import Izom.GlarpGlorpFlorp
import Izom.AntiUnification
import Izom.VoogdAlgebra

namespace ISARecovery.Explorp

section Interpretation
variable {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
variable {State Location Exit Encoding Error : Type}

/-- A valuation is kept with the concrete state and the earlier applications.
Composition carries all three, including results of tests preceding a branch. -/
structure ReplayFrame (sig : Izom.Plotkin.Signature) (V D Cell : sig.sort → Type)
    (State Location Exit Error : Type) where
  valuation : (s : sig.sort) → V s → D s
  history : List (Application sig.sort D D Cell Location Exit Error)
  configuration : Configuration State Location Exit

local notation "Frame" => ReplayFrame sig V D Cell State Location Exit Error
local notation "Symbolic" => SymbolicFlorp sig V D Cell Location Exit Error
local notation "SymbolicApp" => Application sig.sort D (Izom.Plotkin.Term sig V) Cell Location Exit Error
local notation "Concrete" => ConcreteFlorp sig D Cell Location Exit Error
abbrev PrimitiveMeaning (sig : Izom.Plotkin.Signature) (D : sig.sort → Type) :=
  (op : sig.operator) → ((i : Fin (sig.arity op)) → D (sig.domain op i)) → D (sig.codomain op)
local notation "Primitive" => PrimitiveMeaning sig D

/-- A concrete instance of the existing Voogd algebra. Its substitutions are
state transformers; PCs are predicates. No recovery law is assumed. -/
def replayISA : Izom.Voogd.SymbolicISA (Frame → Frame) (Frame → Prop) Frame where
  id_sub := id
  compose_sub first second := fun s => second (first s)
  eval_sub effect s := effect s
  pc_true := fun _ => True
  pc_and first second := fun s => first s ∧ second s
  pc_lift effect condition := fun s => condition (effect s)
  satisfies s condition := condition s
  eval_compose _ _ _ := rfl
  eval_id _ := rfl
  compose_id_left _ := rfl
  compose_id_right _ := rfl
  compose_assoc _ _ _ := rfl
  sat_true _ := True.intro
  sat_and _ _ _ := Iff.rfl
  sat_lift _ _ _ := Iff.rfl
  pc_not condition := fun s => ¬ condition s
  sat_not _ _ := Iff.rfl

/-- Ground one application's expressions in its current symbolic valuation. -/
def groundApplication (primitive : Primitive) (frame : Frame) (a : SymbolicApp) :
    Application sig.sort D D Cell Location Exit Error :=
  a.map (fun _ => Izom.Plotkin.interpret primitive frame.valuation)

/-- The same callable Glorp computes outputs; the frame records the actual
application and advances its configuration. -/
def applicationEffect (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (a : SymbolicApp) (frame : Frame) : Frame :=
  let concrete := groundApplication primitive frame a
  { frame with
    history := frame.history ++ [concrete]
    configuration := effect carrier concrete frame.configuration }

/-- Admission is derived from operations, sources, reads, and actual outputs. -/
def applicationPC (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (a : SymbolicApp) (frame : Frame) : Prop :=
  admitted carrier frame.history (groundApplication primitive frame a) frame.configuration

/-- A nonbranching application interpreted as an existing Voogd branch. -/
def applicationBranch (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (a : SymbolicApp) :
    Izom.Voogd.Branch (Frame → Frame) (Frame → Prop) where
  sub := applicationEffect carrier primitive a
  pc := fun frame => applicationPC carrier primitive a frame ∧
    a.operation.branchDecision = none

/-- A branching application with the PC for one of its two possible choices.
The linked prior test value is checked by applicationPC before this choice. -/
def choiceBranch (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (a : SymbolicApp) (choice : Bool) :
    Izom.Voogd.Branch (Frame → Frame) (Frame → Prop) where
  sub := applicationEffect carrier primitive a
  pc := fun frame => applicationPC carrier primitive a frame ∧
    (∃ decide, a.operation.branchDecision = some decide) ∧
    branchChoice (groundApplication primitive frame a) = choice

/-- Voogd's collection of paths, composed using its existing branch operation.
Both suffixes are present; their choice PCs select the feasible one. -/
def florpModel (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) : Symbolic →
    Izom.Voogd.BranchModel (Frame → Frame) (Frame → Prop)
  | .empty => fun b => b = Izom.Voogd.Branch.skip replayISA
  | .step a => fun b => b = applicationBranch carrier primitive a
  | .seq first second => fun b => ∃ left right,
      florpModel carrier primitive first left ∧
      florpModel carrier primitive second right ∧
      b = Izom.Voogd.Branch.compose replayISA left right
  | .branch a suffix => fun b => ∃ choice continuation,
      florpModel carrier primitive (suffix choice) continuation ∧
      b = Izom.Voogd.Branch.compose replayISA
        (choiceBranch carrier primitive a choice) continuation

/-- Pairwise disjointness of Florp path conditions (ICTAC 2023, Lemma 1).
Two branches accepting the same frame are equal as branches, even away from
that frame. This uses the deterministic choice of a Florp, so it need not
hold for arbitrary Voogd branch models. -/
theorem florpModel_eq_of_satisfied
    (carrier : Carrier sig.sort D Cell State Encoding Error) (primitive : Primitive)
    (f : Symbolic) :
    ∀ (initial : Frame) (b c : Izom.Voogd.Branch (Frame → Frame) (Frame → Prop)),
      florpModel carrier primitive f b → florpModel carrier primitive f c →
      b.satisfiedBy replayISA initial → c.satisfiedBy replayISA initial → b = c := by
  induction f with
  | empty | step _ =>
      intro _ _ _ hb hc _ _
      exact hb.trans hc.symm
  | seq first second ihFirst ihSecond =>
      intro initial b c hb hc sb sc
      obtain ⟨left, right, hl, hr, rfl⟩ := hb
      obtain ⟨left', right', hl', hr', rfl⟩ := hc
      obtain ⟨sl, sr⟩ := (Izom.Voogd.Branch.compose_satisfiedBy replayISA _ _ initial).mp sb
      obtain ⟨sl', sr'⟩ := (Izom.Voogd.Branch.compose_satisfiedBy replayISA _ _ initial).mp sc
      cases ihFirst initial left left' hl hl' sl sl'
      cases ihSecond (left.effect replayISA initial) right right' hr hr' sr sr'
      rfl
  | branch a suffix ih =>
      intro initial b c hb hc sb sc
      obtain ⟨choice, tail, ht, rfl⟩ := hb
      obtain ⟨other, tail', ht', rfl⟩ := hc
      obtain ⟨guard, st⟩ := (Izom.Voogd.Branch.compose_satisfiedBy replayISA _ _ initial).mp sb
      obtain ⟨guard', st'⟩ := (Izom.Voogd.Branch.compose_satisfiedBy replayISA _ _ initial).mp sc
      have same : choice = other := guard.2.2.symm.trans guard'.2.2
      cases same
      cases ih choice (applicationEffect carrier primitive a initial) tail tail' ht ht' st st'
      rfl

/-- Symbolic meaning is Voogd path membership, PC satisfaction, and evaluation. -/
def voogdDenotes (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (f : Symbolic) (initial final : Frame) : Prop :=
  ∃ b, florpModel carrier primitive f b ∧
    Izom.Voogd.Branch.satisfiedBy replayISA b initial ∧
    Izom.Voogd.Branch.effect replayISA b initial = final

/-- The concrete replay specification retains the same valuation and appends
only applications on the selected execution path. -/
def replayResult (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (f : Symbolic) (initial : Frame) : Frame :=
  let concrete := ground primitive initial.valuation f
  { initial with
    history := initial.history ++ executedApplications carrier concrete initial.configuration
    configuration := finalState carrier concrete initial.configuration }

/-- Pointwise replay correspondence with arbitrary starting history. This is the
claim for combinator induction, not whole-program membership of each subpiece. -/
def ReplayCorrespondence (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : Primitive) (f : Symbolic) : Prop :=
  ∀ initial final : Frame, voogdDenotes carrier primitive f initial final ↔
    pc carrier initial.history (ground primitive initial.valuation f) initial.configuration ∧
    replayResult carrier primitive f initial = final

/-- Project Voogd evaluation back to the observable configuration. History is
still threaded inside the Voogd state, not reset at subexecutions. -/
theorem voogd_configuration_iff
    (carrier : Carrier sig.sort D Cell State Encoding Error) (primitive : Primitive)
    (f : Symbolic) (correct : ReplayCorrespondence carrier primitive f)
    (initial : Frame) (final : Configuration State Location Exit) :
    (∃ b, florpModel carrier primitive f b ∧
      Izom.Voogd.Branch.satisfiedBy replayISA b initial ∧
      (Izom.Voogd.Branch.effect replayISA b initial).configuration = final) ↔
    denotes carrier initial.history (ground primitive initial.valuation f)
      initial.configuration final := by
  constructor
  · rintro ⟨b, member, satisfied, finalEq⟩
    obtain ⟨condition, resultEq⟩ := (correct initial
      (Izom.Voogd.Branch.effect replayISA b initial)).mp
        ⟨b, member, satisfied, rfl⟩
    refine ⟨condition, ?_⟩
    have configurationEq := congrArg ReplayFrame.configuration resultEq
    exact configurationEq.trans finalEq
  · rintro ⟨condition, finalEq⟩
    obtain ⟨b, member, satisfied, resultEq⟩ :=
      (correct initial (replayResult carrier primitive f initial)).mpr ⟨condition, rfl⟩
    refine ⟨b, member, satisfied, ?_⟩
    rw [resultEq]
    exact finalEq

/-- Recovery stated in the existing Voogd model of branches, with candidate
inputs bound to the corresponding reference initial configuration. -/
def VoogdRecoveryStatement
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (envs : StartingEnvironments ref covered au) : Prop :=
  ∀ p initial final,
    (∃ f, covered.shape f = p ∧ ref.behavior f initial final) ↔ ∃ b,
    florpModel ref.carrier ref.primitive (au p).candidate b ∧
    Izom.Voogd.Branch.satisfiedBy replayISA b
      ⟨envs.candidateEnv p initial, [], initial⟩ ∧
    (Izom.Voogd.Branch.effect replayISA b
      ⟨envs.candidateEnv p initial, [], initial⟩).configuration = final

/-- The existing recovery statement and the Voogd-connected one express the
same claim once combinator replay correspondence is established. -/
theorem recovery_statement_iff
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (envs : StartingEnvironments ref covered au)
    (replay : ∀ p, ReplayCorrespondence ref.carrier ref.primitive (au p).candidate) :
    VoogdRecoveryStatement ref covered au envs ↔ RecoveryStatement ref covered au envs := by
  unfold VoogdRecoveryStatement RecoveryStatement
  constructor
  · intro h p initial final
    exact (h p initial final).trans
      (voogd_configuration_iff ref.carrier ref.primitive (au p).candidate
        (replay p)
        ⟨envs.candidateEnv p initial, [], initial⟩ final)
  · intro h p initial final
    exact (h p initial final).trans
      (voogd_configuration_iff ref.carrier ref.primitive (au p).candidate
        (replay p)
        ⟨envs.candidateEnv p initial, [], initial⟩ final).symm

/-- Plotkin reconstruction evaluated in corresponding valuations gives the same
concrete Florp, hence the same Voogd admission checks and callable operations. -/
theorem ground_reconstructed
    (primitive : Primitive) (env : (s : sig.sort) → V s → D s)
    (θ : Izom.Plotkin.Substitution sig V V) (candidate record : Symbolic)
    (reconstructed : specialize θ candidate = record) :
    ground primitive (correspondingEnv primitive env θ) candidate =
      ground primitive env record := by
  rw [← ground_specialize, reconstructed]

end Interpretation
end ISARecovery.Explorp
