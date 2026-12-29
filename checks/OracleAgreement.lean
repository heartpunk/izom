import Izom

/-! One conditional instruction. The source reads the state bit and exits
with that bit. Define its two executions independently of replay and AU. -/
namespace OracleAgreement
open ISARecovery.Explorp Izom.Plotkin

abbrev sig : Signature := ⟨Unit, Bool, fun _ => 0, fun _ _ => (), fun _ => ()⟩
abbrev D (_ : sig.sort) := Bool
abbrev Cell (_ : sig.sort) := Unit
abbrev V (_ : sig.sort) := Empty
abbrev G := Glarp sig.sort D Empty
abbrev App := Application sig.sort D D Cell Unit Bool Empty
abbrev Trace := ConcreteFlorp sig D Cell Unit Bool Empty
abbrev Config := Configuration Bool Unit Bool

def carrier : Carrier sig.sort D Cell Bool G Empty :=
  ⟨fun b _ _ => b, fun _ _ _ b => b, id, some, fun _ => rfl⟩

def g : G := ⟨1, fun _ => (), 0, Fin.elim0, fun _ => .ok (fun j => Fin.elim0 j)⟩

def oracle : Oracle sig.sort D Cell Empty where
  enrich op := ⟨op, [], List.finRange op.inputCount, fun _ => [], fun _ _ => [],
    if h : 0 < op.inputCount then some (fun args _ => args ⟨0, h⟩) else none⟩
  preservesFunction _ := rfl

def app (x b : Bool) : App :=
  ⟨oracle.enrich g, 0, (), fun _ => x, fun _ => .state (), fun j => Fin.elim0 j,
    fun j => Fin.elim0 j, [], [], [], (), [(false, .exit false), (true, .exit true)], .exit b⟩

def run (b : Bool) : Trace := .branch (app b b) (fun _ => .empty)
def start (b : Bool) : Config := ⟨b, .next ()⟩
def finish (b : Bool) : Config := ⟨b, .exit b⟩
def source (f : Trace) (i j : Config) : Prop :=
  ∃ b, f = run b ∧ i = start b ∧ j = finish b

theorem trusted (b : Bool) : oracle.Agrees (run b) := by
  intro a ha
  simp [run, Florp.applications] at ha
  subst a
  rfl

def withDecision (b : Bool) (decide : g.Inputs → g.Outputs → Bool) : App :=
  { app b b with operation := { oracle.enrich g with branchDecision := some decide } }

def branchWith (b : Bool) (decide : g.Inputs → g.Outputs → Bool) : Trace :=
  .branch (withDecision b decide) (fun _ => .empty)

theorem matchesExit (b : Bool) (decide : g.Inputs → g.Outputs → Bool)
    (h : decide (fun _ => b) (fun j => Fin.elim0 j) = b) :
    denotes carrier [] (branchWith b decide) (start b) (finish b) := by
  have step : effect carrier (withDecision b decide) (start b) = finish b := by
    simp only [effect, withDecision, app, oracle, g]
    erw [h]
    cases b <;> rfl
  refine ⟨?_, ?_⟩
  · rw [branchWith, pc]
    refine ⟨?_, ⟨_, rfl⟩, trivial⟩
    refine ⟨rfl, rfl, fun _ => rfl, by simp [withDecision, app], _, rfl, rfl, rfl, rfl,
      by simp [withDecision, app], ?_, ?_⟩
    · change (decide (fun _ => b) (fun j => Fin.elim0 j), Control.exit b) ∈ (app b b).successors
      rw [h]
      cases b
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact congrArg Configuration.control step
  · exact step

theorem feasible (b : Bool) : denotes carrier [] (run b) (start b) (finish b) :=
  matchesExit b (fun args _ => args (0 : Fin 1)) rfl

/-- Erasure leaves exactly the operand undetermined. -/
theorem sameLayout (f : Trace) (b : Bool) (h : f.shape = (run b).shape) :
    ∃ x, f = .branch (app x b) (fun _ => .empty) := by
  cases f <;> simp only [Florp.shape, run, Florp.map, Florp.branch.injEq,
    reduceCtorEq] at h
  case branch a suffix =>
    obtain ⟨ha, hs⟩ := h
    have empty : suffix = fun _ => .empty := by
      funext c
      have hc := congrFun hs c
      cases e : suffix c <;> simp_all [Florp.map]
    subst suffix
    cases a with
    | mk op occ site args src outputs dst reads writes links fall succ out =>
      have hop := congrArg Application.operation ha
      change op = oracle.enrich g at hop
      subst op
      simp only [app, Application.map, Application.mk.injEq, heq_eq_eq, List.map_nil, List.map_eq_nil_iff] at ha
      rcases ha with ⟨_, rfl, _, _, rfl, _, rfl, rfl, rfl, rfl, _, rfl, rfl⟩
      have argsEq : args = fun _ => args (0 : Fin 1) := by
        funext i
        rw [show i = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _]
      have outputsEq : outputs = fun j => Fin.elim0 j := by funext j; exact Fin.elim0 j
      refine ⟨args (0 : Fin 1), ?_⟩
      conv => lhs; rw [argsEq, outputsEq]
      rfl

theorem complete (f : Trace) (i j : Config) (b : Bool)
    (layoutEq : f.shape = (run b).shape) (ok : denotes carrier [] f i j) :
    source f i j := by
  obtain ⟨x, rfl⟩ := sameLayout f b layoutEq
  obtain ⟨condition, rfl⟩ := ok
  rw [pc] at condition
  obtain ⟨⟨_, ctrl, args, _, _, _, _, _, _, _, _, outcome⟩, _⟩ := condition
  have input : x = i.state := args (0 : Fin 1)
  have init : i = start x := by cases i; simp_all [start, app]
  subst i
  have choice : x = b := by
    cases x <;> change Control.exit _ = Control.exit b at outcome <;> exact Control.exit.inj outcome
  subst x
  exact ⟨b, rfl, rfl, by cases b <;> rfl⟩

theorem map_id {A : sig.sort → Type} (f : Florp sig.sort D A Cell Unit Bool Empty) :
    f.map (fun _ x => x) = f := by
  have aid (a : Application sig.sort D A Cell Unit Bool Empty) :
      a.map (fun _ x => x) = a := by
    simp [Application.map, show (fun r : Read sig.sort A Cell => Read.mk r.kind r.cell r.value) = id
      from rfl, show (fun w : Write sig.sort A Cell =>
        Write.mk w.kind w.outputIndex w.cell w.value) = id from rfl]
  induction f <;> simp_all only [Florp.map]

def ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell) (State := Bool)
    (Location := Unit) (Exit := Bool) (Encoding := G) (Error := Empty) where
  carrier := carrier
  oracle := oracle
  primitive b _ := b
  inputEnv _ _ := Empty.elim
  behavior := source
  sound := by
    rintro _ _ _ ⟨b, rfl, rfl, rfl⟩
    exact ⟨trusted b, feasible b⟩
  completeOnLayout := by
    rintro _ _ _ ⟨b, rfl, rfl, rfl⟩ f i j h _ ok
    exact complete f i j b h ok
  encodeRecord f := f.map (fun _ b => .app b (fun j => Fin.elim0 j))
  recordRoundTrip := by
    intro f i
    unfold ground
    rw [Florp.map_map]
    exact map_id f

def capture (b : Bool) : CapturedExecution ref :=
  ⟨start b, finish b, run b, b, rfl, rfl, rfl⟩

def label : Florp sig.sort D (fun _ => Unit) Cell Unit Bool Empty → Bool
  | .branch a _ => match a.outcome with
    | .exit b => b
    | .next _ => false
  | _ => false

abbrev Record := SymbolicFlorp sig V D Cell Unit Bool Empty

theorem uniqueRow (b : Bool) (row : Record)
    (h : ∃ f i j, label f.shape = b ∧ ref.encodeRecord f = row ∧ ref.behavior f i j) :
    row = ref.encodeRecord (run b) := by
  rcases h with ⟨f, i, j, eq, rfl, c, rfl, rfl, rfl⟩
  change c = b at eq
  rw [eq]

def covered : CoveringExecutions ref where
  PathShape := Bool
  classOfLayout := label
  samples b := [capture b]
  shapesAndControlsCovered := by
    rintro _ _ _ ⟨b, rfl, rfl, rfl⟩
    exact ⟨capture b, List.mem_cons_self, rfl⟩
  separating b := by
    constructor
    · exact List.cons_ne_nil _ _
    · intro row h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨run b, start b, finish b, rfl, rfl, b, rfl, rfl, rfl⟩
    · rintro row ⟨f, i, j, _, enc, h⟩
      exact ⟨f, i, j, enc, h⟩
    · intro x hx y hy
      rw [uniqueRow b x hx, uniqueRow b y hy]
    · intro _ _ constant row h
      rw [uniqueRow b row h]
      exact constant _ List.mem_cons_self
    · intro _ _ shared row h
      rw [uniqueRow b row h]
      exact shared _ List.mem_cons_self

def au (b : Bool) : AUResult (sampleRecords covered b) where
  candidate := ref.encodeRecord (run b)
  returned := [identity]
  length_eq := rfl
  reconstructs := by
    intro n θ row sub recd
    change [ref.encodeRecord (run b)][n]? = some row at recd
    cases n <;> simp at sub recd
    subst θ row
    unfold specialize
    rw [show (fun s => @substitute sig V V s identity) = (fun _ t => t) by
      funext s t; exact substitute_identity t]
    exact map_id _
  least other generalizes := generalizes _ List.mem_cons_self

def envs : StartingEnvironments ref covered au where
  candidateEnv _ _ _ := Empty.elim
  corresponds := by
    intro _ _ _ _ _ _ _ _ _ _ x
    exact Empty.elim x

theorem recovered : VoogdRecoveryStatement ref covered au envs :=
  recover_florp ref covered au envs (fun _ => florp_replay_correspondence _ _ _)

/-- Each bit leads to its own satisfied Voogd branch and exit. -/
theorem bothOutcomes (b : Bool) : ∃ branch,
    florpModel carrier ref.primitive (au b).candidate branch ∧
    Izom.Voogd.Branch.satisfiedBy replayISA branch ⟨envs.candidateEnv b (start b), [], start b⟩ ∧
    (Izom.Voogd.Branch.effect replayISA branch
      ⟨envs.candidateEnv b (start b), [], start b⟩).configuration = finish b :=
  (recovered b (start b) (finish b)).mp ⟨run b, rfl, b, rfl, rfl, rfl⟩

/-- The reverse implication rules out a spurious exit on either input. -/
theorem onlyOutcome (b c : Bool) (branch)
    (member : florpModel carrier ref.primitive (au b).candidate branch)
    (sat : Izom.Voogd.Branch.satisfiedBy replayISA branch ⟨envs.candidateEnv b (start b), [], start b⟩)
    (result : (Izom.Voogd.Branch.effect replayISA branch
      ⟨envs.candidateEnv b (start b), [], start b⟩).configuration = ⟨b, .exit c⟩) :
    c = b := by
  obtain ⟨_, _, x, _, startEq, finalEq⟩ :=
    (recovered b (start b) ⟨b, .exit c⟩).mpr ⟨branch, member, sat, result⟩
  have same : b = x := congrArg Configuration.state startEq
  exact (Control.exit.inj (congrArg Configuration.control finalEq)).trans same.symm

/-- Even when a constant decision happens to predict the recorded exit,
the same Glarp cannot be enriched with that decision. -/
def fixed (b : Bool) : Trace := branchWith b (fun _ _ => b)

theorem rejectsFixed (b : Bool) :
    denotes carrier [] (fixed b) (start b) (finish b) ∧ ¬ oracle.Agrees (fixed b) := by
  constructor
  · exact matchesExit b (fun _ _ => b) rfl
  · intro agree
    have eq := agree _ List.mem_cons_self
    have decision := eq_of_heq (Glorp.mk.inj eq).2.2.2.2.2
    have same : (fun (xs : g.Inputs) (_ : g.Outputs) => xs (0 : Fin 1)) = (fun _ _ => b) :=
      Option.some.inj decision
    have absurd := congrFun (congrFun same (fun _ => !b)) (fun j => Fin.elim0 j)
    cases b <;> contradiction

theorem noFixedSource (b : Bool) (i j : Config) : ¬ ref.behavior (fixed b) i j :=
  fun h => (rejectsFixed b).2 (ref.sound _ _ _ h).1

#print axioms covered
#print axioms recovered
#print axioms bothOutcomes
#print axioms onlyOutcome
#print axioms rejectsFixed
#print axioms noFixedSource
end OracleAgreement
