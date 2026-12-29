import Izom.FlorpInstantiation

namespace ISARecovery.Explorp

/-! Plotkin-to-Voogd recovery. The replay induction quantifies over complete
frames, so smaller pieces inherit their starting valuation, state, and history.
Single, sequence, and branch replay cases are proved by combinator induction.
Recovery uses one coverage-to-AU witness argument for every combinator. -/

private theorem replayResult_seq
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Encoding Error : Type}
    (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : PrimitiveMeaning sig D)
    (first second : SymbolicFlorp sig V D Cell Location Exit Error)
    (initial : ReplayFrame sig V D Cell State Location Exit Error) :
    replayResult carrier primitive (Florp.seq first second) initial =
      replayResult carrier primitive second (replayResult carrier primitive first initial) := by
  cases initial
  simp [replayResult, ground, Florp.map, executedApplications, finalState, List.append_assoc]

private theorem replayResult_branch
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Encoding Error : Type}
    (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : PrimitiveMeaning sig D)
    (a : Application sig.sort D (Izom.Plotkin.Term sig V) Cell Location Exit Error)
    (suffix : Bool → SymbolicFlorp sig V D Cell Location Exit Error)
    (initial : ReplayFrame sig V D Cell State Location Exit Error) :
    replayResult carrier primitive (Florp.branch a suffix) initial =
      replayResult carrier primitive
        (suffix (branchChoice (groundApplication primitive initial a)))
        (applicationEffect carrier primitive a initial) := by
  cases initial
  simp [replayResult, ground, Florp.map, executedApplications, finalState,
    applicationEffect, groundApplication, List.append_assoc]

/-- Induction over the actual combinators. Each smaller-piece assumption
quantifies over the valuation, current configuration, and preceding history. -/
theorem florp_replay_correspondence
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Encoding Error : Type}
    (carrier : Carrier sig.sort D Cell State Encoding Error)
    (primitive : PrimitiveMeaning sig D)
    (f : SymbolicFlorp sig V D Cell Location Exit Error) :
    ReplayCorrespondence carrier primitive f := by
  induction f with
  | empty =>
      intro initial final
      simp [voogdDenotes, florpModel, Izom.Voogd.Branch.satisfiedBy,
        Izom.Voogd.Branch.effect, Izom.Voogd.Branch.skip, replayISA,
        pc, ground, Florp.map, replayResult, executedApplications, finalState]
  | step a =>
      intro initial final
      simp [voogdDenotes, florpModel, Izom.Voogd.Branch.satisfiedBy,
        Izom.Voogd.Branch.effect, applicationBranch, applicationPC,
        applicationEffect, groundApplication, replayISA, pc, ground,
        Florp.map, replayResult, executedApplications, finalState, Application.map]
  | seq first second ihFirst ihSecond =>
      intro initial final
      constructor
      · rintro ⟨b, ⟨left, right, memberFirst, memberSecond, rfl⟩, satisfied, resultEq⟩
        obtain ⟨satFirst, satSecond⟩ :=
          (Izom.Voogd.Branch.compose_satisfiedBy replayISA left right initial).mp satisfied
        obtain ⟨pcFirst, firstEq⟩ :=
          (ihFirst initial (Izom.Voogd.Branch.effect replayISA left initial)).mp
            ⟨left, memberFirst, satFirst, rfl⟩
        obtain ⟨pcSecond, secondEq⟩ :=
          (ihSecond (Izom.Voogd.Branch.effect replayISA left initial) final).mp
            ⟨right, memberSecond, satSecond,
              (Izom.Voogd.Branch.compose_effect replayISA left right initial).symm.trans resultEq⟩
        rw [← firstEq] at pcSecond secondEq
        refine ⟨?_, ?_⟩
        · simpa [pc, ground, Florp.map, replayResult] using And.intro pcFirst pcSecond
        · rw [replayResult_seq]
          exact secondEq
      · rintro ⟨condition, resultEq⟩
        have conditions :
            pc carrier initial.history (ground primitive initial.valuation first) initial.configuration ∧
            pc carrier (replayResult carrier primitive first initial).history
              (ground primitive (replayResult carrier primitive first initial).valuation second)
              (replayResult carrier primitive first initial).configuration := by
          simpa [pc, ground, Florp.map, replayResult] using condition
        obtain ⟨left, memberFirst, satFirst, firstEq⟩ :=
          (ihFirst initial (replayResult carrier primitive first initial)).mpr ⟨conditions.1, rfl⟩
        obtain ⟨right, memberSecond, satSecond, secondEq⟩ :=
          (ihSecond (replayResult carrier primitive first initial) final).mpr
            ⟨conditions.2, by rw [← replayResult_seq]; exact resultEq⟩
        refine ⟨Izom.Voogd.Branch.compose replayISA left right,
          ⟨left, right, memberFirst, memberSecond, rfl⟩, ?_, ?_⟩
        · apply (Izom.Voogd.Branch.compose_satisfiedBy replayISA left right initial).mpr
          exact ⟨satFirst, by rw [firstEq]; exact satSecond⟩
        · rw [Izom.Voogd.Branch.compose_effect, firstEq]
          exact secondEq
  | branch a suffix ihSuffix =>
      intro initial final
      constructor
      · rintro ⟨b, ⟨choice, continuation, member, rfl⟩, satisfied, resultEq⟩
        obtain ⟨satChoice, satSuffix⟩ :=
          (Izom.Voogd.Branch.compose_satisfiedBy replayISA
            (choiceBranch carrier primitive a choice) continuation initial).mp satisfied
        change applicationPC carrier primitive a initial ∧
          (∃ decide, a.operation.branchDecision = some decide) ∧
          branchChoice (groundApplication primitive initial a) = choice at satChoice
        obtain ⟨admission, decision, choiceEq⟩ := satChoice
        subst choice
        obtain ⟨pcSuffix, suffixEq⟩ :=
          (ihSuffix (branchChoice (groundApplication primitive initial a))
            (applicationEffect carrier primitive a initial) final).mp
            ⟨continuation, member, satSuffix,
              (Izom.Voogd.Branch.compose_effect replayISA _ continuation initial).symm.trans resultEq⟩
        refine ⟨?_, ?_⟩
        · simpa [pc, ground, Florp.map, applicationPC, applicationEffect,
            groundApplication, Application.map] using And.intro admission (And.intro decision pcSuffix)
        · rw [replayResult_branch]
          exact suffixEq
      · rintro ⟨condition, resultEq⟩
        let choice := branchChoice (groundApplication primitive initial a)
        let middle := applicationEffect carrier primitive a initial
        have conditions : applicationPC carrier primitive a initial ∧
            (∃ decide, a.operation.branchDecision = some decide) ∧
            pc carrier middle.history (ground primitive middle.valuation (suffix choice))
              middle.configuration := by
          simpa [choice, middle, pc, ground, Florp.map, applicationPC,
            applicationEffect, groundApplication, Application.map] using condition
        obtain ⟨continuation, member, satSuffix, suffixEq⟩ :=
          (ihSuffix choice middle final).mpr
            ⟨conditions.2.2, by rw [← replayResult_branch]; exact resultEq⟩
        refine ⟨Izom.Voogd.Branch.compose replayISA
          (choiceBranch carrier primitive a choice) continuation,
          ⟨choice, continuation, member, rfl⟩, ?_, ?_⟩
        · apply (Izom.Voogd.Branch.compose_satisfiedBy replayISA _ continuation initial).mpr
          refine ⟨?_, satSuffix⟩
          change applicationPC carrier primitive a initial ∧
            (∃ decide, a.operation.branchDecision = some decide) ∧
            branchChoice (groundApplication primitive initial a) = choice
          exact ⟨conditions.1, conditions.2.1, rfl⟩
        · rw [Izom.Voogd.Branch.compose_effect]
          exact suffixEq

private theorem map_eq_empty
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    (values : (s : Kind) → A s → B s)
    (f : Florp Kind Value A Cell Location Exit Error)
    (h : f.map values = Florp.empty) : f = Florp.empty := by
  cases f <;> simp_all [Florp.map]

/-- Changing operands preserves enrichment because shape retains operations. -/
theorem Oracle.agrees_of_shape_eq
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    {oracle : Oracle Kind Value Cell Error}
    {f : Florp Kind Value A Cell Location Exit Error}
    {g : Florp Kind Value B Cell Location Exit Error}
    (same : f.shape = g.shape) (trusted : oracle.Agrees g) : oracle.Agrees f := by
  have erased : oracle.Agrees g.shape := by
    unfold Oracle.Agrees Florp.shape
    rw [Florp.applications_map]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact trusted b hb
  rw [← same] at erased
  intro a ha
  apply erased (a.map (fun _ _ => ()))
  rw [Florp.shape, Florp.applications_map]
  exact List.mem_map_of_mem ha

/-- Replay is exact on the layouts realized by the source. A witness fixes
only the layout, leaving the new operands and configurations unrestricted. -/
theorem Reference.correspondence
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Error Encoding : Type}
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    {g f : ConcreteFlorp sig D Cell Location Exit Error}
    {i j : Configuration State Location Exit} (source : ref.behavior g i j)
    (same : f.shape = g.shape) (initial final : Configuration State Location Exit) :
    ref.behavior f initial final ↔ denotes ref.carrier [] f initial final :=
  ⟨fun h => (ref.sound _ _ _ h).2,
    ref.completeOnLayout g i j source f initial final same
      (Oracle.agrees_of_shape_eq same (ref.sound g i j source).1)⟩

theorem recover_florp
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Error Encoding : Type}
    (ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error))
    (covered : CoveringExecutions ref)
    (au : ∀ p, AUResult (sampleRecords covered p))
    (envs : StartingEnvironments ref covered au)
    (replay : ∀ p, ReplayCorrespondence ref.carrier ref.primitive (au p).candidate) :
    VoogdRecoveryStatement ref covered au envs := by
  apply (recovery_statement_iff ref covered au envs replay).mpr
  intro p initial final
  constructor
  · rintro ⟨execution, rfl, referenceExecution⟩
    have feasible := (ref.sound execution initial final referenceExecution).2
    obtain ⟨θ, reconstructed⟩ := covered.reference_instance au
      (covered.shape execution) execution initial final rfl referenceExecution
    rw [envs.ground_correspondence (covered.shape execution) θ execution
      initial final rfl referenceExecution reconstructed]
    exact feasible
  · intro learnedExecution
    obtain ⟨g, i, j, source, _, sameLayout⟩ := covered.candidate_source au p
    have same := (shape_ground ref.primitive (envs.candidateEnv p initial)
      (au p).candidate).trans sameLayout
    exact ⟨_, covered.candidate_shape au p (envs.candidateEnv p initial),
      (ref.correspondence source same initial final).mpr learnedExecution⟩

end ISARecovery.Explorp
