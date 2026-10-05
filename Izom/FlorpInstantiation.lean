import Izom.FlorpVoogd

namespace ISARecovery.Explorp

section SlotExtensionality
variable {Kind : Type} {Value A Cell : Kind → Type} {Location Exit Error : Type}

theorem list_eq_of_two_maps {α β γ : Type} (f : α → β) (g : α → γ)
    (joint : ∀ a b, f a = f b → g a = g b → a = b)
    (xs ys : List α) (first : xs.map f = ys.map f) (second : xs.map g = ys.map g) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
      cases ys with
      | nil => simp at first
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at first second
          rw [joint x y first.1 second.1, ih ys first.2 second.2]

theorem reads_eq (xs ys : List (Read Kind A Cell))
    (shapes : xs.map (fun r => (⟨r.kind, r.cell, ()⟩ : Read Kind (fun _ => Unit) Cell)) =
      ys.map (fun r => (⟨r.kind, r.cell, ()⟩ : Read Kind (fun _ => Unit) Cell)))
    (values : xs.map (fun r => (⟨r.kind, r.value⟩ : (s : Kind) × A s)) =
      ys.map (fun r => (⟨r.kind, r.value⟩ : (s : Kind) × A s))) : xs = ys := by
  apply list_eq_of_two_maps _ _ _ xs ys shapes values
  intro a b shapeEq valueEq
  cases a
  cases b
  simp_all [Read.mk.injEq]

theorem writes_eq (xs ys : List (Write Kind A Cell))
    (shapes : xs.map (fun r => (⟨r.kind, r.outputIndex, r.cell, ()⟩ : Write Kind (fun _ => Unit) Cell)) =
      ys.map (fun r => (⟨r.kind, r.outputIndex, r.cell, ()⟩ : Write Kind (fun _ => Unit) Cell)))
    (values : xs.map (fun r => (⟨r.kind, r.value⟩ : (s : Kind) × A s)) =
      ys.map (fun r => (⟨r.kind, r.value⟩ : (s : Kind) × A s))) : xs = ys := by
  apply list_eq_of_two_maps _ _ _ xs ys shapes values
  intro a b shapeEq valueEq
  cases a
  cases b
  simp_all [Write.mk.injEq]

theorem Application.eq_of_shape_observations
    (a b : Application Kind Value A Cell Location Exit Error)
    (shapeEq : a.map (fun _ _ => ()) = b.map (fun _ _ => ()))
    (valuesEq : ∀ slot index, a.observeValue slot index = b.observeValue slot index) : a = b := by
  cases a with
  | mk op occ site args sources outputs dest reads writes links fall successors outcome =>
    cases b with
    | mk op' occ' site' args' sources' outputs' dest' reads' writes' links' fall' successors' outcome' =>
      have operationEq := congrArg Application.operation shapeEq
      dsimp [Application.map] at operationEq
      cases operationEq
      simp only [Application.map, Application.mk.injEq, heq_eq_eq] at shapeEq
      rcases shapeEq with ⟨_, rfl, rfl, _, rfl, _, rfl, readsShape, writesShape, rfl, rfl, rfl, rfl⟩
      have argsEq : args = args' := by
        funext i
        have h := valuesEq .argument i.val
        simpa [Application.observeValue, i.isLt] using h
      have outputsEq : outputs = outputs' := by
        funext i
        have h := valuesEq .output i.val
        simpa [Application.observeValue, i.isLt] using h
      have readsValues : reads.map (fun r => (⟨r.kind, r.value⟩ : (k : Kind) × A k)) =
          reads'.map (fun r => (⟨r.kind, r.value⟩ : (k : Kind) × A k)) := by
        apply List.ext_getElem?
        intro i
        have h := valuesEq .read i
        simpa [Application.observeValue, List.getElem?_map, Option.map_eq_bind, Function.comp_def] using h
      have writesValues : writes.map (fun r => (⟨r.kind, r.value⟩ : (k : Kind) × A k)) =
          writes'.map (fun r => (⟨r.kind, r.value⟩ : (k : Kind) × A k)) := by
        apply List.ext_getElem?
        intro i
        have h := valuesEq .write i
        simpa [Application.observeValue, List.getElem?_map, Option.map_eq_bind, Function.comp_def] using h
      have readsEq := reads_eq reads reads' readsShape readsValues
      have writesEq := writes_eq writes writes' writesShape writesValues
      subst args' outputs' reads' writes'
      rfl

end SlotExtensionality


section
variable {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
variable {Location Exit Error : Type}
local notation "TypedTerm" => ((s : sig.sort) × Izom.Plotkin.Term sig V s)

@[simp] theorem observeSubterm_aspect
    (f : SymbolicFlorp sig V D Cell Location Exit Error)
    (p : ObservationPosition) (aspect : ObservationAspect) :
    observeSubterm f { p with aspect := aspect } = observeSubterm f p := rfl

theorem term_of_operator {s : sig.sort} (t : Izom.Plotkin.Term sig V s)
    (op : sig.operator) (head : observeOperator t = some op) :
    ∃ args : (i : Fin (sig.arity op)) → Izom.Plotkin.Term sig V (sig.domain op i),
      (⟨s, t⟩ : TypedTerm) = ⟨sig.codomain op, .app op args⟩ := by
  cases t with
  | var x => simp [observeOperator] at head
  | app other args =>
      simp only [observeOperator, Option.some.injEq] at head
      cases head
      exact ⟨args, rfl⟩

def substituteObserved (θ : Izom.Plotkin.Substitution sig V V) (t : TypedTerm) : TypedTerm :=
  ⟨t.1, Izom.Plotkin.substitute θ t.2⟩

theorem Florp.applications_map
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    (values : (s : Kind) → A s → B s)
    (f : Florp Kind Value A Cell Location Exit Error) :
    (f.map values).applications = f.applications.map (Application.map values) := by
  induction f with
  | empty => rfl
  | step a => rfl
  | seq first second ihFirst ihSecond =>
      simp [Florp.map, Florp.applications, ihFirst, ihSecond]
  | branch a suffix ih =>
      simp [Florp.map, Florp.applications, ih]

theorem Application.observeValue_map
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    (values : (s : Kind) → A s → B s)
    (a : Application Kind Value A Cell Location Exit Error)
    (slot : ObservationSlot) (index : Nat) :
    (a.map values).observeValue slot index =
      (a.observeValue slot index).map (fun t => ⟨t.1, values t.1 t.2⟩) := by
  cases slot <;> simp [Application.observeValue, Application.map, List.getElem?_map]
  all_goals
    first
    | split <;> rfl
    | cases h : a.observedReads[index]? <;> rfl
    | cases h : a.observedWrites[index]? <;> rfl

theorem Florp.observeValue_map
    {Kind : Type} {Value A B Cell : Kind → Type} {Location Exit Error : Type}
    (values : (s : Kind) → A s → B s)
    (f : Florp Kind Value A Cell Location Exit Error) (p : ObservationPosition) :
    (f.map values).observeValue p =
      (f.observeValue p).map (fun t => ⟨t.1, values t.1 t.2⟩) := by
  unfold Florp.observeValue
  rw [Florp.applications_map, List.getElem?_map]
  cases h : f.applications[p.application]? with
  | none => rfl
  | some a =>
      change (a.map values).observeValue p.slot p.index =
        (a.observeValue p.slot p.index).map (fun t => ⟨t.1, values t.1 t.2⟩)
      exact a.observeValue_map values p.slot p.index

theorem Florp.applications_length_shape
    {Kind : Type} {Value A Cell : Kind → Type} {Location Exit Error : Type}
    (f : Florp Kind Value A Cell Location Exit Error) :
    f.shape.applications.length = f.applications.length := by
  simp [Florp.shape, Florp.applications_map]

theorem Florp.eq_of_shape_applications
    {Kind : Type} {Value A Cell : Kind → Type} {Location Exit Error : Type}
    (f g : Florp Kind Value A Cell Location Exit Error)
    (shapeEq : f.shape = g.shape) (applicationsEq : f.applications = g.applications) :
    f = g := by
  induction f generalizing g with
  | empty =>
      cases g <;> simp_all [Florp.shape, Florp.map]
  | step a =>
      cases g <;> simp_all [Florp.shape, Florp.map, Florp.applications]
  | seq first second ihFirst ihSecond =>
      cases g <;> simp [Florp.shape, Florp.map] at shapeEq
      rename_i first' second'
      have firstShape : first.shape = first'.shape := shapeEq.1
      have secondShape : second.shape = second'.shape := shapeEq.2
      have lengthEq : first.applications.length = first'.applications.length := by
        simpa only [Florp.applications_length_shape] using
          congrArg (fun f => f.applications.length) firstShape
      change first.applications ++ second.applications =
        first'.applications ++ second'.applications at applicationsEq
      have firstEq : first.applications = first'.applications := by
        simpa [List.take_append, lengthEq] using
          congrArg (List.take first.applications.length) applicationsEq
      have secondEq : second.applications = second'.applications := by
        simpa [List.drop_append, lengthEq] using
          congrArg (List.drop first.applications.length) applicationsEq
      rw [ihFirst first' firstShape firstEq, ihSecond second' secondShape secondEq]
  | branch a suffix ih =>
      cases g <;> simp [Florp.shape, Florp.map] at shapeEq
      rename_i a' suffix'
      change a :: (suffix false).applications ++ (suffix true).applications =
        a' :: (suffix' false).applications ++ (suffix' true).applications at applicationsEq
      simp only [List.cons_append, List.cons.injEq] at applicationsEq
      have suffixShape : ∀ choice, (suffix choice).shape = (suffix' choice).shape :=
        fun choice => congrFun shapeEq.2 choice
      have lengthEq : (suffix false).applications.length = (suffix' false).applications.length := by
        simpa only [Florp.applications_length_shape] using
          congrArg (fun f => f.applications.length) (suffixShape false)
      have falseEq : (suffix false).applications = (suffix' false).applications := by
        simpa [List.take_append, lengthEq] using
          congrArg (List.take (suffix false).applications.length) applicationsEq.2
      have trueEq : (suffix true).applications = (suffix' true).applications := by
        simpa [List.drop_append, lengthEq] using
          congrArg (List.drop (suffix false).applications.length) applicationsEq.2
      have suffixEq : suffix = suffix' := by
        funext choice
        cases choice
        · exact ih false (suffix' false) (suffixShape false) falseEq
        · exact ih true (suffix' true) (suffixShape true) trueEq
      rw [applicationsEq.1, suffixEq]

theorem Florp.eq_of_shape_observations
    {Kind : Type} {Value A Cell : Kind → Type} {Location Exit Error : Type}
    (f g : Florp Kind Value A Cell Location Exit Error)
    (shapeEq : f.shape = g.shape)
    (valuesEq : ∀ p, f.observeValue p = g.observeValue p) : f = g := by
  apply Florp.eq_of_shape_applications f g shapeEq
  apply List.ext_getElem?
  intro i
  have atShape := congrArg (fun f => f.applications[i]?) shapeEq
  simp only [Florp.shape, Florp.applications_map, List.getElem?_map] at atShape
  cases hf : f.applications[i]? with
  | none =>
      cases hg : g.applications[i]? <;> simp_all
  | some a =>
      cases hg : g.applications[i]? with
      | none => simp_all
      | some b =>
          have appShape : a.map (fun _ _ => ()) = b.map (fun _ _ => ()) := by
            simpa [hf, hg] using atShape
          have appValues : ∀ slot index, a.observeValue slot index = b.observeValue slot index := by
            intro slot index
            have h := valuesEq ⟨i, slot, index, [], .term⟩
            simpa [Florp.observeValue, hf, hg] using h
          rw [Application.eq_of_shape_observations a b appShape appValues]

theorem observeRoot_same_sort
    (f g : SymbolicFlorp sig V D Cell Location Exit Error) (shapeEq : layout f = layout g)
    (p : ObservationPosition) {s : sig.sort} (t : Izom.Plotkin.Term sig V s)
    (observed : observeRoot f p = some ⟨s, t⟩) :
    ∃ u : Izom.Plotkin.Term sig V s, observeRoot g p = some ⟨s, u⟩ := by
  have atShape := congrArg (fun f => f.observeValue p) shapeEq
  simp only [layout, Florp.shape, Florp.observeValue_map] at atShape
  change (observeRoot f p).map (fun t => (⟨t.1, ()⟩ : (s : sig.sort) × Unit)) =
    (observeRoot g p).map (fun t => (⟨t.1, ()⟩ : (s : sig.sort) × Unit)) at atShape
  rw [observed] at atShape
  cases h : observeRoot g p with
  | none => simp [h] at atShape
  | some root =>
      obtain ⟨sort, value⟩ := root
      have sortEq : s = sort := by
        simpa [h] using atShape
      cases sortEq
      exact ⟨value, rfl⟩

theorem observeRoot_specialize (θ : Izom.Plotkin.Substitution sig V V)
    (f : (SymbolicFlorp sig V D Cell Location Exit Error)) (p : ObservationPosition) :
    observeRoot (specialize θ f) p = (observeRoot f p).map (substituteObserved θ) := by
  unfold observeRoot Florp.observeValue specialize
  rw [Florp.applications_map, List.getElem?_map]
  cases h : f.applications[p.application]? with
  | none => simp
  | some a =>
      cases p.slot <;>
        simp [Application.map, Application.observeValue, substituteObserved, List.getElem?_map]
      all_goals
        first
        | split <;> rfl
        | cases h : a.observedReads[p.index]? <;> rfl
        | cases h : a.observedWrites[p.index]? <;> rfl

theorem observeTermAt_substitute (θ : Izom.Plotkin.Substitution sig V V)
    {s u : sig.sort} (t : Izom.Plotkin.Term sig V s) (path : List Nat)
    (value : Izom.Plotkin.Term sig V u)
    (observed : observeTermAt t path = some ⟨u, value⟩) :
    observeTermAt (Izom.Plotkin.substitute θ t) path =
      some ⟨u, Izom.Plotkin.substitute θ value⟩ := by
  induction path generalizing s with
  | nil =>
      simp only [observeTermAt, Option.some.injEq] at observed
      cases observed
      simp [observeTermAt]
  | cons n rest ih =>
      cases t with
      | var x => simp [observeTermAt] at observed
      | app op args =>
          simp only [observeTermAt] at observed
          by_cases bound : n < sig.arity op
          · simp only [Izom.Plotkin.substitute, observeTermAt, dite_eq_left bound]
            exact ih _ (by simpa only [dite_eq_left bound] using observed)
          · simp [bound] at observed

theorem observeSubterm_specialize (θ : Izom.Plotkin.Substitution sig V V)
    (f : (SymbolicFlorp sig V D Cell Location Exit Error)) (p : ObservationPosition) {s : sig.sort}
    (t : Izom.Plotkin.Term sig V s)
    (observed : observeSubterm f p = some ⟨s, t⟩) :
    observeSubterm (specialize θ f) p = some ⟨s, Izom.Plotkin.substitute θ t⟩ := by
  unfold observeSubterm at *
  rw [observeRoot_specialize]
  cases h : observeRoot f p with
  | none => simp [h] at observed
  | some root =>
      simp only [h, Option.map_some] at *
      exact observeTermAt_substitute θ root.2 p.subtermPath t observed

theorem observeTermAt_append {s u : sig.sort} (t : Izom.Plotkin.Term sig V s)
    (path rest : List Nat) (value : Izom.Plotkin.Term sig V u)
    (observed : observeTermAt t path = some ⟨u, value⟩) :
    observeTermAt t (path ++ rest) = observeTermAt value rest := by
  induction path generalizing s with
  | nil =>
      simp only [observeTermAt, Option.some.injEq] at observed
      cases observed
      rfl
  | cons n path ih =>
      cases t with
      | var x => simp [observeTermAt] at observed
      | app op args =>
          simp only [observeTermAt] at observed
          by_cases bound : n < sig.arity op
          · simpa only [List.cons_append, observeTermAt, dite_eq_left bound] using
              ih _ (by simpa only [dite_eq_left bound] using observed)
          · simp [bound] at observed

theorem observeSubterm_child (f : (SymbolicFlorp sig V D Cell Location Exit Error)) (p : ObservationPosition)
    (op : sig.operator)
    (args : (i : Fin (sig.arity op)) → Izom.Plotkin.Term sig V (sig.domain op i))
    (observed : observeSubterm f p = some ⟨_, .app op args⟩) (i : Fin (sig.arity op)) :
    observeSubterm f { p with subtermPath := p.subtermPath ++ [i.val] } =
      some ⟨_, args i⟩ := by
  unfold observeSubterm at *
  cases h : observeRoot f p with
  | none => simp [h] at observed
  | some root =>
      have sameRoot : observeRoot f { p with subtermPath := p.subtermPath ++ [i.val] } =
          observeRoot f p := rfl
      rw [sameRoot, h]
      rw [h] at observed
      change observeTermAt root.2 p.subtermPath = some ⟨_, .app op args⟩ at observed
      change observeTermAt root.2 (p.subtermPath ++ [i.val]) = some ⟨_, args i⟩
      rw [observeTermAt_append root.2 p.subtermPath [i.val] (.app op args) observed]
      simp [observeTermAt, i.isLt]

/-- Select a reference expression for each candidate variable that occurs.
Unused variables retain themselves. -/
noncomputable def occurrenceSubstitution (candidate target : (SymbolicFlorp sig V D Cell Location Exit Error)) :
    Izom.Plotkin.Substitution sig V V := by
  classical
  intro s x
  let witnesses := fun w : ObservationPosition × Izom.Plotkin.Term sig V s =>
    observeSubterm candidate w.1 = some ⟨s, .var x⟩ ∧
    observeSubterm target w.1 = some ⟨s, w.2⟩
  exact if h : ∃ w, witnesses w then (Classical.choose h).2 else .var x

variable {samples : List (SymbolicFlorp sig V D Cell Location Exit Error)} (result : AUResult samples) (target : (SymbolicFlorp sig V D Cell Location Exit Error))
variable
    (constants : ∀ p v, Izom.ConstantOn observe (fun f => f ∈ samples) p v →
      observe target p = some v)
    (sharing : ∀ p q, Izom.EqualColumnsOn observe (fun f => f ∈ samples) p q →
      observe target p = observe target q)

include sharing in
theorem occurrenceSubstitution_value (p : ObservationPosition) {s : sig.sort}
    (x : V s) (t : Izom.Plotkin.Term sig V s)
    (candidateAt : observeSubterm result.candidate p = some ⟨s, .var x⟩)
    (targetAt : observeSubterm target p = some ⟨s, t⟩) :
    occurrenceSubstitution result.candidate target s x = t := by
  classical
  have existsWitness : ∃ w : ObservationPosition × Izom.Plotkin.Term sig V s,
      observeSubterm result.candidate w.1 = some ⟨s, .var x⟩ ∧
      observeSubterm target w.1 = some ⟨s, w.2⟩ :=
    ⟨(p, t), candidateAt, targetAt⟩
  unfold occurrenceSubstitution
  rw [dite_eq_left existsWitness]
  obtain ⟨chosenCandidate, chosenTarget⟩ := Classical.choose_spec existsWitness
  have equalSamples : Izom.EqualColumnsOn observe (fun f => f ∈ samples)
      { (Classical.choose existsWitness).1 with aspect := .term }
      { p with aspect := .term } := by
    intro sample member
    obtain ⟨θ, reconstructed⟩ := result.sample_instance sample member
    have chosen := observeSubterm_specialize θ result.candidate _ (.var x) chosenCandidate
    have current := observeSubterm_specialize θ result.candidate p (.var x) candidateAt
    rw [reconstructed] at chosen current
    simp [observe, chosen, current]
  have equalTarget := sharing _ _ equalSamples
  simpa [observe, chosenTarget, targetAt] using equalTarget

include constants in
theorem covered_operation (p : ObservationPosition) (op : sig.operator)
    (args : (i : Fin (sig.arity op)) → Izom.Plotkin.Term sig V (sig.domain op i))
    (candidateAt : observeSubterm result.candidate p =
      some ⟨sig.codomain op, Izom.Plotkin.Term.app op args⟩)
    (t : Izom.Plotkin.Term sig V (sig.codomain op))
    (targetAt : observeSubterm target p = some ⟨sig.codomain op, t⟩) :
    observeOperator t = some op := by
  have fixed : Izom.ConstantOn observe (fun f => f ∈ samples)
      { p with aspect := .operator } (.operator op) := by
    intro sample member
    obtain ⟨θ, reconstructed⟩ := result.sample_instance sample member
    have sampled := observeSubterm_specialize θ result.candidate p (.app op args) candidateAt
    rw [reconstructed] at sampled
    simp [observe, sampled, Izom.Plotkin.substitute, observeOperator]
  have preserved := constants _ _ fixed
  have preserved' : (observeOperator t).map (Observation.operator (V := V)) =
      some (Observation.operator (V := V) op) := by
    simpa [observe, targetAt] using preserved
  cases h : observeOperator t with
  | none => simp [h] at preserved'
  | some other =>
      simpa [h] using preserved'

include constants sharing in
theorem covered_subterm {s : sig.sort} (t : Izom.Plotkin.Term sig V s) :
    ∀ (p : ObservationPosition) (u : Izom.Plotkin.Term sig V s),
      observeSubterm result.candidate p = some ⟨s, t⟩ →
      observeSubterm target p = some ⟨s, u⟩ →
      Izom.Plotkin.substitute (occurrenceSubstitution result.candidate target) t = u := by
  induction t with
  | var x =>
      intro p u candidateAt targetAt
      exact occurrenceSubstitution_value result target sharing p x u candidateAt targetAt
  | app op args ih =>
      intro p u candidateAt targetAt
      have head := covered_operation result target constants p op args candidateAt u targetAt
      obtain ⟨operands, uEq⟩ := term_of_operator u op head
      have uEq' : u = .app op operands := by simpa using uEq
      rw [uEq'] at targetAt ⊢
      simp only [Izom.Plotkin.substitute]
      apply congrArg (Izom.Plotkin.Term.app op)
      funext i
      exact ih i { p with subtermPath := p.subtermPath ++ [i.val] } (operands i)
        (observeSubterm_child result.candidate p op args candidateAt i)
        (observeSubterm_child target p op operands targetAt i)

include constants sharing in
/-- Separating coverage makes every reference record an instance of the
candidate. The substitution is selected from actual reference occurrences. -/
theorem AUResult.covered_instance (sameLayout : layout result.candidate = layout target) :
    ∃ θ, specialize θ result.candidate = target := by
  let θ := occurrenceSubstitution result.candidate target
  refine ⟨θ, ?_⟩
  apply Florp.eq_of_shape_observations
  · exact (layout_specialize θ result.candidate).trans sameLayout
  · intro p
    change observeRoot (specialize θ result.candidate) p = observeRoot target p
    rw [observeRoot_specialize]
    cases candidateAt : observeRoot result.candidate p with
    | none =>
        cases targetAt : observeRoot target p with
        | none => rfl
        | some root =>
            obtain ⟨s, t⟩ := root
            obtain ⟨u, impossible⟩ := observeRoot_same_sort target result.candidate
              sameLayout.symm p t targetAt
            rw [candidateAt] at impossible
            contradiction
    | some root =>
        obtain ⟨s, t⟩ := root
        obtain ⟨u, targetAt⟩ := observeRoot_same_sort result.candidate target sameLayout p t candidateAt
        have candidateSubterm : observeSubterm result.candidate { p with subtermPath := [] } =
            some ⟨s, t⟩ := by
          unfold observeSubterm
          change (observeRoot result.candidate p).bind (fun t => observeTermAt t.2 []) = some ⟨s, t⟩
          rw [candidateAt]
          simp [observeTermAt]
        have targetSubterm : observeSubterm target { p with subtermPath := [] } =
            some ⟨s, u⟩ := by
          unfold observeSubterm
          change (observeRoot target p).bind (fun t => observeTermAt t.2 []) = some ⟨s, u⟩
          rw [targetAt]
          simp [observeTermAt]
        have equal := covered_subterm result target constants sharing t
          { p with subtermPath := [] } u candidateSubterm targetSubterm
        rw [targetAt]
        simpa [substituteObserved, θ] using congrArg
          (fun t => some (⟨s, t⟩ : TypedTerm)) equal

end

/-- One coverage-to-AU connection, shared by every Florp combinator. -/
theorem CoveringExecutions.reference_instance
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {State Location Exit Error Encoding : Type}
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    (covered : CoveringExecutions ref) (au : ∀ p, AUResult (sampleRecords covered p))
    (p : covered.PathShape) (f : ConcreteFlorp sig D Cell Location Exit Error)
    (initial final : Configuration State Location Exit)
    (shapeEq : covered.shape f = p) (feasible : ref.behavior f initial final) :
    ∃ θ, specialize θ (au p).candidate = ref.encodeRecord f := by
  have sameLayout := covered.candidate_layout au p f initial final shapeEq feasible
  obtain ⟨constants, sharing⟩ := covered.reference_constraints p f initial final shapeEq feasible
  exact AUResult.covered_instance (au p) (ref.encodeRecord f) constants sharing sameLayout


/-- Only the values at actual variable occurrences affect grounding. -/
theorem ground_eq_of_occurrence_agreement
    {sig : Izom.Plotkin.Signature} {V D Cell : sig.sort → Type}
    {Location Exit Error : Type}
    (primitive : PrimitiveMeaning sig D)
    (left right : (s : sig.sort) → V s → D s)
    (candidate : SymbolicFlorp sig V D Cell Location Exit Error)
    (agreement : ∀ (position : ObservationPosition) (s : sig.sort) (x : V s),
      observeSubterm candidate position = some ⟨s, .var x⟩ →
      left s x = right s x) :
    ground primitive left candidate = ground primitive right candidate := by
  have termAgreement : ∀ {s : sig.sort} (t : Izom.Plotkin.Term sig V s)
      (position : ObservationPosition),
      observeSubterm candidate position = some ⟨s, t⟩ →
      Izom.Plotkin.interpret primitive left t =
        Izom.Plotkin.interpret primitive right t := by
    intro s t
    induction t with
    | var x =>
        intro position occurs
        exact agreement position _ x occurs
    | app op args ih =>
        intro position occurs
        simp only [Izom.Plotkin.interpret]
        apply congrArg (primitive op)
        funext i
        exact ih i { position with subtermPath := position.subtermPath ++ [i.val] }
          (observeSubterm_child candidate position op args occurs i)
  apply Florp.eq_of_shape_observations
  · rw [shape_ground, shape_ground]
  · intro position
    unfold ground
    rw [Florp.observeValue_map, Florp.observeValue_map]
    cases atRoot : candidate.observeValue position with
    | none => rfl
    | some root =>
        obtain ⟨s, t⟩ := root
        have occurs : observeSubterm candidate { position with subtermPath := [] } =
            some ⟨s, t⟩ := by
          unfold observeSubterm observeRoot
          change (candidate.observeValue position).bind
            (fun root => observeTermAt root.2 []) = some ⟨s, t⟩
          rw [atRoot]
          simp [observeTermAt]
        have equal := termAgreement t { position with subtermPath := [] } occurs
        simpa only [Option.map_some] using congrArg
          (fun value => some (⟨s, value⟩ : (s : sig.sort) × D s)) equal

theorem StartingEnvironments.ground_correspondence
    {ref : Reference (sig := sig) (V := V) (D := D) (Cell := Cell)
      (State := State) (Location := Location) (Exit := Exit) (Encoding := Encoding) (Error := Error)}
    {covered : CoveringExecutions ref} {au : ∀ p, AUResult (sampleRecords covered p)}
    (envs : StartingEnvironments ref covered au)
    (p : covered.PathShape) (θ : Izom.Plotkin.Substitution sig V V)
    (f : ConcreteFlorp sig D Cell Location Exit Error) (initial final : Configuration State Location Exit)
    (shapeEq : covered.shape f = p)
    (feasible : ref.behavior f initial final)
    (reconstructed : specialize θ (au p).candidate = ref.encodeRecord f) :
    ground ref.primitive (envs.candidateEnv p initial) (au p).candidate = f := by
  have equal := ground_eq_of_occurrence_agreement ref.primitive
    (envs.candidateEnv p initial)
    (correspondingEnv ref.primitive (ref.inputEnv initial) θ)
    (au p).candidate
    (envs.corresponds p θ f initial final shapeEq feasible reconstructed)
  rw [equal]
  rw [← ground_specialize, reconstructed]
  exact ref.recordRoundTrip f initial

end ISARecovery.Explorp
