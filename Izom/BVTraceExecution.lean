import Izom.BVTraceExpr
namespace Izom.BVTrace
variable {X : BSort → Type} [∀ s, DecidableEq (X s)]

/-- A single sorted component update; all other components retain their values. -/
def update {V : BSort → Type} (state : (s : BSort) → X s → V s)
    {sort : BSort} (x : X sort) (value : V sort) : (s : BSort) → X s → V s :=
  fun other y => if h : sort = other then
    if y = h ▸ x then h ▸ value else state other y
  else state other y

theorem evalSub_update (σ : Sub X) (state : State X) {sort : BSort}
    (x : X sort) (e : Expr X sort) :
    evalSub (update σ x e) state = update (evalSub σ state) x (eval state e) := by
  funext other y
  by_cases h : sort = other
  · subst other
    by_cases hy : y = x <;> simp [evalSub, update, hy]
  · simp [evalSub, update, h]

inductive Action (X : BSort → Type) where
  | assign {sort : BSort} (dst : X sort) (rhs : Expr X sort)
  | test (condition : PC X) (taken : Bool)
abbrev Trace (X : BSort → Type) := List (Action X)
inductive TraceError where
  | guardMismatch
  deriving Repr, DecidableEq

def execute : Trace X → State X → Except TraceError (State X)
  | [], state => .ok state
  | .assign x e :: rest, state => execute rest (update state x (eval state e))
  | .test p taken :: rest, state =>
    if eval state p = taken then execute rest state else .error .guardMismatch

def executeExtended (t : Trace X) : Except TraceError (State X) → Except TraceError (State X)
  | .error e => .error e
  | .ok s => execute t s

theorem execute_failure (t : Trace X) (e : TraceError) :
    executeExtended t (.error e) = .error e := rfl

def actionBranch : Action X → Voogd.Branch (Sub X) (PC X)
  | .assign x e => ⟨update idSub x e, .boolLit true⟩
  | .test p taken => ⟨idSub, outcomePC p taken⟩

def compile : Trace X → Voogd.Branch (Sub X) (PC X)
  | [] => .skip bvISA
  | first :: rest => (actionBranch first).compose bvISA (compile rest)

omit [∀ s, DecidableEq (X s)] in
theorem eval_outcome (state : State X) (p : PC X) (taken : Bool) :
    eval state (outcomePC p taken) = true ↔ eval state p = taken := by
  cases taken <;> simp [outcomePC, pcNot, eval, Prim.eval]

theorem action_assign_effect {sort} (x : X sort) (e : Expr X sort) (s : State X) :
    bvISA.eval_sub (actionBranch (.assign x e)).sub s = update s x (eval s e) := by
  exact evalSub_update idSub s x e

theorem execute_iff_branch (t : Trace X) (s s' : State X) :
    execute t s = .ok s' ↔
      bvISA.satisfies s (compile t).pc ∧ bvISA.eval_sub (compile t).sub s = s' := by
  induction t generalizing s with
  | nil => simp [execute, compile, Voogd.Branch.skip, bvISA, eval]
  | cons a rest ih =>
    change execute (a :: rest) s = .ok s' ↔
      ((actionBranch a).compose bvISA (compile rest)).satisfiedBy bvISA s ∧
      ((actionBranch a).compose bvISA (compile rest)).effect bvISA s = s'
    rw [Voogd.Branch.compose_satisfiedBy, Voogd.Branch.compose_effect]
    cases a with
    | assign x e =>
      change execute rest (update s x (eval s e)) = .ok s' ↔ _
      simpa [Voogd.Branch.satisfiedBy, Voogd.Branch.effect, actionBranch,
        bvISA, evalSub_update, evalSub, idSub, eval] using ih (s := update s x (eval s e))
    | test p taken =>
      change (if eval s p = taken then execute rest s else .error .guardMismatch) = .ok s' ↔ _
      simp only [Voogd.Branch.satisfiedBy, Voogd.Branch.effect, actionBranch]
      change (if eval s p = taken then execute rest s else .error .guardMismatch) = .ok s' ↔
        (eval s (outcomePC p taken) = true ∧ bvISA.satisfies s (compile rest).pc) ∧
          bvISA.eval_sub (compile rest).sub s = s'
      rw [eval_outcome]
      by_cases h : eval s p = taken <;> simp [h, ih]

/-- The same action rules, evaluated concretely or symbolically (IFM Definition 8). -/
inductive ConcreteStep : (Trace X × State X) → (Trace X × State X) → Prop where
  | assign (rest : Trace X) (s : State X) (x : X sort) (e : Expr X sort) :
      ConcreteStep (.assign x e :: rest, s) (rest, update s x (eval s e))
  | test (rest : Trace X) (s : State X) (p : PC X) (taken : Bool) (holds : eval s p = taken) :
      ConcreteStep (.test p taken :: rest, s) (rest, s)

inductive SymbolicStep : (Trace X × Sub X × PC X) → (Trace X × Sub X × PC X) → Prop where
  | assign (rest : Trace X) (σ : Sub X) (φ : PC X) (x : X sort) (e : Expr X sort) :
      SymbolicStep (.assign x e :: rest, σ, φ) (rest, update σ x (subst σ e), φ)
  | test (rest : Trace X) (σ : Sub X) (φ p : PC X) (taken : Bool) :
      SymbolicStep (.test p taken :: rest, σ, φ)
        (rest, σ, pcAnd φ (subst σ (outcomePC p taken)))

theorem symbolic_step_sound {t rest : Trace X} {σ σ' : Sub X} {φ φ' : PC X}
    (step : SymbolicStep (t, σ, φ) (rest, σ', φ')) (s0 : State X)
    (admitted : eval s0 φ' = true) :
    ConcreteStep (t, evalSub σ s0) (rest, evalSub σ' s0) := by
  cases step with
  | assign rest σ φ x e =>
    rw [evalSub_update, eval_subst]
    exact .assign rest _ x e
  | test rest σ φ p taken =>
    apply ConcreteStep.test
    have h := (bvISA.sat_and s0 φ (subst σ (outcomePC p taken))).mp admitted
    exact (eval_outcome _ p taken).mp ((eval_subst σ s0 _).symm ▸ h.2)

theorem symbolic_step_complete {t rest : Trace X} {σ : Sub X} {φ : PC X}
    {s0 s' : State X} (admitted : eval s0 φ = true)
    (step : ConcreteStep (t, evalSub σ s0) (rest, s')) :
    ∃ σ' φ', SymbolicStep (t, σ, φ) (rest, σ', φ') ∧
      eval s0 φ' = true ∧ evalSub σ' s0 = s' := by
  cases step with
  | assign rest _ x e =>
    refine ⟨update σ x (subst σ e), φ, .assign rest σ φ x e, admitted, ?_⟩
    rw [evalSub_update, eval_subst]
  | test rest _ p taken holds =>
    refine ⟨σ, pcAnd φ (subst σ (outcomePC p taken)), .test rest σ φ p taken, ?_, rfl⟩
    apply (bvISA.sat_and s0 φ _).mpr
    refine ⟨admitted, ?_⟩
    change eval s0 (subst σ (outcomePC p taken)) = true
    rw [eval_subst]
    exact (eval_outcome _ p taken).mpr holds
end Izom.BVTrace
