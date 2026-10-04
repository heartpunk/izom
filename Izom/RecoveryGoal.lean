import Izom.BVTraceExecution

namespace Izom
open BVTrace

/-- The research theorem. Its unfinished proof intentionally reports the goal.

The interfaces below are parameters awaiting concrete definitions: native
execution records, generalized traces, actual AU bindings, coverage, AU, and
symbolic meaning. This declaration does not assume their correctness.
AU must support arbitrary subexpressions, actual specialization, reconstruction,
and leastness. Coverage relates samples to executions of the reference paths.
The symbolic interpretation must use the existing grounded primitive semantics.
No JSON representation or decoding is part of this target.
-/
theorem generalize_recovers_paths
    {X : BSort → Type} [∀ sort, DecidableEq (X sort)]
    {Path ConcreteRecord GeneralizedTrace Bindings : Type}
    (RecordsOfTrace : Trace X → ConcreteRecord → Prop)
    (CoversTraceClass : List ConcreteRecord → (ConcreteRecord → Prop) → Prop)
    (generalizeTraces : List ConcreteRecord →
      Except String (GeneralizedTrace × List Bindings))
    (symbolicMeaning : GeneralizedTrace → Voogd.Branch (Sub X) (PC X))
    (paths : Path → Trace X)
    (samples : Path → List ConcreteRecord)
    (generalized : Path → GeneralizedTrace)
    (returned : Path → List Bindings)
    (coverage : ∀ path, CoversTraceClass (samples path)
      (RecordsOfTrace (paths path)))
    (au : ∀ path, generalizeTraces (samples path) =
      .ok (generalized path, returned path)) :
  ∀ s s',
    (∃ path, execute (paths path) s = .ok s') ↔
    ∃ path,
      bvISA.satisfies s (symbolicMeaning (generalized path)).pc ∧
      bvISA.eval_sub (symbolicMeaning (generalized path)).sub s = s' := by
  skip

end Izom
