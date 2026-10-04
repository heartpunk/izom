import Izom.BVTraceExecution
import Izom.AntiUnification
import Izom.Coverage

namespace Izom
open BVTrace

/-- The unfinished recovery theorem, now using actual native substitution-based
AU contracts and separating coverage. The AU producer must return reconstruction
and leastness proofs; no arbitrary instance relation stands in for substitution.
Native capture/observations and grounded symbolic meaning still need definitions
connecting this generic signature to the existing trace semantics. -/
theorem generalize_recovers_paths
    {X : BSort → Type} [∀ sort, DecidableEq (X sort)]
    {Path Position Observation Layout : Type}
    {sig : Plotkin.Signature} {V : sig.sort → Type} {traceSort : sig.sort}
    (RecordsOfTrace : Trace X → Plotkin.Term sig V traceSort → Prop)
    (observe : Plotkin.Term sig V traceSort → Position → Option Observation)
    (layout : Plotkin.Term sig V traceSort → Layout)
    (valid : Plotkin.Term sig V traceSort → Prop)
    (generalizeTraces : (samples : List (Plotkin.Term sig V traceSort)) →
      Except String (Plotkin.AUResult samples))
    (symbolicMeaning : Plotkin.Term sig V traceSort → Voogd.Branch (Sub X) (PC X))
    (paths : Path → Trace X)
    (samples : Path → List (Plotkin.Term sig V traceSort))
    (results : (path : Path) → Plotkin.AUResult (samples path))
    (coverage : ∀ path, CoversClass observe layout valid (samples path)
      (RecordsOfTrace (paths path)))
    (au : ∀ path, generalizeTraces (samples path) = .ok (results path)) :
  ∀ s s',
    (∃ path, execute (paths path) s = .ok s') ↔
    ∃ path,
      bvISA.satisfies s (symbolicMeaning (results path).candidate).pc ∧
      bvISA.eval_sub (symbolicMeaning (results path).candidate).sub s = s' := by
  skip

end Izom
