import Izom.ISAReplay

namespace ISARecovery

/-!
Intentional open theorem for the exploration. Compile this file separately to
see the remaining native AU/coverage goal. Izom.ISAReplay builds without holes.

The reference carrier and exhaustive capture are opaque premises. Coverage is
bundled in CoveredReference. There is NO PathRecovery field or recovery axiom.
The checked replay theorems eliminate the PC/effect obligations below.

Still to connect: native observation positions to term holes and inputEnv,
and the reconstruction/leastness contracts to class-wide operand correspondence.
The reference uses observeTrace and traceLayout, which are actual native syntax
observations. The connection from shared subterms to inputEnv remains open.
-/

theorem recover_opaque_isa
    {sig : Izom.Plotkin.Signature} {V D : sig.sort → Type}
    {State Location Exit Error : Type}
    [InstructionReplayable (Instruction (.ofSignature sig) D) State Location Exit Error]
    [DecidableEq Location] [DecidableEq Exit]
    (ref : CoveredReference (sig := sig) (V := V) (D := D)
      (State := State) (Location := Location) (Exit := Exit) (Error := Error))
    (results : ∀ p, TraceAUResult (ref.samples p)) :
    RecoveryStatement ref results := by
  rw [recoveryStatement_iff_replay]
  intro initial final
  rw [ref.capture]
  have sameSkeleton := ref.layout_matches results
  -- Only class-wide AU correspondence remains: PCs/effects are discharged.
  skip

end ISARecovery
