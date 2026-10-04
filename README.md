# Izom

Foundations for native anti-unification and trace recovery. The `Izom` library contains typed bitvector expressions and their semantics, concrete trace execution and symbolic compilation, and the Voogd composition algebra. Anti-unification and its recovery theorem remain to be implemented.

Enter `nix develop`, then run `lake build`. Elan uses the pinned `lean-toolchain` and may download it on first use. No executable exists yet.

The `isa-replay-exploration` bookmark starts from WIP parent `75bc7378`.
`Izom/ISAReplay.lean` explores instruction codecs, typed opcode operands, opaque
ISA replay, and PCs derived from recorded control outcomes. Build it independently
with `nix develop --command lake build Izom.ISAReplay`; it has no proof holes.
Both Voogd branch composition and a first-order state-expression/PC representation
are proved equivalent to ordered concrete replay. Specialization commutes with
operand interpretation and preserves replay, including its derived guards.

The reference package bundles trusted exhaustive capture and separating coverage
over native subterm observations. Coverage plus AU reconstruction already proves
agreement of the full opcode/location/control skeleton. `TraceAUResult` is a
list-native specification, not an executable AU implementation.

Run `nix develop --command lake env lean Izom/ISARecoveryGoal.lean` to display the
intentional remaining goal: class-wide replay correspondence between native
reference records and the generalized candidate. The connection between AU hole
bindings, native sharing observations, and initial-state operand environments is
still open. No recovery assumption is hidden in the reference package. The root
build also retains the original unfinished `Izom/RecoveryGoal.lean` theorem.
