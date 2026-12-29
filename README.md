# Izom

Typed anti-unification and trace recovery in Lean. The library contains
bitvector expression semantics, concrete trace execution, symbolic compilation,
the Voogd composition algebra, and an exploratory glarp/glorp/florp setup.

Enter `nix develop`, then run `lake build`. Elan uses the pinned `lean-toolchain`
and may download it on first use. No executable exists yet.

The exploratory `glarp-glorp-explorp` bookmark ended at
[`015b645`](https://github.com/heartpunk/izom/commit/015b645588decb22e9932f6e78f00ffcb5384a27),
an ancestor of `main`. No separate branch is needed. The current definitions
are in [`Izom/GlarpGlorpFlorp.lean`](Izom/GlarpGlorpFlorp.lean):

- Glarp: a callable function with typed input/output positions. No bound operands.
- Glorp: that function plus callable observations and test/branch information.
  No particular application or observed execution values are stored here.
- Florp: inductive compositions of applications. Bindings, sources, destinations,
  concrete observations, and connections between applications belong here.

Concrete and symbolic Florps use the same Glarp/Glorp functions. Grounding
changes application expressions into values; it does not change the functions.
Output references are called `outputIndex`. Trusted enrichment preserves the
original callable Glarp. The reference, coverage hypothesis, and AU reconstruction
and leastness contracts are explicit. Corresponding starting environments are
specified separately from replay correctness.

`Izom/FlorpVoogd.lean` connects this setup to the existing Voogd algebra.
A replay frame carries the symbolic valuation, concrete configuration, and
previous applications. Symbolic Florps denote Voogd collections of branches;
sequencing uses `Branch.compose`, and both branch suffixes have derived choice
conditions. The recovery-statement adapter is proved conditional on combinator
replay correspondence; it does not assume recovery.

Build the connected definitions with
`nix develop --command lake build Izom.FlorpVoogd`.
Run `nix develop --command lake env lean Izom/FlorpRecoveryGoal.lean` to check
the completed replay and recovery proofs. Verification results are saved in
`Izom/FlorpRecoveryGoals.txt`. All combinator replay cases are proved with
arbitrary starting valuation, state, and history. Both recovery directions
are proved, including equality of the reference and learned shape class;
the replay hypothesis can be supplied by `florp_replay_correspondence`.

Recovery is indexed by one shape class on both sides: the reference witness
must have shape p, and the learned template is exactly the AU candidate for p.
No arbitrary learned class may be substituted. Structural shape is defined by
erasing values from Florp; class labels are computed from that structure.
Grounding preserves shape, and the AU candidate's class follows from sample
reconstruction and coverage. No additional shape-preservation axiom is assumed.

Supply `Reference.behavior` for the complete source program independently of
sampling and AU. Raw `denotes` can replay unrelated programs and even different
enrichments of the same Glarp. The source has two representation obligations.

- `Reference.sound` requires every source execution to replay and satisfy
  `Oracle.Agrees` for every application, including both branch suffixes.
  This fixes the callable decision. Its result can vary with the inputs.
  Each `CapturedExecution` now carries source evidence, from which feasibility
  and agreement follow.
- `Reference.completeOnLayout` requires every agreeing replay on a layout
  realized by the source to be source behavior, for all operands and starting
  configurations. A source with additional hidden constraints must represent
  them in replay to meet this obligation.

Coverage still ranges over **all** source executions. It cannot certify that
an external program was faithfully represented or restore omitted layouts.
`CoveringExecutions.candidate_source` proves that the candidate has a realized
layout. `Reference.correspondence` then gives exact replay on that layout.

Run `nix develop --command bash .ci/lean.sh` for the build and the
[one-bit regression](checks/OracleAgreement.lean). It constructs coverage,
recovers both exits, and rejects constant decisions even when they agree
with the observed exit on one input.

`CoveringExecutions.candidate_layout` proves that an AU candidate has the same
operation/control layout as every feasible reference Florp in its class.
`reference_constraints` transports sampled constants and shared observations
to the full class using the existing separating-coverage laws.
`Izom/FlorpInstantiation.lean` constructs one substitution from reference
occurrences and proves `CoveringExecutions.reference_instance` for every
feasible reference Florp. The existing starting-environment correspondence
then grounds the AU candidate to that Florp, preserving its path condition
and final configuration. Build the witness proof with
`nix develop --command lake build Izom.FlorpInstantiation`.

The earlier ISA exploration, including its old application-based abstraction,
is preserved in parent revision `cda3d34b`; its superseded files are retired
from the current tree. WIP ancestor `75bc7378` remains in history.
