# What can be recovered locally?

A reusable lower-level operation can reduce the evidence needed at its
callers. Two costs matter separately. Which layouts need a witness? Within
one layout, which apparent constants and shared bindings survive every
feasible execution? [SeparatingSamples.lean](Izom/SeparatingSamples.lean)
answers the second question under explicit hypotheses. The first depends
on the interface between caller and callee.

## One class, one baseline and at most m further captures

Fix a nonempty class of valid records with one layout. Supply a genuine
baseline capture, a list of *m* observation positions containing every
column that varies on the class, and decidable equality of observations.
For each listed column we need a way to ask whether it ever differs from
its baseline value or another listed column. A positive answer must produce
a capture in the class that exhibits the difference. A negative answer
must establish equality throughout the class. A timeout is inconclusive.

`Izom.SeparatingSamples.select` processes the list from the tail. Compare
the next column with the already processed columns and a fixed copy of its
baseline value on all retained rows. If nothing matches, no extra row is
needed. Otherwise, challenge just one match. All the old matches agree with
each other on the retained rows. By induction they agree everywhere in the
class, so a single counterexample breaks every false match. The baseline
ensures any matching constant has exactly the reference value.

`length_le` bounds the returned list by *m + 1*. With the search contract
`Exact`, the stability condition on omitted positions, validity and common
layout, `coversClass` proves [`CoversClass`](Izom/Coverage.lean) for the
encoded captures. This preserves every `some` constant and every column
equality, including equality of missing entries. For example, start with
`(none, none)`. A second row `(some 1, some 1)` refutes constancy but still
suggests sharing. A third row `(some 1, none)` refutes sharing too.

The finite implementation `scan` searches an existing pool. `scan_exact`
needs its encoded image to equal the class. This gives compression for
an exhaustive pool and only pool-relative guarantees for arbitrary logs.
An alternative implementation might use targeted inputs, with at most
one challenge per listed column. Proving `Exact` or finding a single witness
may itself require many executions.

### Where this fits IZOM

For a single obligation of [`CoveringExecutions.separating`](Izom/GlarpGlorpFlorp.lean), take
captures to be `CapturedExecution ref`, encode by
`fun c => ref.encodeRecord c.execution`, and use `observe` on the full
reference class indexed by the chosen shape label. This requires decidable
equality for the particular typed observations. Each position names an
application, argument/output/read/write slot, index, subterm path and
term/operator aspect. The list must account for all of these. A fixed
number of operands does not bound *m*. A single operand could contain
terms of unbounded depth across the class, making arbitrarily deep paths
vary between absent and present. A uniform finite syntax bound and bounded
arities would allow a finite list for a fixed layout.

`Florp.applications` visits **both** suffixes of a branch. A class of
complete Florps may therefore require information absent from any single
executed path. `Florp.shape` retains control outcomes, links and combinators.
It need not coincide with a sequence of Boolean decisions. The selector
does not discover the classes, produce a capture of an unvisited suffix,
supply enrichment, or implement anti-unification. Finite observations
alone cannot identify an unrestricted callable.

For a realizable local example, consider a single nonbranching application
that takes one Boolean argument from a state cell and has no outputs or
recorded memory events. Keep the site, wiring and enrichment fixed. Encode
each Boolean by its own nullary operator. Given both initial bit values,
the argument's root term and root operator are the two varying positions.
Every deeper path is absent. Scanning the two records retains the baseline
and the other bit.

For an AU result on the selected records, `AUResult.selected_instance`
proves every record in the class is a specialization of the candidate.
It uses [`AUResult.covered_instance`](Izom/FlorpInstantiation.lean) directly.
The selector is constructive given its inputs. The existing occurrence
substitution in that final existence proof uses classical choice.

### An obstruction to global coverage

The current `CoveringExecutions ref` is impossible when `State` and
`Location` are inhabited. [The checked counterexample](checks/LocalRecovery.lean)
uses one total, zero-input, zero-output Glarp with two different Glorps.
One decides false, the other true. Each has a matching successor and
empty suffixes. Both are admitted, so `Reference.correspondence` includes
both. Matching their shapes preserves the entire Glorp, but every
`CapturedExecution` must enrich that same Glarp through one fixed oracle.
It cannot return both Glorps.

This blocks using [`recover_florp`](Izom/FlorpRecoveryGoal.lean) for such
global instances. The local result assumes no global coverage. A future
program-level contract needs to identify the intended enriched program
and justify coverage of its feasible shapes. The definitions here remain
unchanged. Run the examples after building with
`nix develop --command lake env lean checks/LocalRecovery.lean`.

## When the counts add

Consider a finite set of distinct local recovery obligations. Count a
callee once only if its checked semantics can be instantiated at every
intended call. Include caller-specific wiring, any context distinctions
that remain and all required local classes. If each class *i* meets the
hypotheses above, the combined lists contain at most **Σᵢ (1 + mᵢ)** captures.
This is conditional accounting. It becomes a bound on successful local
acquisitions only with control over the baseline and distinguishing
inputs, and an observation mechanism that returns the requisite records.
One global run might supply several local records. Some requested local
inputs may be unreachable from a particular caller.

For example, let each of *n* sequential stages branch on its own input
bit, leaving later bits unchanged, with distinguishable outcomes and a
common continuation. Every decision vector is feasible, so there are
2ⁿ whole execution paths. With two separately recoverable guarded classes
per stage there are 2n local baseline obligations plus their separating
witnesses. This counts paths and local obligations in the example, without
asserting 2ⁿ different IZOM layouts or a lower bound of 2ⁿ program runs.

### Composition has to preserve context

[`glorpify`](Izom/GlarpGlorpFlorp.lean) enriches an existing callable.
It does not compile a recovered Florp into a reusable Glorp. A sound
replacement must agree on admission and observable effects for every
reachable entry frame, including the state, control, valuation and any
history the continuation can inspect. A smaller interface needs a proof
that omitted differences are unobservable. Rebinding sites, occurrences,
producer indices, aliases, test links and destinations matters. A standalone
reference starts with empty history, whereas a caller may supply a prefix.

For branches with effects F and G and conditions P and Q, the composed
effect is G(F(s)) and its condition is P(s) ∧ Q(F(s)). These are
[`Branch.compose_effect` and `Branch.compose_satisfiedBy`](Izom/VoogdAlgebra.lean).
Consequently, equal admission and equal output frames on admitted inputs
suffice for sequential substitution when the first outputs lie in the
second summary's validity domain. [Florp replay](Izom/FlorpRecoveryGoal.lean)
threads these frames. [Branch disjointness](Izom/FlorpVoogd.lean) gives
uniqueness within a fixed Florp. Neither proves the replacement contract.

For a failure case, both stages read the same unchanged bit. Both local
outcomes occur, but only 00 and 11 are possible. Forgetting that bit and
choosing each outcome afresh adds two impossible paths. A hidden mode,
alias or earlier choice can cause the same failure. Preserve the correlation
in the interface or split the contexts and count them separately. For
unbounded loops, finite unfolding covers only the chosen iterations.
Reuse beyond that needs an inductive summary with a justified domain and
a treatment of termination and faults.

A sequence of bounded-size stage descriptions with shared continuations
can stay linear in *n*. Enumerating the branch relation can still expose
2ⁿ paths. Neither a compact runtime representation nor an efficient
reachability solver follows from the capture bound.

## Prior work

- [Godefroid, Compositional Dynamic Test Generation, pp. 6–7](https://patricegodefroid.github.io/public_psfiles/popl2007.pdf#page=6)
  already compares the sum and product of local path counts, reuses
  summaries and identifies the possible exponential cost of solving.
  Here the additional question is separating bindings inside a class.
- [ShapeIt, §2.4](https://storage.googleapis.com/gweb-research2023-media/pubtools/7531.pdf#page=4)
  infers likely template relationships over trace-derived dimension states.
  IZOM needs justified coverage to extend sampled equalities to the class.
- [Heule et al., Stratified Synthesis](https://stefanheule.com/papers/pldi16-strata.pdf#page=2)
  reuse instruction semantics to synthesize more instructions, testing
  competing implementations with distinguishing inputs. Our challenges
  distinguish observation columns within a fixed layout.
- [Approximation algorithms for the test cover problem](https://pure.tue.nl/ws/files/2021610/559540.pdf#page=4)
  studies choosing tests to distinguish items. Here rows can have many
  values, genuinely equal columns may remain equal, and the selector
  gives an upper bound without minimizing the sample.
- Voogd et al. supply the [deterministic disjointness result](https://doi.org/10.1007/978-3-031-47963-2_22)
  and [compositional symbolic trace semantics](https://doi.org/10.1016/j.tcs.2025.115263).
  These justify the form of the composition law independently of acquisition.
