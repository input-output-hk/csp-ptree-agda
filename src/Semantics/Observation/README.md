# Generic observation semantics

These modules define weak matching and finite may testing for arbitrary labelled
transition systems. States can be process residuals with attacker frames, ordinary
state-machine states, or other carriers. The four core modules contain no process
trees, CSP operators, protocol alphabets, or cryptographic constructors.

`Native.agda` separately connects this theory to the existing native PTree weak
semantics. Existing native relation definitions and protocol proof bodies are unchanged.
BAC and Helios have exact observer adapters in their example directories from
T3; T4/T5 migrated their proofs to the generic methods while preserving original
properties and compatibility imports. TLS also uses the generic execution,
interpretation, cursor and may-testing theory. T8 records the reviewed BAC native
import pragma compatibility changes.

## Interfaces and modules

`Core.System Action Test s r o` supplies a state carrier, transitions labelled by
`Maybe Action`, and a `passes state test` predicate. `nothing` denotes an internal
move; `just a` denotes one public action. States, transition evidence, tests, and
test evidence have explicit universe parameters. Compared systems share action
and test types but can have different state carriers and evidence universes.

`Agreement` compares every test in both directions. It assumes neither decidable
tests nor a particular frame representation. A security instance can represent
recipe success, failure, and result equality as tests. Tests may also expose
refusals or divergence when the instance explicitly supplies those predicates;
the generic theory imposes no implicit refusal or divergence requirement.

| Module | Definitions and main proofs |
| --- | --- |
| `Core` | `System`, `word`, and reflexive/symmetric/transitive state-test agreement |
| `Execution` | `SilentStar`, `WeakStep`, `Exec`, concatenation, strong-to-weak embedding, and conversions between weak steps and empty/singleton-word executions |
| `Simulation` | Coinductive `Sim` and `Bisim`, finite/weak replay, reflexivity, simulation transitivity, and bisimulation symmetry/transitivity |
| `MayTesting` | `MayIncluded`, `MayTestingIncluded`, `MayEquivalent`, equivalence of whole-test/selected-test formulations, simulation-to-may inclusion, and bisimulation-to-may equivalence |
| `Native` | Bidirectional native bridges for silent paths, weak steps, finite executions, `WSim`, and `Wbisim`; explicit termination witnesses |
| `Examples` | Finite non-PTree instances checking branching, terminal state tests, silent padding, and different state carriers |
| `Interpretation` | Exact execution/test interpretation transport for simulation and finite may inclusion |
| `Cursor` | Positions and exact preceding-step folds inside one fixed finite execution |
| `Context` | Finite may preservation under interleaving with services that use persistent public guards |
| `ContextBoundary` | Finite may equivalence in isolation and a distinguishing interleaving with a volatile test |
| `PublicView` | Finite may preservation for a view that tracks public metadata and translates actions and tests |
| `All` | Imports the theory, native bridges and calibration modules |

`Sim` requires state-test agreement and forward weak matching after every source
step. `Bisim` retains one shared relation for both directions of step matching.
A pair of independent simulations is not its definition.

`MayIncluded` matches each finite source run by a target run with the same public
word and agreement on every terminal test. `MayTestingIncluded` allows the caller
to select an arbitrary predicate of tests after the source run. The target run may
depend on that selection. Since the selection can contain all tests, the two
formulations imply each other constructively. A version restricted to finite
selections would need its own statement and proof.

`Context.may-equivalent` reuses finite may equivalence in a service interleaving.
An action determines how far the protocol's public cursor advances. A service
can use positive and negative tests that persist from the cursor where they are
read. The proof matches the entire protocol run first, then uses final test
agreement to replay the exact service decisions at their original public
positions. `ContextBoundary.separated` shows how a service can distinguish two
isolated finite-may equivalent systems when a guard can cease to hold after a
protocol move. [R4 plan](../../../docs/plans/r4-compositional-privacy.md)

Termination is an action-policy decision of the instance. It is never silently
excluded by the generic core. Refusal and divergence preservation are also
instance-specific; no new FD implication is assumed.

## Native compatibility

`Native.native R` uses states `PTree E I R`, actions `Event√ R`, empty tests, and
exactly the existing native LTS transitions. It retains carried values and every
termination event `√ r`; it does not project or erase visible labels.

| Existing native relation | To generic semantics | Back to existing semantics |
| --- | --- | --- |
| Internal path | `from-native-silent` | `to-native-silent` |
| Weak step | `from-native-weak` | `to-native-weak` |
| Finite execution | `from-native-exec` | `to-native-exec` |
| `Semantics.WeakSim.WSim` | `wsim-to-observation` | `observation-to-wsim` |
| `Semantics.WeakBisim.Wbisim` | `wbisim-to-observation` | `observation-to-wbisim` |

These are conversions of witnesses in both directions. They do not assert
propositional equality of coinductive proof records or rely on record eta.
The adapter has no security frame tests; protocol recipe observers instead use
`Security.Indistinguishability.NativeObserver` and the exact application adapters. `FSim`, `FSimF`, `DRbisim`, strong bisimulation, and their existing theorem
signatures are unchanged.

## Calibration examples

- `Branching.separation` supplies simulations in both directions and may
  equivalence between `a.(b+c) + a.b` and `a.(b+c)`, while refuting bisimulation.
  Thus the shared relation cannot be replaced by independent simulations.
- `PayloadTests.same-word` supplies identical output words and agreement at the
  initial states. `not-may-included` and `not-simulated` show that the final state
  test still separates the systems.
- `SilentPadding.delay-bisimilar` matches a genuine source tau by target
  stuttering and a target public action by a tau-padded source action.
- `DifferentStates.wrapped-bisim` relates two different state carriers without
  converting both to native trees.
- `Native.termination-visible` and `termination-run` exhibit a retained native
  return event with its exact returned value.

## Checking

From the repository root:

```sh
python3 tools/indistinguishability/check.py --family observation --mode both
python3 tools/indistinguishability/check.py --check-contracts-only
```

The first command checks source-only local staging copies independently in
ordinary and command-line `--safe` modes. The original T1 family selection remains
BitMask, Helios, and BAC; the observation family is opt-in. The original ordinary
BAC loading finding T1-F1 is handled separately by the T8 pragma-only
compatibility record; the original T1 failure remains in its historical results.

For editor loading or direct checks, from `src/`:

```sh
agda Semantics/Observation/All.agda
agda --safe Semantics/Observation/All.agda
```

Pure modules declare local `--safe`; coinductive pure modules also declare
`--guardedness`. The native adapter and aggregate declare `--guardedness`, matching
the native import convention. External standard-library interfaces are reused.
The theory contains no new axioms, holes, or disabled termination/productivity
checks. T2 verification evidence is in `tools/indistinguishability/t2-results.json`.

## Exact interpretation transport (T5)

`Interpretation.For source target interpret` transports and reflects simulation
and finite may inclusion through a state interpretation. Clients prove
pointwise test correspondence, execution soundness, and execution completeness
with equality of the reached target state and the interpreted source residual.
These obligations cover arbitrary finite continuations from every represented
state, not just complete executions from a protocol's root. No injectivity or
surjectivity of the state interpretation is required.

`sim-to` replays restored source executions; `sim-from` restores the native
matching executions and keeps their related residuals. `may-to` and `may-from`
retain the public word and final test agreement. Interpretation may turn one
source step into a weak target execution, as needed when hiding registrations.
The module is independent of PTrees, CSP, and security alphabets.

BAC instantiates it twice for its raw and privately hidden interpretations. Its
native scheduler soundness/completeness and hiding-restoration theorems discharge
the execution premises. The original simulation and may endpoints are recovered
through exact presentation adapters. Original T2 module sources remain unchanged;
this is an additional reusable theorem module checked by the BAC/adapters family.


`Cursor.agda` is a safe, universe-polymorphic description of exact positions in
one fixed `Exec`. Descending through an internal or visible step keeps the same
remaining execution evidence and endpoint; `past` folds only the actual preceding
steps. It imports only observation Core/Execution, with no CSP, runtime or protocol
alphabet dependency. TLS uses it to keep one retrospective final-run assignment
while proving source role/frame/token invariants at every position, avoiding a
new assignment for each shorter prefix.


## T7 dependency and integration review

The pure core, Execution, Simulation, MayTesting, Interpretation and Cursor stay
independent of PTrees, CSP and Security. Native is the separate PTree bridge;
Examples supplies calibrations. Generic layers never import protocol examples.
The checker now guards these boundaries transitively and provides the opt-in
`--family framework` fresh ordinary/safe regression for all examples, adapters
and negative controls. See the [consolidation review](../../../docs/notes/indistinguishability-consolidation.md)
for shared BAC/TLS obligations and the explicit deferral of further protocol
matching-method extraction. No existing theorem or proof body changed in T7.

T7 validation passed the 519-module framework in ordinary and command-line safe
modes. Each stage began with zero local interfaces; after whole-process heap
failures, separate phase processes completed the SAME stages and final aggregates
using only interfaces generated in those stages. No repository/M4 seed was used;
external registered interfaces were reused. Audit findings: zero. Seven Python
tests pass. Existing theorem types/bodies, contracts and fixtures are unchanged.
Further session-matcher extraction is explicitly deferred per the review; no
privacy theorem depends on it. Evidence: `tools/indistinguishability/t7-results.json`
at the repository root.
