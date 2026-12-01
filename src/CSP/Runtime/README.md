# Lazy replication scheduler

`Replication.agda` supplies independent operational syntax and exact native
correspondence for `Stop`, `Prefix`, `Output`, interleaving and lazy unbounded
`Rep`. It is parameterized by the visible alphabet, typed-channel equality, and
return universe. Each output carries its own payload equality decision; receive
continuations accept every value of their channel.

`Runtime` contains ordinary role stages, parallel compositions, pools with a
next-copy counter and running accumulator, and pending parallel/Rep collisions.
`visible` operates on syntax alone. `Silent` independently propagates silent
steps or commits one pending alternative. `denote` uses the actual CSP operators.
No finite session bound or process-tree equality principle is assumed.

The native correspondence retains exact residuals:

| Pair | Meaning |
| --- | --- |
| `visible-sound` / `visible-complete` | Syntax and native visible successors agree. |
| `silent-sound` / `silent-complete` | Each silent move has an exact counterpart. |
| `Encoded.run-sound` / `run-complete` | Raw logs execute in both representations with the same endpoints. |
| `Complete.all-runs-complete` | Every finite native trace restores a raw log, syntax run, and equal denoted endpoint. |

`Encoded` takes a raw carrier, typed channel/value encoding, native event map,
and a proof that the encoding preserves that event. `Complete` additionally
takes a decoder for every typed native event and proves that re-encoding it
preserves the entire event. Arbitrary incomplete codecs cannot claim whole-LTS
completeness. All interpreted runtime states have `react` nodes, so
`denote-no-return` accounts explicitly for the absence of native termination.

Pools and collisions preserve both old operands and advanced alternatives. A
fresh action increments the counter once; a running-copy action leaves it alone.
Silent allocation may diverge. These results concern finite runs and exact
operational correspondence, without a divergence-freedom or FD claim.

`ReplicationChecks.agda` uses an independent Boolean alphabet to check both
collision branches, running/fresh counter updates, and a native collision trace
restored by whole-LTS completeness. The module imports no security protocol.

BAC's `BACRepRuntime` specializes this machinery and retains its raw codec,
passport/reader syntax, observation attachment and compatibility exports locally.
Its `single-denote` and `repeated-denote` remain definitional `refl` proofs for
the original native roots. Its compiler, decomposition, role ownership and
branching refutation remain protocol-specific.

From the repository root:

```sh
python3 tools/indistinguishability/check.py --family runtime --mode both
```

Both modules use the native `--guardedness` convention and are also checked with
command-line `--safe` from fresh local source copies.


`Focus.agda` and `Layout.agda` build on `Separation` to schedule independently
owned finite operands while retaining literal lazy future families. A focus
stores one exact context and composes with enclosing focuses. A labelled layout
records multiple current leaf states, including stopped leaves, and compiles to
an exact runtime. Paths identify selected occurrences; `replace` advances one
occurrence, `selected` locates its new state, and `other` preserves every
*differently labelled* occurrence's exact prior state. Labels need no decidable
equality or enumeration. Partner operands, receive functions, counters and future
families are retained literally; no function extensionality or unconditional
parallel congruence is assumed. The modules remain independent of security
alphabets and observation policies. TLS supplies original framed execution lifts
and native controls that switch roles while preserving an independent publication.
