# Code map: the 42i frame through the tree

A navigation index, not a claim of ownership. It records **where 42i's vocabulary
lives** and **which address a code section works at**. It does not say that 42i
proves the analytic estimates: those come from Mathlib, PrimeNumberTheoremAnd
and TauCeti, and the map marks them as analysis.

Positions are as of `42i-prep @ 4a1bd4a`; line numbers drift, names do not.

## The frame in one paragraph

For a point `s : ℂ` the Klein group `V₄` acts by `s ↦ 1 - s` (the mirror or
tumble) and `s ↦ s̄` (conjugation). The orbit has four points in general. The
invariant **address** is `(Wobble s, |s.im|)` with `Wobble s = |s.re - 1/2|`;
the signed **departure** is `Departure s = s.re - 1/2`, so `Wobble = |Departure|`.
The **null set** is `Departure = 0`, the reference line `re = 1/2`, which is the
perpendicular bisector of `0` and its tumble partner `1`. The orbit centroid is
`1/2`, and the signed charges of a mirror-invariant set cancel. `H_bridge` is
the statement that every non-trivial zero has nonnegative departure.

## The primitives and where they are defined

| notion | definition | meaning |
| --- | --- | --- |
| mirror `r` | `Plane.reflect` (Plane.lean:15), `WobbleBridge.tumble` (WobbleBridge.lean:38) | `s ↦ 1 - s` |
| conjugation `c` | `Complex.conj` / `starRingEnd ℂ` | `s ↦ s̄` |
| Klein tumble | `WobbleBridge.kleinTumble` (WobbleBridge.lean:42) | `r ∘ c` |
| orbit | `WobbleBridge.kleinOrbit` (WobbleBridge.lean:364) | the `V₄` orbit, four points |
| address | `WobbleBridge.address` (WobbleBridge.lean:1685) | `{s, r s}` (the two-point address) |
| twin pair | `WobbleBridge.twinPair` (WobbleBridge.lean:576) | `(s, r s)` |
| wobble | `Plane.Wobble` (Plane.lean:23); copies at Analytic.lean:28, WobbleChain.lean:24 and :1840 | `|re - 1/2|`, the invariant |
| departure | `Analytic.Departure` (Analytic.lean:31) | `re - 1/2`, signed |
| balance | `Plane.Is42iBalanced` (Plane.lean:63, a structure) | the mirror-closed charge condition |
| seam | `QuarterTurn.seam` (QuarterTurn.lean:30), `WobbleBridge.seam` (WobbleBridge.lean:10451) | where two predicates agree |
| `H_pos` | `Analytic.H_pos` (Analytic.lean:34), `Basic.H_pos` (Basic.lean:27) | zeros have zero wobble |
| `H_bridge` | `Analytic.H_bridge` (Analytic.lean:47), `LedgerBridge.H_bridge` (LedgerBridge.lean:65) | zeros have nonnegative departure |

A word used twice: **charge**. In the orbit language it is the signed departure
(`Departure`, and the zero-charge sums). `Rotation.charge` (Rotation.lean:51) is a
different thing, a `Register → ℤ` charge of the tick register. The section
"Zero charges" (WobbleBridge.lean:10732) means the Perron zero sum `x^ρ/ρ`.

## Where each notion is used

Exact-identifier occurrences, top modules:

| notion | modules (occurrences) |
| --- | --- |
| `Wobble` | WobbleBridge 177, WobbleChain 30, WobbleWavePipeline 27, Analytic 18, ThetaBridge 18 |
| `Departure` | Analytic 14, WobbleBridge 3, ThetaBridge 2 |
| `tumble` | WobbleBridge 152, WobbleChain 3 |
| `kleinTumble` | WobbleBridge 15 |
| `kleinOrbit` | WobbleBridge 20 |
| `twinPair` | WobbleBridge 21 |
| `address` | WobbleBridge 54, Padic 6 |
| `starRingEnd` (conjugation) | WobbleBridge 191, TensorWeb 24 |
| `H_bridge` | WobbleWavePipeline 12, Analytic 11, WobbleBridge 8, ThetaBridge 6, LedgerBridge 6 |
| `Is42iBalanced` | Plane 7, CarrierBridge 3, ThetaBridge 3 |
| `Occupies` | WobbleBridge 7 |

## WobbleBridge sections by address

`WobbleBridge.lean` is the core: 15,228 lines, and its declaration graph is one
connected component of **504** declarations (plus 101 small components), so no
section is independent of the rest.

| line | section | address |
| --- | --- | --- |
| 35 | Tumble and Klein tumble | orbit: `r`, `c`, `V₄` |
| 306 | Inversion wave signatures | orbit: behaviour under `r` |
| 354 | Frame-independent values | invariants: address, twin pair, orbit classification |
| 752 | The tunnel and its angle of attack | invariants: geometry about the null point |
| 1037 | The wobble window | strip: the band `Wobble < 1/2`, `Occupies` |
| 1212 | Phase balance does not imply occupancy | no-go: phase does not decide occupancy |
| 1288 | Place separation: radical support versus strip departure | strip versus arithmetic |
| 1343 | Prime-typed reference and integer points | real axis: `im = 0` |
| 1381 | Amplitude signature of a zero term | analysis: norms of zero terms |
| 1415 | The 90° split | turns: the quarter turn |
| 1667 | Phase, magnitude, and addresses | orbit: additive and multiplicative addresses |
| 1904 | The bridge is zero wobble | bridge: `H_bridge` as `Wobble = 0` |
| 1967 | The three forms of RH, equated | bridge: `H_pos`, `H_bridge`, `I42` |
| 2004 | `ζ(1)` and the trivial zeros | real axis, left half-plane |
| 2606 | The trivial zeros as a baseline | Li: the auxiliary pair baseline |
| 2925 | Zero counting from growth (Jensen) | analysis: the divisor count |
| 3391-3663 | Growth of the completed zeta; Parts A-E | analysis: theta kernel and Mellin |
| 3663-9896 | *(unlabelled)* | analysis core: zeta bounds, Hadamard, Perron, Li, L-functions |
| 9896 | The requirements of `H_bridge` | bridge: the typed requirements |
| 10044 | Conjugate pairs close the half bridge | conjugation `c` |
| 10148 | Prime rotations of a CRT wobble shape | arithmetic: primes |
| 10199 | Equating structure against structure | bridge: equivalences |
| 10266 | The 42i coordinate | invariants |
| 10330 | Frame offsets and the agreed frame | invariants |
| 10444 | Shared seams | seam |
| 10660 | Tracing a tumble | orbit: one mirror step |
| 10732 | Zero charges | Perron: the zero sum and its residues |

The unlabelled middle is the reason the follow-up split is planned: it is most of
the analytic core and it has no internal headings yet.

## The modules

| module | role | 42i address |
| --- | --- | --- |
| Analytic | the definitions and the interface `H_pos`, `H_bridge`, `NontrivialZero` | null set |
| Plane | the plane invariants, `Wobble`, `Is42iBalanced` | invariants |
| WobbleBridge | the core: orbit algebra, zeta estimates, Hadamard, Perron, Li | all |
| WobbleChain | the prime side: `ψ`, Robin and abc windows, residuals | arithmetic |
| WobbleWavePipeline | the reverse-RH resonance interface and the von Koch endgame | bridge |
| TensorWeb | the `V₄` character decomposition of the plane and multiplicative frames | orbit |
| QuarterTurn, Rotation, TickRotation | turns, the register charge, periodicity | turns |
| LedgerBridge | the ledger target statement and its bridge equivalences | bridge |
| Partition | the zero-locus partition, the bridge equivalences | bridge |
| ThetaBridge | the theta kernel route to the completed zeta | analysis |
| Padic | the p-adic place: valuation, unit ball, strong triangle inequality | another place |
| Cluster, Complementarity, CoordinateWindow | supporting structure (clusters, null complementarity, coordinate windows) | invariants |

## The honest limit

- The map says where the vocabulary is, not who proves what. Every bound in the
  analytic modules comes from analysis; 42i's symmetries decide *which case* to
  prove, not *how large* the answer is.
- No mirror-invariant predicate decides the side of the line
  (`no_invariant_separates_half`), so the map cannot be turned into a decision
  procedure.
- The Riemann hypothesis is proved upstream (Alpöge-Claude, arXiv:2612.00887),
  not by this tree. The 42i target `riemann-invariance-42i` remains conditional
  on `H_bridge`.
