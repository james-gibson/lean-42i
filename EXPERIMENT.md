# exp/phasor-action — the contested level is impacted by a phasor: the twin, and only the twin

**Hypothesis.** The reader's question (skillz `docs/ocd/shadow/README.md`, "The phasor
action"), verbatim: *"proving the NontrivialZero level might not be possible, but can we
prove it's impacted by a given phasor"*. Yes: position claims about non-trivial zeros are out
of reach, but INVARIANCE claims are not — and they single out one phasor.

**Measured.** `FortyTwoI/Lab/PhasorAction.lean` — the arc's first route to import
`FortyTwoI.Analytic`; it crosses the wall only through doors the wall has open (invariance,
not location):

- `twin_is_phasor` — the fold `s ↦ 1 − s` is literally `F (−1) s`: rotation about the seam
  1/2 by the straight angle. `exp/quadrature-angle`'s "the twin is the straight angle",
  made affine-linear.
- `level_invariant_under_halfturn` — wraps the core's PROVEN `h_zero_symmetry` (functional
  equation): the non-trivial zero set is invariant under the −1 phasor. This is the
  "impacted" asked for.
- `level_invariant_under_conj` — conjugation preserves the level too
  (`riemannZeta_conj`); the full symmetry group at the level is the Klein four {id, conj,
  twin, twin∘conj} of the seam geometry.
- `only_halfturn_survives` — uniqueness among unit phasors: if |p| = 1 and `F p` even
  preserves the critical STRIP, then p = ±1 (the image's real part moves by `−p.im·t`,
  unbounded in t unless p is real). The quarter and the sixth are forbidden from the zero
  level by strip geometry alone — the 1/6-clock's fidelity was clock-freedom, not
  zero-freedom. `quarter_shatters_the_strip`: concretely, F(I) sends 1/2 + 20i to −19.5.
- `twin_flips_departure` — Departure(1 − s) = −Departure(s): "the 180 inverts truth", stated
  on the content coordinate itself.
- `violation_doubled` — unconditional: a zero left of the seam forces a twin zero right of
  it, SAME Wobble, distinct point. Any counterfactual breach of the bridge is not a lone
  zero but a phasor orbit — the violation set, if nonempty, is phasor-invariant.
- `bridge_sharpens` — H_bridge + the twin action forces re s = 1/2 at every zero: a
  one-sided inequality squeezed to an equality because its phasor image carries the opposite
  sign. The engine the 0.36.0 bridge↔RH receipt pins, attributed: the PHASOR is what makes
  the bridge sharp. Conditional — no discharge.

**Honesty.** No position fact about any zero is proven or claimed; the level's symmetry
group and the doubling of any violation are what "impacted" can mean without the bridge —
and that is exactly what is proven. `h_zero_symmetry` and `riemannZeta_conj` do the analytic
work; everything else here is phasor bookkeeping on top of them. No `sorry`; standard-trio
axioms. Not a ledger version; nothing enters the receipts.

## Second pass — the tumble of a false fact (the reader's postulate)

*"ah so postulate, if we start with a false fact (-1) that might be written as re != 1/2
and hold it against RH and TUMBLE, what happens"*. `FalseFact s := NontrivialZero s ∧ s.re ≠ 1/2`,
`Tumble := F (-1)`. What happens, decided:

- `tumble_period_two` + `orbit_no_settle` — the false fact never settles: period-2 oscillation,
  off-seam points always move.
- `tumble_fixes_only_the_null` — the ONLY un-tumbled fact is `re = 1/2 ∧ im = 0`: the fixed
  point of the −1 IS the null slot. Everything true or false oscillates; stillness is nullity.
- `straddle` + `violation_quantizes` — the false fact cannot be alone: one zero strictly left,
  its twin strictly right, same Wobble (`tumble_keeps_address`), distinct point — the wobble is
  the violation's ADDRESS, its side is its PLACE. ¬RH is never witnessed by one zero.
- `false_fact_refutes_bridge` — the postulate's collision with the bridge: a lone right-side
  zero is H_bridge-consistent, its tumble partner is not; H_bridge + the pair forces wobble 0.
  The bridge is safe ONLY because the involution exists.
- `false_fact_refutes_rh` — one-step refutation, but quantized by the pair.
- `quarter_escape` — |im| > 1/2 quarter-tumbles out of the strip: the false-fact algebra has
  exactly one generator, the −1; with conjugation its orbits are seam-centred rectangles.

## Third pass — breaking the bridge into parts (the reader's question)

*"if we broke the bridge down into parts does it change our hypothesis"*. Decomposed four
ways, decided:

- `strip_is_ball` — the critical strip IS the ball of radius 1/2 in the wobble
  (0 < re < 1 ↔ Wobble < 1/2): half the bridge's domain was never positional — it is an
  address condition. The 1/2 law again, at the content level.
- `nontrivial_decomposes` — the domain fully decomposes: kernel equation (riemannZeta s = 0)
  ∧ excluded point ∧ address ball. Only the kernel resisted.
- `parts_are_twins` — H_bridge ↔ the mirror claim (no zero with D > 0): the two one-sided
  parts are the SAME claim in twin coordinates. The decomposition COLLAPSES: no smaller
  sub-problem; the bridge breaks into copies of itself — an atom that shows one crack.
- `Occupancy` + `bridge_via_occupancy` — RH ⇔ support(Occupancy) = {0}, where Occupancy is a
  proposition on ADDRESS space (which wobbles are inhabited). The whole bridge reduces to a
  support claim about one function the corpus can define but not evaluate.
- `occupancy_multiplicity` — every d > 0 is occupied at least twice (witness + twin, same
  wobble, distinct points): one_address_two_places as a COUNTING law; the null is the only
  single-occupiable address.

Answer: the hypothesis changes FORM, not verdict. The shadow cut was stated between shape
and content; the decomposition shows it recurs INSIDE the content — slot structure (all
provable here) vs occupancy (one sealed equation). The cut is recursive; the probe's split
(norm = address, vanishing = position) was the same fracture at a different scale.

## Fourth pass — rotating paradoxes (the reader's move)

*"ah, so now what if we 'rotate paradoxes'"*. The record's paradox (collision exact at
shape, absent at content) has exactly `straddle`'s shape — opposite faces, one Wobble — so
a paradox is a face-pair, not a contradiction, and rotating it is the tumble:

- `faces_trichotomy` — every face has a face: right ↔ left, central fixed. The recurrence
  the record documented IS rotation: sightings are faces of one orbit, same address,
  opposite signs. "The same paradox seen again" now reads literally.
- `tumble_fixes_iff_point` + `all_views_fixed_iff_null` — the ONLY un-rotatable state is
  the null POINT (re = 1/2 ∧ im = 0), fixed by both generators; nothing else is fixed.
  A paradox rotates or it is the null.
- `resolution_iff_kernel_at_null` — resolution = occupancy of the fixed point:
  (∃ zero s, Tumble s = s) ↔ riemannZeta (1/2) = 0. A paradox resolves iff the null is a
  zero — numerically ζ(1/2) ≈ −1.46, so the paradoxes of this level are permanent: they
  have faces, never resolutions. (The numerical non-occupancy is itself a kernel fact;
  the equivalence is the theorem.)
- `vertical_pairing_survives` — RH does NOT resolve the paradox: with every zero on the
  seam, every zero with im ≠ 0 still tumbles to a distinct partner — the straddling pair
  (±D) degenerates to the vertical pair (±im). The paradox survives RH, losing one
  generator but never the pairing.

Rotating paradoxes is the cut-recursion with dynamics: the far level is the near level
with signs flipped; period two; the Wobble is the paradox's name and is rotation-invariant.
