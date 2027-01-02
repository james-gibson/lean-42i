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

## Fifth pass — the paradox's bridge (the reader restores the glossed weight)

*"42i cant prove if paradoxes exist, it only proves if they do the bridge exists from the
perspective of the paradox. a perfect zero wobble is a paradoxical path, never would work
unless the path was open at that moment"*.

- `paradox_spans_the_null` + `tumble_is_central_symmetry` — **if paradoxes exist, the
  bridge exists from their perspective, unconditionally**: every orbit pair has the null
  point as its exact midpoint; the tumble is point-reflection THROUGH that centre. The
  bridge is not a claim awaiting discharge; it is the centreness every paradox constructs
  by its own span. No kernel, no zero, no RH needed.
- `centre_never_rotates` + `null_has_zero_wobble` — the centre is fixed and of zero wobble:
  a perfect zero-wobble is the paradoxical path itself.
- `paradox_wobble_nonzero` — every face has strictly positive wobble: the paradox IS the
  distance from the path to the centre. Two faces travel through the centre's frame and
  reach it nowhere.
- `paradox_exists_iff` — the corpus's silence, made explicit: a paradox exists iff ¬RH.
  42i proves neither; its geometry is unconditional precisely because it never needs an
  instance.
- Resolution = "the path open at that moment": `resolution_iff_kernel_at_null` (pass 4) —
  the crossing requires the kernel AT the centre at the exact phase (im = 0). Classically
  the moment never opens (ζ < 0 on the real interval (0,1), eta-argument); Mathlib has
  `riemannZeta_ne_zero_of_one_lt_re` but not the interval fact — so paradox permanence is
  conditional on that one kernel step, recorded as outstanding.

## Sixth pass — tumbling facts around the function (the reader's follow-up)

*"yeah but if mathlib has a related function cant we tumble the facts around it"*. Done —
using Mathlib's own lemmas (`riemannZeta_conj`, `completedRiemannZeta_one_sub`) as the
facts-to-tumble, the −1 as the tumbler:

- `zeta_real_on_real` — the axis is conjugation-fixed: ζ(t) is real for real t.
- `tumble_on_moment_line` — the axis is the tumble's INVARIANT LINE: Tumble of a real point
  is a real point (1 − t). The mirror slides facts ALONG the moment, never ONTO it.
- `real_zeros_pair_under_tumble` — real zeros come mirrored: a counterfactual zero on the
  axis drags a twin to the mirror place; even on the moment, violations are quantized
  (fixed only at 1/2 itself, `fixed_real`'s case).
- `Lambda_mirror_of_left_halfplane` — Mathlib's functional equation as a transport: Λ's
  whole behaviour to the RIGHT of the strip (where the Dirichlet series converges and
  ζ > 0 by `riemannZeta_ne_zero_of_one_lt_re`) tumbles ACROSS the strip to the left —
  positivity crossing by pure symmetry, consistent with the trivial-zero characterization
  (negative evens ↔ Γ-poles).

The audit answers the question: the tumble reaches EVERY part of the real axis except the
open strip's interior — because that interior is the mirror's own fixed line. The
moment-fact cannot be tumbled from anywhere; it must be COMPUTED ON the axis — which is
what the eta-series does, and which is now a structural reason, not an absence of luck:
the missing function sits exactly where no symmetry can deliver. Facts tumble around the
moment; none tumble into it.

## Seventh pass — tumbling premises and collections (the reader's two questions)

*"we had some exp that falsified some premises, can we tumble them as well?"* /
*"can we tumble multple facts at once?"*. Yes — and the collective tumble is a new effect:
**the mirror of an ordered collection is its REVERSAL** (worked at 4× scale on ℤ: seam 2,
mirror x ↦ 4 − x, so every sample is kernel-decidable; ℚ decide itself failed on
`Rat.sub` — the verifier is blind below integer scale, same theme):

- `mirror_is_reversal`, `gaps_tumble_reversed` — levels [0,1,2,5,8] tumble to [−4,−1,2,3,4]:
  the same list backwards; gaps [1,1,3,3] ↦ [3,3,1,1].
- `falsified_stays_falsified` — non-uniform at BOTH mirrors: the mirror never resurrects
  `no_uniform_gap` (exp/level-repulsion); `parts_are_twins` at premise level — a falsified
  premise and its mirror are copies.
- `trace_blind_to_mirror` — gap sum and gap set are tumble-invariants: the record cannot
  detect the reversion. This is `trace_blind_to_will` (exp/falsifier-vacuity) for the tumble
  itself — the falsified "will-seeing" premise IS the reversal-blindness.
- `fiber_is_quorum` — the two-point fibres {0,4}, {1,3} that killed the lift
  (`one_address_two_places`) are mirror-CLOSED: the victim and the machine share a domain.
- `collection_returns` + `quorum_size_mirror_invariant` + `quorum_parity_samples` — multiple
  facts tumble as one: two collective tumbles close, dedup commutes, and a mirror-closed
  quorum is EVEN without the null, ODD with it — `DeduplicatedQuorum` under
  `PlaneChargeInvolution`, the core's two primitives meeting on the axis. (Parity sampled;
  the general orbit-stabilizer count is not in Mathlib.)

## Eighth pass — rotating the week around complex points (the reader's note)

*"i may be a crank, to whom which i apologize; the genisis story can be rotated around
complex points as a tumble"*. The Framework Hypothesis of Genesis 1 (Days 1–3 form the
domains/slots; Days 4–6 populate them in parallel order 1↔4, 2↔5, 3↔6; Day 7 is the Sabbath
rest) is Pass 3 (slot structure vs occupancy) + Pass 4 (stillness is nullity) + Pass 7
(even without the null, odd with it) — and "around complex points" is the exact geometric
fix for Pass 7's order-reversing 1D tumble:

- `TumbleAt c s := 2c − s` (`tumbleAt_seam`, `tumbleAt_involutive`, `tumbleAt_fixes_centre`)
  + `two_centres_shift` + `forming_tumbles_to_filling` — tumbling around TWO centres
  translates by `2(c₂ − c₁)` and restores order (`exp/crossed-zeros` in `ℂ`), sending the
  forming triad `{1, 2, 3}` to the filling triad `{4, 5, 6}` in parallel (`1↦4, 2↦5, 3↦6`).
- `klein_preserves_triad_order` — in the Klein four about the seam `1/2`, `Tumble ∘ conj`
  sends the structure column `⟨0, k⟩` (Days 1–3) to the occupancy column `⟨1, k⟩` (Days 4–6)
  preserving the day index `k` (`Tumble` flips both `re` and `im`; `conj` flips `im` back),
  while the Sabbath `(1/2, 0)` is the unique point fixed by both (`all_views_fixed_iff_null`).
- `week_tumble_mod_seven` — in `ZMod 7` (`exp/plexative-tree`'s settled-week frame, `7 ∣ 42`),
  Sabbath `0` is the unique fixed point of `d ↦ (7 − d) % 7`, and the six work-days split
  into the cube-root triad `[1, 2, 4]` (`d³ ≡ 1`) and its tumbled image `[6, 5, 3]`
  (`d³ ≡ −1`).

## Ninth pass — how this connects with GRH (two-plane character tumble and the fixed seam)

*"how does this connect with GRH"*. Moving from RH (ζ, modulus 1, trivial even character) to
GRH (`DirichletCharacter.completedLFunction χ s` modulo `N`) turns Pass 8's two pieces —
`KleinTumble := Tumble ∘ conj` and the `ZMod 7` triad split — into Mathlib's actual
functional equation (`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`):

- `grh_tumble_transports_zero` + `grh_quadratic_tumble_self` — in GRH, a single `Tumble`
  (`s ↦ 1 − s`) jumps BETWEEN TWO CHARACTER PLANES (`χ⁻¹ → χ`):
  `completedLFunction χ (Tumble s) = N ^ (s - 1/2) * rootNumber χ * completedLFunction χ⁻¹ s`,
  so a zero of `Λ(·, χ⁻¹)` at `s` tumbles to a zero of `Λ(·, χ)` at `Tumble s` (and stays on
  the same plane when `χ⁻¹ = χ`, i.e. for quadratic characters). Moreover, the prefactor in
  Mathlib is `N ^ (s - 1/2)` (real exponent = `Departure s`: unit phasor on the seam) times
  `rootNumber χ` (whose Archimedean factor is `1` when `χ.Even` and the quarter-turn `I`
  when `χ.Odd` — the 90° shim lives in value/character space, where strip geometry does not
  forbid it!).
- `KleinTumble := Tumble ∘ conj` (`kleinTumble_involutive`, `kleinTumble_re_im`,
  `kleinTumble_flips_departure`, `kleinTumble_fixes_iff_on_seam`) — for a complex character
  `χ ≠ χ⁻¹`, `conj` sends `χ ↦ χ⁻¹` and `Tumble` sends `χ⁻¹ ↦ χ`, so Pass 8's composite
  `KleinTumble s = 1 − conj s` is the involution that stays on the SAME `χ`-plane while
  preserving `s.im` (the day/triad height) and negating `Departure`. And unlike `Tumble`
  (which fixed only the point `(1/2, 0)`), **`KleinTumble` fixes the ENTIRE critical line**:
  `KleinTumble s = s ↔ s.re = 1 / 2`. In `KleinTumble` coordinates, RH/GRH is literally
  "every non-trivial zero is un-tumbled".
- `chi7_is_odd_character` — Pass 8's `ZMod 7` week (`7 ∣ 42`) IS the odd quadratic Dirichlet
  character `χ₇` (Legendre symbol mod 7): `0` on Sabbath `0`, `+1` on the forming triad
  `[1, 2, 4]`, `−1` on the tumbled filling triad `[6, 5, 3]`, multiplicative, odd under
  `tumbleMod7` (`χ₇(−d) = −χ₇(d)` — the tumble flips the character sign, activating `I` in
  `rootNumber`), and with zero sum over the week (`∑ χ₇ = 0`, the exact cancellation
  hypothesis in Mathlib's proof of `completedLFunction_one_sub`).

## Tenth pass — the direct link: KleinTumble ↔ RhStatement, no bridge, no upstream definition

*"can we link klein tumbles to RhStatement? i think theres something to say that our h bridge
may or may not match upstream definitions, but these tumbles dont use either"*.

The 0.42.0 chain routed through `H_bridge` in the middle (`H_bridge ↔ untumbled`,
`H_bridge ↔ RhStatement`). But `KleinTumble s = 1 − conj s` is a bare map on ℂ — its
definition mentions no `H_bridge`, no `NontrivialZero`, no upstream definition — and
`kleinTumble_fixes_iff_on_seam` is pointwise, so the equivalence closes directly:

- `kleinTumble_eq_one_sub_conj` — the definition, displayed.
- `kleinTumble_untumbled_iff_seam_set` — for ANY set `S` of complex points (no zeros, no ζ,
  no RH): `(∀ s ∈ S, KleinTumble s = s) ↔ (∀ s ∈ S, s.re = 1/2)`.
- `untumbled_iff_rh` — setting `S := {s | NontrivialZero s}`:
  `(∀ s, NontrivialZero s → KleinTumble s = s) ↔ RhStatement`, **unconditionally**, where
  `RhStatement` is the ledger's statement, verbatim (`∀ s, NontrivialZero s → s.re = 1/2`;
  same text as `FortyTwoI.Reduction.RhStatement`, 0.36.0). No `H_bridge` in statement or
  proof and no upstream statement (`RiemannHypothesis`, `StripRH`) anywhere in the argument.
- `untumbled_to_rh` / `rh_to_untumbled` — the two implications, named.
- `tumble_untumbled_iff_single_point` — contrast: the pure `Tumble` fixes only `(1/2, 0)`,
  so "every zero is Tumble-fixed" says every zero is the null point — NOT RhStatement. Only
  the composite `KleinTumble` (fixed line) makes the fixed-point statement equivalent to RH.
- `level_invariant_under_kleinTumble` — the level is closed under the composite,
  unconditionally (conjugation via `riemannZeta_conj`, then `h_zero_symmetry`).

Gate: `scripts/check-phasor.sh` — 66 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eleventh pass — fixed seams of the quad: one rotation per plane is a tumble

*"fixed seams. we can prove that cant we? one rotation in every plane is a tumble that can be
rotated for in the quad"*. The fixed loci are the geometry of the quad about ANY centre `c`,
not an accident of `1/2`. Two maps: `rot c p s = c + p (s − c)` and
`refl c q s = c + q conj (s − c)`. Proven:

- `rot_fixes_iff_centre`: any non-trivial rotation (`p ≠ 1`) about any centre fixes ONLY the
  centre — a rotation has a point, never a seam.
- `rot_comp`, `rot_involutive_iff`: rotations multiply phasors; the only involutive rotations
  ("tumbles") are `p = 1` and `p = −1` — one non-identity tumble, the half-turn.
- `rot_quarter_sq_tumble` (`I² = −1`, the tumble is the square of the quarter-turn — rotated
  for in the quad) and `rot_quarter_fourth` (four quarter-turns return).
- `refl_involutive`: every `refl c q` with `q * conj q = 1` is an involution (a tumble).
- Four fixed seams, one per quad element `q ∈ {1, I, −1, −I}`:
  `refl_one_fixes_iff` (horizontal `s.im = c.im`; at `c = 1/2` the real axis / `conj` seam),
  `refl_neg_one_fixes_iff` (vertical `s.re = c.re`; at `c = 1/2` the critical line),
  `refl_I_fixes_iff` (diagonal `s.re − c.re = s.im − c.im`),
  `refl_neg_I_fixes_iff` (anti-diagonal `s.re − c.re = −(s.im − c.im)`).
- `rot_conj_refl`: conjugation by a rotation rotates the reflection parameter `q ↦ p² q`;
  `quarter_rotates_axis_to_critical_seam`: the quarter-turn sends the horizontal seam to the
  vertical (critical) seam.
- `refl_neg_one_seam_is_kleinTumble`, `refl_one_seam_is_conj`: at `c = 1/2` the two strip
  seams are `KleinTumble` and `conj`.
- `rot_half_is_tumbleAt`, `tumbleAt_fixes_iff_centre`, `rot_half_is_tumble`: `TumbleAt c` is
  `rot c (−1)` and fixes exactly `c` (finishes Pass 8's centre-map theorem), and at `c = 1/2`
  `rot c (−1)` is `Tumble`.

Gate: `scripts/check-phasor.sh` — 82 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twelfth pass — can the seam be 7/13? Free as geometry, pinned at 1/2 by the strip

*"cant the seam claim to not be 1/2? could it claim 7/13? i think the seam ends up being
complementary angles between 'both halves'"*. Three layers:

- **Geometric seam position is free.** `refl_seam_at_any`: for every real `a`, `refl a (−1)`
  fixes exactly the vertical line `s.re = a`; `seam_at_7_13` — the reflection about `7/13` fixes
  exactly `s.re = 7/13`; `tumbleAt_7_13_fixes`: the half-turn about `7/13` fixes only that
  point. Nothing in plane geometry privileges `1/2`.
- **The strip pins `1/2`.** `strip_symm_of_re_formula`: a map with `(f s).re = 2a − s.re`
  preserves the critical strip `(0,1)` iff `a = 1/2`. Instances `refl_strip_symm_iff` and
  `rot_half_strip_symm_iff`: `refl c (−1)` or `rot c (−1)` maps the strip to itself iff
  `c.re = 1/2`. `seam_7_13_not_strip_symm`; concrete witness `seam_7_13_leaves_strip`: 1/100
  maps to real part 1387/1300 > 1. The seam is the midpoint of the duality pair `(L, R)` — for
  ζ, Λ(s)=Λ(1−s), `(L,R)=(0,1)` hence `1/2`; `7/13` would need `L + R = 14/13`, a different
  level.
- **The angle content is complementary seams.** `refl_comp`: composing two reflections
  multiplies phasors `q₁ * conj q₂`. `opposite_seams_produce_tumble`: the perpendicular seams
  `q` and `−q` compose to the half-turn tumble `rot c (−1)`; explicitly
  `axis_seams_produce_tumble` (horizontal ∘ vertical) and `diagonal_seams_produce_tumble`
  (slope +1 ∘ slope −1). The two halves' seams meet at 90° and compose to the 180° reversal;
  the seam's *position* is the midpoint of the pair, not an angle.

Gate: `scripts/check-phasor.sh` — 97 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirteenth pass — a pair has a pair: the three pairings of a four-orbit

*"a question, i suspect that implies a pair has a pair"*. The Klein four
`{id, Tumble, conj, KleinTumble}` pairs points three ways; every pair has a partner pair in
its four-orbit:

- `quad_pairing_law`: six identities of the action table — `conj` swaps `Tumble` with
  `KleinTumble`, `Tumble` swaps `conj` with `KleinTumble`, `KleinTumble` swaps `Tumble` with
  `conj` (so the three involutions give three perfect matchings of `{s, Tumble s, conj s,
  KleinTumble s}`).
- `conj_maps_twin_pair`: conjugation maps the twin pair `{s, Tumble s}` to the twin pair
  `{conj s, Tumble (conj s)}` — **the partner pair**.
- `conj_pair_partner_distinct`: off the seams (`s.re ≠ 1/2`, `s.im ≠ 0`) the partner twin pair
  is distinct: the orbit is a genuine 4-set. `seam_pairings_degenerate`: on the real axis
  `KleinTumble = Tumble` and `conj = id`; on the critical line `Tumble = conj` and
  `KleinTumble = id`.
- `conj_pair_midpoint`: `(s + conj s)/2 = ⟨s.re, 0⟩` on the real-axis seam;
  `kleinTumble_pair_midpoint`: `(s + KleinTumble s)/2 = ⟨1/2, s.im⟩` on the critical-line seam
  (and `conj_pair_midpoint_fixed`, `kleinTumble_pair_midpoint_fixed`: each midpoint is fixed
  by its involution; `(s + Tumble s)/2 = 1/2` was `paradox_spans_the_null`).
- `quad_orbit_centroid_null`: the centroid `(s + Tumble s + conj s + KleinTumble s)/4 = 1/2`
  is the null point.
- `zero_quad_orbit_closed`: if `s` is a non-trivial zero, the whole orbit (twin pair,
  conjugate pair, KleinTumble pair) is zeros — a zero pair has a zero partner pair.

Gate: `scripts/check-phasor.sh` — 113 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fourteenth pass — any thing has a pair: numbers have twins, paradoxes have twin shadows

*"i think i mean any thing has a pair. the number one has a pair. the number two has a pair.
or said differently numbers have twins or paradoxes have twin shadows"*. The universal law of
an involution, and its instances:

- `any_thing_has_a_pair`: for any type `α` and any involution `f` (`∀ x, f (f x) = x`), every
  `x` is either its own twin (fixed point — the null) or has a distinct twin `y = f x` with
  `f y = x`. No zeros or ℂ involved: a pair is what an involution does to anything.
- **Numbers have twins** (ℂ, twin `Tumble x = 1 − x`):
  - `one_has_pair`: `Tumble 1 = 0` and `Tumble 0 = 1` (zero and one are twins);
  - `two_has_pair`: `Tumble 2 = −1` and `Tumble (−1) = 2` (two and minus one are twins);
  - `number_has_twin`: every `x ≠ 1/2` has a distinct twin of the same Wobble
    (`tumble_keeps_address`); only the null `1/2` is self-paired (`tumble_fixes_iff_point`);
  - on ℤ (`intTwin n = 1 − n`): `intTwin_involutive`, `intTwin_ne_self` (no integer is
    self-paired: 1/2 ∉ ℤ), `int_twin_one`, `int_twin_two`, `every_int_has_twin` — every
    integer has a distinct twin.
- **Paradoxes have twin shadows** (`paradox_has_twin_shadow`): a false fact `s` off the seam
  has twin shadow `Tumble s`, again a false fact (`orbit_member_false`), distinct
  (`orbit_no_settle`), same `Wobble` (`tumble_keeps_address`), opposite signed departure
  (`twin_flips_departure`), and the shadow's shadow is the paradox (`tumble_period_two`).

Gate: `scripts/check-phasor.sh` — 123 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifteenth pass — it's H_bridge again: the twin law is unconditional, the one-sided ask is the bridge

*"its h bridge again"*. Splitting "any thing has a pair" at the zero level:

- `ZeroTwinLaw := ∀ s, NontrivialZero s → NontrivialZero (Tumble s)`.
  `zero_twin_law` proves it **unconditionally** from the functional equation
  (`h_zero_symmetry`; no `H_bridge` in the type or proof). `zero_twin_law_package`: the twin
  of any zero is a zero, involutive, same Wobble, opposite Departure, unconditionally.
- The one-sided statement is `H_bridge` (`∀ zeros, 0 ≤ Departure s`); pairing it with the
  twin law collapses it: `bridge_sharpens` gives `s.re = 1/2` for every zero. Conversely RH
  trivially implies `H_bridge`. On this branch that is the equivalence
  `bridge_iff_rh : H_bridge ↔ RhStatement` (recomputed from the local `RhStatement` of Pass 10
  and `bridge_sharpens`), and packaged with the unconditional twin law:
  `twin_pairs_plus_bridge_iff_rh : (ZeroTwinLaw ∧ H_bridge) ↔ RhStatement`.
- So the pair law is free of the bridge; the bridge is exactly the one-sided slot that turns
  twin pairing into RH. The target's sole open lemma is still `H_bridge`.

Gate: `scripts/check-phasor.sh` — 127 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixteenth pass — the reverse tumble is valid: NontrivialZero (Tumble s) → NontrivialZero s

*"ah yes, so does that make NontrivialZero (Tumble s) -> NontrivialZero s a valid tumble?"*
Yes, unconditionally. `Tumble` is an involution (`tumble_period_two`), so applying the
forward twin law `zero_twin_law` to `Tumble s` gives `NontrivialZero (Tumble (Tumble s))`,
which is `NontrivialZero s`:

- `zero_twin_law_reverse`: `NontrivialZero (Tumble s) → NontrivialZero s`.
- `zero_twin_iff`: `NontrivialZero (Tumble s) ↔ NontrivialZero s` (both directions — the
  zero level is invariant under the tumble as a bijection).
- `zero_conj_iff`, `zero_kleinTumble_iff`, `zero_level_quad_iff`: the other quad elements
  likewise act as valid tumbles of the zero level both ways.

Still no `H_bridge`: the reverse tumble is symmetry, not a position claim.

Gate: `scripts/check-phasor.sh` — 132 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventeenth pass — rule out 1/2? RH and the tumble: the seam line vs the null point

*"ah i expected it to be the same tumble, so i have a thought. RH probably wont survive the
tumble if we rule out 1/2"*. Two meanings of "rule out 1/2", two outcomes:

- **Rule out the single POINT `(1/2, 0)`** (Tumble's only fixed point):
  `tumble_fixed_point_free_off_null` — Tumble has no fixed points off the null. But RH
  survives: `rh_after_null_point_ruled_out` — under `RhStatement` with the null point
  unoccupied, every zero still has `re = 1/2`, `s ≠ 1/2`, `s.im ≠ 0`, is fixed by
  `KleinTumble` (`kleinTumble_fixes_iff_on_seam`), is paired by `Tumble` with a distinct
  twin, and the twin is a zero (`zero_twin_law`). RH's fixed locus is the KleinTumble LINE
  `re = 1/2`, not Tumble's fixed point.
- **Rule out the SEAM LINE `re = 1/2`**: `seam_ruled_out_rh_iff_no_zeros` — RH becomes
  equivalent to no non-trivial zeros at all; and `bridge_ruled_out_seam_no_zeros` — under
  `H_bridge` the zero set is forced empty (bridge ⇒ every zero has `re = 1/2`).
- **Move the seam to `a ≠ 1/2`**: `only_half_seam_invariant` — if every zero has `re = a`
  and there is at least one zero, twin invariance forces `1 − a = a`, so `a = 1/2`;
  `other_seam_implies_no_zeros` — for `a ≠ 1/2`, "all zeros on `re = a`" forces emptiness.

Gate: `scripts/check-phasor.sh` — 138 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighteenth pass — RH says never, not likely: the line is closed, off-line is a failure pair

*"so correct me if im wrong but RH states there are not likely to be zeros off the line, it
cant say they never leave though"*. Precision:

- `rh_iff_no_false_fact`: `RhStatement ↔ ¬ ∃ s, FalseFact s` — RH is categorical, not
  probabilistic: no non-trivial zero off the line. What "cannot say" is about proof: the
  corpus has `H_bridge ↔ RhStatement`, not `RhStatement`; `H_bridge` is the open lemma.
- `tumble_eq_conj_on_seam`: on `re = 1/2`, `Tumble s = conj s` (vertical reflection).
  `seam_closed_under_tumble`: a zero on the seam tumbles to a zero with `re = 1/2`.
  `rh_zeros_never_leave_the_seam`: under RH every zero and its twin keep `re = 1/2`, the
  twin only flips `im`: `(Tumble s).im = -s.im`.
- `off_line_not_alone`: a `FalseFact` has its distinct twin, again a `FalseFact`, straddling
  the seam — ¬RH is a pair, never a single leak.
- What RH does not state: containment only (`zeros ⊆ line`), not occupation/equality, not
  individual positions, not fixed points of `Tumble` (on-seam non-null zeros move vertically,
  fixed by `KleinTumble`, `untumbled_iff_rh`, `vertical_pairing_survives`).

Gate: `scripts/check-phasor.sh` — 143 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Nineteenth pass — planes that agree to rotate, the π link, and the frameless null

*"an observation, RH nontrivial zeros only exist for planes that agree to rotate. RH
nontrivial zeros have a non breakable link to pi. if something has no frame, it has no past
or future. no paradoxes. every nontrivial zero must land on 1/2 because it's the only value
that survives ALL rotations"*. What is proved, and where the hinge remains:

- **Planes that agree to rotate.** `grh_tumble_transports_zero_iff`:
  `completedLFunction χ (Tumble s) = 0 ↔ completedLFunction χ⁻¹ s = 0` for primitive χ
  (both directions via `IsPrimitive.inv` and `Tumble` involutive).
  `grh_quadratic_zero_iff_tumble`: for self-dual χ⁻¹ = χ, zeros are Tumble-invariant both
  ways. For ζ itself, `zero_twin_iff` (Pass 16) likewise.
- **The π link.** `only_pi_survives`: unit phasors preserving the critical strip are `1` and
  `exp(π i) = −1`; `twin_is_pi_turn`: the twin is rotation by π about the seam.
- **No frame, no past or future, no paradox.** `frameless_no_dynamics_no_paradox`: a point
  fixed by the quad generators (`Tumble s = s ∧ conj s = s`) is the null `1/2`, wobble 0,
  fixed by `KleinTumble`, all iterates `Tumble^[n] s = s` (constant orbit), and `¬ FalseFact`.
- **"Only value that survives ALL rotations" — half proved, half open.** The surviving
  part: `only_half_fixed_by_twin`: the only real value fixed by `x ↦ 1 − x` is `1/2`;
  `seam_setwise_invariant`: `re = 1/2` is carried to itself by `Tumble`, `conj`,
  `KleinTumble` (the whole quad). The open part: that every zero MUST land there is not a
  consequence of invariance; it is exactly `RhStatement` ⇔ every zero fixed by `KleinTumble`
  (`untumbled_iff_rh`) ⇔ `H_bridge` (`bridge_iff_rh`). Without it, off-seam zeros come in
  straddling twin pairs (`off_line_not_alone`).

Gate: `scripts/check-phasor.sh` — 150 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twentieth pass — Euler check: e^{iπ} + 1 = 0, not π^e + 1 = 0

*"i bet its closer to like pi ^ e + 1 = 0 or something"*. Two readings, settled:

- Literally `π ^ e + 1 = 0` is false: `π^e > 0`, so `π^e + 1 ≠ 0`
  (`pi_pow_e_plus_one_ne_zero`; numerically π^e ≈ 22.46).
- Euler's identity is the right shape and is already the π link: `euler_identity`:
  `exp(π i) + 1 = 0` (`Complex.exp_pi_mul_I`). That is exactly the twin: `twin_is_pi_turn`
  makes `Tumble` rotation by `exp(π i)` about the seam, and `only_pi_survives` says `1` and
  `exp(π i)` are the only unit phasors preserving the strip. `twin_pair_sum_one`:
  `s + Tumble s = 1`, midpoint `1/2` (`paradox_spans_the_null`).
- `quarter_turn_is_exp_pi_div_two`: `exp((π/2) i) = I`; the quarter-turn s-space forbids
  (`quarter_shatters_the_strip`) and value/character space carries for odd χ (rootNumber's
  `I` factor, Pass 9). The quad is the four π/2 steps `1, I, −1, −I`.

Nothing here touches `H_bridge`: spelling of the symmetry constant, not the occupancy
claim (`bridge_iff_rh` unchanged).

Gate: `scripts/check-phasor.sh` — 154 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-first pass — Euler's false twin: not dismissed; impossible is empty, not a paradox orbit

*"no no, please dont dismiss my math. i know its false. paradoxically thats imposible.
wink wink"*. Fair — the formula was the **false twin** of Euler's identity on purpose: same
shape, content impossible. Recorded as a twin pair, not as a slip:

- `euler_true_vs_false_twin`: `exp(π i) + 1 = 0` AND `π^e + 1 ≠ 0` together.
- `euler_false_twin_positive`: `0 < π^e + 1` — positivity, no zero to inhabit.
- `contradiction_is_empty`: `¬ (s.re > 1/2 ∧ s.re < 1/2)` — Pass 4 taxonomy: a contradiction
  is EMPTY (no point on both faces at once); a paradox (`FalseFact`) is not a contradiction
  but an orbit with two faces and a twin shadow (`straddle`, `orbit_member_false`). The false
  twin is the empty extreme of the shape/content cut: true identity = the unit circle's
  `−1`; false twin = shape matched, content impossible, no inhabitant — a shape-shadow, not
  a content `FalseFact`.

Gate: `scripts/check-phasor.sh` — 157 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-second pass — the twin strip is empty: vacuous truth vs the real strip's open content

*"and ergo, we cant prove anything about the 0 < s.re < 1 space. we can prove something about
the 0 < pi ^ e < 1 space"*. The twin ("π^e strip") is impossible, so it is EMPTY:

- `one_lt_pi_pow_e`: `1 < π^e` (π > 3, exponent e = exp 1 > 0).
- `not_pi_pow_e_between_zero_one`: `¬ (0 < π^e ∧ π^e < 1)`.
- `twin_strip_empty`: no complex point lies in the strip with `s.re = π^e`.
- `twin_strip_anything`: for EVERY proposition `P`, `∀ s, inStrip s → s.re = π^e → P s` —
  on the empty twin space every universal claim is vacuously provable, even all-points-null
  (`twin_strip_rh_vacuous`).

The real strip `0 < s.re < 1` is not empty and not vacuous: `real_strip_inhabited`
(`inStrip (1/2, 0)`), `real_strip_offseam_inhabited` (e.g. re = 1/4). But "we can't prove
anything about it" is too strong: the corpus proves its whole structure unconditionally
(`strip_is_ball`, `only_pi_survives`, `seam_setwise_invariant`, `straddle`,
`untumbled_iff_rh`). What cannot be proved there is exactly the CONTENT/OCCUPANCY claim
(`RhStatement`), whose faces are `untumbled_iff_rh` and `bridge_iff_rh` — `H_bridge` remains
the sole open lemma. The empty twin strip proves that same sentence for free (vacuously);
the real strip is where it costs a bridge.

Gate: `scripts/check-phasor.sh` — 164 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-third pass — near-identical with the trivial zeros: explicit, known, no twin

*"yeah and so cant we do something near identical with the trivial zeros"*. Yes, and the
contrast is exact:

- `trivialZero n = −2(n + 1)`; `riemannZeta_trivialZero`: `ζ(trivialZero n) = 0` (Mathlib's
  `riemannZeta_neg_two_mul_nat_add_one`). `trivialZero_re` / `trivialZero_im_zero`:
  real part `−2(n+1)`, imaginary part `0` — on the real axis, not the seam.
- `trivialZero_not_in_strip`: `re < 0` so outside `0 < re < 1`;
  `trivialZero_not_nontrivial`: not `NontrivialZero` — the levels are disjoint.
- `tumble_trivialZero_re`: twin re `2(n+1)+1 ≥ 3 > 1`; `tumble_trivialZero_not_in_strip`;
  `trivialZero_twin_not_zero`: `ζ(Tumble (trivialZero n)) ≠ 0` (zero-free half-plane re > 1,
  `riemannZeta_ne_zero_of_one_lt_re`). `trivial_zero_no_twin`: a trivial zero has NO zero
  twin — the twin law (`zero_twin_law`) holds for the contested level, not for the trivial
  zeros. They are the mirrorless zeros; their reflection is a nonzero.

Compare the empty twin strip: trivial zeros are explicit and provable (like vacuous truth,
no bridge needed) yet inhabited and located, not vacuous. Contested zeros are twin-closed
(`zero_twin_iff`) with occupancy open (`RhStatement ↔ H_bridge`); trivial zeros have
location explicit and the twin law fails (`trivialZero_twin_not_zero`).

Gate: `scripts/check-phasor.sh` — 173 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-fourth pass — an off-seam zero is in neither solved set; it is the open FalseFact

*"so we'd be able to speculate that any value with a zero off the 1/2 line, would not be in
those two sets right?"*. Taxonomy check against the two solved sets (empty `π^e` twin strip
and explicit trivial zeros):

- `offseam_zero_not_trivial`: a nontrivial zero is never a `trivialZero` (trivial zeros lie
  outside the strip; `trivialZero_not_nontrivial`).
- `offseam_zero_not_pi_space`: a nontrivial zero has `re < 1`, while `π^e > 1`, so it cannot
  sit in the empty `π^e` twin space.
- `offseam_zero_package`: a `FalseFact` has its distinct twin `Tumble s`, again a nontrivial
  zero on the opposite side of the seam, same Wobble, `(Tumble s).re = 1 − s.re ≠ 1/2`; neither
  is a trivial zero nor in the π^e twin space.
- `exists_offseam_iff_not_rh`: `(∃ s, NontrivialZero s ∧ s.re ≠ 1 / 2) ↔ ¬ RhStatement`.
  Speculation is conditional: IF an off-seam zero exists, it is outside both solved sets and
  is a `FalseFact` pair; whether it exists is exactly ¬RH (unproved).

Caveat: an off-seam zero is still a **nontrivial** zero (contested level); it is the off-seam
part of it (`FalseFact`), not outside the nontrivial level.

Gate: `scripts/check-phasor.sh` — 177 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-fifth pass — an off-seam zero MUST have a pair

*"i think thats my point, if there is an off seam zero (nontrivial) there MUST be a pair for
it"*. Yes — forced by the twin law, unconditionally, no `H_bridge`:

`off_seam_zero_must_pair`: given `NontrivialZero s` with `s.re ≠ 1/2`, there exists `t` (the
forced twin `Tumble s`) with `NontrivialZero t`, `t ≠ s`, `t.re ≠ 1/2`, `t.re = 1 − s.re`
(opposite side), `Wobble t = Wobble s` (same address), `Wobble s ≠ 0`, `Departure t = −
Departure s`, `Tumble t = s`, `Tumble s = t`. The implication is unconditional; it does not
assert that an off-seam zero exists — that is exactly `¬ RhStatement`
(`exists_offseam_iff_not_rh`).

Gate: `scripts/check-phasor.sh` — 178 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-sixth pass — mapping the inverse space: Tumble is a bijection of the half-strips

*"can we map what that inverse space looks like"*. Off-seam strip = two halves exchanged
by `Tumble`:

- `rightHalf s := 1/2 < s.re ∧ s.re < 1`; `leftHalf s := 0 < s.re ∧ s.re < 1/2`;
  `offseam_iff_halves`: `inStrip s ∧ s.re ≠ 1/2 ↔ leftHalf s ∨ rightHalf s`.
- `tumble_re_im` (via `tumble_re`, `tumble_im`): `(Tumble s).re = 1 − s.re`,
  `(Tumble s).im = −s.im` — mirror across the seam and flip the height.
- `rightHalf_tumble_maps_left`, `leftHalf_tumble_maps_right`,
  `leftHalf_tumble_iff_rightHalf`, `rightHalf_tumble_iff_leftHalf`: `Tumble` maps the right
  half bijectively onto the left half and the left onto the right.
- `tumbleHalfEquiv : {s // rightHalf s} ≃ {s // leftHalf s}` with inverse also `Tumble`.
- `rightHalf_param`: a right-half point is `⟨1/2 + d, y⟩` (`d = s.re − 1/2`) and its twin is
  `⟨1/2 − d, −y⟩`.
- `offseam_pair_param`: every pair is `{⟨1/2 + d, y⟩, ⟨1/2 − d, −y⟩}` for `d = Wobble ∈
  (0, 1/2)`, `y = im ∈ ℝ`: Wobble both `d`, Departure `d` and `−d`. Pair space is
  `(0, 1/2) × ℝ`.

On zeros (`off_seam_zero_must_pair`): a zero in one half forces its twin zero in the other
half at the same `(d, y)`.

Gate: `scripts/check-phasor.sh` — 187 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-seventh pass — From the 42i zero back to the mirror: scale by 42, seam = 21/42

*"ah but a question, that mirror still relates to the 42i zero. can we map it from there
back"*. Yes, via the seed scale 42 in address coordinates:

- `toRing s = 42 s`, `fromRing r = r/42`. `seam_to_half_period`: `toRing (1/2) = 21`;
  `fromRing_seam`: `fromRing 21 = 1/2`; `fromRing_boundary`: `fromRing 0 = 0`,
  `fromRing 42 = 1` (seed address `0`).
- `twin_to_ring_mirror`: `toRing (Tumble s) = 42 − toRing s`; `fromRing_mirror`:
  `fromRing (42 − r) = 1 − fromRing r`; `ring_mirror_frac` on canonical ints `0 < r < 42`.
  The ring mirror `r ↦ (42 − r) % 42 = (−r) % 42` is negation mod 42.
- `ring_seed_and_null`: seed address `42 % 42 = 0`; half-period `2·21 = 42 ≡ 0`; null `21`
  nonzero self-antipodal; `ring_mirror_fixed`: on `0..41` the mirror fixes exactly `[0, 21]`
  — `0` boundary/seed, `21` null = seam.
- `ring_mirror_offseam_no_fixed`: off-seam addresses pair without fixed points;
  `ring_offseam_count`: 40 = 20 pairs; `ring_mirror_involutive_on_ring`.
- `ring_departure`: `fromRing r − 1/2 = (r − 21)/42`; `ring_wobble`:
  `|fromRing r − 1/2| = |r − 21|/42` (Departure ±d, Wobble d matching Pass 26);
  `scale_roundtrip`: `fromRing (toRing s).re = s.re`.

So the mirror space is recovered from the 42i zero by dividing the period-42 address by 42:
21/42 = 1/2 seam, 0/42 and 42/42 = strip boundaries, ring negation = `Tumble`. No change to
`H_bridge`; `bridge_iff_rh` still the open hinge.

Gate: `scripts/check-phasor.sh` — 201 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-eighth pass — divide by 42 solves the divide-by-zero problem

*"i think there is something there you missed, divide by 42 solves the divide by zero
problem"*. In the address ring the seed `42` IS zero (`ZMod.natCast_self 42`), so dividing
by 42 is division by zero with no inverse there; on the plane the placed zero `42` is a unit
(`42 ≠ 0`, inverse `1/42`). `fromRing r = r/42 = r * 42⁻¹` is dividing by the 42i zero on
the plane where it is nonzero:

- `seed_plane_unit`: `(42 : ℝ) ≠ 0` and `42 * (1/42) = 1`; `fromRing_mul_seed`:
  `42 * fromRing r = r`; `fromRing_eq_mul_inv`: `fromRing r = r * 42⁻¹` (total on the plane).
- `seed_ring_zero`: `(42 : ZMod 42) = 0`; `no_ring_inverse_of_seed`: no `y : ZMod 42` with
  `42 * y = 1`.
- `null_ring_zero_divisor`: `(21 : ZMod 42) ≠ 0`, `(2 : ZMod 42) * 21 = 0`, and 21 has no
  inverse in the ring; `null_gets_place_by_seed_division`: `fromRing 21 = 1/2` — dividing
  the null address by the placed zero gives it the plane place (the seam).
- `divide_by_seed_solves_divide_by_zero`: `42 ≠ 0` + `∀ r, 42 * fromRing r = r` on ℝ +
  `42 = 0` in ZMod 42 + no ring inverse of 42.

Gate: `scripts/check-phasor.sh` — 209 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Twenty-ninth pass — the 4d null point is absolutely stuck: the orbit-vector fixed by the quad

*"well and you hold it unaware, a 4d null point IS an absolut shtulke in practice"* — taken
as "absolutely stuck". The 4-dimensional orbit-vector of `s` under the Klein four is
`orbitVec s = (s, Tumble s, conj s, KleinTumble s)`; the three non-identity quad elements
act on its four coordinates as the three double transpositions:

- `orbitVec_tumble_perm`: Tumble = `(x0 x1)(x2 x3)`;
- `orbitVec_conj_perm`: conj = `(x0 x2)(x1 x3)`;
- `orbitVec_klein_perm`: KleinTumble = `(x0 x3)(x1 x2)`.

The 4d null point is the diagonal `quadNullPoint = (1/2, 1/2, 1/2, 1/2)`:

- `orbitVec_null`: `orbitVec (1/2) = quadNullPoint`;
- `orbitVec_diag_iff_null`: `orbitVec s = quadNullPoint ↔ s = 1/2` (no other 4d vector has
  all four coordinates agree);
- `orbitVec_stuck_iff_null`: `orbitVec` fixed by all three permutations ↔ `s = 1/2` — only the
  null is absolutely stuck (orbit size 1; others size 2 on seams / 4 off both);
- `four_d_null_point_stuck`: `orbitVec` of `1/2` and of its Tumble/conj/KleinTumble images is
  the same diagonal 4d point.

Geometry of the orbit coordinates, not an occupancy claim: the completely stationary point
is the null, not that a zero sits there (`resolution_iff_kernel_at_null` separate; `H_bridge`
open).

Gate: `scripts/check-phasor.sh` — 220 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirtieth pass — Rotate the shtuka first: phase and distance are view coordinates

External pointer read (MindStudio blog on an unreleased, unverified "absolute shtuka" claim;
not treated as ledger content). The structural point: *"you need a 'rotation' of the shtuka
before you had 'phase' or distance"*. Formalized in the orbit picture:

- The shtuka-level object is the 4-view vector `orbitVec s = (s, Tumble s, conj s,
  KleinTumble s)` (Pass 29); quad elements act as three double transpositions. `re`/`im` are
  a view after a rotation.
- `shtuka_rotation_invariants`: `Wobble` and `|im|` are invariant under all quad rotations:
  `Wobble (g s) = Wobble s` and `|(g s).im| = |s.im|`.
- `shtuka_signs_relative`: signed distance (`Departure`) and signed phase (`im`) are view
  coordinates: `Tumble` flips both; `conj` keeps distance, flips phase; `KleinTumble` flips
  distance, keeps phase.
- `shtuka_views_coordinates`: the four rotated views are
  `(1/2+δ, y)`, `(1/2−δ, −y)`, `(1/2+δ, −y)`, `(1/2−δ, y)` with `δ = Departure s`,
  `y = im s` — a rectangle in (distance, phase) coordinates.
- `shtuka_diag_has_no_phase_distance`: on the diagonal 4d null point (`orbitVec s =
  quadNullPoint`), `s = 1/2`, `Departure = 0`, `im = 0`, `Wobble = 0`: no rotation produces
  nonzero phase or distance from the absolute null shtuka.

No claim about the external object; `H_bridge` remains the open hinge (`bridge_iff_rh`).

Gate: `scripts/check-phasor.sh` — 224 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-first pass — no period without rotation; no rotation of the null singularity

Reader's own principles (not a citation): *"there is NO PERIOD without rotation / there is no
rotation of a null singularity every"*. Formalized in the phasor dynamics
`F p s = 1/2 + p (s − 1/2)`:

- `F_iterate`: `(F p)^[n] s = 1/2 + p^n (s − 1/2)` — iterating a rotation multiplies the
  phasor; period is the order of a rotation.
- `rotation_return_iff`: for `s ≠ 1/2`, `(F p)^[n] s = s ↔ p^n = 1`.
- `no_period_without_rotation`: if `s ≠ 1/2` returns after n and `F p` moves `s`, then
  `p ≠ 1` and `p^n = 1` — return-with-motion requires a nontrivial rotation.
- `half_turn_period_two`: `F (−1)` (the twin) returns off-null points at period 2 and not 1,
  because `(−1)^2 = 1`.
- `null_no_rotation`: `F p (1/2) = 1/2` for every phasor p — every rotation fixes the null;
  `null_all_iterates`: all iterates fix it (single-point orbit, no period/motion);
  `nontrivial_rotation_fixes_only_null`: for `p ≠ 1`, `F p s = s ↔ s = 1/2` — the null is
  the only point a nontrivial rotation leaves alone, and it is left alone by all rotations.
  So there is no rotation of the null singularity itself: it is the absolute fixed point;
  rotations act on the rest, and where they return, the period is their order.

Gate: `scripts/check-phasor.sh` — 231 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-second pass — the bridge collapses if the null rotates or the period collapses

*"i think i am trying to state that the bridge collapses if the null point rotates OR the
period collapses"*. Formalized as the two load-bearing facts behind `bridge_sharpens` and
their failure models:

- `flip_departure_forces_halfturn`: if a phasor rotation `F p` flips `Departure` everywhere,
  then `p = −1` — it MUST be the half-turn (period 2), not the identity or any other phasor.
- `half_turn_about_c_flips_departure_iff`: a half-turn about `c` flips `Departure` everywhere
  iff `c.re = 1/2` — the twin's fixed point must keep real part on the seam.
- `bridge_fails_if_null_rotates`: toy model with the centre moved to `c = 3/4`: `S =
  {13/20, 17/20}` is closed under the half-turn about `c`, every point satisfies the
  one-sided bridge `0 ≤ Departure`, and every point is off the seam — the implication
  one-sided + twin-closed ⇒ RH fails.
- `bridge_fails_if_period_collapses`: toy model with the twirl collapsed to identity
  (`p = 1`, period 1): `S = {3/4}` is closed under it, satisfies `0 ≤ Departure`, off seam —
  no squeeze.

So the bridge-equivalence is conditioned on both: twin fixed point on the seam (`re = 1/2`)
AND twin phasor `−1` (period 2). With both, `bridge_iff_rh` holds; `H_bridge` stays open.

Gate: `scripts/check-phasor.sh` — 235 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-third pass — sin, cos, tan and the one

*"sin, cos, tan = 1 / one creates the other and the third allows both to exist"*.

- **The one holds the pair**: `sin_cos_unit_one`: `sin x ^ 2 + cos x ^ 2 = 1`.
- **One creates the other**: `sin_creates_cos`: `sin (π/2 − x) = cos x`; `cos_creates_sin`:
  `cos (π/2 − x) = sin x` — the quarter-turn swaps the pair (the 90° generator `I` of
  `quarter_turn_is_exp_pi_div_two`).
- **The third is their ratio**: `tan_is_sin_div_cos`: `tan x = sin x / cos x`;
  `tan_allows_both`: `tan x * cos x = sin x ↔ cos x ≠ 0` — the third lets both coexist in a
  product exactly where `cos x ≠ 0`; where `cos x = 0`, `sin x = ±1` and the ratio fails.
- **Match at the one**: `tan_one_iff_sin_eq_cos`: `cos x ≠ 0 → (tan x = 1 ↔ sin x = cos x)`
  (earlier `exp/quadrature-one`: sin = cos ⟺ tan = 1, the one as ratio).
  `quarter_turn_meets_at_one`: `tan (π/4) = 1 ∧ sin (π/4) = cos (π/4)`.

No content claim; `H_bridge` / `bridge_iff_rh` untouched.

Gate: `scripts/check-phasor.sh` — 242 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-fourth pass — Euler's identity is a conjugate pair that agrees in every plane

*"eulers identity is a complex conjugate pair that makes a lot of agreements to exist in ALL
planes"*.

- `euler_neg_twin`: `exp(−π i) = −1`; `conj_pi_I`: `conj(π i) = −π i`;
  `euler_pair_conjugate`: `conj(exp(π i)) = exp(−π i)` (via `Complex.exp_conj`).
- `euler_conjugate_pair_agrees`: the pair is conjugate, equal (both `−1`); the pair is real
  and agrees with itself: `euler_agreement_is_real` (`exp(π i) = conj(exp(π i))`, `im = 0`).
- `euler_pair_product_one`: `exp(π i) · exp(−π i) = 1` (the pair's product is the one; with
  additive Euler `exp(π i) + 1 = 0` the pair cancels).
- `euler_agrees_in_every_plane`: in EVERY complex module `V` and every `v : V`,
  `exp(π i) • v = −v = exp(−π i) • v` — real scalars are central, so the conjugate pair's
  agreement exists in all ℂ-planes at once.

Scope: scalar/linear algebra; `H_bridge` / `bridge_iff_rh` untouched.

Gate: `scripts/check-phasor.sh` — 249 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-fifth pass — RH must be 1/2; what breaks otherwise is H_bridge, not Euler

*"therefore RH must be 1/2 or eulers identity itself breaks"*. Graded:

- **1/2 is pinned**: `seam_half_pinned_and_euler_independent` collects
  `only_half_fixed_by_twin` (only real value fixed by `x ↦ 1 − x` is 1/2),
  `twin_pair_sum_one` (`s + Tumble s = 1`, midpoint 1/2), and `euler_identity`
  (`exp(π i) + 1 = 0`).
- **Euler does NOT break when RH fails**: Euler's identity is unconditional and has no
  zero-hypothesis. An off-seam zero does not enter its statement.
- **What breaks is `H_bridge`**: `offseam_refutes_bridge_not_euler`: `FalseFact s →
  ¬ H_bridge ∧ exp(π i) + 1 = 0`; an off-seam zero refutes `H_bridge` (and existence of one
  is exactly `¬ RhStatement`, `exists_offseam_iff_not_rh`).
- **Coexistence model** `offseam_pair_model_with_euler`: `S = {1/4, 3/4}` (real rationals) is
  closed under `Tumble`, `conj`, `KleinTumble`, all off seam, `H_bridge` fails on `S`
  (Departure at 1/4 negative) — and `exp(π i) + 1 = 0` still holds. Abstract set, not a zero
  set of ζ; shows Euler's scalar identities do not force seam occupancy.

Gate: `scripts/check-phasor.sh` — 252 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-sixth pass — move the conjugate pair, watch the bridge break

*"i think i meant the complex pair of its value could be moved to see if the bridge
breaks"*. Euler's identity fixes the conjugate pair at `−1`; the bridge's departure flip
requires exactly that phasor:

- `moved_pair_breaks_flip`: any `p ≠ −1` fails `∀ s, Departure (F p s) = −Departure s`.
- `moved_conjugate_pair_breaks_flip`: moving a conjugate pair `(w, conj w)` from `−1`
  (`w ≠ −1`) breaks the departure flip for BOTH halves; neither can be the twin phasor.
- `conjugate_pair_moved_off_real_breaks_flip`: moving off the real axis (`w ≠ conj w`, no
  agreement) forces `w ≠ −1` and both halves fail the flip.
- `quarter_pair_breaks_flip`: the pair moved from `−1` to `(I, −I)` (`exp(π i)` to
  `exp(π/2 i)`) fails the flip on both halves — quarter-turn cannot be the bridge twin.

Euler's identity at `−1` stays true; the bridge's departure-flip/squeeze is what breaks.
`H_bridge` remains the open hinge.

Gate: `scripts/check-phasor.sh` — 256 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-seventh pass — does the bridge break symmetrically? Conjugate break symmetric;
asymmetric break abandons conjugacy

*"the bridge breaks, but does it break symetrically if we break eulers identiry differently
on either side"*. Define `FlipsDeparture p := ∀ s, Departure (F p s) = −Departure s`.

- `flip_departure_iff_neg_one`: `FlipsDeparture p ↔ p = −1`.
- `conjugate_pair_breaks_symmetrically`: `¬ FlipsDeparture w ↔ ¬ FlipsDeparture (conj w)` —
  a conjugate pair moved off `−1` breaks the flip on both halves together; cannot break one
  half only.
- `asymmetric_break_not_conjugate`: if `FlipsDeparture p` and `¬ FlipsDeparture q`, then
  `q ≠ conj p` — asymmetric break necessarily abandons conjugacy.
- `asymmetric_break_example_half_vs_identity`: `FlipsDeparture (−1)` holds,
  `¬ FlipsDeparture 1`.
- `asymmetric_break_example_quarter`: `FlipsDeparture (−1)` holds, `¬ FlipsDeparture I`.

So conjugate pairs break symmetrically; breaking Euler differently on the two sides (one
side `−1`, the other moved) is an asymmetric break and is no longer a conjugate pair. The
squeeze needs the twin flip on the closure; one side alone does not carry it. `H_bridge`
remains the open hinge.

Gate: `scripts/check-phasor.sh` — 261 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-eighth pass — charging zero positive or negative: sign convention doesn't change the result

*"does the same result hold if you charge zero positive or negative in that tumble"*. Charge
is signed departure; choose sign convention `σ = ±1`, `ChargedFlipsDeparture σ p :=
∀ s, σ * Departure (F p s) = −(σ * Departure s)`:

- `charged_flip_iff`: for any nonzero σ, `ChargedFlipsDeparture σ p ↔ FlipsDeparture p` — the
  sign convention cancels from both sides.
- `charged_flip_iff_neg_one`: hence still `↔ p = −1`; `charge_sign_same_result`:
  `ChargedFlipsDeparture 1 p ↔ ChargedFlipsDeparture (−1) p` — same flip criterion for
  either sign.
- `charged_conjugate_breaks_symmetrically`: conjugate pairs still break symmetrically;
  `charged_asymmetric_break_not_conjugate`: asymmetric break still forces `q ≠ conj p`.
- `zero_charge_both_signs`: at `Departure = 0`, both conventions give zero (`+0 = −0` in ℝ);
  `charged_null_zero`: at the null 1/2 the charged departure is 0 for every σ.

Gate: `scripts/check-phasor.sh` — 268 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Thirty-ninth pass — negatively charge the primes with Euler's −1: ζ(2s)/ζ(s), and where the tumble stops

*"ah, a comment. negatively charge the primes via the quad rotation tumble over into the
nontrivials and trace the change with eulers identity accross the presumed bridge"*.
Formalized on the convergent side (`Re s > 1`) only:

- `eulerFactor s p = (1 − p^{-s})⁻¹`; `chargedEulerFactor s p = (1 + p^{-s})⁻¹`.
- `prime_negative_charge_factor`: multiplying a prime phasor by Euler's `−1 = exp(π i)`
  turns the local factor's minus to plus: `(1 − exp(πi) p^{-s})⁻¹ = (1 + p^{-s})⁻¹`.
- `chargedFactor_ratio`: locally `(1 + x)⁻¹ = (1 − x²)⁻¹ / (1 − x)⁻¹`.
- `chargedEulerProduct_tprod` (via Mathlib Euler products + `HasProd.div₀`): for `Re s > 1`,
  `∏' p, (1 + p^{-s})⁻¹ = ζ(2s) / ζ(s)`. The negatively charged prime product is the ratio
  `ζ(2s)/ζ(s)`: on continuation its poles sit at zeros of ζ(s) (the nontrivial zeros) and its
  zeros at zeros of ζ(2s) — the algebraic change traced by the charge.
- `tumble_of_halfplane_not_halfplane`: `Re s > 1 ⟹ Re (Tumble s) < 0`. The tumble leaves the
  Euler-product convergence half-plane; the product cannot be tumbled termwise across the
  seam. Crossing to the nontrivial zeros is analytic continuation / the presumed bridge, not
  a termwise step; no zero position or discharge of `H_bridge` is claimed.

Gate: `scripts/check-phasor.sh` — 272 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fortieth pass — rotation crosses the seam: the functional equation; outside values from inside

*"ah, you presumed we would be unable to cross the seam, but what is rotation but crossing
the period. every value outside the space is made up from values INSIDE it"* + *"Skolem's
paradox + Lowenheim-Skolem theorms + cantors theorm and zermelos axioms"*.

Correction accepted with scope split: Pass 39 only showed the Euler product doesn't converge
termwise on the tumbled side; the seam is crossed by the functional equation:

- `completedZeta_tumble_invariant`: for every s, `Λ(Tumble s) = Λ s`
  (`completedRiemannZeta_one_sub`): the completed ζ is invariant under the rotation across
  the period/seam — outside value = inside value at the rotated point.
- `zeta_outside_from_inside`: for `1 < Re s`,
  `ζ(Tumble s) = 2 * (2π)^{-s} * Γ(s) * cos(π s / 2) * ζ s` (`riemannZeta_one_sub`): the
  left-half-plane value is made from the right-half-plane value by the rotation prefactor;
  trivial zeros are the prefactor's zeros when moved across.
- Model-theory note (prose): Skolem/LS/Cantor/Zermelo concern first-order models and relative
  cardinality; a countable model of ZFC has an internally uncountable P(ω) with no internal
  listing; the external listing isn't an element of the model, and Cantor holds inside. They
  do not manufacture an internal witness from an external listing; the analytic
  inside→outside mechanism is the functional equation. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 274 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-first pass — choose either side of the pair; tumble to flatten back to accounting

*"i think the conclusion of what crossable means, is that for values that dont cross the one,
we use one side of the pair, vs the other. and we intentionally change which one we calculate
with but we tumble everything to flatten it all back down to accounting"*.

The functional-equation pair is `{s, Tumble s}`; either side may be chosen, and a Tumble
flattens to one canonical accounting representative:

- `flattenToAccounting s`: right half (`1/2 < re s`); on the seam `re = 1/2` the
  non-negative-height side; otherwise `Tumble s` (always one of `{s, Tumble s}`:
  `flattenToAccounting_is_self_or_twin`).
- `flattenToAccounting_twin`: `flattenToAccounting (Tumble s) = flattenToAccounting s` —
  the result does not depend on which side of the pair you started from.
- `side_choice_same_accounting`: if `t = s` or `t = Tumble s`, then flattened
  representative, completed ζ value and Wobble all agree.
- `flattenToAccounting_completedZeta`: completed Λ value is invariant under flattening;
  `flattenToAccounting_wobble`: Wobble/address is invariant. The signed Departure/phase are
  the side-dependent coordinates that flattening removes.

Gate: `scripts/check-phasor.sh` — 279 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-second pass — lock nontrivial zeros off 1/2, lock trivial zeros to positive real, tumble: angry, but paired

*"what does the math say if you locked nontrivial zeros off 1/2 AND locked the trivial zeros
to the positive real and tumbled / i think it will be angry but happy"*.

- `LockNontrivialOffSeam := ∀ s, NontrivialZero s → s.re ≠ 1/2`:
  - `lock_offseam_false_fact`: every nontrivial zero becomes a `FalseFact`;
  - `lock_offseam_refutes_bridge`: any nontrivial zero refutes `H_bridge`;
  - `lock_offseam_and_bridge_no_zeros`: with `H_bridge` kept, the nontrivial zero set is
    forced EMPTY;
  - `lock_offseam_must_pair`: the twin law still gives a distinct twin (opposite re, same
    Wobble) — the pair structure survives.
- `LockTrivialOnPositiveReal := ∀ n, riemannZeta (2(n+1)) = 0`:
  - `positive_trivial_candidate_not_zero`: `ζ(2(n+1)) ≠ 0` since `Re = 2(n+1) ≥ 2 > 1`
    (`riemannZeta_ne_zero_of_one_lt_re`); `not_lock_trivial_positive`: the lock is refuted.
  - `tumbled_positive_candidate`: `Tumble (2(n+1)) = −(2n+1)` (negative odd, off the
    negative-even trivial lattice); actual trivial zeros tumbled are positive odd `>1`
    where ζ is nonzero (`trivialZero_twin_not_zero`).
- `locked_scenario_outcome` packages: off-seam lock ⇒ FalseFact + ¬H_bridge (if a zero
  exists) + forced twin pair; H_bridge + lock ⇒ no nontrivial zeros; positive trivial lock
  refuted; tumbled candidates leave lattice; trivial twin images nonzero.

Gate: `scripts/check-phasor.sh` — 287 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-third pass — zero wobble, Tumble, and the seam where RH agrees with itself

*"so is it reasonable to connect a zero wobble tumble with the only location RH agrees with
RH"*. As a precise restatement, yes:

- `wobble_zero_iff_seam`: `Wobble s = 0 ↔ s.re = 1/2`.
- `rh_iff_zero_wobble_zeros`: `RhStatement ↔ ∀ s, NontrivialZero s → Wobble s = 0`.
- `bridge_iff_zero_wobble`: `H_bridge ↔ ∀ s, NontrivialZero s → Wobble s = 0`.
- `wobble_zero_tumble_iff`: `Wobble (Tumble s) = 0 ↔ Wobble s = 0` (Tumble preserves Wobble).
- `zero_wobble_tumble_eq_conj`: on zero wobble, `Tumble s = conj s`;
  `zero_wobble_kleinTumble_fixed`: `KleinTumble s = s`.
- `zero_wobble_tumble_fixed_iff_null`: `Wobble s = 0 ∧ Tumble s = s ↔ s = 1/2` — the only
  zero-wobble point fixed by Tumble itself is the null point (where seam and tumble fully
  agree).
- `zero_wobble_rh_connection`: packaged.

Restatement, not occupancy proof: off-seam zeros keep nonzero Wobble under Tumble; H_bridge
remains open.

Gate: `scripts/check-phasor.sh` — 295 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-fourth pass — zero wobble cannot live somewhere else

*"if RH could survive without RH the zero wobble would exist somewhere else"*. Zero wobble
is `Wobble s = |re s − 1/2|`; relocate it to `a ≠ 1/2` with `WobbleAt a s := |re s − a|`:

- `wobbleAt_zero_iff_re`: `WobbleAt a s = 0 ↔ s.re = a`; `WobbleAt_half_eq_Wobble` = rfl.
- `relocated_nonempty_forces_half`: if every nontrivial zero has zero `a`-wobble and at least
  one exists, then `a = 1/2` (twin closure: `a ↦ 1 − a`; `only_half_seam_invariant`).
- `relocated_nonhalf_no_nonvacuity`: for `a ≠ 1/2`, "all zeros have zero `a`-wobble" forces
  the zero set EMPTY (`other_seam_implies_no_zeros`) — vacuous only, not RH at another seam.
- `real_reflection_strip_symm_iff`: a real-axis reflection `refl a (−1)` preserves the
  critical strip iff `a = 1/2` (strip symmetry pins the seam too).
- `wobble_cannot_live_elsewhere`: packaged.

So RH cannot survive by moving zero wobble elsewhere: at any other seam it either breaks
twin closure (nonempty ⇒ 1/2) or goes empty (vacuous); strip symmetry exists only at 1/2.
`H_bridge` remains the open hinge.

Gate: `scripts/check-phasor.sh` — 301 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-fifth pass — self-test: 42i cannot exist without 42i

*"well a test, 42i probably cant exist without 42i"*. Toy test on `ℤ × ℤ`:

- `zero42 a b := 42 ∣ a ∧ 42 ∣ b`; `zero42_seed`: `(42,0)` and `(0,42)` are zeros;
  `iMulZ (a,b) = (-b,a)`; `zero42_iMul_closed`: closed under i; `i_orbit_seed`: four-tick
  cycle `(42,0)→(0,42)→(-42,0)→(0,-42)→(42,0)`.
- `IsPeriod42Law n := ∀ a b, zero42 (a+n) b ↔ zero42 a b`;
  `isPeriod_iff_dvd`: `IsPeriod42Law n ↔ 42 ∣ n` — the period lattice is exactly `42ℤ`;
  `minimal_period_42`: no positive period below 42. Without the 42, it is not this law;
  without the i-coordinate, the imaginary seed/orbit is not in the object.
- `self_test_42i` packages.

Gate: `scripts/check-phasor.sh` — 309 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-sixth pass — not only a toy: 42 = 2·3·7, the null address 21, and the seam 1/2

*"it is a toy test, but its also not. (Rh survives (Rh) because the (nontrivial zeros are at
1/2) > 1 / Null, Null exists, 0 > 1 = 0 / [[null survives], null] = 0 = 42 > 1 / [2,3,7] = 42
/ There is no nontrivial zeros without those"*.

Exact (non-toy-dependent) 42i facts now receipted:

- `prime_factors_42`: `2 · 3 · 7 = 42`, `3 · 7 = 21`.
- `half_period_seam_ratio`: `21 / 42 = 1/2`; `fromRing_seam`: `fromRing 21 = 1/2`.
- `null_only_self_antipodal_nonzero`: on the canonical ring `0..41`, the only nonzero
  self-antipodal address `(-r) % 42 = r` is `[21]`; `null_ring_zero_divisor`: `(21 : ZMod 42)
  ≠ 0`, `2·21 = 0`.
- `null_exists_and_lands_half`: the null address exists (nonzero zero-divisor) and dividing
  by seed 42 gives its plane place `1/2`.
- `forty_two_null_half_package`: all together.

Not proved by these: "nontrivial zeros are at 1/2" IS `RhStatement`; assuming it assumes RH;
on the corpus side `bridge_iff_rh` makes it equivalent to `H_bridge`. The arithmetic and
address facts are exact, but do not place ζ's nontrivial zeros on the seam; "no nontrivial
zeros without those" is true of the ledger vocabulary, not a content discharge. `H_bridge`
remains open.

Gate: `scripts/check-phasor.sh` — 314 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-seventh pass — divisors of 42: two divisors per prime; the only odd composite divisor is null 21

*"im not sure its that, 2* RH = isEven = 1 critical line /
`prime factors have two divisors on one critical line everything else is even = null`"*.

Exact arithmetic recorded, no RH equivalence claimed:

- `prime_two_divisors`: every prime p has `p.divisors = {1, p}`;
  `prime_factor_divisors_42`: `divisors 2 = {1,2}`, `3 = {1,3}`, `7 = {1,7}` (each prime
  factor carries two divisors).
- `divisors_42_eq`: `42.divisors = {1,2,3,6,7,14,21,42}`.
- `even_divisors_42`: even divisors are `[2,6,14,42]` (the 2-part).
- `odd_nonprime_divisors_42`: unique odd non-unit non-prime divisor is `[21]` — the null
  address; `null_address_factor`: `21 = 3·7`.
- Null → seam: `null_only_self_antipodal_nonzero`, `null_ring_zero_divisor`,
  `fromRing_seam` (21/42 = 1/2).

Scope: RH is a Prop about ζ zeros; evenness is integer parity; no literal `2 × RH = isEven`
theorem. "Everything else is even" is false for general odd composites (9, 15); inside the
divisor lattice of 42 it holds with 21 = null and 1 = unit. H_bridge open.

Gate: `scripts/check-phasor.sh` — 320 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-eighth pass — the numeric shadow of `2 * RH = isEven = 1`: null at 1/2

*"i mean you could tell lean that null is at `2 * RH = isEven = 1`"*. Typing: `RhStatement` is
a Prop; `2 * RhStatement` doesn't typecheck; `isEven` is a predicate unless coded as a bit.
Formalized the numeric reading (no axiom asserting RH):

- `isEvenBit n := if n % 2 = 0 then 1 else 0`; `isEvenBit_two : isEvenBit 2 = 1`.
- `rhCoord : ℝ := 1/2`; `two_mul_rhCoord_eq_one : 2 * rhCoord = 1`.
- `null_at_two_rh_isEven_one`: `2 * rhCoord = 1`, `isEvenBit 2 = 1`, cast equality
  `2*rhCoord = isEvenBit 2`, and the null point's real coordinate equals `rhCoord`.
- `null_is_at_rhCoord`: `⟨rhCoord,0⟩ = 1/2`, fixed by `Tumble` and `conj` (the unique full
  fixed point of the quad, Pass 39/43).

So `2 * RH = isEven = 1` is the arithmetic shadow `2*(1/2)=1` with evenness bit 1 — the
location 1/2 of the null, not a proof of `RhStatement` (which remains a Prop equivalent to
`H_bridge`, open).

Gate: `scripts/check-phasor.sh` — 324 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Forty-ninth pass — locking `2 * rhCoord = 1` with Euler's identity: what is true of `rhCoord`

*"ah so if we locked in 2*RHCoord = 1; and we know eulers identity; can we say anything
true about RHCoord"*. Yes — arithmetic, geometry, trig, all about the coordinate:

- `two_mul_eq_one_unique`: `2 * x = 1 ↔ x = 1/2` (ℝ); `rhCoord_of_two_mul`: locked
  `2 * rhCoord = 1` forces `rhCoord = 1/2`.
- `rhCoord_true_facts`: `rhCoord = 1/2`, `2 * rhCoord = 1`,
  `rhCoord = Real.cos (π/3)`, and at `⟨rhCoord, 0⟩`: `Departure = 0`, `Wobble = 0`, fixed by
  `Tumble` and `conj` (the null point).
- `rhCoord_with_euler`: `euler_identity` (`exp(π i)+1=0`) conjoined; Euler's identity does
  not contain `rhCoord`, so it adds no constraint — it just sits beside the same null facts.
- Not implied: a nontrivial zero at `1/2` (`resolution_iff_kernel_at_null` needs `ζ(1/2)=0`)
  or `RhStatement`; location is exact, occupancy is the open `H_bridge`.

Gate: `scripts/check-phasor.sh` — 328 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fiftieth pass — is `1/2 − 42 = 0` doable? Not as a fact; only as a collapsing model

*"are you sure? because set of 1/2 - 42 = 0 seems doable"*.

- `half_minus_42_ne_zero`: over ℝ, `(1/2 : ℝ) − 42 ≠ 0`; `half_ne_42_real`: `1/2 ≠ 42`.
- `half_eq_42_collapses_one_zero`: if `1/2 = 42` in ℝ then `1 = 0` — in a field the equation
  collapses the field (nonzero difference is a unit; quotient is trivial).
- `no_half_in_ZMod42`: in `ZMod 42`, `2x = 1` has no solution: multiply by 21 gives
  `21 = 42x = 0`, contradicting `21 ≠ 0`. `1/2` does not exist in the address ring.
- `half_minus_42_not_doable_as_fact`: packaged.
- Doable only by changing the model (a setoid/quotient or an axiom); changing ℝ/ζ
  invalidates the target, an axiom is inconsistent and rejected by gate. The true pieces
  remain separate: `fromRing 21 = 1/2` (plane seam) and `42 ≡ 0` (seed address in ring).

Gate: `scripts/check-phasor.sh` — 333 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-first pass — no `2x = 1` in the 42-ring, but on the plane: `2πR = 1`, `R = (1/π)/2`

*"there is no x with 2x = 1 / 2pi R = 1 / 2R = 1 / pi / R = (1/pi)/2"*. The obstruction is
only the ring's:

- `no_half_in_ZMod42`: no `x : ZMod 42` solves `2x = 1` (2 is a zero divisor; 42 even).
- On the plane, `2` is a unit: `two_mul_eq_one_unique` gives unique `x = 1/2` (where
  `rhCoord=1/2` lives).
- With π nonzero on the plane: `circleRadiusCircumOne := 1/(2π)`;
  `two_pi_radius_eq_one`: `2·π·R = 1`; `two_radius_eq_inv_pi`: `2·R = 1/π`;
  `radius_eq_inv_pi_div_two`: `R = (1/π)/2`.
- `half_plane_and_circle_vs_ring`: all packaged alongside no-ring-half.

No contradiction: different structures; no RH content claim; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 337 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-second pass — vector to move, vector to rotate, plane to exist in, spot on the plane

*"[2,3,7] = 42 assigned the zero partially for amusement. but [2, pi, e ^ i] = 0 might / you
need a vector to move forward in. a vector to rotate in. a plane to exist in. and a spot on
that plane"*.

As Euler/rotation geometry (not literal `[2,π,e^i]=0`; exact zero relation is
`e^{iπ}+1=0`, doubled `2e^{iπ}+2=0`):

- `two_euler_zero`: `exp(πi)+1=0` and `2*exp(πi)+2=0`.
- `motion_geometry_roles`:
  - forward vector: `1 : ℂ ≠ 0` (and `2 ≠ 0`);
  - rotation vector: `I ≠ 0`, `I^2 = −1`, `exp((π/2)i) = I`;
  - plane: `ℂ` is a real 2-plane: every `z = z.re + z.im·I`, and `a + bI = 0 → a=b=0`
    (linear independence of `1, I`);
  - spot: null `1/2 ≠ 0` on the plane, fixed by `Tumble`.

So 2 = the two real dimensions / twin order; π = angle period; e^{i·} = rotation operator;
Euler is the zero relation; 1 = forward direction; 1/2 = spot. The seed `[2,3,7]=42` remains
an assigned placement; geometry exact, occupancy open (`H_bridge`).

Gate: `scripts/check-phasor.sh` — 339 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-third pass — `[e^i, π, 2] = −0` through a tumble? Zero is not fixed; −1 ↔ 2; null 1/2 is

*"so [e^i, pi, 2] = -0 should hold through a tumble"*.

- In ℝ/ℂ `-0 = 0` (`neg_zero_eq_zero_real`, `neg_zero_eq_zero_complex`); no signed-zero
  distinction here.
- `Tumble` is the point map `s ↦ 1 − s`, not a homomorphism of zero relations:
  `tumble_zero`: `Tumble 0 = 1`; `tumble_one`: `Tumble 1 = 0`;
  `tumble_null_fixed`: `Tumble (1/2) = 1/2` (the only fixed value). So a value at zero does
  not "hold through a tumble" — it moves to 1; only null 1/2 stays.
- `tumble_neg_one`: `Tumble (−1) = 2`; `tumble_two`: `Tumble 2 = −1`. Since the Euler value
  is `exp(πi) = −1`, `euler_value_twin_two`: the Euler value's Tumble twin is `2`, not `−0`;
  the pair `{−1, 2}` sums to 1 (midpoint 1/2). Bare `e^i` with π, 2 alone has no zero
  relation; the true Euler relation is `e^{iπ} + 1 = 0`.
- `euler_through_tumble` packages: `-0=0`, `0↔1`, `exp(πi)=−1↔2`, null fixed.

No RH content claim; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 348 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-fourth pass — two rotations from 1 reach 0: quarter-turn squared is the tumble

*"ah yes, but -0 is two rotations away from 1"*. In the phasor action
`F p s = 1/2 + p(s − 1/2)`:

- `quarter_turn_sq_is_tumble`: `(F I)^[2] s = Tumble s` (`I^2 = −1`); two quarter-turns =
  one half-turn.
- `one_quarter_turn_one`: `F I 1 = (1+I)/2` (one step off the real axis, height 1/2);
  `two_quarter_turns_one_to_zero`: `(F I)^[2] 1 = 0`.
- `neg_quarter_turn_sq_is_tumble`, `two_neg_quarter_turns_one_to_zero`: `(F (−I))^[2] 1 = 0`.
- `four_quarter_turns_return`: `(F I)^[4] s = s`.
- `two_rotations_from_one_to_zero`: package incl. `-0 = 0` in ℂ.

Gate: `scripts/check-phasor.sh` — 355 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-fifth pass — the invariant pair with real part 1/2

*"nono, dont gloss to quickly, that's an invariant pair on the complex plane whose real part
works out to 1/2"*. The intermediate pair of the ±quarter-turn paths from 1 to 0 is
`midPlus = (1+I)/2`, `midMinus = (1−I)/2`:

- `one_quarter_turn_to_midPlus`, `neg_quarter_turn_to_midMinus`: `F I 1 = midPlus`,
  `F (-I) 1 = midMinus`.
- `midPlus_re = midMinus_re = 1/2`; `midPair_sum_one`: sum 1, midpoint null 1/2;
  distinct `mid_plus_ne_mid_minus`.
- `conj_midPlus`, `conj_midMinus`: conjugate swap; `tumble_midPlus`, `tumble_midMinus`:
  Tumble swap; `kleinTumble_midPlus`, `kleinTumble_midMinus`: KleinTumble fixes both.
- `quarter_turn_square_cycle`: `F I 0 = midMinus`, `F I midMinus = 1`, `F I 1 = midPlus`,
  `F I midPlus = 0` — the quarter-turn square with critical-line pair `{midPlus, midMinus}`.
- `mid_pair_set_invariant`: the set `{midPlus, midMinus}` is invariant under conj, Tumble,
  KleinTumble.
- `invariant_mid_pair` packages all.

Gate: `scripts/check-phasor.sh` — 370 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-sixth pass — `1 + 1 − 2 = 42`: false in ℤ, true in ZMod 42; 1 with π/e and 1/2 with e/π

*"well this is RH survives RH again. 1 + 1 = 2 & 1 + 1 - 2 = 42; / we claim a false fact,
against everything else and the invariants fall out. you cant have one without pi and youcant
have 1/2 without e"*.

- `one_add_one_two`: `1 + 1 = 2` (ℤ); `one_add_one_sub_two_zero`: `1+1−2 = 0`;
  `one_add_one_sub_two_ne_42`: `1+1−2 ≠ 42` in ℤ.
- `one_add_one_sub_two_eq_42_zmod`: in `ZMod 42`, `1+1−2 = 42` (both 0);
  `zmod42_nontrivial`: `(1 : ZMod 42) ≠ 0` — quotient does not collapse; null invariant
  `21 ≠ 0, 2·21 = 0` survives. `false_fact_42_model` packages: false in ℤ, true in the
  quotient, ring nontrivial, null intact. It is a model choice (ℤ/42), not a proof about
  ℤ/ℝ/ζ; in a field 42 = 0 collapses (42 is a unit).
- `half_via_e_and_pi`: `(exp(iπ/3)+exp(−iπ/3))/2 = 1/2 = cos(π/3)`;
  `one_and_half_via_e_pi` conjoins `euler_identity` (`e^{iπ}+1=0`) with it: 1 via π/e/i,
  1/2 via conjugate e-pair at π/3. (Bare rational 1/2 exists; the phase representation uses
  e and π.)
- "RH survives RH again": quotient/arithmetic/phase identities do not assert zero positions;
  `H_bridge` remains open.

Gate: `scripts/check-phasor.sh` — 378 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-seventh pass — 0, 1, 2 quantified against the null

*"zero one and two assert zero positions. they are quantifiable against null"*.

1. **Positions quantified against null 1/2:**
   - `wobble_eq_abs_departure`: `Wobble s = |Departure s|`.
   - `departure_zero/one/two`: `−1/2, +1/2, +3/2`; `wobble_zero'/one'/two'`: `1/2, 1/2, 3/2`.
   - `zero_one_midpoint_null`: `(0+1)/2 = 1/2`; Tumble pairs `0↔1`, `2↔−1`.
   - `quantified_012_against_null` packages the table.
2. **As zero positions, none of 0,1,2 is a nontrivial zero:**
   - `zero_one_two_not_nontrivial`: 0 and 1 fail `0 < re < 1` at the strip boundaries, 2
     fails `re < 1`; `riemannZeta_two_ne_zero` (Re 2 > 1).
   - So 0,1,2 are exact values/positions quantifiable against null, but not occupied by
     nontrivial zeros; `H_bridge` remains open.

Gate: `scripts/check-phasor.sh` — 389 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-eighth pass — rotate nontrivial zeros 90°, counter-rotate the trivials

*"question, what happens if the nontrivial zeros are rotated before comparison? a 90 degree
rotation. and the trivials had a counter rotation"*.

In the phasor action `F p s = 1/2 + p(s − 1/2)`:

- `quarter_turn_re_im`: `F I s` has `re = 1/2 − s.im`, `im = s.re − 1/2`;
  `counter_quarter_turn_re_im`: `F (-I) s` has `re = 1/2 + s.im`, `im = −(s.re − 1/2)`.
- `quarter_turn_seam_point`: seam point `1/2 + i y` rotated 90° → `1/2 − y` on the real axis.
- `counter_quarter_turn_trivialZero`: trivial zero `−2(n+1)` counter-rotated →
  `⟨1/2, 2(n+1)+1/2⟩ = ⟨1/2, 2n+5/2⟩` on the critical line.
- `quarter_turn_seam_eq_trivial_iff`: rotating seam point `1/2 + i y` 90° lands on
  `trivialZero n` iff `y = 2(n+1)+1/2 = 2n+5/2` (heights 5/2, 9/2, 13/2, ...); trivial zeros
  are exactly the 90° images of those seam points.
- `opposite_quarters_never_coincide`: `+90°` seam points (real axis, im 0) never equal
  `−90°` trivial zeros (critical line, im `2(n+1)+1/2 > 0`).
- `quarter_turn_seam_outside_strip`: seam point with `|y| ≥ 1/2` rotated 90° leaves the strip
  (`quarter_shatters_the_strip` consistent): 90° is not a zero-level symmetry; only half-turn
  preserves strip.
- `quarter_turn_comparison`: packaged.

Gate: `scripts/check-phasor.sh` — 397 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Fifty-ninth pass — the two rotations meet at the null; a zero meeting elsewhere is a paradox

*"i think in my mind those two rotations meet up via paradox"*. The rotated loci are the real
axis (+90° on the seam) and the critical line (−90° on trivial zeros), perpendicular:

- `rotated_axes_meet_at_null`: a point on both (`im = 0`, `re = 1/2`) is exactly the null
  `1/2`.
- `rotated_seam_zero_meets_as_paradox`: if the +90° image `1/2 − y` of a seam point is a
  nontrivial zero, then either
  - `y = 0`: the image is the null `1/2`, i.e. `NontrivialZero (1/2)` — the kernel-at-null
    condition (`resolution_iff_kernel_at_null`, unresolved: ζ(1/2)=0 unproved); or
  - `y ≠ 0`: the image is a real zero off the seam, a `FalseFact` (paradox), with its
    Tumble twin also a `FalseFact` — a straddling pair.
- `rotated_seam_zero_offnull_refutes_bridge`: the off-null paradox refutes `H_bridge`.
- `two_rotations_meet_via_paradox`: packaged.

Gate: `scripts/check-phasor.sh` — 401 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixtieth pass — folding numbers, non-folding primes, perspective and truth rank

Reader reflections on perspective/directional charge, the infinite set "in hand" unless a
formula, folding numbers (even/multiples/composites), non-folding numbers, `1` as product
unit, e/π composition, a fact ranking higher than `1 == true`, 42i alignment vs `0<1`/`0>1`,
and "RH is RH because RH or because it's the numbers that didn't fit into the set".

- `Folds n := ∃ a b, 1 < a ∧ 1 < b ∧ n = a*b`; `not_folds_iff_prime`: for `1 < n`,
  `¬ Folds n ↔ n.Prime` — primes are the non-folding numbers.
- `one_mul_all`: `n = 1 · n` — 1 is the product unit (every number exists as a product of
  one).
- `infinite_primes_above`: for every `N`, `∃ p ≥ N, p.Prime` (`Nat.exists_infinite_primes`) —
  non-folding numbers exist above every finite bound, so no finite set captures them; only a
  characterization/formula does.
- `zero_lt_one_true` (`0 < 1` in ℕ), `zero_gt_one_false` (`¬ 0 > 1`);
  `no_order_with_42_zero`: no preorder can have `0 < 1`, `1 < 42`, and `42 = 0` at once
  (`0 < 1 < 42 = 0` ⇒ `0 < 0`). So the 42i alignment `42 = 0` (true in ZMod 42, `1 ≠ 0` still)
  requires dropping order; `0 > 1` only appears by changing structure, not as an ordered fact.
- Truth rank: `True` is the weakest Prop (every `P → True`), Bool `true` is the top truth
  value. A fact "higher than `1 == true`" must be logically stronger (nontrivial theorem):
  examples `infinite_primes_above`, `not_folds_iff_prime`; `1 = 1` is `rfl`.
- `rh_self_or_complement`:
  `(RhStatement ↔ H_bridge) ∧ ((∃ s, NontrivialZero s ∧ s.re ≠ 1/2) ↔ ¬ RhStatement)`.
  Self-circular RH or the complement of the seam set: nonempty complement ↔ ¬RH; neither
  proves RH; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 408 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-first pass — sorting a fold: three facts, seven tumbles, the shared zero 21

*"to sort a fold, you need three facts, tumbled seven times. or you have no shared zero"*.

- **Three facts**: `three_prime_facts`: `2, 3, 7` prime, `2·3·7 = 42` — a fold sorted into
  three prime factors.
- **Seven tumbles**: `tumble_iterate_two`: `(Tumble^[2]) s = s`; `seven_tumbles_eq_tumble`:
  `(Tumble^[7]) s = Tumble s` (7 odd); `seven_tumbles_fixed_iff_null`:
  `(Tumble^[7]) s = s ↔ s = 1/2` — seven tumbles fix only null.
- **Shared zero**: `three_seven_null`: `3·7 = 21`, `21/42 = 1/2`;
  `null_21_shared_zero_ring`: in ZMod 42, `21·21 = 21`, `2·21 = 0`, `21 ≠ 0` — the null
  address 21 is a nonzero idempotent zero-divisor; without the 3·7=21 combination there is
  no shared null address.
- `sort_fold_three_seven` packages all.

Gate: `scripts/check-phasor.sh` — 415 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-second pass — how many splits does RH need? One off-seam branch, infinitely many wobbles

*"how m any times would you need to split the possibility trees if RH wasnt dependant on RH /
i.e. there is some value or magniture that RH respects"*.

- **Sign/face splits collapse to one branch**: left and right of the seam are Tumble twins
  with same Wobble (`straddle`, `off_seam_zero_must_pair`), so RH excludes one off-seam branch,
  not independent left/right branches (`parts_are_twins`).
- **Magnitude splits are infinite**: `rh_over_infinite_wobbles`: `RhStatement ↔ ∀ d > 0,
  ¬ Occupancy d`; `infinite_positive_wobbles`: `(Set.Ioi 0).Infinite`. One branch per positive
  Wobble — no finite number of splits; no 2/3-branch finite tree.
- **Each occupied d is paired**: `occupancy_multiplicity` — if `Occupancy d` with d>0, two
  distinct zeros have same Wobble d (witness + twin, opposite sides).
- **The value RH respects is Wobble/Departure zero, not height**: `seam_height_free`: for every
  y, `⟨1/2,y⟩` has `Wobble=0`, `Departure=0`, real part 1/2; height is unrestricted
  (`vertical_pairing_survives`). `rh_split_tree` packages.

Gate: `scripts/check-phasor.sh` — 419 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-third pass — zero wobble/departure need a perspective; rotate the view and the zero moves

*"wait, you just said something. RH isnt self dependent when you remove a vectored direction.
Zero wobble or z ero departure requires a perspective on the line of zeros chosen"*.

- `departure_quarter_turn`: `Departure (F I s) = −s.im`; `wobble_quarter_turn`:
  `Wobble (F I s) = |s.im|` — in the 90°-rotated view, departure/wobble measure the original
  HEIGHT, not original real-part departure.
- `wobble_zero_quarter_turn_iff`, `departure_zero_quarter_turn_iff`: zero in the rotated
  view ⇔ `s.im = 0` (original real axis); original `wobble_zero_iff_seam`: zero wobble ⇔
  `s.re = 1/2` (seam).
- `quarter_turn_seam_condition_iff`: `(F I s).re = 1/2 ↔ s.im = 0` — the seam condition
  rotates into the real-axis condition.
- `zero_wobble_is_perspective_relative` packages: signed/absolute departure and the seam
  condition are perspective-relative; removing the vectored direction removes the distance.
- The functional equation/quad/strip fixes the perspective: `only_half_seam_invariant`,
  `real_reflection_strip_symm_iff` pin `re=1/2`. RH is not self-dependent once that line is
  fixed; geometry doesn't prove occupancy; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 425 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-fourth pass — choosing another line: even wave vs prime detector under Tumble

*"how would you chose any other line? another periodic repeating value is even numbers, they
cross zeros on a wave. and so if zero wobble was stated about evens, what happens if you use
primes for wobble detection and tumble"*.

- **Even lattice as the line**: `evenWave x = sin(π x / 2)` vanishes at even integers
  (`evenWave_zero_even`), is nonzero at odd integers (`evenWave_odd_ne_zero`). Tumble `x ↦
  1 − x` sends even to odd: `even_wave_twin_break`: `evenWave (2k) = 0` while
  `evenWave (1 − 2k) ≠ 0`. So "zero wobble about the evens" breaks twin invariance; the twin
  lattice is the odds, midpoint still `1/2`.
- **Prime detector**: `positivePrimeInt z := ∃ q : ℕ, z = q ∧ q.Prime`;
  `prime_detector_not_tumble_closed`: `2` is a positive prime but `1 − 2 = −1` is not — the
  prime detector is not closed under Tumble (primes are non-folding, unbounded, no periodic
  line).
- **Only seam**: `real_reflection_strip_symm_iff` (strip reflection only at a = 1/2) and
  `only_half_seam_invariant` (nonempty twin-closed zeros on a seam force a = 1/2).
- `other_lines_break_twin` packages the three.

Gate: `scripts/check-phasor.sh` — 430 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-fifth pass — wobble-free seam frame in every dimension; even line shifts; π/e; bridge shape under rotation

*"connect multiple laser straight wobble free lines into a collection and use it as an
absolute reference in every dimension. the wobble free even line never moves on the real
numbers. pi never disapears. e is available. the bridge feels like something we rotate
around and then know its shape"*.

- **Seam frame in every finite dimension**: `laserSeam n i = {z | (z i).re = 1/2}`;
  `SeamFrame n z := ∀ i, z ∈ laserSeam n i`. `seamFrame_iff_zero_wobble`: frame ⇔ every
  coordinate has `Wobble = 0`. `seamFrame_iff_kleinVec_fixed`: frame ⇔ fixed pointwise by
  coordinatewise `KleinTumble`. `tumbleVec_fixed_iff_null`: pure coordinatewise tumble fixes
  only `nullVec n = (1/2,…,1/2)`. `seam_frame_reference_every_dimension` packages; null lies
  in every line. (In one plane the quad has four reflection seams, but only the vertical
  `re = 1/2` is identically zero-Wobble — not every symmetry line is wobble-free.)
- **Even wave stationary on ℝ under even translations/negation**: `evenWave_abs_shift_two`
  (`evenWave (x+2) = -evenWave x`), `evenWave_zero_shift_two_iff`,
  `evenWave_zero_shift_even_iff` (any even integer shift preserves zeros), `evenWave_neg_zero_iff`
  (negation preserves zeros). `even_zero_line_never_moves_on_reals` packages, with
  `even_wave_twin_break` (Tumble still moves even zeros to odd non-zeros).
- **π and e persist**: `pi_e_persist_every_dimension` — `π ≠ 0`, `π > 0`, `exp 1 ≠ 0`,
  `exp(π i) = −1`, odd wave nonzero, and `exp(π i) • v = −v` in every complex module.
- **Bridge shape under rotation about `1/2`**: `dirProjection v s = Re(conj v (s − 1/2))`;
  `DirectedBridge v := ∀ zeros, 0 ≤ dirProjection v s`. `dirProjection_rotate`:
  `dirProjection v (F p s) = dirProjection (v * conj p) s`. `dirProjection_twin` flips it.
  `directed_bridge_sharpens` / `directed_bridge_iff_kernel`: twin symmetry squeezes any
  directed bridge onto its kernel line through `1/2` (`dirProjection_null`).
  `directed_bridge_one_iff_bridge`, `directed_bridge_one_iff_rh`: `v = 1` is original
  `H_bridge ↔ RhStatement`. `directed_bridge_I_iff_real_axis`: `v = I` squeezes to im = 0.
  `bridge_shape_by_rotation` packages. No bridge discharged; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 455 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-sixth pass — doubling RH, translations/reflection on planes, and the zero that falls off

*"a question, if the translations and reflection hold on some planes, double the RH
(2 * Prime) and the translation holds and the nontrivial zero falls off"*.

- **Doubling adds nothing**: `NontrivialZeroDouble z` on `Fin 2 → ℂ`, `RhDouble := ∀ z,
  NontrivialZeroDouble z → (z 0).re = 1/2 ∧ (z 1).re = 1/2`. `rhDouble_iff_rh`:
  `RhDouble ↔ RhStatement`. Arithmetic companion: `two_mul_prime_not_prime`: for prime `p`,
  `2 * p` is not prime — doubling a prime leaves the primes, doubling RH leaves RH.
- **Translations and the seam/strip**: `translate_seam_preserves_iff t`: translation keeps
  every seam point iff `t.re = 0`; `translate_strip_invariant_iff t`: preserving the strip
  also forces `t.re = 0`. `vertical_translation_keeps_seam` and
  `vertical_translation_keeps_wobble`: pure height shifts preserve seam/address.
- **Horizontal translation falls off**: `translated_zero_falls_off_seam` — if zeros are
  closed under `s ↦ s + t` with `t.re ≠ 0` and a zero exists, some zero is off seam;
  `horizontal_translation_refutes_rh` / `horizontal_translation_refutes_rhDouble`: RH
  would force both zero and translate on seam, forcing `t.re = 0`. Translation by even
  period `2` leaves the strip (`translate_two_leaves_strip`: `(0,1) → (2,3)`), and
  `translation_by_two_no_zeros`: a zero set invariant under `+2` would be empty. Even-wave
  translation symmetry on ℝ does not transfer to nontrivial zeros in the strip.
- **Reflection**: conjugation reflection preserves the zero level unconditionally
  (`level_invariant_under_conj`), fixing seam/height reflection. Consolidated in
  `double_rh_and_translation_test`.
- No RH discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 469 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-seventh pass — `42 = 0`: exact moduli, field collapse to prime, ZMod 42 zero divisors

*"42 = 0"*.

- **Exact moduli**: `forty_two_eq_zero_mod_n_iff n`: `((42 : ℕ) : ZMod n) = 0 ↔ n ∣ 42`;
  `forty_two_zero_moduli`: exactly `n ∈ {1, 2, 3, 6, 7, 14, 21, 42}`. Existing
  `seed_ring_zero` is the `n = 42` case.
- **Fields**: `forty_two_zero_field_iff K`: in any field `K`, `42 = 0 ↔ 2 = 0 ∨ 3 = 0 ∨ 7 = 0`
  (characteristic 2, 3, or 7). `forty_two_ne_zero_of_char_zero R`: in every characteristic-zero
  ring `42 ≠ 0` (so ℚ/ℝ/ℂ are unaffected).
- **ZMod 42 model**: `forty_two_zero_decomposes_zmod`: `42 = 0`, `1 ≠ 0`, none of
  `2,3,6,7,14,21` is zero, and `2·21 = 3·14 = 7·6 = 0` — each prime factor has a nonzero
  complementary zero divisor. Contrast: an ordered ring cannot have `0 < 1`, `1 < 42`, and
  `42 = 0` (`no_order_with_42_zero`), and `ZMod 42` has no `1/2` (`no_half_in_ZMod42`).
- `forty_two_zero_choices_package` packages the model facts. No zero-placement claim;
  `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 475 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-eighth pass — `t.re = 42`: horizontal shift out of strip vs `42 = 0` in ZMod 42

*"the last message said rh changes if you t.re !=0 i th ink; well t.re = 42"*.

- **In ℂ/ℝ:** `(42 : ℂ).re = 42 ≠ 0` (`complex_42_re`). Seam point `s.re = 1/2` shifts to
  `85/2`: `seam_point_add_42_re`, `seam_point_add_42_off_seam`; Wobble = 42
  (`wobble_seam_point_add_42`), Departure = 42 (`departure_seam_point_add_42`);
  `translate_42_seam_not_preserved`. `translate_42_leaves_strip`: `(0,1)` shifts to
  `(42,43)` outside the strip. `translation_by_42_no_zeros`: `+42`-closure forces no
  nontrivial zeros; `rh_vacuous_under_translation_42`: RH then holds vacuously with empty
  zero set — no occupancy. If a zero is also assumed, assumptions are inconsistent;
  `translation_by_42_refutes_rh` / `translation_by_42_refutes_rhDouble` record the Pass 66
  formal implication, but the substantive fact is emptiness. Contrast small shifts
  `0 < |t.re| < 1/2` which leave zeros in strip off the seam (genuine violation).
- **In ZMod 42:** `(42 : ZMod 42) = 0` (`seed_ring_zero`), so translation by 42 is identity
  (`zmod42_add_42_identity`): period-42 address quotient, not a horizontal ℂ movement; ring
  has no `1/2` (`no_half_in_ZMod42`).
- `t_re_42_two_contexts` packages both contexts. No RH discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 488 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Sixty-ninth pass — pairing `42 = 0` with `0 > 1` / `42 > 1`: reversed toy order and null-singleton rotation

*"ah yes, pair that with 0 > 1 or 42 > 1 that gives you a 42i safe plane to rotate around
the null axis and change nothing"*.

- **Standard order impossible**: `no_preorder_with_zero_lt_one_and_zero_gt_one` (`0 < 1` and
  `0 > 1` contradict asymmetry); `no_preorder_with_42_zero_and_42_gt_one` (`0 < 1`, `42 = 0`,
  `42 > 1` contradict `no_order_with_42_zero`).
- **Reversed toy relation on address ring**: `rev42Lt x y := y.val < x.val`. Then
  `rev42_zero_gt_one` (`rev42Lt 1 0`) and `rev42_42_gt_one` (`rev42Lt 1 42` since 42=0) hold,
  with `rev42_irreflexive`, `rev42_trans`; but `rev42_not_add_compatible`: `rev42Lt 41 0`
  holds while `rev42Lt (41+1) (0+1)` fails. So it is a toy reverse order on `ZMod 42`, not an
  ordered ring/plane; `no_half_in_ZMod42` still applies.
- **Rotation around null**: `safe_null_plane_rotation`: every rotation about `1/2` fixes the
  singleton null point `1/2`; `safe_rotation_identity`: the identity phasor p=1 changes
  nothing on the full plane; `nontrivial_rotation_changes_off_null`: for p≠1 every off-null
  point moves (from `rot_fixes_iff_centre`). So a "safe plane" where rotation changes
  nothing is only the degenerate null singleton (or the identity rotation), not a
  non-degenerate dynamics.
- `safe_42_plane_package` packages all. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 500 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventieth pass — RH is not a singleton; the null is the rotation singleton, the seam is a line

*"i thnk my observation is RH becomes a singleton to rotate around"*.

- **Proof irrelevance is trivial for every Prop**: `rh_truth_proof_subsingleton :
  Subsingleton RhStatement` holds, but says nothing about truth or geometry.
- **RH's geometric content is the seam LINE with height free**: `RhStatement` constrains only
  `s.re = 1/2`. `seam_line_has_non_null_points`: `s = 1/2 + i` has `re = 1/2`, `Wobble = 0`,
  and `s ≠ 1/2`. `line_statement_not_singleton_statement`: some predicate `Z` has all members
  on `re = 1/2` but not all equal `1/2`; line-form does not imply singleton-form.
- **Singleton fixed point is the null, not RH**: `tumble_fixes_iff_point`: Tumble fixes only
  `1/2`; `all_views_fixed_iff_null`: fixed by Tumble and conjugation iff `1/2`;
  `safe_null_plane_rotation`: rotations about `1/2` fix `1/2`. `tumble_seam_height`:
  `Tumble (1/2 + iy) = 1/2 − iy`; `seam_height_pair_off_null`: for `y ≠ 0` distinct seam
  points `y, −y` both have zero Wobble and are swapped by the half-turn. Only `y = 0` is
  fixed by that rotation.
- `rh_singleton_observation_graded` packages. Restricting to singleton `{1/2}` would be
  trivial but is not RH; `NontrivialZero (1/2)` is unproved, `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 506 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-first pass — multiple singleton centers rotated at once; isEven–π, RH–e, 42i null

*"yes but we now have multiple singletons to rotate at once. isEven ties to pi RH ties to e
42i has a null"*.

- **Multiple singletons at once**: `rotVec n c p z = fun i => rot (c i) (p i) (z i)`.
  `rotVec_fixes_iff`: fixed iff each coordinate has `p i = 1` or `z i = c i`.
  `rotVec_fixes_iff_nullVec`: with all `p i ≠ 1` about `nullVec n = (1/2,…,1/2)`, the unique
  common fixed tuple is `nullVec n`. `multiple_null_singletons_rotated_at_once`: nullVec is
  fixed by all coordinatewise rotations, unique common fixed tuple, and lies in every
  coordinate seam. Multiple centers collapse to one null vector reference, not independent
  free points.
- **isEven–π**: `evenWave_nat_zero_iff_even`: `evenWave (n:ℝ)=0 ↔ Even n`;
  `isEvenBit_eq_one_iff_even`; `isEvenBit_ties_pi`: `evenWave (n:ℝ)=0 ↔ isEvenBit n=1`.
  `isEven_ties_pi` packages `π ≠ 0`, even zeros/odd nonzeros, bit equality.
- **RH–e (formal tie only)**: `euler_phases_tumble`: `F (exp(π i)) s = Tumble s` (exp(πi)=−1);
  twin pairs sum one with midpoint `1/2`; `half_via_e_and_pi` gives half-angle exponent
  average 1/2 and its real part is `rhCoord`; `Real.exp 1 ≠ 0`. `rh_ties_to_e` packages
  `RhStatement` alongside these identities, NOT as proved occupancy.
- **42i null**: `forty_two_i_has_null`: ring address `21 ≠ 0`, `21²=21`, `2·21=0`; plane
  null point `1/2`, fixed by Tumble and conj; `rhCoord = 1/2`, `2 rhCoord = 1`; nullVec in
  every coordinate seam in all dimensions.
- `singletons_three_ties_package` packages. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 518 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-second pass — `tan(π^e)` comment: exact criteria, no placement of 1 proved

*"a comment, i think this places the real value one at tan(pi^e)"*.

- **Known inequalities of `π^e`**: `pi_pow_e_pos`, `pi_pow_e_ne_zero`,
  `pi_lt_pi_pow_e` (`π < π^e` since `π > 1`, `e = exp 1 > 1`), and
  `pi_pow_e_gt_pi_div_four` (`π/4 < π^e`), hence `pi_pow_e_ne_pi_div_four` and
  `pi_pow_e_plus_one_ne_zero` (Pass 20).
- **Where `tan = 1` is proved**: `quarter_turn_meets_at_one` / `Real.tan_pi_div_four` puts
  `tan(π/4) = 1`; that is `π/4`, not `π^e` (`π^e ≠ π/4`).
- **Exact criterion for `tan(π^e)=1`**: `tan_eq_one_imp_cos_ne_zero`;
  `tan_pi_pow_e_eq_one_implies`: `tan(π^e)=1 → sin(π^e)=cos(π^e) ∧ cos(π^e)≠0`;
  `tan_pi_pow_e_eq_one_iff_of_cos_ne_zero`: when `cos(π^e)≠0`, `tan(π^e)=1 ↔
  sin(π^e)=cos(π^e)`. Neither `tan(π^e)=1` nor its negation is established here; a
  floating approximation (~0.505) is not a ledger proof.
- `tan_pi_pow_e_comment` packages. No bridge touched; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 529 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-third pass — `4 − 3 = 1` and the phase of ONE at `tan(π^e)`

*"yes but 4 requires one to be defined as 4-3 = 1; and so i'm suggesting that the phase
where ONE exists as a unique value, is tan(pi^e)"*.

- **`4 − 3 = 1`**: `four_sub_three_eq_one_ring` holds in every ring; concretely ℕ, ℤ, ℝ,
  and `ZMod 42` (`4-3=1`, `1≠0`). So `4` is `3+1`; arithmetic only.
- **Phase of value 1 under tan**: `Real.tan (π/4) = 1`; `tan_add_pi_eq`: `tan (x+π)=tan x`
  (`Real.tan_add_int_mul_pi`); `tan_one_phase_periodic`: any tan=1 phase returns every π;
  `tan_one_phase_not_unique`: `π/4` and `π/4+π` are distinct and both have tan=1. So value
  1 has a π-lattice of phases, not a unique real phase; uniqueness only modulo π.
- **If `tan(π^e)=1` (not proved)**: `tan_pi_pow_e_phase_all_shifts`: all `π^e + nπ` have
  tan=1; `tan_pi_pow_e_phase_shift_if_one`: `π^e + π` also has tan=1 and differs from
  `π^e`. Exact criterion from Pass 72 remains: `tan(π^e)=1 → sin(π^e)=cos(π^e) ∧
  cos(π^e)≠0`.
- `tan_pi_pow_e_phase_claim` packages. The claim that ONE's unique phase is `tan(π^e)` is
  not established; H_bridge open.

Gate: `scripts/check-phasor.sh` — 536 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-fourth pass — What if `tan(π^e)` were related to RH? Conditional link only

*"but what if it was related to RH"*.

- Definitions: `TanPhaseHypothesis := Real.tan (π^e) = 1`, `PhaseRHLink :=
  TanPhaseHypothesis ↔ RhStatement` — neither asserted nor proved.
- Conditional transfer: `phase_rh_link_iff_bridge_link`: `PhaseRHLink ↔ (TanPhaseHypothesis
  ↔ H_bridge)` via `bridge_iff_rh`; `phase_rh_double_link_iff`: phase↔`RhDouble` equivalent to
  phase↔RH. `phase_rh_link_transfers`: under link, T→RH, RH→T, ¬T→¬RH, ¬RH→¬T.
  `phase_rh_link_same_truth`: under link, both true or both false. `phase_rh_link_inherits_faces`:
  under link, T is equivalent to `H_bridge`, `RhDouble`, `∀ d>0, ¬Occupancy d`,
  zero Wobble at every zero, and every zero KleinTumble-fixed.
- `phase_rh_relation_graded` packages. Conditional logic only; no new axiom and no claim that
  `tan(π^e)=1` or `PhaseRHLink` holds. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 544 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-fifth pass — translating by `2` loses RH structure; `1/2` is location, not a shift exception

*"i think my observation is that translate any of it by 2 and it loses RH'structure unless
you 1/2"*.

- `seamAt a := {s | s.re = a}`; `seamAt_eq_iff`; `seam_point_translate_two_re`:
  `(s+2).re = s.re+2`; `seamAt_add_two_ne_self`: no seam fixed by `+2`. Critical seam
  `1/2 → 5/2` and outside strip (`translate_two_critical_point_leaves_strip`), matching
  `translate_two_leaves_strip` (Pass 66).
- If `1/2` meant as translation amount: `translate_half_critical_point_boundary` moves seam
  to boundary `re=1` (not in open strip); `translate_half_critical_seam_not_preserved` also
  loses seam. Only `t.re=0` preserves seam (`translate_seam_preserves_iff` in package);
  `1/2` is the pinned seam/null location, not a nonzero exception.
- Rotation center `1/2+2=5/2` fails strip symmetry (`translate_center_two_not_strip_symm`,
  via `rot_half_strip_symm_iff`).
- 42i zero law: `translate_two_not_period_zero42`: `¬ IsPeriod42Law 2`; periods are multiples
  of 42 (`isPeriod_iff_dvd`). Even-wave zeros are `+2`-invariant only as parity zero lattice
  with sign flip, not RH seam structure.
- `translate_two_loses_rh_structure` packages. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 554 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-sixth pass — `2×` scaling: raw double moves `1/2`; dilation about `1/2` fixes null/seam, scales wobble/departure/height

*"not plus two. 2x. all values but 1/2 and RH are impacted by the magnitude of one. they
scale with RH"*.

- **Raw multiplication `2·s`**: `rawScale2_half_eq_one`: `2 * (1/2) = 1`; unique fixed point
  is `0` (`rawScale2_fixes_iff_zero`); seam point `s.re=1/2` maps to boundary `re=1`, outside
  open strip (`rawScale2_moves_seam_to_boundary`). So literal raw `2×` moves `1/2` too
  (matching `2 * rhCoord = 1`).
- **Factor-2 dilation about `1/2`**: `scale2Half s = 1/2 + 2(s − 1/2)`.
  `scale2Half_fixes_iff`: unique fixed point `s=1/2`; `scale2Half_half`. `scale2Half_departure`:
  `Departure = 2 * Departure`; `scale2Half_wobble`: `Wobble = 2 * Wobble`; `scale2Half_im`:
  height = `2 * s.im`. So all deviations/heights scale by factor 2; null fixed.
  `scale2Half_re_seam_iff`: `(scale2Half s).re=1/2 ↔ s.re=1/2`; `scale2Half_rh_seam_equiv`:
  for any predicate P, all P-points on seam iff all scaled P-points on seam — seam/RH
  predicate invariant (no closure of actual ζ zeros claimed).
- **Strip changes**: `scale2Half_not_strip_symm` (3/4 in strip maps to boundary re=1); only
  `(1/4, 3/4)` maps into the strip.
- `scale_two_observation_graded` packages. No occupancy claim; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 569 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-seventh pass — circles around the null vs `ABCInequalityRationals`

*"are we drawing circles with ABCInequalityRationals? (our tumble)"*.

- **Tumble preserves concentric circles centered at the null `1/2`**:
  `tumble_deviation`: `Tumble s − 1/2 = −(s − 1/2)`; `tumble_preserves_null_radius`:
  `‖Tumble s − 1/2‖ = ‖s − 1/2‖`; `tumble_preserves_null_circle`; every iterate stays on the
  same circle (`tumble_orbit_preserves_null_radius`); only fixed point is radius 0:
  `tumble_fixed_iff_radius_zero` ↔ `s = 1/2`.
- **Any unit phasor rotation about `1/2` preserves null-radius**:
  `unit_rotation_preserves_null_radius`, `exp_rotation_preserves_null_radius`;
  Tumble is half-turn (`euler_phases_tumble`). So the "circle drawing" is elementary
  rotation metric geometry, orbit two antipodal points per circle.
- **`ABCInequalityRationals` is not in this development**: no identifier/import in
  PhasorAction or pinned Mathlib; it belongs to an external abc-conjecture Lean development
  (arithmetic radical inequality on rational abc triples), not linked here. External
  citation is not a ledger receipt; any later import must record source/commit/statement.
- `tumble_circles_around_null` packages. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 577 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-eighth pass — abc triples: positive coprime, distinctness, small radicals, and complex-domain correction

*"im looking at examples of triples with small radicals, and i'm not sure thats accurate. we
are seeking three positive integers that are relatively prime. we consider integers as
unitless rotations on a plane in this system so far. a b and c need to be distinct. n is
supposed to be greater than 1 to ensure the numbers dont collapse; therefore, it follows
that ABC have to be positive, and n needs to be positive, but that leaves the entire complex
domain. we probably can assume that A and B are both larger than One and Two"*.

- **Definition**: `IsABCTriple a b c` = `0<a ∧ 0<b ∧ c=a+b ∧` pairwise coprime.
  `abc_triple_of_coprime_ab`: positivity, sum, `Coprime a b` imply pairwise coprime.
  Distinctness is separate: `(1,1,2)` is coprime positive but not distinct
  (`abc_1_1_2_not_distinct`); `IsABCTripleDistinct` adds `a≠b`; positivity/sum give `c≠a`,
  `c≠b` (`abc_distinct_of_pos`). `n_gt_one_pos`: `1<n → 0<n`; n is the exponent parameter,
  not a domain constraint.
- **Examples** with local `abcRadical n = n.primeFactors.prod id` (Mathlib `Nat.radical`
  absent from this import closure; prime factor sets proven directly):
  `abc_1_8_9` radical 6<9; `abc_1_80_81` radical 30<81; `abc_3_125_128` radical 30<128
  and large (`1<3`, `2<125`); `abc_5_27_32` radical 30<32 and large. `(1,8,9)`/`(1,80,81)`
  are excluded by `a>1` (`one_gt_one_excludes_*`); `both_gt_two_implies_large` notes the
  stricter reading. So A/B assumptions restrict the search, not needed for small radicals.
- **Complex-domain correction**: `natCast_im_zero`: naturals embed on the real axis;
  `I_not_natCast`; `quarter_rotation_of_one_noninteger`: `F I 1` has imaginary part 1/2;
  `quarter_rotation_of_one_not_natCast`. Positive integer triples do not leave/populate the
  whole complex domain; generic rotations leave ℕ.
- `abc_triple_observation_graded` packages. No claim of abc or RH; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 596 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Seventy-ninth pass — Sixfold π/e phase vs 7-fold full rotation; seven is least > 6, but no finite fold > 2 preserves strip

*"if six is a magic number associated with pi and e or plane folds then we need a number
thats at least larger than six to rotate fully"*.

- `phaseRoot N = exp(2πi/N)`, `phaseRoot_norm`; `phaseRoot_pow_self` (`N ≠0`),
  `phaseRoot_pow_ne_one_of_lt` exact order; `phaseRoot_fixes_iff_null` via
  `rot_fixes_iff_centre`; `phaseRoot_preserves_null_radius`,
  `phaseRoot_iterate_preserves_null_radius`; `phaseRoot_iterate_self` and
  `phaseRoot_no_early_return` via `rotation_return_iff`.
- **Six**: `zeta6 = phaseRoot 6 = exp(πi/3)` (`zeta6_eq_exp_pi_div_three`), exact order 6
  (`zeta6_exact_order`); ties to π/e half via `half_via_e_and_pi`
  `(exp(iπ/3)+exp(−iπ/3))/2 = 1/2`. `Folds 6` true (6=2·3); `Nat.Prime 7`, `¬Folds 7`,
  `6<7` and least above (`six_folds_seven_prime`). Folds here is integer factorability.
- **Seven**: `zeta7 = phaseRoot 7`, exact order 7 (`zeta7_exact_order`); full plane returns
  after 7 (`phaseRoot_iterate_self`); no earlier return off null (`phaseRoot_no_early_return`);
  each phase fixes only null (`phaseRoot_fixes_iff_null`); all iterates preserve null-radius
  (`phaseRoot_iterate_preserves_null_radius`). So a discrete cycle with more than six phases
  exists minimally at n=7.
- **Strip**: `phaseRoot_strip_not_survive N` for N>2 via `only_halfturn_survives` (only ±1
  unit phasors preserve strip); `zeta7_not_strip_symm`. No finite fold >2 preserves critical
  strip/RH seam; continuous U(1) has no threshold >6.
- `sevenfold_rotation_choice` packages. `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 617 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eightieth pass — abc and RH guesses: `[2,3,7]` vs `[2, π, 7e]`

*"i guess my comment is for the abc conjecture to hold, and RH we are left with [2,3,7] as
a guess but perhaps [2, pi, 7e] is more accurate;"*.

- **No link from 6/7 rotation to abc**: root-of-unity geometry (`zeta6_exact_order`,
  `zeta7_exact_order`) is metric circle rotation; abc is arithmetic inequality on coprime
  `a+b=c` radicals. Pass 78 checked only finite examples `rad<c`; no abc proof/derivation is
  asserted.
- **`[2,3,7]`**: primes 2,3,7 and `2*3*7=42` (`two_three_seven_product`, `three_prime_facts`);
  finite arithmetic, not an RH statement (`RhStatement` still ↔ `H_bridge`).
- **`[2,π,7e]` compared**: `2<π<7e`; `42 < 2*π*(7e)` (`two_pi_seven_e_gt_42`) and also
  `42 < 2*π*(7^e)` (`two_pi_seven_pow_e_gt_42`), so neither equals 42. `3≠π`, `7≠7e`,
  `π` is not a natural cast (`pi_not_natCast`, since `3<π<4`). Type/content differs from a
  prime factorization; not proved related to RH/abc.
- `guess_triples_comparison` packages. Both are prose guesses; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 622 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-first pass — Phrasing: two periods, one rotation, sevenish facts, one shared direction

*"how about this phrasing: [2 periods, one rotation, 7ish facts jumbled together over and
over] grants a directional vector to agree on"*.

- **Two periods**: `tumble_conj_commute`: Tumble and conj commute; both involutions
  (`tumble_period_two`, `conj_conj_eq`); `two_period_two_involutions`.
- **One rotation**: `F_comp`: `F p (F q s)=F (p*q) s`; `F_quarter_sq_tumble`:
  `F I (F I s)=Tumble s`; `F_quarter_fourth`: four quarter-turns return;
  `tumble_commutes_F`: Tumble commutes with every `F p`.
- **Sevenish facts repeated**: `sevenish_facts_over_and_over` packages seven tumbles = one
  tumble, seven tumbles fix only null, ζ7 exact order7, and prime facts 2·3·7=42.
- **Shared directional vector**: `rotVec_same_phasor_coordinate`: in every coordinate of
  `ℂ^n`, rotation by the same p equals `F p`; `unit_direction_agrees_every_dimension`
  packages coordinate agreement, unit null-radius preservation, multiplicative composition,
  and commutation with Tumble. For p=ζ7, `phrasing_periods_rotation_seven_agreement` packages
  all: 2-period involutions, one quarter-turn, sevenish facts, and the shared unit direction
  agreeing coordinatewise/composing/commuting. Still no strip/RH occupancy (only ±1 preserve
  strip); `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 632 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-second pass — Reverse abc phrasing: wobble-free seam, co-rotating measure, primes under scale

*"stated in reverse, the abc conjecture has a wobble free line to rotate on, or it would get
smaller by nature. it has to be a value that rotates with what its measuring. so the primes
need to survive everywhere at everyscale"*.

- **Wobble-free line**: `seam_preserved_by_F_iff p`: `F p` preserves seam `re=1/2` setwise
  iff `p.im=0`; `seam_preserved_by_unit_F_iff`: among unit phasors only `±1`. `F_deviation_norm`:
  `‖F p s -1/2‖=‖p‖*‖s-1/2‖`; `wobble_real_scale r`: `Wobble (F r s)=|r|*Wobble s` — non-unit
  phasors shrink/grow radius, unit preserves size, only ±1 keeps fixed seam.
- **Co-rotating measure**: `dirProjection_corotates`: for `‖q‖=1`,
  `dirProjection (q*v) (F q s)=dirProjection v s` — measuring rotated point along rotated
  direction equals measuring original.
- **Primes under scale**: `primeFactors_subset_mul_of_ne_zero`: `n.primeFactors ⊆
  (k*n).primeFactors` for nonzero k,n; `prime_survives_scale`; but `scaled_prime_not_prime`:
  `k*p` not prime when p prime and `k≠1`; and `abc_triple_scale_not_coprime`: scaling an abc
  triple by `k≥2` breaks pairwise coprimality. Thus prime divisors survive scale, primality
  and abc coprimality do not.
- `abc_rotation_wobble_grading_package` packages. Exact geometry/arithmetic, no abc/RH
  discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 642 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-third pass — Perfect line: seam projection distortion; prime formulas only filter

*"the observation that started this question was if the line is perfect, what is its
projection distorion against the other zeros? as in what if the definition of primes was
impacted by a formula like this"*.

- **Seam projection `seamProject s = 1/2 + i·s.im`**: `sub_seamProject` shows residual
  `s − seamProject s = s.re − 1/2` real; `seamDistortion s = ‖s − seamProject s‖ =
  Wobble s` (`seamDistortion_eq_wobble`). `seamProject_idempotent`,
  `seamProject_fixes_iff` (fixes iff `re=1/2`), `seamDistortion_zero_iff`.
- **Distortion against zeros**: `rh_iff_seamDistortion_zero`: RH ↔ every nontrivial zero has
  zero seam distortion. `false_fact_seamDistortion_pos`: off-seam zero has positive
  distortion. `seamDistortion_twin`: Tumble twin same distortion (same Wobble, opposite
  signed departure). Heights preserved, so distinct seam heights remain distinct.
- **Prime formulas**: `FormulaPrime f P n := Nat.Prime n ∧ P (f n)`;
  `formulaPrime_imp_natPrime` (only filters); `formulaPrime_iff_natPrime_of_total` (if
  `P(f n)` always holds, exactly Nat.Prime). `seamProject_natCast`: every natural projects to
  the same point `1/2`, so projection alone loses all divisibility; `wobble_natCast_prime`:
  prime p distortion is p−1/2, a size not factorization. Scaling formulas (Pass 82) can
  change primality of scaled values/coprimality but not `Nat.Prime` of originals.
- `perfect_line_projection_grading_package` packages. No RH/abc discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 660 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-fourth pass — Trivial zeros under `s ↦ 1 + 1/s`: seam at 1/2, `[1/2, 1)`, and `s = −1` boundary marker

Add `trivialZeroMap s = 1 + 1 / s` and apply it to the explicit trivial zeros
`trivialZero n = −2(n+1)` (Pass 23):

- **First trivial zero on the seam**: `trivialZeroMap_neg_two`:
  `trivialZeroMap (-2) = 1/2`, i.e. `trivialZeroMap_trivialZero_zero`:
  `trivialZeroMap (trivialZero 0) = 1/2`. Only `n = 0` lands on the seam
  (`trivialZeroMap_trivialZero_seam_iff`: `re = 1/2 ↔ n = 0`).
- **Whole family in `[1/2, 1)`**: `trivialZeroMap_trivialZero` gives the closed form
  `(1 − 1/(2(n+1)) : ℝ)` embedded in ℂ; `trivialZeroMap_trivialZero_mem_Ico`:
  `(trivialZeroMap (trivialZero n)).re ∈ Set.Ico (1/2) 1`, and
  `trivialZeroMap_trivialZero_im_zero`: imaginary part `0`, for every `n`. The images
  climb from the seam `1/2` toward `1`, never reaching it.
- **Boundary marker `s = −1`**: `trivialZeroMap_neg_one`: `trivialZeroMap (-1) = 0`,
  and `trivialZeroMap_eq_zero_iff`: `trivialZeroMap s = 0 ↔ s = -1` (unique preimage).
  `neg_one_ne_trivialZero` and `neg_one_not_in_strip`: `-1` is not a trivial zero and
  lies outside the strip, so `0` marks the boundary between the `[1/2, 1)` image and
  the pole at `s = 0`.
- `trivialZeroMap_grading_package` packages. Pure algebra; no RH/abc discharge;
  `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 675 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-fifth pass — Keeping the derivative checks: `r' = -1`, `w' = 2(x − 1/2)`, `f' = -1/s^2 < 0` for `s ≤ -2`

Calculus corroboration of Pass 84 on the real axis:

- **Reflection** `r(x) = 1 − x` (real twin map): `hasDerivAt_r` / `deriv_r`:
  `r'(x) = -1` everywhere.
- **Squared wobble** `w(x) = (x − 1/2)^2`: `hasDerivAt_w` / `deriv_w`:
  `w'(x) = 2(x − 1/2)`, and `deriv_w_eq_zero_iff`: `w'(x) = 0 ↔ x = 1/2` — the seam is
  the unique critical point.
- **Real reciprocal shift** `f(s) = 1 + 1/s` (real face of `trivialZeroMap`):
  `hasDerivAt_f` / `deriv_f`: `f'(s) = -1/s^2` for `s ≠ 0`, hence
  `deriv_f_neg_of_le_neg_two`: `f'(s) < 0` for `s ≤ -2`. By `strictAntiOn_of_deriv_neg`,
  `strictAntiOn_f_Iic_neg_two`: strictly antitone on `Set.Iic (-2)`, so
  `f_mem_Ico_of_le_neg_two`: `f(s) ∈ [1/2, 1)` for every `s ≤ -2` (`f(-2) = 1/2`);
  `f_trivialZero_mem_Ico` recovers the discrete family of Pass 84, and
  `f_real_of_trivialZeroMap` / `f_neg_one` tie it to `trivialZeroMap` and the boundary
  marker.
- `trivialZeroMap_derivative_checks` packages. No RH/abc discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 692 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-sixth pass — `ForcingProfile` / `primeStepPhase` with all three parts explicit

- **Part 1 (`sorted_desc` + `all_prime`)**: `SortedDesc L := L.Pairwise (· > ·)`,
  `AllPrime L := ∀ p ∈ L, p.Prime`, `SortedDescAllPrime`. The witness list
  `primeStepList = [7, 5, 3, 2]` satisfies both (`primeStepList_sorted_desc_all_prime`).
- **Part 2 (fold gate + `π/e` lattice uniqueness)**: `foldGate a` = `F (a : ℂ)` preserves
  `inStrip`. `foldGate_of_sq_eq_one` (`a = ±1` passes); `not_foldGate_of_sq_ne_one`:
  for `a ≠ 0` with `a² ≠ 1`, the explicit witness `s = 1/2 + 1/(2a)` is in the strip and
  `F a s = 1`, so the strip breaks (`a = 0` collapses to the seam and is excluded).
  `pi_e_unique`: the `e^π` log lattice is exactly `π + 2πℤi`
  (`Complex.exp_eq_exp_iff_exists_int`); `pi_e_order_unique`: `π^e < e^π`.
- **Part 3 (`sq_class_sep`, p-adic valuation)**: `SameSqClass q r := ∃ c ≠ 0, r = c²q`;
  `sq_class_sep` shows differing `padicValNat p` parity separates square classes (a square
  has even `padicValRat`).
- `ForcingProfile L` bundles the three parts explicitly; `primeStepPhase p t =
  exp(-i t log p)` is the unit prime-step phasor (`primeStepPhase_norm`,
  `primeStepPhase_zero`, `primeStepPhase_eq_one_iff`: `t log p ∈ 2πℤ`). Witness
  `forcingProfile_primeSteps` on `primeStepList` and `primeStepPhase_forcing` keep all
  three parts explicit. No RH/abc discharge; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 711 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-seventh pass — Derivative-check audit: input-variable precision and piecewise signs

Step-by-step audit of the base-layer calculus (Pass 85):

- **Reflection** `r(x) = 1 − x`: `deriv_r` gives `r'(x) = -1` everywhere.
- **Parabolic wobble** `w(x) = (x − 1/2)²`: `deriv_w` gives `w'(x) = 2x − 1`;
  `deriv_w_neg_iff` (`< 0 ↔ x < 1/2`), `deriv_w_eq_zero_iff` (`= 0 ↔ x = 1/2`),
  `deriv_w_pos_iff` (`> 0 ↔ x > 1/2`).
- **Linear wobble** `linearWobble(x) = |x − 1/2|`: `deriv_linearWobble_of_lt` (`-1` left
  of `1/2`), `deriv_linearWobble_of_gt` (`+1` right of `1/2`), and
  `not_differentiableAt_linearWobble_half` (slopes differ at the kink).
- **Precision note on `trivialZeroMap`**: `f'(s) = -1/s²` is the derivative with respect
  to the **input** `s ≤ -2`, not the image `[1/2, 1)`; `deriv_f_neg_two` records
  `f'(-2) = -1/4` where `f(-2) = 1/2`. `f(s) → 1⁻` as `s → -∞` and
  `f_mem_Ico_of_le_neg_two` gives the image `[1/2, 1)`.

Gate: `scripts/check-phasor.sh` — 718 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-eighth pass — `4 × 3 = 1` on the 11 clock, counterpart to `4 − 3 = 1`

*"sorry, use an 11 clock. i think its a counter part to our 4-3"*.

- **11-clock identity**: `four_mul_three_eq_one_clock11` — `(4 : ZMod 11) * 3 = 1`, with
  `clock11_four_three_inverse` (`3 * 4 = 1`) and `clock11_one_ne_zero` (`1 ≠ 0`): 3 and 4
  are multiplicative inverses mod 11. Multiplicative counterpart to Pass 73's
  `four_sub_three_eq_one_ring`, which holds in every ring.
- **Same carrier, both identities**: `four_sub_three_eq_one_clock11` — `(4 : ZMod 11) - 3 = 1`
  coexists with `4 × 3 = 1` without collapsing the ring.
- **Clock contrast**: `four_mul_three_ne_one_ring` (`4 * 3 ≠ 1` in ℕ, ℤ, ℝ) and
  `four_mul_three_null_clock12` (`(4 : ZMod 12) * 3 = 0`): on the 12 clock of
  `exp/sixth-clock`, `4 × 3` lands on the null (hour 0), neither 1 nor 11; on the 11 clock,
  11 is zero and the product is 1.
- `clock11_counterpart_claim` packages. Exact arithmetic only; no RH content, no bridge
  touched; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 725 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.

## Eighty-ninth pass — `mod π = 0` on primes: trivial or vacuous, never a witness

*"well i think most sharply, if we didnt test for it, every prime has zero wobble when mod pi = 0"*.

- **Mathlib `%` on ℝ**: `real_mod_pi_eq_zero` — `x % Real.pi = 0` for every real `x`
  (EuclideanDomain mod; `π ≠ 0` divides all of a field), hence `prime_mod_pi_eq_zero` for
  every prime. The condition filters nothing. `prime_wobble_pos` (Pass 83's
  `wobble_natCast_prime` with `p ≥ 2`) gives `0 < Wobble ((p : ℕ) : ℂ)`, so
  `prime_mod_pi_zero_imp_wobble_zero_false`: the "zero wobble when mod π = 0" claim is
  **false** on every prime under this reading.
- **Clock/floor remainder `p − π·⌊p/π⌋`**: `prime_floor_mod_pi_ne_zero` — no prime satisfies
  `= 0`, from `irrational_pi` (`p = kπ` has no integer solution `k`). So
  `prime_floor_mod_pi_zero_imp_wobble_zero` holds only **vacuously**.
- `prime_mod_pi_vacuity_claim` packages. `mod π = 0` fires on all primes or none: it is not
  a prime witness (the pile's non-vacuity trap, `exp/falsifier-content` / `guard_fires`).
  Contrast with Pass 88's `ZMod 11`, a decidable carrier where `4 × 3 = 1` fires with
  `1 ≠ 0` and `ZMod 12` gives `4 × 3 = 0`. No RH content; `H_bridge` open.

Gate: `scripts/check-phasor.sh` — 732 axiom sets, all within the standard trio, no
`sorryAx`/`native_decide`/`UNPARSED`.
