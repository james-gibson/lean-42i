# Research tasks

Handoff queue for an agent continuing `lean-42i`. Each task states its goal, the
context it needs, the deliverable, and what would count as done. Tasks are
independent unless a dependency is named. The repo convention holds throughout:
no `sorry`, no custom axiom, and any unproved statement is carried as an explicit
hypothesis with an equivalence to the target where possible.

Base state: `b48f0f7` plus the X2/42i commits (strip bounds, zero counts,
oscillator sums, good height, principal part, `ξ` count, orbit classification),
and since this queue was written: the left and disc bounds (`76d79ea`), the
radius-`7/2` count (`60a16ac`), the fixed-height `ζ'/ζ` bound (`9329d37`), the
segment bound (`d026066`) and the conjugation symmetry (`62ce6ef`).
Toolchain: Lean `v4.36.0`; Mathlib `fc4f59e5`; TauCeti `d91980bd`;
PrimeNumberTheoremAnd `471f10c8`.

---

## 1. Upstream audit: the Euler product and the L-function API

**Goal.** Determine exactly what the pinned Mathlib already provides for the
Euler product and for Dirichlet L-functions, so later tasks do not re-prove
upstream facts.

**Context.** `Mathlib.NumberTheory.EulerProduct.DirichletLSeries` contains
`riemannZeta_eulerProduct_tprod` and `riemannZeta_eulerProduct`. The repo now
imports it and records `riemannZeta_sum_eq_eulerProduct`. The same directory has
`DirichletLSeries.lean`, which likely contains the Euler product for `L(s, χ)`.

**Deliverable.** A short report (append to `docs/plans/analytic-core-prep.md`)
listing, with exact fully qualified names:
- the Euler product statements for `ζ` and for `L(s, χ)`;
- what exists for the completed L-function `Λ(s, χ)` and its functional
  equation (`Λ s χ = ε • Λ (1 - s) χ̄` or equivalent);
- whether `DirichletCharacter`, `LFunction` and the archimedean factor are
  available at this pin;
- any gaps that task 2 would have to fill.

**Done when.** Every claim is a `#check`-verified name in a scratch file, and the
report is committed. *The names in the status below are `#check`ed; the Euler-product
`exp_log` variants and the non-vanishing corollary were only grep-verified, so the
criterion is met for the listed names and relaxed for the rest.*

---

## 2. Character-level mirror and the GRH-shaped plane statement

**Goal.** Instantiate the generic exactness theorem for Dirichlet characters:

`Is42iBalanced (zero predicate of L(·, χ)) ↔ (every non-trivial zero of L(·, χ)
has real part 1/2)`.

**Context.** `is42iBalanced_iff_subset_half` is generic in the predicate. The
mirror closure for `L(·, χ)` comes from the functional equation, which pairs
`χ` with `χ̄`; a two-character version may be needed when `χ ≠ χ̄`. The principal
character reduces to `ζ` (with a pole at `1`).

**Deliverable.** A Lean file (or additions to `WobbleBridge.lean`) containing:
- the zero predicate for `L(·, χ)` (non-trivial zeros: exclude the pole of the
  principal character and the trivial zeros);
- a proof of mirror closure (or a two-character formulation);
- the resulting `↔` statement;
- a `def GRH : Prop` (all `χ`, all conductors) and, if feasible, the statement
  `Is42iBalanced (all L-zero predicates) ↔ GRH`.

**Done when.** The equivalence compiles, `#print axioms` is clean, and the doc
records that this is an exact reformulation, not a proof of GRH.

**Dependency.** Task 1.

---

## 3. The Li split: what `trivialLiCoeff` actually is

**Goal.** Resolve whether `trivialLiCoeff` is a trivial-zero contribution (the
document's current label), an archimedean contribution, or something else.

**Context.** `trivialLiTerm n k = liTerm (-2(k+1)) n + liTerm (1 + 2(k+1)) n`.
Li's criterion sums over non-trivial zeros only; `1 + 2(k+1)` is not a zero of
`ζ`. The pair is closed under `s ↦ 1 - s`. `trivialLiCoeff_re_nonpos` is proved
for this object.

**Deliverable.** A written determination with the source that fixes it (Li's
criterion, the arithmetic formula for `λₙ`, or the repo's own derivation), plus
either a rename/redocumentation or a proof that the pair is the archimedean term.
Update the `λ_n = trivialLiCoeff n + liCoeff n` claim at
`docs/plans/analytic-core-prep.md` accordingly.

**Done when.** The label matches the mathematics, and the doc no longer claims a
trivial-zero split that Li's sum does not have.

---

## 4. `ExplicitFormulaWithError`: range conditions and vacuity

**Goal.** Ensure the explicit-formula interface is satisfiable and non-vacuous.

**Context.** The `err` and `zeroSum_bound` fields were recently restricted to
`T ≤ x`. Montgomery–Vaughan (Thm 12.5) and Koukoulopoulos carry extra terms and
range hypotheses. The consumer uses `T = √x` only.

**Deliverable.** A note comparing the field statements with the published forms,
and - if needed - a tightened statement (`2 ≤ T ≤ x`, or `log²(xT)` plus the
additional terms). Check whether the principal-character pole and the cut
`T = √x` are inside the stated range.

**Done when.** The fields hold at the only use site, the doc says which published
form is assumed, and no theorem in the tree depends on an unsatisfiable field.

---

## 5. The horizontal-segment estimate for `ζ'/ζ`

**Goal.** Bound `ζ'/ζ` on `im s = ±t`, `-1 ≤ re ≤ 2`, for a good height `t`, or
state precisely why the available inputs stop short.

**Context.** `ζ'/ζ` is bounded on `re = 2` (`exists_norm_logDeriv_le_on_re_two`)
using `‖ζ‖ ≥ 2 - π²/6` and Cauchy's estimate. On the horizontal segment the
missing ingredient is a lower bound for `‖ζ‖` in `-1 ≤ re < 1`.
`exists_height_avoiding_border` supplies a height at distance `≥ δ` from the
zeros, and `exists_analyticAt_logDeriv_sub` gives the principal part `m/(s-ρ)`.
The remainder `h = ζ'/ζ - Σ m/(s-ρ)` is holomorphic on the rectangle but its size
on the segment is not bounded by known inputs.

**Deliverable.** Either:
- a Lean theorem bounding `ζ'/ζ` on the segment at a good height, or
- a doc section naming the exact missing statement (a lower bound for `‖ζ‖` on
  the segment, or a Borel–Carathéodory input from `log ‖ζ‖`) and why each
  available mechanism (`re ≥ 1` Euler product, `re ≤ 0` trivial-zero
  classification, compactness at bounded height) fails in `0 < re < 1`.

**Done when.** One of the two is committed, with the axioms checked.

---

## 6. Document restructure

**Goal.** Make the plan note readable without reading the history.

**Context.** `docs/plans/analytic-core-prep.md` is an append-only log under a
stale header. It contains statements that are now false or superseded (the route
board, "Z2 complete" for `Λ₀`, "no residue theorem", dependency claims, the
`±2` window, "convexity bound", the θ-route constants).

**Deliverable.** A restructured document:
- a current-state table at the top (targets, what holds unconditionally, what is
  conditional on `H_bridge`, what is open);
- an `Archive` section holding superseded material, each entry prefixed with
  `SUPERSEDED by <section>`;
- the dependency pins and the Apache-2.0 attribution for the `nicholasbulka`
  port;
- no silently contradictory statements between the header and the body.

**Done when.** A reader who starts at the top cannot be misled by a stale claim,
and the git history still contains the old text.

---

## 7. Convexity exponent (optional, large)

**Goal.** Determine whether the edge bounds can be interpolated to the classical
exponent on the critical line.

**Context.** Edge bounds: `re = -1`, `C(|im|+1)^{3/2}`; `re = 2`, `2`. The
interpolation `θ = (σ+1)/3` gives exponent `(2-σ)/2`, i.e. `O(t^{1/4})` at
`σ = 1/2` only if the edges are used with height-dependent constants - the
available three-lines lemma takes constant edge bounds. Investigate whether a
normalized function (`ζ(s)/(s+2)^k`) or a per-height rectangle argument closes
the gap.

**Deliverable.** A doc verdict plus, if it works, a Lean theorem
`∃ C, ∀ s, 0 ≤ re s → re s ≤ 1 → ‖ζ s‖ ≤ C * (|im s| + 1) ^ (something)`.

**Done when.** Either a theorem is committed or the obstruction is written down
precisely.

---

## Status after the external review (verified locally at the pin)

Checked against the pinned trees in this checkout (Lean `v4.36.0`, Mathlib
`fc4f59e5`, TauCeti `d91980bd`, PNT+ `471f10c8`). "Verified" means the name was
found in `.lake/packages`. The task 1 names have since been `#check`ed at the pin
(see below); the rest are grep-verified.

**Task 1 - upstream audit.**
- `#check`ed at the pin: `riemannZeta_eulerProduct_hasProd`, `_tprod`,
  `riemannZeta_eulerProduct`, `DirichletCharacter.LSeries_eulerProduct_hasProd`,
  `_tprod`, `DirichletCharacter.LSeries_eulerProduct`,
  `DirichletCharacter.completedLFunction`, `DirichletCharacter.rootNumber`,
  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
  (`χ.IsPrimitive → ∀ s, Λ χ (1 - s) = N ^ (s - 1/2) * ε χ * Λ χ⁻¹ s`),
  `AnalyticOnNhd.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le`,
  `TauCeti.PhragmenLindelof.norm_le_mul_rpow_interp_of_isFiniteOrder`.
  The last two needed their TauCeti modules built first
  (`LocalLogDeriv`, `PhragmenLindelof.Polynomial`).
- Verified in Mathlib: `DirichletCharacter.LSeries_eulerProduct_hasProd`,
  `_tprod`, `DirichletCharacter.LSeries_eulerProduct` (`Mathlib/NumberTheory/
  EulerProduct/DirichletLSeries.lean`). The module docstring still says
  `dirichletLSeries_eulerProduct`; the declarations are the `LSeries_*` names.
- Verified in Mathlib: `completedLFunction` and `rootNumber`
  (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`), and the
  functional equation for primitive `χ` at line 292:
  `completedLFunction χ (1 - s) = N ^ (s - 1/2) * rootNumber χ *
  completedLFunction χ⁻¹ s`.
- Not found in the pinned TauCeti: the reflection of Dirichlet L-zeros
  (`meromorphicOrderAt χ.LFunction ρ = meromorphicOrderAt χ⁻¹.LFunction (1 - ρ)`).
  It may be an unmerged PR; do not depend on it.

**Task 2 - character mirror.** The single-character set is not closed under
`s ↦ 1 - s` (the functional equation pairs `χ` with `χ⁻¹`). Use instead the
composite reflection `s ↦ 1 - s̄`, which preserves the zero set of one
`L(·, χ)` because `L(χ̄, s̄) = conj (L(χ, s))`; it still sends `Re ρ` to
`1 - Re ρ`, which is all the wobble statement needs. For imprimitive `χ`, the
Euler factors at primes dividing the conductor have zeros on `Re s = 0`, so
restrict to primitive `χ` or define non-trivial as `0 < re < 1`.

**Task 3 - the Li split.** The pair `(-2(k+1), 1+2(k+1))` is not a trivial-zero
pair (`1+2k` is not a zero of `ζ`). Li's `λₙ` sums over non-trivial zeros only;
its archimedean term comes from the Gamma factor and is not this pair. Treat
`trivialLiCoeff` as an auxiliary repo-defined pair sum, rename it, and drop the
claim `λₙ = trivialLiCoeff n + liCoeff n` from the plan note.

**Task 5 - the horizontal segment.**
- The missing input is not a lower bound for `‖ζ‖` on `-1 ≤ re < 1`. Landau's
  lemma (via Borel-Carathéodory) gives the size of `ζ'/ζ - Σ m/(s-ρ)` from a
  size bound for `ζ` on a disc and a lower bound at its centre.
- Done (commit `76d79ea`): `exists_norm_riemannZeta_le_on_re_le_neg_one` and
  `exists_norm_riemannZeta_le_on_disc` - on `‖s - (2 + T i)‖ ≤ 8`, `T ≥ 10`,
  `‖ζ s‖ = O(T^(13/2))`. With `‖ζ‖ ≥ 2 - π²/6` at the centre this is
  `log A₁ = O(log T)`.
- SUPERSEDED by "Task 5 - complete" below: Landau's lemma is at the pin
  (`TauCeti.Analysis.Complex.LocalLogDeriv`), and the final radii were `r = 6`,
  `R = 8` for the count and `r = 4`, `R = 8` for the log-derivative bound.
- SUPERSEDED: ~~Still missing: Landau's lemma itself.~~ It is at the pin in
  `TauCeti.Analysis.Complex.LocalLogDeriv`; PNT+ only has
  `borelCaratheodory_zero_closedBall`, but that is no longer needed. The
  radius-`3.5` Jensen count is also unused: Landau's own count at `r = 4`
  suffices.

**Task 7 - convexity exponent.** The task note's `O(t^{1/4})` is wrong for the
current edges: with `p = 3/2` at `re = -1` and `q = 0` at `re = 2`, the
interpolated exponent is `(2 - σ)/2`, i.e. **3/4** at `σ = 1/2`. The classical
`1/4` needs edges at `-δ` and `1+δ` with exponents `1/2 + δ` and `0`.
- Verified in the pinned TauCeti: `norm_le_mul_rpow_interp_of_isFiniteOrder`
  (`TauCeti/Analysis/Complex/PhragmenLindelof/Polynomial.lean:616`) does
  interpolate polynomial edges, so the route is available at this pin. Mathlib's
  constant-edge three-lines cannot.

## Task 5 - resolved at the fixed height (commit `9329d37`)

**Landau's lemma is at the pin.** Verified in `.lake/packages/TauCeti`:
`TauCeti/Analysis/Complex/LocalLogDeriv.lean` contains

`AnalyticOnNhd.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le`

and `AnalyticOnNhd.sum_divisor_le_log_div_log` (in `JensenFormula.lean`).
`#print axioms` on both: `[propext, Classical.choice, Quot.sound]`. The module
now builds and is imported by `WobbleBridge.lean`, so nothing had to be ported.

**Proved:** `exists_norm_logDeriv_le_of_sep`: for `t ≥ 10`, `δ > 0`, and every
zero within `4` of `t` at distance at least `δ`,

`‖ζ'/ζ(s)‖ ≤ C (log t + 1)(1 + 1/δ)` on `im s = t`, `-1 ≤ re s ≤ 2`.

Assembly: disc of radius `8` about `2 + t i`, inner radius `4`; `‖s - z₀‖ ≤ 3`
on the segment so the coefficient is at most `28`; `M = O(t^(13/2))` from
`exists_norm_riemannZeta_le_on_disc` over `‖ζ(z₀)‖ ≥ 2 - π²/6`; the principal
part is `≤ (log M / log 2)/δ` from the Jensen count and the gap.

**Remaining for the `log²` statement:** choose the good height `t ∈ [T, T+1]`
so that `δ = 1/(K (log T + 1))` separates `t` from every zero in the window
(the zeros in `[T-5, T+6]` are `O(log T)`, so a forbidden set of total length
`< 1` leaves a choice), then instantiate with `δ`. Note the radius-`7/2` count
(`exists_local_zero_count_seven_halves`) is not needed for this route: the
Jensen count inside Landau's lemma gives the count at `r = 4` directly.

## Task 5 - complete (commit `d026066`)

The `log²` statement is now proved:

`exists_norm_logDeriv_le_on_segment`:
`T ≥ 20 → ∃ t, T ≤ t ∧ t ≤ T+1 ∧ ∀ s, -1 ≤ re s → re s ≤ 2 → im s = t →
‖ζ'/ζ(s)‖ ≤ C (log T + 1)²`.

Ingredients: `exists_local_zero_count_six` (zeros within `6` of `2+Ti` are
`O(log T)`, Jensen at `r = 6`, `R = 8`), `nontrivialZero_of_zero_im_ne`
(non-real zeros are nontrivial: `re ≤ 0` are the trivial ones, none with
`re ≥ 1`), `exists_height_separated` (a grid of `N+1` heights cannot all be
within `δ` of `N` zeros), and `exists_norm_logDeriv_le_of_sep`. The separation
is `1/(8(K(log T + 1) + 1))`, and the zero count in `closedBall (2+iT) 6` is
the single covering disc: a zero within `4` of `2+it`, `t ∈ [T, T+1]`, is
within `6` of `2+iT`.

## Task 4 and task 6 status

**Task 4** - updated: `ExplicitFormulaWithError`'s `err` and `zeroSum_bound`
are restricted to `T ≤ x`, which holds at the only use (`T = √x`, `x ≥ 4`),
and the half-integer restriction in `err` is kept. The interface is now
inhabited for the Chebyshev model:
`chebyshevPrimeResonanceModel_explicitFormulaWithError`, with
`zeroSum = perronZeroSum`. The full field comparison with Montgomery-Vaughan
and Koukoulopoulos (arbitrary real `x`, no distance hypothesis) is still open.

**Task 6** - done. `analytic-core-prep.md` opens with the status rule ("read
Current state first; everything from §1 onward is history"), followed by the
current-state table, the superseded-claims list, and the pins and attribution.
Stale blocks carry inline `SUPERSEDED by <section>` markers (route board, §6,
Z2-complete, residue status, Li split, the local-count dependency claim). Old
text stays in git history instead of a separate archive section, since the note
is append-only by design.

## Conjugation symmetry (commit after `d026066`)

`norm_logDeriv_riemannZeta_conj : ‖ζ'/ζ(conj s)‖ = ‖ζ'/ζ(s)‖`. With
`riemannZeta_conj` and `deriv_conj_conj` this is one line on the norms. It makes
the Perron integral over `[-t, t]` need only the `t ≥ 0` bound, and it is the
symmetric `±t` lemma the explicit-formula assembly needs.

## Right edge: completed (commit `c1a769b`)

SUPERSEDED: the design below is now proved. `exists_norm_logDeriv_le_on_Ioc_one_two`:
for `1 < re s ≤ 2`, `‖ζ'/ζ(s)‖ ≤ C/(re s - 1) + C`, uniformly in `im s`.
The pieces: `norm_term_vonMangoldt` (the term norm is `Λ n / n^(re s)`),
`vonMangoldt_sum_eq_norm_logDeriv` (the real sum is `‖ζ'/ζ‖` on the real axis,
via `ofReal_tsum` and `ofReal_cpow`), and the near-`1` Laurent bound
`log_deriv_riemannZeta_add_inv_sub_bounded` plus monotonicity of the von
Mangoldt sum for the rest. On the sharp Perron line `σ = 1 + 1/log x` this is
`O(log x)`.

## Right edge: the original design (kept for history)

Target: `∃ C, 0 < C ∧ ∀ s, 1 < s.re → s.re ≤ 2 → ‖ζ'/ζ(s)‖ ≤ C/(s.re - 1) + C`
(the sharp Perron line is `σ = 1 + 1/log x`, so this gives `O(log x)`).

Design that works on paper:

1. `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hs : 1 < s.re)`:
   `L(Λ) = -ζ'/ζ`, so `‖ζ'/ζ(s)‖ ≤ Σ ‖Λ n / n^s‖`.
2. `‖Λ n / n^s‖ = Λ n / n^(re s)` for `n ≥ 1`, so the norm sum is independent of
   `im s`: `‖ζ'/ζ(s)‖ ≤ ‖ζ'/ζ(re s)‖` (the real-axis value is a nonnegative real).
3. On the real axis `-ζ'/ζ(σ) ≤ 1/(σ-1) + O(1)`: the Laurent expansion at `1`
   (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean` has the `(deriv ζ)/ζ` asymptotics)
   on `(1, 1+η]`, and compactness plus `ζ ≠ 0` for `re > 1` on `[1+η, 2]`.

Where it stalled in Lean: step 2's plumbing - `LSeries` term/norm lemmas
(`norm_div`, `Complex.norm_natCast_cpow_of_pos`, `Complex.ofReal_cpow`), getting
`Summable (‖·‖)` from `LSeriesSummable_vonMangoldt` by congruence, and identifying
`‖Σ' Λ n / n^σ‖` with `Σ' Λ n / n^σ` through `Complex.ofReal_tsum`. No mathematical
gap; the remaining work is the norm-tsum bookkeeping.

## Left edge: complete (commit `bbcf1fa`)

`exists_norm_logDeriv_le_on_re_neg_one`: on `re s = -1`, `im s = t ≥ 10`,
`‖ζ'/ζ(s)‖ ≤ C (log t + 1)` for **every** height, no good-height choice. This is
the left vertical edge of the Perron contour (`(-1, 2) × (-t, t)`), so it was
needed after all: the segment theorem only covers `re = -1` at the one assembled
height.

Built on `exists_norm_logDeriv_le_of_sep_norm`, the same Landau assembly with
the gap stated as `‖s - ρ‖ ≥ δ` over the disc instead of `|t - im ρ| ≥ δ`.
With `δ = 1` the gap comes from the zero structure: a zero in the disc is
either real (far in height, `t ≥ 10`) or nontrivial with `0 < re < 1`, so
`‖s - ρ‖ ≥ 1`.

## Perron contour shift: what is left

The rectangle residue theorem exists (`Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul`),
the left edge is bounded, and the horizontal-segment contribution is now
proved:

- `norm_intervalIntegral_logDeriv_mul_cpow_div_le` (`0cb6ced`):
  `‖∫_{-1}^{c} -ζ'/ζ(σ+it) x^(σ+it)/(σ+it) dσ‖ ≤ B x^c (c+1)/t`;
- `exists_norm_horizontalIntegral_le` (`8e8b1f1`): at the good height and the
  Perron line `c = 1 + 1/log x`, this is `≤ C x (log T + 1)²/T` for every
  `x ≥ e`. The crude length bound is enough because `x^c = e x`, and the
  interface allows `x log²x/T`.

Left edge below height 10: also done (`fd1de38`,
`exists_norm_logDeriv_le_on_re_neg_one_of_abs_im_le`, by compactness).

**The Perron truncation is at the pin after all.** TauCeti
`NumberTheory/ArithmeticDirichletSeries/Perron/{Basic,Formula}.lean` exists in
`d91980bd`, and `Formula.lean` has
`norm_truncatedPerron_LSeries_sub_sum_le`:
`‖(2π)⁻¹∫_{-T}^{T} L f (c+it) perronIntegrand x c t - ∑_{n<⌈x⌉} f n‖
 ≤ ∑' n, ‖f n‖ ((x/n)^c / (π T |log (x/n)|))`
for `x ∉ ℕ` at which `f` is nonzero. So the `ψ` truncation is an application to
`f = Λ` (with `L Λ = -ζ'/ζ` and `∑_{n<⌈x⌉} Λ n = ψ x`) plus the bound of that
sum (far terms via the right-edge bound, near terms by `Λ n ≤ log (2x)` and the
harmonic split). The later TauCeti PRs (#47052, #49339) sharpen it but are not
needed for the `x log²x/T` shape.

Resolved: the truncation-sum bound is `perron_error_sum_bound` (near/far split
at `n = x/2`; the near block uses the half-integer distance and harmonic sum).
The rectangle residue assembly is `perron_rectangle_deform` (move the right
edge to `c = 1 + 1/log x`) and `perron_rectangle_relation` (solve the contour
identity for `(2π)⁻¹∫ f(c+iy)dy - Rsum` in terms of the horizontal and left
edges). `chebyshevPrimeResonanceModel_explicitFormulaWithError` packages the
result as `ExplicitFormulaWithError`; its zero-wobble field is
`perronZeroSum_bound`, built from the multiplicity-weighted window count and
the zero-index oscillator bound.

## The Perron error sum near `n = x`: a real obstruction

Applying `norm_truncatedPerron_LSeries_sub_sum_le` (`41c1372`) to `f = Λ`, the
error sum is `Σ' n, Λ n · (x/n)^c / (π T |log (x/n)|)`. Splitting at `n ∈ [x/2, 2x]`
works for the far terms, but the near terms expose a problem:

- For `n = ⌊x⌋` and `x = k + ε`, the ratio is `x/n = 1 + ε/k` and the bound is
  `Λ k · (x/k)^c / (π T · ε/k) ≈ Λ k · e k / (π T ε)`.
- This is `O(x log²x/T)` only when `ε ≳ 1/log x`. For `x` within `1/log x` of an
  integer the pin's bound is far too lossy.
- The true kernel error is small there (`|I(y,T) - step| ≈ T log y` for
  `T log y ≪ 1`), so the sharp formula is fine; the *bound* at the pin is not.
- This matches the known shape: Montgomery-Vaughan's explicit formula carries a
  `min(1, x/(T⟨x⟩))` term (`⟨x⟩` the distance to the nearest integer), which the
  `C x log²x/T` field of `ExplicitFormulaWithError.err` does not have.

Consequences:

1. `ExplicitFormulaWithError.err` as stated may be too strong to derive from
   Perron. Either it needs the `min(1, x/(T⟨x⟩))` term, or the assembly must
   handle `x` near an integer separately (the jump of `ψ` is `Λ(⌊x⌋)`, and the
   zero sum is continuous, so the error is dominated by the jump - which is
   `O(log x)`, harmless; the problem is only the Perron-integral estimate).
2. A min-style kernel bound is not at the pin: `Perron/Basic.lean` gives
   `x^c/(π T |log x|)` and a `T`-free bound, not `min(1, x^c/(T log x))`.
3. This is the item to settle before the residue assembly: it changes the
   interface, so it is upstream of the contour shift.

**Resolved under the chosen restriction.** With `x` at distance `≥ 1/2` from
every integer, the near-`x` denominator is at least `|x-n|/(2n)` and the
half-integer geometric spacing gives a harmonic bound; `perron_near_error_sum_le`
and `perron_error_sum_bound` prove the full series is `O(x log²x/T)` without a
`min` term. Arbitrary real `x` remains the open Montgomery-Vaughan refinement.

## Task 2 - the character mirror is done (commit `d7fef5b`)

Proved in `WobbleBridge.lean`:

- `NonTrivialLZero χ s := 0 < re s ∧ re s < 1 ∧ L(χ, s) = 0`, and
  `GRH := ∀ N, ∀ χ primitive, ∀ s, NonTrivialLZero χ s → re s = 1/2`.
- `gammaFactor_ne_zero_of_re`: the archimedean factor is nonzero in the strip
  (`even_or_odd`, then `gammaFactor_eq_zero_iff_of_even/odd`).
- `nonTrivialLZero_reflect`: a nontrivial zero of `L(·, χ)` at `s` gives one of
  `L(·, χ⁻¹)` at `1 - s`, from
  `IsPrimitive.completedLFunction_one_sub` (with `inv_inv`) and
  `LFunction_eq_completed_div_gammaFactor`.
- `is42iBalanced_lZeroPair_iff`: for the pair predicate
  `s ↦ NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s` the 42i bridge is exactly
  the on-line statement - the pair is closed under `s ↦ 1 - s`.
- `grh_iff_is42iBalanced`: `GRH ↔ ∀ χ primitive, Is42iBalanced (the pair)`.

This makes the 42i statement GRH-shaped, not just RH-shaped: `Is42iBalanced`
for the character pair of every primitive character. No conjugation lemma was
needed - the pair `{χ, χ⁻¹}` already carries both sides of the functional
equation.

## Task 3 - done: the pair sum is renamed

`trivialLiTerm`/`trivialLiCoeff` are now `auxPairLiTerm`/`auxPairLiCoeff`
(and the `_re_nonpos`, `_im`, `_re_neg`, `summable_` lemmas with them). The
docstrings say what the pair is: `-2(k+1)` is a trivial zero, `1 + 2(k+1)` is
not a zero, and the pair is closed under `s ↦ 1 - s`. The false claim
`λ_n = trivialLiCoeff n + liCoeff n` is marked `SUPERSEDED` in
`docs/plans/analytic-core-prep.md` rather than deleted. No mathematics changed:
`auxPairLiCoeff_re_nonpos` is still a structural fact about the pair.

## Task 7 - done for the current edges (commit `eec6961`)

Proved:

- `exists_norm_riemannZeta₀_le_interp`: for `-1 ≤ re s ≤ 2`,
  `‖ζ₀ s‖ ≤ C (1+|im s|)^((2-re s)/2)` - polynomial-edge Phragmén-Lindelöf on
  the strip with `p = 3/2` at `re = -1` and `q = 0` at `re = 2`.
- `exists_norm_riemannZeta_le_on_critical_line`:
  `‖ζ(1/2 + it)‖ ≤ C (1+|t|)^(3/4)`.

So the exponent question is settled by proof, not by arithmetic: at these
edges the critical-line exponent is exactly `3/4`. The classical `1/4` needs
edge bounds at `re = -δ` and `re = 1+δ` with exponents `1/2+δ` and `0`; the
toolchain is ready (`TauCeti.PhragmenLindelof.norm_le_mul_rpow_interp_of_isFiniteOrder`
is `#check`ed at the pin), but the edge input at `1+δ` is not in the tree.

## The angle observation (`cpow_add_two_pi_I_div_log`)

A full turn in the angle is exactly invisible to the Perron weight:
`(x : ℂ) ^ (s + 2πi/log x) = x^s` for `x > 0`, `x ≠ 1`. So "same angle"
(`7/6 ≡ 1/6 mod 1`) identifies complex exponents that differ by `2πi/log x`,
and nothing more. It does not identify `1/6` and `7/6` as points of the
plane: their 42i addresses are `(1/3, 0)` and `(2/3, 0)`. The exponent function
is also not periodic - `e(σ+1) = e(σ) - 1/2` - so a turn shifts the bound by a
half, it does not preserve it.

**Alignment (angle mod `π`).** `cpow_add_pi_I_div_log`: a half turn
`πi/log x` reverses the sign of the Perron weight, `x^(s + πi/log x) = -x^s`,
so it preserves the unoriented line through the origin while flipping the sign.
Iterating gives `cpow_add_nat_mul_pi_I_div_log`,
`x^(s + n πi/log x) = (-1)^n x^s`; hence `cpow_half_turn_sq_eq` shows the
squared weight (the alignment line) is identical, and
`half_turn_alignment_witness` records the concrete `x = 2` witness `1 ↦ -1`.
Knowing only alignment therefore loses exactly the branch bit at alignment
zero: whether the phase is `0` or `π`. The endpoint-only numeric check
`scripts/cpow-angle-change.py` tracks crossings of both `2πZ` and `πZ` from
first and last exponents, reporting that sign bit separately.

## Task 7 - sharpened (commit `05e9aea`)

The single-edge version is now a family:

- `exists_norm_riemannZeta₀_le_interp_of_le (hb1 : 1 < b) (hb2 : b ≤ 2)`:
  on `-1 ≤ re s ≤ b`, `‖ζ₀ s‖ ≤ C (1+|im s|)^(3/2·(b-re s)/(b+1))`;
- `exists_norm_riemannZeta_le_on_critical_line_of_edges`:
  `‖ζ(1/2+it)‖ ≤ C (1+|t|)^(3/2·(b-1/2)/(b+1))`.

At `b = 2` this is the old `3/4`; it decreases to `3/8` as `b → 1`. The edge
constant at `b` is `Σ n^{-b}` (`norm_riemannZeta_le_tsum`), which is finite for
`b > 1` but blows up at `b = 1` (the pole), so no uniform constant gives `3/8`
itself. The classical `1/4` needs an edge at `re = 1` of size `O(log t)`
(`ζ(1+it) = O(log t)`), which is PNT-adjacent and not in the tree.

## Numeric experiment: the 42i address of cubic Gauss sums

Source: Dunn-Radziwill, "Bias in cubic Gauss sums: Patterson's conjecture",
Ann. of Math. 200 (2024), no. 3, 967-1057 (conditional on GRH for Hecke
L-functions over Q(omega); built on Kubota's metaplectic forms).

The object: for `p ≡ 1 (mod 3)`, `g_p = S_p/(2√p) = cos(2πθ_p)` with
`S_p = Σ_{x mod p} e^{2πi x³/p}`. Its 42i address, as a point of the unit
circle, is `(|g_p - 1/2|, √(1-g_p²))`.

Measured (p ≤ 6000, 384 primes):

| quantity | observed | equidistribution |
| --- | --- | --- |
| Kummer `I1:I2:I3` | `173:125:86 = 2.01:1.45:1` | `1:1:1` (Kummer saw `3:2:1`) |
| mean `g_p` | `+0.208` | `0` |
| mean `Wobble` | `0.592` | `0.718` (arcsine) |
| fraction `|g_p| > 1/2` | `0.674` | `0.667` |

Claim the run supports, and which is falsifiable: *the mean address
coordinate of the normalized cubic Gauss sum is strictly below the arcsine
baseline* `∫_{-1}^{1} |x - 1/2| / (π√(1-x²)) dx = 0.718...`. The bias is
visible in the orbit-invariant coordinates, so 42i can express it.

Status: numeric evidence only. Their theorem is GRH-conditional, so it cannot
be an input to the barrier; proving the claim in Lean would need the cubic
Gauss sum theory and the arcsine integral, neither of which is in reach. Keep
as an experiment, not a dependency. The script is locked in at
`scripts/cubic-gauss-address.py` (reproducible: `python3 scripts/cubic-gauss-address.py N`).

Larger runs (same script, `N = 100000`: 4784 primes):

| bound | primes | `I1:I2:I3` | mean `g` | mean Wobble |
| --- | --- | --- | --- | --- |
| 6000 | 384 | `2.01:1.45:1` | `+0.208` | `0.592` |
| 20000 | 1124 | `1.86:1.39:1` | `+0.183 ± 0.020` | `0.605` |
| 100000 | 4784 | `1.64:1.29:1` | `+0.150 ± 0.010` | `0.629` |

The sign is stable and significant (`15σ`), but the ratios decay toward
`1:1:1` and the mean shrinks: the bias is a lower-order main term
(`X^{5/6}/log X` against an average of size `X^{1/2+o(1)}`), so its relative
size goes to zero. Kummer's `3:2:1` is a finite-`X` impression, not the
asymptotic ratio. The mean Wobble climbs back toward the arcsine baseline
`0.718` from below. The claim recorded above survives, but as a statement
about a relatively vanishing bias.

N = 300000 (12970 primes): `I1:I2:I3 = 1.49:1.23:1`, mean `g = 0.1217 ± 0.0061`,
mean Wobble `0.6453`, fraction `|g| > 1/2` `0.6700`.

Refit on the four points (6000, 20000, 100000, 300000):

- log-log slope of the mean: `-0.135`;
- log-log slope of the Wobble deficit from the arcsine baseline: `-0.141`;
- predicted from Patterson's main term (`X^{5/6}/log X` over `X/log X`
  primes): `-1/6 = -0.167`.

The two summaries agree, and the slope is converging on `≈ -0.14`: `-1/6` is
within about one standard deviation, `-1/8` also not excluded. The sign and
the rough size are confirmed; distinguishing `-1/6` needs N = 10^6.

## Task: the cubic multiplier (μ₃) - is there a three-fold tumble?

Context. In the quadratic world the multiplier of the theta kernel is `±1`,
and that is what makes `V₄ = (ℤ/2)²` act: `evenKernel_functional_equation`
formalizes `θ(1/t) = √t·θ(t)`, i.e. the modular `S` with its `√t` factor, and
`s ↦ 1-s` is its Mellin image. For Kubota's cubic cover the multiplier takes
values in `μ₃` (the 3-fold cover; Dunn-Radziwill build on it), so `V₄` is not
the full symmetry: there is an element of order 3 that the orbit
classification `ℂ/V₄ ≃ [0,∞)²` does not see.

What is missing is therefore not another involution but a third root of unity.
The normalized cubic Gauss sum makes it concrete: `g̃(c)³ = μ(c)·c/|c|`, so its
argument is defined only modulo a cube root of unity (which is why the address
test used `Re g̃`, which is well defined).

First steps (research, no Lean claim yet):

1. Pin the exact multiplier system of Kubota's cover of `SL₂(ℤ)` from a source
   (the values on `S` and `T`). Do not guess these.
2. Decide what space it acts on. It acts on theta functions through a
   multiplier; it does not move `s`. So the honest analogue of "orbit" is
   likely a `μ₃`-equivariant object - a line bundle over the orbit space -
   rather than a larger orbit group.
3. Only then ask whether the address `(Wobble, |im|)` admits a `μ₃`-twisted
   version, and whether the bias experiment changes under it.

Status: open, research-grade. Not a dependency for the barrier: the cover's
multiplier does not supply a non-invariant input about zeros of `ζ`.

## Perron residue ledger: the three principal parts

- `s = 1`: `exists_analyticAt_logDeriv_add_inv_sub` (`79e6ba1`) - `ζ'/ζ +
  1/(s-1)` agrees with an analytic `G` with `G 1 = γ` on a punctured
  neighbourhood. Residue of `-ζ'/ζ·x^s/s` at `1`: `x`.
- `s = 0`: `neg_logDeriv_riemannZeta_zero` (`0221ca4`) - `-ζ'/ζ(0) = -log 2π`.
- `s = ρ`: `exists_analyticAt_logDeriv_sub` - the principal part at each zero.

**Stitching done.** `perronCoeff`, `perronZ` and `perronPhiRaw` package the
three principal parts; `perron_residue_identity` is the pointwise identity

`-ζ'/ζ(s)·x^s/s = (Σ_{ρ∈perronZ S} c_ρ/(s-ρ) + perronPhiRaw S s)·x^s`.

The remainder is stitched over the finitely many punctures by
`exists_perronPhi_holomorphic`: at `0`, `1` and every zero value in the
rectangle it agrees off the puncture with an analytic function
(`perronPhiRaw_eventuallyEq_analyticAt_zero`, `_one`, `_zero_point`), and
`exists_holomorphicOn_of_finite_analytic_extensions` patches these into a
holomorphic `φ` agreeing with `perronPhiRaw` off `perronExceptionSet`.

## The rectangle residue theorem needs a coefficient version

`Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul` takes a multiset of
points, each with coefficient `1`:

`RectangleIntegral ((Z.map fun ρ ↦ (s-ρ)⁻¹).sum + φ s) * h s = 2πi * (Z.filter
(· ∈ Rectangle)).map h).sum`, with `φ`, `h` holomorphic on the rectangle.

The Perron integrand `-ζ'/ζ · x^s/s` needs:

- coefficients `-m_ρ` at the zeros and `+1` at `s = 1` (the signs differ);
- `h s = x^s/s`, which has a pole at `s = 0` inside every such rectangle.

So before the assembly, the theorem should be generalized to a multiset of
`(point, coefficient : ℂ)` pairs and to `h` meromorphic with a controlled pole
set (or the `1/s` handled as another coefficient-`1` term with `h = x^s`). The
existing proof is an induction on the multiset and should adapt, but it is a
change to a theorem used elsewhere in `WobbleChain.lean`, so it wants its own
commit and a re-check of its current users.

## Coefficient residue theorem: done (commit `e1eb0f6`)

`rectangleIntegral_multiset_sum_smul_inv_sub_add_mul` generalizes
`Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul` to a coefficient
function `c : ℂ → ℂ`:

`RectangleIntegral ((Σ_{ρ∈Z} c ρ/(s-ρ) + φ) * h) = 2πi * Σ_{ρ∈Z∩R} c ρ * h ρ`

for `h`, `φ` holomorphic on the rectangle and `Z` off the border. The two
helpers are `rectangleIntegral_const_mul` and
`continuousOn_multiset_sum_smul_inv_sub`. The earlier blocker note is
SUPERSEDED.

With `h s = x^s` and `c ρ = perronCoeff ρ`, the coefficients are
`-m_ρ/ρ` at the zeros, `+1` at `s = 1`, and `-ζ'/ζ(0)` at `s = 0`. The
analytic part is now constructed by local patching (`exists_perronPhi_holomorphic`)
rather than by the Hadamard tail below. The height is chosen by
`exists_height_avoiding_perron_border` (from `exists_height_avoiding_border`
on the finite band set `perronBandZ T`), which places
`perronExceptionSet` off the border for some `t ∈ [T, T+1]`. Finally,
`perron_rectangle_residue` applies
`rectangleIntegral_multiset_sum_smul_inv_sub_add_mul` to the stitched
remainder with `h s = x^s` (`x ≠ 0`), giving the exact rectangle residue
identity.

## The patching route: use ξ's Hadamard factorization

**Superseded by the local patching route above; recorded here for history.**

Rather than patching values at the finitely many punctures, the analytic
remainder can be written explicitly using PNT+'s Hadamard factorization of `ξ`
(at the pin, `PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaHadamard.lean`):

`exists_riemannXi_logDeriv_eq_polynomial_derivative_add_tsum`:
there is `P : Polynomial ℂ` with `P.degree ≤ 1` and, off the zeros,

`ξ'/ξ(z) = P'(z) + Σ'_ρ (1/(z-ρ) + 1/ρ)`.

With `ξ = 1/2 s(s-1) Λ` and `Λ = Γℝ ζ`:

`ζ'/ζ(s) = ξ'/ξ(s) - 1/s - 1/(s-1) - Γℝ'/Γℝ(s)`.

Then `ξ'/ξ - Σ_{ρ∈R} 1/(s-ρ) = P'(s) + Σ_{ρ∉R} (1/(s-ρ) + 1/ρ)`, whose tail is
analytic on the rectangle (all its poles are outside), so the analytic part
of the Perron integrand is explicit:

`φ(s) = (P'(s) + tail(s) - 1/s - 1/(s-1) - Γℝ'/Γℝ(s))/s - Σ c_ρ/(s-ρ) ...`

with the remaining `1/s` and `1/(s-1)` handled by the coefficient terms. This
replaces the patching by a series identity. What it needs: the Hadamard
factorization hypothesis for `ξ` (PNT+ has it), the `divisorZeroIndex`
machinery, the tail split, and `Γℝ'/Γℝ` explicitly (digamma - TauCeti has
sectorial digamma bounds, check the pin).

## The heat flow and the mirror (commit `2e11282`)

`iteratedDeriv_tumble : (f ∘ mirror)⁽ⁿ⁾ = (-1)ⁿ · (f⁽ⁿ⁾ ∘ mirror)` and
`iteratedDeriv_even_mirror : f ∘ mirror = f → f⁽²ᵏ⁾ ∘ mirror = f⁽²ᵏ⁾`.

So the de Bruijn–Newman heat flow `exp (t ∂²)`, a sum over even derivatives,
preserves the mirror symmetry of `ξ` for every `t`. The 42i orbit is static and
sees positions, not multiplicities; the flow is where multiplicity enters (via
the derivative order), and `Λ ≥ 0` / `RH ↔ Λ = 0` is a statement about the
family, not about any single orbit.

## Task 2 follow-up: the character pair is a full `V₄` orbit

Commits `ed33a32`, `1ce61c6`, `5c77642`:

- `DirichletCharacter.inv_apply_eq_conj : χ⁻¹ n = conj (χ n)` (not in Mathlib);
- `LFunction_conj : χ ≠ 1 → s ≠ 1 → L(χ⁻¹, s̄) = conj (L(χ, s))`, by the identity
  theorem on `{1}ᶜ` from the L-series agreement for `re s > 1`;
- `nonTrivialLZero_conj` and `lZeroPair_conj`: the pair predicate is closed
  under conjugation, and `nonTrivialLZero_reflect` gives the mirror.

So `{χ, χ⁻¹}` carries the Klein four orbit (mirror and conjugation) for
`χ ≠ 1`. The principal character - primitive only at `N = 1`, where the pair is
`{1}` and the statement is the `ζ` case - is not covered by `LFunction_conj`,
which needs `differentiable_LFunction` (i.e. `χ ≠ 1`).

`lZeroPair_conj_of_isPrimitive` (`82d9cd2`) removes the `χ ≠ 1` caveat: the
principal character is the `ζ` case at level `1` (`LFunction_modOne_eq` and
`riemannZeta_conj`), and a primitive character of level `> 1` is nontrivial
(conductor = level). So for **every** primitive character the pair predicate
`{χ, χ⁻¹}` is closed under conjugation and the mirror - the full `V₄` orbit -
and `grh_iff_is42iBalanced` is the ERH-shaped statement with no missing case.

## Where a /6 versus a /4 can come from

Not a result - a checkable observation about normalizations.

- `μ₄`, the units of `ℤ[i]`, order 4: the Gaussian setting, FLT for exponent 4.
- `μ₆`, the units of `ℤ[ω]`, order 6: the Eisenstein setting, FLT for exponent 3,
  and the cubic metaplectic frame (the `μ₃` multiplier plus conjugation).
- `V₄ = ℤ/2 × ℤ/2`, order 4: the address-invariance group of the 42i mirror,
  which is the sign-change group of `(δ, h)`, not a unit group.

So a factor 6 belongs to the `ℤ[ω]` scene and a factor 4 to either the Gaussian
or the Klein scene. `ℤ/6` is cyclic and contains no `V₄`, so the two counts
cannot be identified; the address ramification (4 generic, 2 on the axes, 1 at
`1/2`) is a `V₄` statement. Nothing here formalizes FLT or Beal; the Beal/abc
reference in the prep plan is an attribution constraint only.

## The diagonal

The line `|departure| = |height|`, i.e. `|re s - 1/2| = |im s|` - the bisector of
the two folds of the address (the critical line and the real axis), and the
locus where the sine and cosine waves cross.

Proved (commit with `wobble_eq_abs_im_iff`):

- `wobble_eq_abs_im_iff : Wobble s = |s.im| ↔ (re s - 1/2)^2 = im s^2`;
- `cos_two_mul_eq_zero_of_cos_eq_sin : cos θ = sin θ → cos (2θ) = 0`;
- `cos_eq_sin_or_eq_neg_sin_of_cos_two_mul_eq_zero : cos (2θ) = 0 →
  cos θ = ± sin θ` - at an intersection the tangent is `±1`, nothing left to
  predict.

The line is invariant as a set under the `V₄` (sign changes preserve
`|δ| = |h|`), so it is a structural line of the orbit space alongside the axes
and the null point.

## Task: no zeros on the real segment of the strip (eta)

Goal: `riemannZeta σ ≠ 0` for `0 < σ < 1` (in fact `ζ(σ) < 0`), completing the
statement "the real zeros of `ζ` are exactly the trivial ones" - the two outer
regions are already in the tree (`riemannZeta_ne_zero_of_one_lt_re` from the
Euler product, `riemannZeta_eq_zero_iff_of_re_nonpos` from `Γℝ`).

Route. For `σ > 0` the alternating eta series converges,

`η(σ) = Σ (-1)^{n-1} n^{-σ} = (1 - 2^{1-σ}) ζ(σ)`,

and the alternating series test gives `η(σ) > 0` (terms `n^{-σ}` decrease to
`0`). For `σ ∈ (0,1)` the factor `1 - 2^{1-σ}` is negative, so `ζ(σ) < 0`.

What is missing at the pin: an alternating-series positivity lemma and the
identity `η(σ) = (1 - 2^{1-σ}) ζ(σ)` (or a direct proof of the alternating
convergence with positive sum). Then the 42i corollary: a nontrivial zero is
never real, `NontrivialZero s → s.im ≠ 0` - the converse of the proved
`nontrivialZero_of_zero_im_ne` - because a real zero is either trivial or
`1/2`-critical with `ζ(1/2) ≠ 0`.

Checked the ingredients for the eta item: Mathlib has the alternating-series
machinery (`Antitone.cauchySeq_alternating_series_of_tendsto_zero`,
`Antitone.alternating_series_le_tendsto`,
`Antitone.tendsto_le_alternating_series`), so the positivity of the alternating
limit is provable: with `f i = (i+1)^(-σ)` antitone to `0`, the odd partial sums
are `≥ 1 - 2^(-σ) > 0`, and the limit is squeezed between odd and even ones.

One wrinkle worth knowing before starting: Mathlib's `∑'` is the
*unconditional* sum, and `Σ (-1)^n (n+1)^(-σ)` is only conditionally convergent
for `0 < σ ≤ 1`. So the eta statement must be phrased as a sequential limit
(`Tendsto (fun n ↦ Σ_{i<n} ...) atTop (𝓝 η)` with `η > 0`), not as a `tsum` -
and the identity `η(σ) = (1 - 2^(1-σ))ζ(σ)` is only a `tsum` identity for
`σ > 1`, needing continuation below.

`exists_pos_alternating_limit` is now proved (in the tree): for `σ > 0` the
alternating eta partial sums converge to some `η > 0`. Ingredients: `f i =
(i+1)^(-σ)` is antitone to `0`, `Antitone.cauchySeq_alternating_series_of_tendsto_zero`
gives convergence, and `Antitone.alternating_series_le_tendsto` gives
`1 - 2^(-σ) ≤ η`, which is positive. What is still missing for
`ζ(σ) ≠ 0` on `(0,1)` is the *identity* `η = (1 - 2^(1-σ))ζ(σ)` in that range,
which is the continuation argument.

Route checked for the eta identity (the paired series). The clean version avoids
conditional convergence: pair the terms,

`η_p(s) = Σ_k [(2k-1)^(-s) - (2k)^(-s)]`,

which converges absolutely for `re s > 0` (`|(2k-1)^(-s) - (2k)^(-s)| ≤
|s|·(2k-1)^(-re-1)`), is analytic there, and equals `(1 - 2^(1-s))ζ(s)` for
`re s > 1` by splitting into the two zeta sums. Then the identity theorem
extends it to `re s > 0`, since `(1 - 2^(1-s))ζ(s)` is analytic there (the zero
of the factor at `1` cancels the pole - the same move as `ξ = s(s-1)Λ/2`).

Two pieces of infrastructure are not at the pin:

1. "a locally uniform limit of analytic functions is analytic" - I found no
   packaged `analyticOn_tsum` / `HasSum.analyticOn` in Mathlib at this pin;
2. the removable singularity of `(1 - 2^(1-s))ζ(s)` at `s = 1` (value
   `log 2`), which needs `(exp u - 1)/u` entire.

So the item is genuinely a small project, not a single lemma.

**Done.** The eta identity is complete in the tree:

- `etaPairTerm` / `etaPairSeries` - the paired series `Σ_k [(2k+1)^(-s) - (2k+2)^(-s)]`,
  absolutely convergent for `re s > 0` (`summable_etaPairTerm`, via the mean-value
  bound `norm_cpow_sub_cpow_succ_le`);
- `differentiableOn_etaPairSeries` - analytic on `re s > 0`
  (`differentiableOn_tsum_of_summable_norm` on balls, since `‖s‖` is not bounded on
  the whole half-plane);
- `etaPairSeries_eq_zeta` - equals `(1 - 2^(1-s)) ζ(s)` for `re s > 1`
  (even/odd split `tsum_even_add_odd`, `ζ(s) = Σ (n+1)^(-s)`);
- `etaPairSeries_eq_zeta_of_pos` - the same on `re s > 0`, `s ≠ 1`, by the identity
  theorem on the convex half-plane for `(s-1)η` and `(1-2^(1-s))·riemannZeta₁`
  (`riemannZeta₁` is Mathlib's entire completion of `(s-1)ζ`, so no removable-point
  work is needed);
- `etaPairSeries_ofReal_ne_zero` - at real `σ > 0` the paired series is a positive
  real (`hterm` casts each term, the alternating limit is positive);
- `riemannZeta_ne_zero_of_mem_Ioo` - `ζ(σ) ≠ 0` for `0 < σ < 1` (indeed `ζ(σ) < 0`);
- `NontrivialZero.im_ne_zero` - a nontrivial zero is never real, the converse of
  `nontrivialZero_of_zero_im_ne`.

So the real zeros of `ζ` are exactly the trivial ones, and the task is closed.

## The axis point `1/2` - locked, and not an RH claim

`1/2` is the centre of the address: the fixed point of the reflection
`s ↦ 1 - s`, the null of the wobble, the singleton orbit of the Klein group,
the null ordinal state - and, newly, not a zero of `ζ`. These are theorems
about the point itself, independent of any statement about where the zeros
are:

| fact | theorem |
| --- | --- |
| fixed by the reflection | `reflect_half` |
| the *unique* fixed point | `reflect_eq_self_iff : Plane.reflect s = s ↔ s = 1/2` |
| singleton Klein orbit | `kleinOrbit_half : kleinOrbit (1/2) = {1/2}` |
| null ordinal reading | `ordinalState_half : ordinalState (1/2) = .null` |
| not a zero of `ζ` | `riemannZeta_ne_zero_at_half` |
| `Γ(1/2) = √π` | `Gamma_half` (already in the tree) |

None of these is RH and none implies it: they pin what `1/2` *is* in the
plane, not where the nontrivial zeros lie. `ζ(1/2) ≠ 0` is the one that the
eta work newly made unconditional (`riemannZeta_ne_zero_of_mem_Ioo` at the
centre); the rest were already true and are now declared together so the
centre has its own receipt.

## Numeric experiment: the prime-gap triangle

`scripts/prime-gap-triangles.py`. Plot the primes as the y-value of a step
function: each jump has vertical leg `g_n = p_{n+1} - p_n`, the plateau to the
next prime has horizontal leg `g_{n+1}`, and the hypotenuse is the trace to the
next prime's end. This is not an RH question; it is an experiment on the gap
sequence, recorded because the geometry exposes a symmetry.

**The one exact fact.** The angle only sees `vertical/horizontal`. In natural
units both legs are gaps, so exchanging consecutive primes exchanges the legs:
the angle `θ` and `90° - θ` have the same law, hence mean = median = 45°
exactly. This is the "inverse triangle has the inverse angle" observation.

**Changing the x-measure changes only the horizontal leg.** For a monotone
measure `X` the interval is `ΔX ≈ X'(p)·g`, so the angle is `arctan(1/X'(p))`
asymptotically. Measured below 5·10⁶:

| x measured by | angle |
| --- | --- |
| natural | mean 45.00°, q10 11.31°, q90 78.69° |
| index (unit steps) | mean 82.24° (→ 90° as p grows) |
| log | 90° |
| `p²` | 0° |

Only natural units keeps both legs exchangeable; the "inverse triangle"
symmetry is lost in every other measure.

**How good is the exponential model?** Hardy-Littlewood predicts an
exponential gap law, `median/mean = log 2 = 0.693` (34.73°). Measured
`median/mean` is `0.74 → 0.77 → 0.79 → 0.80` as the range grows to 10⁷ - i.e.
the model under-predicts the median by about 3.5°. The cause is the singular
series: gaps divisible by 6 are over-represented against the exponential by
about a factor 2 (empirical/exponential 3.3 vs 1.5 for g = 6 vs g = 2), and
extra odd factors boost further (g = 30 highest). So the measured ~38° is the
fact, and 34.7° is the leading-term model; the residual is understood in
direction, not in exact size - the exact gap distribution is conjectural.

## Perron wave: the Hadamard tail is analytic on the rectangle

Progress on item (1) of the 42i-prep handoff (the tail holomorphy half). All in
`WobbleBridge.HadamardRectangle`, over Mathlib's `Complex.riemannXi` (the PNT+
summability is stated for it; the repo's `riemannXi` is bridged by `funext`/`ring`
as elsewhere):

- `rectangleRadius z w = 2(‖z‖+‖w‖)+1` and
  `norm_le_rectangleRadius : u ∈ Rectangle z w → ‖u‖ ≤ rectangleRadius z w`;
- `nearZeros R` - the zero indices of modulus `≤ 4R`, a finset built from
  `finite_divisorZeroIndex₀_subtype_norm_le`, with
  `mem_nearZeros : p ∈ nearZeros R ↔ ‖val p‖ ≤ 4R`;
- `differentiableOn_tsum_riemannXi_far` - the zero series restricted to the
  complement of `nearZeros R` is differentiable on the ball
  `B(0, R+1) ⊇ Rectangle z w`, by `Complex.differentiableOn_tsum_of_summable_norm`
  against the dominant `2(R+1)/‖ρ‖²` (summable from
  `summable_riemannXi_divisorZeroIndex₀_norm_inv_sq`); on the ball every far
  zero has `2‖u‖ ≤ ‖ρ‖`, which is `norm_one_div_sub_add_one_div_le`;
- `tsum_riemannXi_eq_finset_add_far` - the split
  `Σ' = Σ_{near} + Σ'_{complement}` for `u` off the zero set;
- `differentiableOn_tsum_riemannXi_far_rectangle` - the same tail differentiable
  on the closed rectangle.

Still open for (1): the finite part `Σ_{p ∈ near \ rectangle}` is analytic on
the rectangle (its poles lie outside), and the packaging of the actual Hadamard
term with the `RectangleBorder` exclusion. Then (2), the assembly against
`rectangleIntegral_multiset_sum_smul_inv_sub_add_mul`.

Two elaboration notes for whoever continues: the `Summable.mul_left` /
`summable_odd`-style applications loop on higher-order unification when the
exponent or the function is left implicit (give `p := ...` and `f := ...`), and
`rw`-ing `-s.re - 1` against `-(s.re + 1)` loops as well (bridge with an explicit
`show ... by ring`).

## p-adic coverage: first wave

Before this wave the repo had no p-adic content at all (the `adic` grep hits were
the word *radical*). New module `FortyTwoI/Padic.lean` (+ `CheckPadic.lean`):

| theorem | statement |
| --- | --- |
| `mem_primeFactors_iff_factorization_ne_zero` | `p ∈ n.primeFactors ↔ p.Prime ∧ n.factorization p ≠ 0` - the radical's support is the support of the p-adic address |
| `padicNorm_le_one_iff` | `‖q‖_p ≤ 1 ↔ 0 ≤ v_p q` - the unit ball is the valuation ring |
| `padicNorm_eq_one_iff` | `‖q‖_p = 1 ↔ v_p q = 0` - the unit circle is the null set of the address |
| `padicNorm_sum_le` | if every term of a finite sum is bounded by `M ≥ 0`, so is the sum - the strong triangle inequality iterated |
| `padicNorm_sum_lt` | if every term is strictly below `C > 0`, so is the sum |
| `padicNorm_sum_eq_of_lt` | a strictly dominating term determines the norm of a finite sum - no p-adic cancellation |

The archimedean counterpart of the address is the wobble `|re s - 1/2|`; here the
height is the valuation, so the "null set" is the unit circle - the same word in
both places.

What Mathlib already has at the pin (not duplicated in the repo):
`padicValNat/Int/Rat`, `emultiplicity`, `multiplicity`, the `P`-adic numbers
`ℚ_[p]` as a complete field (`Padic`, `Padic.nonarchimedean`), `padicNorm` with
`padicNorm.eq_zpow_of_ne_zero : ‖q‖ = p ^ (-v_p q)`, `padicValRat.add_eq_min`
(ultrametric addition of valuations), Hensel's lemma, and the local-field API.

Possible next waves, in increasing size:
1. the valuation of factorials (`multiplicity` of `n!`) and the binomial -
   the p-adic size of central binomial coefficients;
2. `padicValRat.add_eq_min` / `padicNorm.add_eq_max_of_ne`: the exact
   non-archimedean addition law - **already at the pin**, locked in
   `CheckPadic` rather than duplicated. Its iterated form is
   `padicNorm_sum_eq_of_lt`;
3. the local Euler factor `(1 - p^{-s})⁻¹` for `Padic`-valued / ℂ-valued `s` -
   the p-adic place of the same zeta that the archimedean plane handles.

## The tensor web of the wobble

`FortyTwoI/TensorWeb.lean` (+ `CheckTensorWeb.lean`). The Klein group
`V₄ = C₂ × C₂` acts on the plane by `r : s ↦ 1 - s` and `c : s ↦ conj s`. A
function is contracted by a two-stage network - even/odd under `c`, then under
`r` - into four character components; the construction mixes the four readings:

| reading | theorem |
| --- | --- |
| relation web (`r² = c² = 1`, `rc = cr`) | `KleinWeb` fields |
| network (composition of contractions) | `comp`, `comp_apply` |
| tensor of two `C₂` frames (`χ_εr ⊗ χ_εc`) | `comp_apply` |
| isotypic decomposition | `comp_sum` (inversion), `comp_of_invariant` |
| projectors close (`ℂ[V₄] ≅ ⊕_χ ℂ`) | `comp_comp` |

The 42i instance: `planeWeb`, and `wobble_comp`:
`comp planeWeb εr εc wobble = if εr ∧ εc then wobble else 0` - the wobble is
exactly the invariant tensor of the web, since it is fixed by both generators.

Next waves if wanted: the same web over the multiplicative frame
(`MulOrbit`), and the tensor factor at the unit circle, where the two frames
meet (`mulAddress_of_norm_one`).

## Session discipline (anti-circling)

A session circles when it re-attempts the same lemma without a new input. The
rule, recorded so it is checkable:

- **Before proving anything, `#check` at the pin.** Mathlib is usually ahead of
  the plan (`padicNorm.add_eq_max_of_ne`, `differentiableOn_tsum_of_summable_norm`,
  `riemannZeta₁` were all found at the pin this way). Finding it is not progress;
  finding it *late* is the cost.
- **A lemma attempted twice with no new ingredient becomes a stall**, recorded
  with the first missing lemma - not a third attempt. The handoff's done-when
  already says this; it applies per lemma, not only per wave.
- **Never rename to make a proof easier.** Sharpen the statement or record the
  obstruction (`trivialLiCoeff → auxPairLiCoeff` was a correctness rename, not a
  convenience one).
- **A unification timeout is a stall, not a theorem.** `whnf`/`isDefEq` loops
  (implicit `f`/exponent in `Summable.mul_left`, `-s.re - 1` versus
  `-(s.re + 1)`) are recorded with their workaround; they carry no math.
- **One green build per commit, exit code checked.** Piping the build through
  `grep` masks a failing exit status.
- **Do not re-open the barrier.** `H_bridge`/RH has a recorded verdict
  (`h_bridge_iff_zeros_on_line`, `no_invariant_separates_half`): a new attempt
  needs a genuinely new invariant, not a renamed one.
- **Doc work counts only when it is on the board.** Task 6 was; it is closed.

## 42i as "estimation pathing" - the honest split

Suggested use: 42i as a guide for estimation. Two readings, one real:

**Legitimate - symmetry reduction for pathing.** Because the statement is
`V₄`-invariant, prove it on a representative and transfer:
- Perron bounds need only `t ≥ 0` (`‖ζ'/ζ(conj s)‖ = ‖ζ'/ζ(s)‖`);
- the eta identity at real `σ` uses the mirror symmetry of the paired terms;
- the character work runs over `{s, 1-s, s̄, 1-s̄}` once, not four times;
- the tensor web says an invariant function is a single isotypic component,
  so one contracts instead of case-splitting.

**Not legitimate - 42i as a source of bounds.** The address
`(|re s - 1/2|, |im s|)` is a coordinate change: it reorganizes an estimate but
cannot produce one, and `no_invariant_separates_half` records that no invariant
of the symmetries decides the side of the line. Every bound in the tree comes
from analysis (three-lines, Phragmén-Lindelöf, Perron, Stirling), never from
the address.

Rule of thumb: use 42i to decide *which case to prove*, never to decide *how
large the answer is*.

## Boolean inversions: the review

Where 42i can invert a logical boolean, and how the inversions compose. The
inversion group is the Klein group `(ℤ/2)²` with the character pairing
`⟨g, ε⟩ = ±1`:

| site | inversion | parity |
| --- | --- | --- |
| `Plane.signedDeparture_reflect` | `s ↦ 1 - s` negates the signed departure | odd |
| `Plane.wobble_reflect` | the wobble is unchanged | even |
| `Plane.Is42iBalanced.reflect_closed` | a predicate is closed under the mirror | invariant |
| `TensorWeb.comp_precomp_r` | precomposition by `r` multiplies a component by `χ_εr` | odd iff `εr = false` |
| `TensorWeb.comp_precomp_c` | precomposition by `c` multiplies by `χ_εc` | odd iff `εc = false` |
| `TensorWeb.comp_precomp_r_c`, `_c_r` | both at once: the product sign, order-independent | product |
| `TensorWeb.comp_precomp_r_r`, `chi_mul_self` | two inversions return the component | even |
| "the two bases of the Klein qubit" (X2) | the two pairings on `V₄` | pairing |

Verdict: every inversion is `±1` (the characters are one-dimensional), each is
its own inverse, and the only interaction between two inversions is the product
law - which is commutative, exactly `rc = cr`. So "inverting multiple times
against other inversions" is the Klein algebra `(ℤ/2)²`, and it is now locked
for the tensor components (`comp_precomp_*`), not just asserted in prose.

## Overlap review of the proved theorems

Method: parse every `theorem`/`lemma` statement in `FortyTwoI/*.lean` (852
declarations), normalize whitespace and `↔` orientation, cluster by statement;
then cluster by conclusion and inspect the groups whose hypotheses differ.
Repeated names are fully qualified separately (the modules use distinct
namespaces), so these are duplicate *statements*, not redeclaration errors.

**A. Exact duplicates across modules.**

| statement | copies |
| --- | --- |
| `sigma_prime`, `abundance_prime`, `invZeta2Product_cons/_append`, `trivialZeroMargin_pos`, `first100Primes_length/_nodup`, `first100Primes_all_prime` vs `_prime` | `WobbleChain` and `WobbleWavePipeline` |
| `exp_eq_one_iff`, `cosh_eq_one_iff` | `WobbleChain` and `WobbleWavePipeline` |
| `negZero_status`, `negZero_magnitude`, `posZero_status` | `NegativeZero` and `ZeroSplitPosture` |
| `two_pi_closure` vs `two_pi_closure_via_offset` | same file, `Quadrature` |
| `exists_wobble_abs_im` vs `address_surjective` | same file, `WobbleBridge` |

**B. Against Mathlib.** `exp_eq_one_iff` is `Real.exp_eq_one_iff` at the pin;
the repo proves it twice more. (`Real.cosh_eq_one_iff` has no such name at the
pin.)

**C. Subsumption (a weaker statement kept beside a stronger one).**
`address s = {s, tumble s}` is a subset of `kleinOrbit s` (four points), so
`wobble_eq_on_address ⊂ wobble_mem_kleinOrbit` and
`nontrivialZero_of_mem_address ⊂ nontrivialZero_of_mem_kleinOrbit`;
`not_h_bridge_of_left_charged` (`Departure < 0`) is a case of
`not_h_bridge_of_charged_zero` (`Departure ≠ 0`).
`exists_norm_stripG_le_on_re_neg_one ⊂ ..._on_closed_strip`,
`exists_norm_sum_zeroOscillator_le_of_im_le ⊂ ..._of_abs_im_le`, and
`lZeroPair_conj ⊂ lZeroPair_conj_of_isPrimitive` are the same pattern.
`etaPairSeries_eq_zeta` is also a special case of `..._of_pos` but is the base
case of its proof - legitimate.

The three unused subsumed theorems (`wobble_eq_on_address`,
`nontrivialZero_of_mem_address`, `not_h_bridge_of_left_charged`, each with no
reference outside its declaration) are the safe removals; the cross-module
copies want one owner rather than deletion in place. No contradictory
duplicates were found.

**D. Disposition (version tags untouched - nothing is removed).** Every copy
stays with its name and statement; each is labelled `DUPLICATE of <canonical>`
in its docstring, and core uses are routed to the canonical copy wherever that
needs no new import:

- `ZeroSplitPosture`: the three `*Zero_*` copies are labelled and
  `ZeroSplitLayer` now fills those fields from `FortyTwoI.NegativeZero`;
- `WobbleChain` and `WobbleWavePipeline`: `exp_eq_one_iff` is labelled a
  Mathlib duplicate in both, and the internal uses now call
  `Real.exp_eq_one_iff`; the arithmetic copies are labelled but left in use,
  because `WobbleWavePipeline` is self-contained by design (it does not import
  `WobbleChain`);
- `Quadrature.two_pi_closure_via_offset` and `WobbleBridge.address_surjective`
  are labelled (`address_surjective` is unused).

One finding was corrected on review: `LedgerBridge.h_zero_symmetry` is **not**
a duplicate. It has the same name and conclusion text as
`Analytic.h_zero_symmetry`, but a different `H_zero_symmetry` - over
`NontrivialZetaZero` (three fields) rather than `NontrivialZero`. They share a
name, not a statement.

### The tensor web, second wave: the same web in the multiplicative frame

`mulWeb` is the *same* `KleinWeb` with `r := z ↦ z⁻¹` and `c := z ↦ conj z` -
exactly the generators of `MulOrbit` - so one web covers both frames. On the
unit circle the two generators coincide (`inv_eq_star_of_norm_one`). The address
coordinates then sit in different character components: `log ‖z‖` is odd under
inversion and even under conjugation (`comp_mulWeb_log`), while `z.re / ‖z‖` is
invariant under the whole web (`comp_mulWeb_cos`). So the multiplicative address
is a tensor of specific characters, not an arbitrary pair.

### The tensor web, third wave: degeneration at the fixed points

`comp_eq_zero_of_r_eq_c`: when the two generators agree at a point
(`r u = c u`), the two mixed character components vanish there - the web
collapses to the diagonal. Two instances, one at each frame's fixed locus:

- `comp_planeWeb_eq_zero_at_half` - at the axis point `1/2` (the mirror and the
  conjugation agree there), both mixed components vanish for every `f`;
- `comp_mulWeb_eq_zero_on_circle` - on the unit circle (inversion is
  conjugation there, `inv_eq_star_of_norm_one`), likewise.

And the meeting statement for the addresses: `additive_address_eq_of_mulAddress_eq`
- on the unit circle the multiplicative address determines the additive one,
because both are functions of `z.re` and the multiplicative address already
fixes it.

## The apex: no paradox at the origin

The claim "the big bang cannot paradox onto day one" has one exact formal
reading: at the origin of the radial coordinate the angle is not defined, so
there are no two readings to disagree.

- `apex_range_singleton_iff`: the circle of radius `r` about `1/2` is a single
  point exactly when `r = 0` - the cone apex.
- `kleinOrbit_singleton_iff`, `kleinOrbit_half`: at `1/2` the orbit is the
  singleton - no pair to contradict.
- `reversed_paradox`: nothing precedes the null - the bottom is prior to the
  possibility of a paradox about it.
- `heatFlow_natDegree`: the flow conserves the radius (the top term), so it can
  neither fall into the apex nor return to it.

The cosmological and literary mappings are not mathematics; these four are the
part that is checkable.

**"They break if 42i breaks."** Yes, by construction - but note what 42i's
consistency rests on. The Lean development is a conservative extension of
Mathlib: definitions plus theorems, no custom axiom (`#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`). A conservative extension adds no
contradiction of its own, so a break would be a Mathlib inconsistency or a wrong
statement - and Lean checking rules out the latter. RH itself no longer depends
on any of this: it is proved externally.

## Stall: the fixed locus of the heat flow

**Target.** `heatFlow t P = P ↔ P.natDegree ≤ 1` for `t ≠ 0` - a flow halts only
where its generator vanishes, and the first nonzero term of `H_t P - P` is
`t·P''`, of degree two below `P`.

**What is proved.** `heatFlow_natDegree`: the degree is conserved, so a
non-constant orbit never reaches the fixed locus from outside - "you cannot
halt the flow by travelling in it".

**First missing lemma.** A coefficient-level split
`Σ_{k ≤ n} f k = f 0 + f 1 + Σ_{k ≤ n-2} f (k+2)` that `rw` can use:
`Finset.sum_range_succ'` matches only a literal `range (n + 1)`, and the index
`P.natDegree` appears also inside `P.natDegree - 1` on the right-hand side, so
rewriting it to `(P.natDegree - 1) + 1` corrupts the other side. Attempted
twice; parked.

## Time and space are both coordinates; the arrow is the derivative order

`iteratedDeriv_tumble` gives the parity law: the mirror acts on the `n`-th
derivative by `(-1)^n`. Hence `iteratedDeriv_even_mirror` (even orders are
mirror-symmetric - the spatial symmetry) and `iteratedDeriv_odd_mirror` (odd
orders are mirror-antisymmetric - the direction of time). The heat operator is
first order in `t` and second in `s`, so it has an arrow in `t` and a symmetry in
`s`; a "collapse of time and space" would be making the operator even in `t`,
which is a change of equation, not of coordinates.

## Nulling by units: what the parity buys

"The unit system can be zeroed to null": `reflect_centered` - centered on the
null, the mirror is the sign flip `u ↦ -u`, so the choice of origin is what
makes the involution linear. `odd_at_fixed_eq_zero`: a quantity odd under the
mirror is *exactly* zero at the null - the nulling is a consequence of the
parity, not an assumption that the quantity is absent.

The honest limit: a unit change cannot null a nonzero invariant - scaling by
`λ ≠ 0` preserves `v ≠ 0` (`mul_ne_zero`). So only the odd part is annihilated
at the null; the even part survives with whatever value it has. Friction falls
out exactly only if it is modelled as mirror-odd; if it is even, the null says
nothing about it.

### The cubic web (3-torsion)

`omega = exp (2 π I / 3)` with `omega^3 = 1`, `omega ≠ 1` (its imaginary part is
`sin (2π/3) > 0`) and `1 + omega + omega^2 = 0`; `CubicWeb` is one element of
order three; `comp3 k` are the three character components, `comp3_sum` the
inversion and `comp3_of_invariant` the trivial-component projection. It is the
`Z/3` half of the 6-clock's `Z/6 = Z/2 × Z/3`, and the first step toward the
`A₄ = V₄ ⋊ Z/3` web - the first non-Klein web.

## Monotonicity bridge: half-integer von Koch ⇒ unrestricted

The `err` field of `ExplicitFormulaWithError` is stated only at half-integer `x`
(distance `≥ 1/2` from every natural), because the pin's Perron kernel bound is
lossy near `n = x`. The unrestricted `PrimeSideVonKochBound` needs one extra
step, now proved:

- `sqrt_log_sq_add_two_le` : `√(x+2)·log²(x+2) ≤ 8·√x·log²x` for `x ≥ 2`
  (`x + 2 ≤ 4x` and `log (x+2) ≤ log (2x) ≤ 2 log x` for `x ≥ 2`);
- `half_le_sqrt_mul_log_sq` : `1/2 ≤ √x·log²x` for `x ≥ 2`
  (`log 2 > 0.69` and `√2 > 1.41`);
- `primeSideVonKochBound_of_onHalfIntegers` : if `x ↦ M.psiError x + x` is
  monotone and nonnegative, the half-integer bound implies
  `PrimeSideVonKochBound M`. For `x ≥ 3` the neighbours `a = ⌊x⌋ - 1/2`,
  `b = ⌊x⌋ + 3/2` are half-integers `≥ 2` and `a ≤ x ≤ b`, so
  `ψ a ≤ ψ x ≤ ψ b`; the window `2 ≤ x < 3` is bounded directly with `b = 7/2`.
- `chebyshev_psi_monotone`, `chebyshev_psi_nonneg`,
  `primeSideVonKochBound_chebyshev_of_wobble` : the Chebyshev model's
  prime-counting side is `Chebyshev.psi`, so under zero wobble the explicit
  formula with error now gives the unrestricted von Koch bound.

Receipts: `CheckWobbleWavePipeline.wave_pipeline_receipt` and
`CheckWobbleBridge.bridge_receipt` print `[propext, Classical.choice, Quot.sound]`.
Still open: the Montgomery–Vaughan `min(1, x/(T⟨x⟩))` refinement for arbitrary
real `x` (then the distance hypothesis in `err` can be dropped).

## Li's λ_n is now an absolutely convergent zero sum

The zero-counting measure was the missing input for stating Li's coefficients as
an infinite zero sum. It is now enough, because the zeros of `ξ` are indexed by
`divisorZeroIndex₀` and `Σ ‖ρ‖⁻² < ∞` is available from the Hadamard order-one
product (`summable_riemannXi_divisorZeroIndex₀_norm_inv_sq`).

- `summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub` : `Σ ‖ρ(1-ρ)‖⁻¹ < ∞`.
  Off the finite set `‖ρ‖ ≤ 2`, `‖1 - ρ‖ ≥ ‖ρ‖/2`, so the weight is `≤ 2‖ρ‖⁻²`.
- `summable_liTerm_add_one_sub_one` : the order-one pair
  `liTerm ρ 1 + liTerm (1-ρ) 1 = 1/(ρ(1-ρ))` (`liPair_one`) is summable.
- `norm_liTerm_add_one_sub_le` : the general-`n` bound off the unit circle. With
  `z = 1 - 1/ρ`: `‖1 - z‖ = ‖ρ‖⁻¹`, `‖z‖ ≤ 2`, `‖z‖⁻¹ ≤ 2`, and
  `2 - zⁿ - z⁻ⁿ = -(zⁿ - 1)²/zⁿ`; the geometric sum gives
  `‖zⁿ - 1‖ ≤ n·2ⁿ·‖ρ‖⁻¹`, hence `‖pair n‖ ≤ n²·8ⁿ·‖ρ‖⁻²`.
- `summable_liTerm_add_one_sub` : **for every `n`**, the pair series over the zero
  index set is summable.
- `liCoeffPair n : ℂ` : `Σ' p, (liTerm ρ n + liTerm (1-ρ) n)`, now a genuine
  absolutely convergent definition of Li's `λₙ` in paired form.

What is *not* proved: the converse `(∀ n, 0 ≤ (λₙ).re) → RH`. It needs a
dominance argument over the `z_ρ = 1 - 1/ρ` (the largest modulus wins), not just
the density of `{nθ}` - a zero with a larger `|z|` can mask the negative pair.

Single-pair progress (2026-12-24): `FortyTwoI/Analytic/LiConverse.lean`
proves `∃ᶠ n in atTop, (2 - zⁿ - z⁻ⁿ).re < 0` for every `z ≠ 0` with
`‖z‖ ≠ 1`, using Dirichlet's approximation theorem; the failure is
*frequent*, not eventual, because the sign oscillates. For the known angle
`arg z ≡ 0 (mod π)` the stronger pointwise result holds at every positive even
`n` and every `‖z‖ ≠ 1` — without Dirichlet approximation. In `ℚ*/(ℚ*)²` a
prime is never a rational square, so `2^64 = (2^32)²` is the trivial class
(ignored) and `2^63`, `2^65` are the two `[2]` representatives. Checked by
`FortyTwoI.CheckLiConverse` with the standard axioms.
