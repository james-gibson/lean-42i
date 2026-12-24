> **Status note - read "Current state" first.** This is an append-only log; the
> current-state table below is the live view and the only authoritative one.
> Everything from §1 onward is history: where an entry says "missing", "lacks",
> "not available", "not in Mathlib" or "no residue theorem", that describes the
> moment it was written, not the present state. In particular see "CORRECTION:
> the Z2 count is for `Λ₀`, not for `ξ`" and "CORRECTIONS (review pass)" at the
> end. The route board and §6 predate the Phragmén-Lindelöf and residue work and
> are kept for history only.

---
title: 42i prep plan — analytic core: explicit formula, zero counting, Li converse, Robin
status: prepped (no ledger version published)
shape: research + experiment design (prep) → gated experiment waves
attribution_id: 42i-prep-analytic-core-20261217
created: 2026-12-17
---

# 42i prep plan — the analytic core

> **This is a prep plan, not a ledger version.** It changes no target status on
> `james-gibson/42i`, introduces no custom axiom or `sorry`, and claims no credit
> for upstream theorems. Unproven material from this plan belongs in
> `lean-42i-lab`, never in `lean-42i` or `42i`.

## Current state (2026-12-18)

This is the live view; §1 (the route board) and everything below the progress
log are the append-only history and are superseded where marked.

| track | state | anchor section |
| --- | --- | --- |
| Li | kernel, pair weight, `liCoeff`, RH → `Re λ ≥ 0`; `trivialLiCoeff` is an auxiliary pair sum, **not** a trivial-zero part | `CORRECTIONS (review pass)` |
| zero counting | local counts about `2+Ti` (radii 2, 5/2, 7/2, 6) all `O(log T)`; the `ξ` count `Σ divisor ξ (ball T) ≤ C T (log T + 1)` | `Z2: complete`, `CORRECTION: the Z2 count is for Λ₀` |
| explicit formula | Perron interface, rectangle residue theorem, good height, principal part of `ζ'/ζ`, and `‖ζ'/ζ‖ ≤ C log²T` on `-1 ≤ re ≤ 2` at a good height | `X2: ...`, `Task 5 - complete` in `research-tasks.md` |
| Robin | statement, finite window, Euler chain; R2 stalls at the explicit formula | §2 |
| occupancy | full equivalence lattice, no-go | §2 |
| residual | `ResidualBoundedByPNT` proved (`C = 64`); tightening open | §2 |

**Holds unconditionally** (no `H_bridge`, no `sorry`, no custom axiom):

- the mirror structure and the orbit classification (`ℂ/V₄ ≃ [0,∞)²`, the ring
  about the null point, the centroid `1/2`, charge conservation);
- exactness and limits: `Is42iBalanced P ↔ P ⊆ {re = 1/2}` for mirror-closed `P`,
  and no mirror-invariant predicate decides the side;
- the interface: `H_bridge ↔ RH`, `H_pos ↔ ∀ s, NontrivialZero s → s.re = 1/2`;
- the analytic estimates: strip bound for `ζ`, growth and Phragmén-Lindelöf for
  `stripG`, local and window zero counts, oscillator sums, good height,
  zero-free border, principal part of `ζ'/ζ` at a zero, the `ξ` count, `ζ'/ζ`
  bounded on `re = 2`, the left-region and disc bounds, Landau's local lemma
  applied to `ζ'/ζ` on the segment, and `‖ζ'/ζ(conj s)‖ = ‖ζ'/ζ(s)‖`.

**Conditional:** exactly one proposition, `H_bridge` (equivalent to RH). `H_pos`
and the `h_pos` chain are conditional on it.

**Open:**

- `H_bridge` itself - the barrier. No 42i-native route exists
  (`no_invariant_separates_half`).
- The Perron assembly: the height drift (`t ∈ [T, T+1]` versus `T` in the
  cutoff) and the truncated integral itself. The right edge is done:
  `exists_norm_logDeriv_le_on_Ioc_one_two` gives `‖ζ'/ζ(s)‖ ≤ C/(re s - 1) + C`
  for `1 < re s ≤ 2`, i.e. `O(log x)` on `σ = 1 + 1/log x`.
- A global `N(T) = O(T log T)` for `ζ` from `ξ` (the local counts are done).

**Host and guest.** 42i is generic in the zero predicate (`Is42iBalanced P`),
so the host can host itself at each level: each guest - `ζ`, the Dirichlet pair
`{χ, χ⁻¹}`, in principle a metaplectic or Hecke zero set - is served by proving
its mirror closure and instantiating. The metaplectic guest (Dunn-Radziwill's
setting, Hecke L-functions over `ℚ(ω)`) lacks its L-function API at this pin, so
it can be cited and tested against the host but not hosted yet; their theorem is
also GRH-conditional, so it cannot serve the barrier. The one native contact
point is the theta kernel, which this repo already uses for `Λ₀`.

**Superseded claims** (marked inline where found; the history stays in git):

- §1 "zero counting: none", "explicit formula: none", and "no zero counting, no
  argument principle": superseded - the counts exist and the rectangle residue
  theorem is in the repo (`Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul`).
- `Z2: complete`: the count is for `Λ₀`, not for `ξ` - see
  `CORRECTION: the Z2 count is for Λ₀, not for ξ`.
- `X2: residue status` ("no residue theorem"): superseded by the rectangle
  residue theorem and its use in the contour shift.
- The θ-route constants: not results (`CORRECTIONS (review pass)`).
- The Li split label: not a trivial-zero split (`CORRECTIONS (review pass)`).
- `‖ζ‖ ≤ C |im s|²`: a polynomial strip bound, not the convexity exponent. With
  the current edges the interpolated exponent is `(2 - σ)/2` (3/4 on the critical
  line); the classical 1/4 needs edges at `-δ` and `1+δ`, and
  `TauCeti.PhragmenLindelof.norm_le_mul_rpow_interp_of_isFiniteOrder` is available
  at the pin.

**Pins and attribution.** Lean `v4.36.0`; Mathlib `fc4f59e5`; TauCeti
`d91980bd`; PrimeNumberTheoremAnd `471f10c8`. The port from
`nicholasbulka/li-criterion-rh-equivalence-lean` is Apache-2.0 and its notice is
retained.

Every internal route now converges on the same two missing objects: an
**explicit formula** tying `ψ` to the zeros, and a **zero-counting measure**.
This plan sizes that wall, names the first missing lemma per route, and designs
the experiments that either get past it or prove it blocks.

## 0. `42i-prep` handoff

```text
42i-prep handoff
shape:       prep → gated experiment waves (Tracks L, Z, X, R, P); no ledger release
goal:        push each internal route to its first missing analytic lemma, formalize
             everything on the near side of that lemma, and record the stall honestly

env:         cwd=/Users/dev/projects/lean-42i   repo=james-gibson/lean-42i
             branch=main   toolchain=leanprover/lean4:v4.36.0   mathlib=fc4f59e5
             x_lean=http://127.0.0.1:9092/mcp (PID 69678, lean 4.36.0, commit 611c117b)
             lab_repo=/Users/dev/projects/lean-42i-lab (unproven material goes here only)
             ledger_repo=/Users/dev/projects/42i (43 versions through 0.42.0)
             tick=2026-12-17

sources:     FortyTwoI/{Analytic,WobbleChain,WobbleBridge,Partition}.lean
             docs/SYNTHESIS.md, docs/analysis/findings.md
             upstream RH:      leanprover-community/riemann-hypothesis @ 40e56bab / 7a1b34bf
             upstream Beal/abc: openai/math @ d8a83e95 (audited clean: CI run 50141908997)

next:        Track L, Experiment L1 — the general-n Li pair bound
             |(1 - z^n) + (1 - conj z^n)| ≤ n² · ‖1 - z‖²   (pure algebra + trig)
done-when:   every chosen experiment compiles with zero `sorry`, its receipt prints only
             `[propext, Classical.choice, Quot.sound]`, or it is recorded as a documented
             stall naming the first missing lemma
```

## 1. Route board

> **SUPERSEDED** by "Current state (2026-12-18)" at the top. Kept for history.

| route | current state | first missing lemma |
| --- | --- | --- |
| Li | `liTerm` kernel, pair weight `1/(ρ(1-ρ))`, `liCoeff`, RH→Re λ≥0 | general-n pair bound, summability from density, converse |
| zero counting | none | `N(T) = O(T log T)` (argument principle for ξ) |
| explicit formula | none | Perron inversion of `-ζ'/ζ` with truncation error |
| Robin | statement, finite window, Euler chain | ψ-error term ⇒ extremal σ(n)/n |
| occupancy | full equivalence lattice, no-go | `N₀(T)` growth or a positivity functional |
| residual | `ResidualBoundedByPNT` proven (C = 64) | tightening only (C ≈ 4) |

Mathlib has `Chebyshev.psi` and the weak PNT `ψ ~ x` (Wiener–Ikehara), but no
zero-to-ψ link, no zero counting, and no argument principle.

## 2. Experiment catalogue

`E` = easy / single-file proof, `M` = medium / multi-lemma, `H` = heavy or
research-grade (expected stall).

### Track L — Li

| ID | experiment | hypothesis | falsifiable test | expected | cost |
| --- | --- | --- | --- | --- | --- |
| **L1** | General-n pair bound | `|pair n| ≤ n²·‖1-z‖²` for `‖z‖ = 1`, where `pair n = (1-z^n) + (1-z̄^n)` | In `WobbleBridge.lean`, prove `‖(1 - z^n) + (1 - conj z^n)‖ ≤ n^2 * ‖1 - z‖^2` via `1 - cos x ≤ x²/2` and `θ ≤ π‖1-z‖/2` | **Stalls** — first missing lemma: the unit-circle parametrization `z = exp(θ·I)` (not found as `Complex.exp_arg_mul_I` / `eq_exp_mul_I_of_norm_one`). Available: `Real.mul_le_sin`, `Complex.add_conj`, `Real.abs_sin_add_le` (the `n`-fold sin bound follows by induction). | `M` |
| **L2** | Pair summability from a zero weight | If an enumeration `ρ : ℕ → ℂ` has `Σ ‖ρ k‖⁻² < ∞` then the paired Li series is summable | `Summable (fun k => liTerm (ρ k) n + liTerm (1 - ρ k) n)` from `Summable (fun k => (‖ρ k‖)⁻²)` via L1 | Holds | `M` |
| **L3** | Li converse | `(∀ n, 0 ≤ (λ_n).re)` with the full zero set forces no off-line pair | Single-pair step in `FortyTwoI/Analytic/LiConverse.lean`: `‖z‖ ≠ 1` ⇒ **frequently** (not eventually — the sign oscillates) `Re(2 - zⁿ - z⁻ⁿ) < 0`, via Dirichlet approximation (`exists_nat_abs_mul_sub_round_le`). The full converse still needs dominance over the infinite zero set and simultaneous approximation for finitely many dominant angles. | **Single pair done** (2026-12-24); full converse open | `H` |

### Track Z — zero counting

| ID | experiment | hypothesis | falsifiable test | expected | cost |
| --- | --- | --- | --- | --- | --- |
| **Z1** | Zero-counting abstraction | A `ZeroCount` structure (`N : ℝ → ℕ`, `N(T) ≤ c·T·log T`) yields `Σ ‖ρ(1-ρ)‖⁻¹ < ∞` for the paired enumeration | Define the structure and prove the summability consequence by comparison with `Σ 1/k²` | Holds (abstract) | `M` |
| **Z2** | `N(T)` from ξ | The argument principle on a rectangle gives `N(T) = O(T log T)` | Check Mathlib's rectangle contour API for winding numbers and `ξ`'s order; write `ξ` as an exponential-times-product | **Likely stalls** (no argument principle in Mathlib) | `H` |

### Track X — explicit formula

| ID | experiment | hypothesis | falsifiable test | expected | cost |
| --- | --- | --- | --- | --- | --- |
| **X1** | Perron interface | An explicit formula `ψ x = x - Σ_ρ x^ρ/ρ + E x` implies the von Koch envelope under zero wobble | In `WobbleChain.lean`, define the interface `ExplicitFormula M E` and prove `ExplicitFormula M E → (zero wobble → PrimeSideVonKochBound)`, with `E` an explicit error bound | Holds (interface only) | `M` |
| **X2** | Perron inversion | Mathlib has enough Mellin machinery to invert `-ζ'/ζ` | Inspect `Mathlib/NumberTheory/LSeries/` for Mellin inversion | **Likely stalls** | `H` |

### Track R — Robin

| ID | experiment | hypothesis | falsifiable test | expected | cost |
| --- | --- | --- | --- | --- | --- |
| **R1** | Robin window sharpness | `σ(5040)/(5040 log log 5040) > e^γ`, so the boundary `7!` is an exception too | Prove `e^γ < 1.79` from `γ < 0.581`, then a rational check at 5040 | Holds (needs e^γ bounds) | `M` |
| **R2** | Robin → RH | The criterion implies the line statement | Attempt; document the stall at the explicit formula | **Stalls** (X1 needed) | `H` |

### Track P — residuals and audits

| ID | experiment | hypothesis | falsifiable test | expected | cost |
| --- | --- | --- | --- | --- | --- |
| **P1** | Tighten `ResidualBoundedByPNT` | Five-wide monotone buckets recover `C ≈ 4` for all k | Bucket bounds `G_lo · p_hi · 7 ≤ 6C` with max 20.34 → `C = 4` | Holds | `M` |
| **P2** | Full-closure scan of `openai/math` | The directory scan can be widened to the import closure | Extend the CI workflow to scan every module the build touched | Holds in CI | `M` |

## 3. Presumptions ledger

| ID | presumption | how to settle | status |
| --- | --- | --- | --- |
| **P7** | A zero enumeration with `Σ ‖ρ‖⁻² < ∞` exists. | `N(T) = O(T log T)` ⇒ yes. | **Assumed abstractly** (Z1) |
| **P8** | Mathlib's contour machinery suffices for the argument principle. | Inspect `Complex.integral_boundary_rect*`. | **Open** (Z2 decides) |
| **P9** | The Li converse needs only the pair bound. | L3 attempt. | **Likely refuted** (needs density) |
| **P10** | The upstream bundle stays unbuildable here, so only witness statements are usable. | Operator statement (compute space). | **Assumed** |

## 4. Requirements and gates

| ID | statement | invariant | verifier | gate |
| --- | --- | --- | --- | --- |
| **R5** | Zero-sorry, standard-axiom receipt per module | `sorry_count = 0`; axioms ⊆ `{propext, Classical.choice, Quot.sound}` | `lake build FortyTwoI.Check*` | **G1** |
| **R6** | Unproven material stays in the lab repo | No branch or file of this plan lands in `lean-42i` or `42i` before verification | `git -C ~/projects/lean-42i-lab log` | **G5** |
| **R7** | Upstream proofs remain references/witnesses | No `axiom`/`sorry` stands in for RH, Beal, abc | `grep -rn "^axiom \|sorry" FortyTwoI/` | **G3** |
| **R8** | No ledger version published | Version count stays at 43 through the waves | `ls ~/projects/42i/versions/*.json \| wc -l` | **G4** |

## 5. Waves and gates

1. **Wave L** (Li): `L1` → `L2` → attempt `L3`, record the stall.
2. **Wave Z** (counting): `Z1`, then attempt `Z2`, record the stall if the
   argument principle is absent.
3. **Wave X** (explicit formula): `X1` interface, attempt `X2`, record.
4. **Wave R** (Robin): `R1` sharpness, attempt `R2`, record.
5. **Wave P** (housekeeping): `P1` tightening, `P2` CI scan extension.

Each wave ends with `bin`-style receipts: build the owning `Check*` file and
confirm the axiom line before moving on.

## 6. Next step (exactly one)

> **SUPERSEDED** by "Current state (2026-12-18)": this names L1, which is not the
> current next step.

**Run Wave L, Experiment `L1`** in `FortyTwoI/WobbleBridge.lean`: prove the
general-n Li pair bound
`‖(1 - z^n) + (1 - conj z^n)‖ ≤ n^2 * ‖1 - z‖^2` for `‖z‖ = 1`, using
`Real.one_sub_cos_le` (or `x - x³/6 ≤ sin x`) and `2 * Real.sin (θ/2) = ‖1 - z‖`.
Add it to `bridge_receipt` and re-verify `CheckWobbleBridge.lean`.

## 7. Progress log (2026-12-17)

Receipts: every landed item builds with zero `sorry` and an axiom line of
`[propext, Classical.choice, Quot.sound]`.

| ID | outcome | name in the tree |
| --- | --- | --- |
| L1 | **done** — the pair bound is proved without the unit-circle parametrization: `‖pair n‖ = ‖1 - zⁿ‖²` and the geometric sum give `‖1 - zⁿ‖ ≤ n‖1 - z‖` | `WobbleBridge.liPair_norm_le` |
| L2 | **done in corrected form** — from `Σ‖ρ‖⁻²` *and* `‖1 - 1/ρ‖ = 1`. As stated (no unit-circle hypothesis) it is **false** for `n ≥ 2`: `ρ k = k + 2` has `Σ‖ρ‖⁻² < ∞` but the pair series is harmonic | `WobbleBridge.summable_liPair_of_unit` |
| L3 | **stall, and the named lemma is false** — `‖z‖ ≠ 1` does *not* give eventually `Re(2 - zⁿ - z⁻ⁿ) < 0`; at `z = -2` odd powers are positive. The corrected statement is `∃ᶠ n`, proved only at the witness; the general case needs the density of `{nθ}` | `WobbleBridge.not_eventually_liPair_re_neg`, `frequently_liPair_re_neg` |
| Z1 | **done** — shell partition from a counting function with `N(T) ≤ c·T·log T` | `WobbleBridge.summable_inv_sq_of_count`, `summable_inv_mul_of_count` |
| Z2 | stall (expected): no argument principle in Mathlib | — |
| X1 | **done (interface)** | `WobbleWavePipeline.ExplicitFormula`, `primeSideVonKochBound_of_explicitFormula` |
| X2 | stall (expected): no Perron/Mellin inversion | — |
| R1 | **done** — `e^γ < 1.79` and `log log 5040 < 2.144`, so `7!` is an exception too | `WobbleWavePipeline.robin_seven_factorial_exception` |
| R2 | stall (expected): needs X1's explicit formula | — |
| P1 | **done** — `C = 4` for all cutoffs; four-wide buckets (five-wide peaks at 27.7 > 24) | `WobbleChain.residualBoundedByPNT_four` |
| P2 | not applicable here: it targets the `openai/math` CI, not this repo | — |

Mirror and intentional-false notes: the trivial-zero pair `(-2k, 1+2k)` is
closed under `s ↦ 1-s` and its Li term is real and nonpositive (strictly
negative for `n ≥ 1`); the false statements above are kept in the tree as
proved negations rather than deleted.

### Follow-up: the trivial-zero baseline

The mirror pair `(-2k, 1+2k)` is closed under `s ↦ 1-s`; its Li term is real,
nonpositive at every order and strictly negative for `n ≥ 1`. The trivial part
of the Li sum is the convergent series `trivialLiCoeff n = Σ_k trivialLiTerm n k`
(`Summable`, comparison with `Σ (k+1)⁻²`), and `(trivialLiCoeff n).re ≤ 0`.
> **SUPERSEDED**: the split below is not a valid identity. `trivialLiCoeff`
> (now `auxPairLiCoeff`) is an auxiliary pair sum: `1 + 2(k+1)` is not a zero of
> `ζ`, and Li's `λₙ` sums over non-trivial zeros only. See
> `CORRECTIONS (review pass)`. The original text:
>
> So the Li split is `λ_n = trivialLiCoeff n + liCoeff n` with the explicit part
signed negative: an off-line pair must overcome it, it cannot borrow from it.

### Z2 revisited: Jensen is in Mathlib

The plan assumed Z2 was blocked by the absence of the argument principle. It is
not: Mathlib has Jensen's formula (`MeromorphicOn.circleAverage_log_norm`) and
Jensen's inequality for the divisor (`AnalyticOnNhd.sum_divisor_le`). The
counting step is now formalized:

`sum_divisor_le_of_growth` : for `f` entire with `f 0 ≠ 0`, a circle bound
`‖f z‖ ≤ M ‖z‖` and `log (M R) ≤ A·R·log R + B` give
`Σ divisor f (ball T) ≤ (A·2T·log 2T + B - log‖f 0‖) / log 2`, and
`sum_divisor_le_of_growth'` packages it as `O(T log T)`.

So the only remaining gap for Z2 is the growth bound of `ξ`
(`completedRiemannZeta₀`, already defined and entire in Mathlib): on `|s| = R`,
`log ‖ξ s‖ ≤ A·R·log R + B`. That is where the *other* `log` lives - the one
multiplying `R` in the exponent - and it is why the count is `T log T`, not `T`.

### L3 closed in corrected form

The plan's lemma is false (`not_eventually_liPair_re_neg`), but the corrected
statement is now proved in general:

`frequently_liPair_re_neg_of_norm_ne_one` : for `z ≠ 0` and `‖z‖ ≠ 1`,
`∃ᶠ n, Re (2 - zⁿ - z⁻ⁿ) < 0`.

Two ingredients: `frequently_cos_nat_mul_ge` (`cos (nθ) ≥ 1/2` arbitrarily far
out; rational rotations return to `0`, irrational ones are dense on the circle)
and the polar form `Re (2 - zⁿ - z⁻ⁿ) = 2 - cos (nθ)(‖z‖ⁿ + ‖z‖⁻ⁿ)`, whose
second factor grows off the unit circle. The only extra hypothesis is `z ≠ 0`,
where the pair is constant `2`.

### X2: inversion half closed

Mellin inversion exists in Mathlib (`mellinInv_mellin_eq`), as does the
von Mangoldt L-series (`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`) and the
partial-sum integral representation (`LSeries_eq_mul_integral_of_nonneg`).
Combining them gives Perron's representation in the half-plane of convergence:

`perron_vonMangoldt` : for `Re s > 1`,
`-ζ'/ζ (s) = s · ∫_1^∞ ψ(t) t^{-(s+1)} dt`.

What X2 still cannot get: the contour shift across the pole at `1` and the
zeros, i.e. the explicit formula with truncation error. That needs a residue
theorem on rectangles (not in Mathlib) and vertical-line bounds for `ζ'/ζ`.

### Z2: reduced to one growth estimate

`zeroCount_le_of_xi_growth` now states the whole counting reduction against
Mathlib's own `completedRiemannZeta₀`: if
`‖ξ z‖ ≤ exp (A‖z‖ log‖z‖ + B)` on circles (`A, B ≥ 0`), then the divisor mass in
the ball of radius `T` is `O(T log T)`. It rests on `sum_divisor_le_of_growth'`
(Jensen's inequality at `r = T`, `R = 2T`) and on `completedRiemannZeta₀ 0 ≠ 0`.

So Z2's only missing lemma is the circle growth of `ξ`. Mathlib has no Gamma
bounds on vertical lines (only monotonicity lemmas such as
`norm_Gamma_le_norm_Gamma_add_one`) and no ζ bounds in the critical strip, so
that estimate is not yet formalizable from what is available.

### Z2: Gamma side now available

`norm_Gamma_le_Gamma_re` : `‖Γ s‖ ≤ Γ (re s)` for `re s > 0`, from Euler's
integral; `Gamma_re_le_sqrt_pi` and `norm_Gamma_le_sqrt_pi` bound `Γ` by `√π`
on `1/2 ≤ re ≤ 3/2` by convexity (`convexOn_Gamma`). Phragmén-Lindelöf for
vertical strips is also in Mathlib (`vertical_strip`). What still blocks the
growth estimate of `ξ` is ζ on vertical lines (no norm bound in Mathlib) and the
assembly of the strip argument; the Gamma factors are no longer the obstacle.

### Z2: ζ bounds, first half

`norm_riemannZeta_le_tsum` : for `re s > 1`, `‖ζ s‖ ≤ Σ n^{-re s}` (from the
`LSeries` representation and the norm of `n^{-s}`); `norm_riemannZeta_le_two` :
`‖ζ s‖ ≤ 2` for `re s ≥ 2`, via the `p = 2` series (`hasSum_zeta_nat`,
`bernoulli_two`) and `π < 3.1416`. These are the boundary bounds at `re = 2`
that the Phragmén-Lindelöf strip argument needs. Still missing: the
functional-equation side (`re ≤ -1`, needs Γℝ ratio bounds) and the strip
assembly into `zeroCount_le_of_xi_growth`'s hypothesis.

### Z2: boundary bounds assembled

`norm_completedRiemannZeta₀_le_on_re_three` : on `re s = 3`,
`‖Λ₀ s‖ ≤ 2/π + 5/6` (from `Λ₀ = ζ·Γℝ + 1/s + 1/(1-s)`, the ζ and Γ bounds, and
`‖1/s‖ ≤ 1/3`); `norm_completedRiemannZeta₀_le_on_re_neg_two` transfers it to
`re s = -2` by `Λ₀(s) = Λ₀(1-s)`.

Both boundary lines of a Phragmén–Lindelöf strip are therefore bounded by a
constant. The remaining step is the a priori growth condition that
`vertical_strip` requires inside the strip, which needs a ζ bound in
`-2 ≤ re s ≤ 3` - itself usually proved by a second PL/convexity argument.

### X2: truncation-error endgame

`ExplicitFormulaWithError` carries the classical error shape
`|ψ(x) - x + Σ_{‖ρ‖≤T} x^ρ/ρ| ≤ C x log²x / T` and the zero-sum bound
`|Σ_{‖ρ‖≤T} x^ρ/ρ| ≤ C √x log²T` under zero wobble. Its theorem
`primeSideVonKochBound_of_explicitFormulaWithError` takes `T = √x` and gets
the von Koch envelope: the truncation term becomes `√x log²x`, and the zero
sum is already `√x log²(√x) ≤ √x log²x`.

This is the strongest X statement available without the residue theorem: the
explicit formula itself (the source of both fields) still cannot be proved.

### Z2: real Gamma growth

`Gamma_le_self_pow` : `Γ x ≤ x^x` for `x ≥ 1` (convexity between consecutive
integers plus `Γ(n+1) = n!` and `n! ≤ n^n`), i.e. `log Γ x ≤ x log x`. That is
the second of the three missing inputs for the growth of `ξ`; the remaining one
is the ζ strip bound.

### X2: residue status

> **SUPERSEDED**: the rectangle residue theorem is now in the repo and is used
> by the contour shift.

Upstream check (Mathlib): there is still no residue theorem or argument
principle; Mathlib PR #29588 adds residues at isolated singularities via circle
integrals (holomorphic ⇒ zero residue, simple-pole formula) but is open and is
groundwork only. The PrimeNumberTheoremAnd blueprint likewise treats residue
calculus as a first step. The smallest formalizable version for the explicit
formula is the rectangle with simple poles: subtract `c/(s-ρ)` for each zero and
the pole at `1`, apply Cauchy's rectangle theorem to the remainder, and
integrate `1/(s-ρ)` around the rectangle directly.

### Z2: the θ-route (researched, not yet formalized)

With `ψ(t) = Σ_{n≥1} e^{-πn²t}` and `Λ₀(s) = ∫₁^∞ ψ(t)(t^{s/2} + t^{(1-s)/2}) dt/t`,
`ξ(s) = ½ + ½·s(s-1)·Λ₀(s)` for all `s` (numerically checked by the research
helper at `3+4i`, `½+14.1347i`, `-2.5+i`). Then `|ξ(s)| ≤ ½ + 1.045·R(R+1)·π^{-a}Γ(a)`
with `R = |s|`, `a = max(σ,1-σ)/2 ≤ (R+1)/2`, giving
`|ξ(s)| ≤ exp(½·R·log R + 2.2)` for `R ≥ 2` and `≤ e^{2.87}` for `R ≤ 2`.
This avoids ζ strip bounds entirely; it needs the θ-Mellin identity, which is
not in the repo (Mathlib does have the Jacobi theta function and its modular
transformation, and `completedHurwitzZetaEven` is built from `evenKernel`).
The `|Γ s| ≤ Γ(re s)` bound is only claimed for `re s > 0`, which is how it is
stated here (`norm_Gamma_le_Gamma_re`).

### X2: the Lean landscape

Existing Lean work (researched): PNT+ has `PerronFormula.lean`,
`ResidueCalcOnRectangles.lean` (rectangle residue theorem with simple poles,
and a rectangle argument principle), `ZetaBounds.lean`;
TauCeti's truncated Perron (#47547, merged) and a sharp ψ truncation
(#49268, closed unmerged); Hanke's `analytic-number-theory-lean` v0.4.1 lists
Davenport's explicit formula and (per its README) the von Koch bound under RH
as `NTKB.Davenport.psi_sub_self_le_of_riemannHypothesis`; AIOvernight's
`rh-prime-error` derives von Koch under RH from smoothed ψ and contour shifts.
None of these are dependencies of this repo (different Mathlib pins).

### Z2: complete

> **SUPERSEDED** by "CORRECTION: the Z2 count is for `Λ₀`, not for `ξ`" below:
> the count is not the count of `ζ`'s zeros.

`XiGrowth.completedRiemannZeta₀_divisor_le` : there is `C > 0` with
`Σ divisor Λ₀ (ball T) ≤ C·T·(log T + 1)` for `T ≥ 2`. The chain is
`exists_xi_growth` (`‖Λ₀ z‖ ≤ exp (A‖z‖ log‖z‖ + B)` from the Mellin bound of the
theta kernel, ported from `nicholasbulka/li-criterion-rh-equivalence-lean`,
Apache-2.0) feeding `zeroCount_le_of_xi_growth`. No ζ strip bound and no
Phragmén-Lindelöf case split is used.

### X2: TauCeti's change-of-height bound

TauCeti PR #49279 (merged, Mathlib b19a33db, one Lean release ahead of this
repo) proves the change-of-height bound for the sharp Perron zero sum:
moving the cutoff from `T` to `H ∈ [T, T+1]` changes `Σ zetaZeroMult(ρ) x^ρ/ρ`
by at most `C x log(T+2) / T`, with no requirement that the endpoints avoid
zero ordinates. It rests on a local zero count with multiplicity,
`O(log T)` zeros in a disc of radius 4 about `2 + iT`, from Jensen plus
`ζ'/ζ` bounds near `Re = 2`.

> **SUPERSEDED** by "Current state (2026-12-18)": the local count
> `N(T+1) - N(T) = O(log T)` is now in the tree (radii 2, 5/2, 7/2, 6); for the
> other names see the progress log and the current-state table.

What this repo lacks for it: the local count `N(T+1) - N(T) = O(log T)`
(Z2 gives the global `N(T) = O(T log T)` only), `zetaZeroMult`, and the
`ζ'/ζ` window estimates. The PR is a blueprint, not a portable file, at our
Mathlib pin.

### X2: the Phragmén-Lindelöf strip

`norm_completedRiemannZeta₀_le_on_strip` : for `-2 ≤ re z ≤ 3`,
`‖Λ₀ z‖ ≤ 2/π + 5/6`. This applies `PhragmenLindelof.vertical_strip` with the
two boundary bounds at `re = 3` and `re = -2`; the a priori growth hypothesis is
satisfied by the global order-one bound of Z2 (`exists_xi_growth`), since
`‖z‖ ≤ |im z| + 4` in the strip. The completed zeta is therefore uniformly
bounded on the closed strip, not just on its boundary lines.

### Z2/X2: Stirling on vertical lines

TauCeti is now a dependency at `d91980bd`, the revision pinned by
`google-deepmind/formal-papers` tag `v4.36.0`, which uses the same Mathlib rev
`fc4f59e5` as this repo. At that pin TauCeti has
`Analysis/SpecialFunctions/Gamma/Stirling/Vertical.lean`
(`abs_log_norm_Gamma_vertical_sub_le`, `exists_abs_log_norm_Gamma_vertical_sub_le`)
built on the sector theorem. From it:

`exists_norm_Gamma_bounds` : on `a ≤ re s ≤ b` with `a > 0` and `|im s| ≥ T`,
`c₁ · |im s|^(re s - 1/2) · exp(-π|im s|/2) ≤ ‖Γ s‖ ≤ c₂ · …`.

This closes the "two-sided Stirling" gap named earlier. What remains of the
convexity bound for ζ is the functional-equation factor χ and the strip
assembly; the Γ asymptotics are no longer missing.

### X2/Z2: ζ on the left edge

`exists_norm_riemannZeta_le_on_re_neg_one` : there is `C > 0` with
`‖ζ s‖ ≤ C (|im s| + 1)^{3/2}` on `re s = -1`. From the functional equation at
`1 - s` (`re = 2`), with `‖ζ‖ ≤ 2`, `‖Γ‖` by Stirling on the strip `[3/2,5/2]`,
`‖cos‖ ≤ exp |im|` cancelling `Γ`'s exponential, and the compact range covered
by continuity. Together with `‖ζ‖ ≤ 2` on `re ≥ 2`, this gives the two
boundary bounds of a Phragmén-Lindelöf strip for `ζ`.

### X2: the strip function and its Phragmén-Lindelöf bound

`stripG s = (s - 1) ζ s / (s + 2)³` is the function the strip argument applies
to: the `(s + 2)³` clears the growth near `re = -2` and `s = 1` is removable. The
two edge bounds are `norm_stripG_le_on_re_two` (`‖stripG‖ ≤ 3/8` on `re = 2`,
from `‖ζ‖ ≤ 2`) and `exists_norm_stripG_le_on_re_neg_one` (a constant on
`re = -1`, from the ζ left-edge bound).

`exists_stripG_growth` supplies the a priori hypothesis of
`TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow`: in `-1 < re < 2`,
`stripG` grows at most like `exp (B ‖s‖)`. The proof bounds `Λ₀` on the strip
(`norm_completedRiemannZeta₀_le_on_strip`), bounds the denominator below with
Stirling at `Γ (s/2 + 1)` (`exists_norm_Gamma_bounds` on `[1/2, 2]`) and
`‖π^{-s/2}‖ ≥ π⁻¹`, and absorbs the polynomial factor into `exp`.

`exists_norm_stripG_le_on_closed_strip` : `stripG` is uniformly bounded on
`-1 ≤ re s ≤ 2` by Phragmén-Lindelöf. Feeding that bound to
`norm_riemannZeta_le_of_stripG` gives `exists_norm_riemannZeta_le_on_strip` :
`‖ζ s‖ ≤ C |im s|²` on the strip, away from the real axis. That is the
polynomial strip bound for ζ, with no remaining growth input. It is not the
classical convexity exponent; see the correction below.

### X2: the local zero count, the first consumer of the strip bound

The strip bound now feeds a zero count, not just a statement. On `re = 2`,
`norm_riemannZeta_ge_on_re_two` gives `‖ζ‖ ≥ 2 - π²/6`: the constant term of
the Dirichlet series dominates the tail `Σ_{n≥2} n⁻² = π²/6 - 1`.

With that uniform lower bound at the centre of the disc, Jensen's inequality
(`AnalyticOnNhd.sum_divisor_le`) counts the zeros. On the circle of radius `3`
about `2 + T i` (`T ≥ 5`) the strip bound covers `-1 ≤ re ≤ 2` and
`‖ζ‖ ≤ 2` covers `re ≥ 2`, so the circle maximum is `O(T²)`. The count in the
radius-`5/2` disc is therefore `O(log T)`:

- `exists_local_zero_count_shifted` : the count for `w ↦ ζ (w + 2 + T i)` on
  the disc about `0`;
- `exists_local_zero_count` : the same count for `ζ` on the disc about
  `2 + T i`, by translation invariance of the divisor.

The radius `5/2` is chosen so the disc contains the whole window
`0 ≤ re ≤ 1`, `|im - T| ≤ 1`: the farthest corner is at distance `√5 < 5/2`.
The divisor at a zero is at least `1` (`one_le_divisor_closedBall`, from the
factorization `ζ = (s - ρ) · dslope ζ ρ` and non-negativity of the second
factor's divisor), which needs `ζ` to be locally non-zero away from the pole
(`riemannZeta_not_eventually_zero`, from the identity principle on `{1}ᶜ`).
That turns the divisor count into a count of zeros:

`exists_nontrivialZero_count_le` : for every finite set `S` of non-trivial
zeros in the window, `S.card ≤ K (log T + 1)`.

This is a local count `N(T + 1) - N(T - 1) = O(log T)` in a bounded window, the
input the Perron change-of-height argument needs (Z2 gives only the global
`N(T) = O(T log T)`).

### X2: the zero-side oscillator block

`exists_norm_sum_zeroOscillator_le` : for a finite set `S` of non-trivial zeros
with `|im ρ - T| ≤ 1`, `T ≥ 5` and `x ≥ 1`,

`‖Σ_{ρ ∈ S} x^ρ / ρ‖ ≤ K (log T + 1) x / (T - 1)`.

Each oscillator is `x^ρ = x^re ρ · e^{i im ρ · log x}`, so `‖x^ρ‖ ≤ x` on the
strip; every `ρ` in the window has `‖ρ‖ ≥ T - 1`; and the window count bounds
`S.card`. The block is the unit of the explicit-formula zero sum: dyadically
summing the blocks converts `N(T) = O(T log T)` (or the local count) into a
bound on `Σ_{|im ρ| ≤ T} x^ρ / ρ`.

Summing the blocks: `exists_norm_sum_zeroOscillator_le_of_im_le` groups the
zeros with `5 ≤ im ρ ≤ T` by `k = ⌊im ρ⌋`. The window at height `k + 1` holds
`O(log k)` zeros, each at most `x/k`, so the block is `O(x log k / k)`; the
harmonic bound `Σ_{k ≤ T} 1/k ≤ 1 + log T` (`harmonic_floor_le_one_add_log`)
gives `‖Σ x^ρ/ρ‖ ≤ K x (log T + 1)²`.

`exists_norm_sum_zeroOscillator_le_of_abs_im_le` sums both halves: split
`S` by sign of `im`; the upper half is the statement above, and the lower half
is conjugated (`conj (x^(conj ρ)/(conj ρ)) = x^ρ/ρ` for real `x > 0`, via
`Complex.cpow_conj`) and then counted at positive height.

### X2: a good height

`exists_good_height` : for `T ≥ 5` and a finite set `S` of non-trivial zeros with
`|im ρ - (T + 1/2)| ≤ 1` (the window `[T - 1/2, T + 3/2]`), there is `t ∈ [T, T+1]`
with `|t - im ρ| ≥ 1/(8(C+1))` for every `ρ ∈ S`, where `C = K (log(T + 1/2) + 1)`
bounds the count. The window is centered one half-unit above `T` so it contains
every zero within `δ ≤ 1/2` of `[T, T+1]`, which is what makes the conclusion
usable: `S` must be all zeros in that wider window. Proof: if all the `N + 1`
equally spaced heights `T + k/(N+1)` were within `δ` of a zero, the assignment
would be injective (the heights are more than `2δ` apart), giving
`N + 1 ≤ |S| ≤ N`. This is the height-selection input of a contour shift.

### The constant ledger

Every constant in the X2 chain is an explicit expression of a few base inputs; none
of them is a numeral, because the base inputs are not numerals.

**Base (opaque).** From TauCeti's `exists_abs_log_norm_Gamma_vertical_sub_le a b`
we get `C_Γ` and `T_Γ` for each pair `(a, b)` used: `(3/2, 5/2)` on the left edge
and `(1/2, 2)` for the strip function. Both are existentially quantified
upstream, so no numeral can be extracted without changing TauCeti.

**Derived, in order.**

| theorem | constant |
| --- | --- |
| `exists_norm_Gamma_bounds a b` | `c₁ = √(2π)·e^{-|C_Γ|}`, `c₂ = √(2π)·e^{|C_Γ|}`, `T = max T_Γ 1` |
| `exists_norm_riemannZeta_le_on_re_neg_one` | `C_ζ = max M (c₂/π²)`, `M = sup_{re=-1, |im|≤T} ‖ζ‖` (compact, not numeric) |
| `exists_norm_stripG_le_on_re_neg_one` | `D₋ = 16·C_ζ + 1` |
| `norm_stripG_le_on_re_two` | `3/8` |
| `exists_stripG_growth` | `A = 1`, `B = π/4 + 1`, bound `K_g = 4·(2/π + 11/6)·π/(2c₁)` |
| `exists_norm_stripG_le_on_closed_strip` | `D = max D₋ (3/8)` |
| `exists_norm_riemannZeta_le_on_strip` | `C_s = 27·D` |
| `exists_local_zero_count(_shifted)` | `K_N = (max 2 (log(C_s+2) + 2log2 - log(2-π²/6)) + 1) / log(6/5)` |
| `exists_norm_sum_zeroOscillator_le` | `K_N` |
| `..._of_im_le` | `2·K_N` |
| `..._of_abs_im_le` | `4·K_N` |
| `exists_nontrivialZero_count_le` | `K_N` |
| `exists_good_height` | margin `δ = 1/(8(K_N(log T + 1) + 1))` |

**Where the numerals come from.**

- `3/8`: `‖ζ‖ ≤ 2` on `re = 2` and `‖s + 2‖ ≥ 4`, then `(‖s+2‖+4)·2 ≤ (3/8)‖s+2‖³`.
- `27`: `(3|im s|)³ / |im s| = 27|im s|²`.
- `16`: `2·C·8` from `w·w = |im s|³ ≤ 8‖s+2‖³`, plus one slack.
- `6/5`: `R/r = 3/(5/2)` in Jensen.
- `2 - π²/6`: `1` (the `n = 1` term) minus the tail `π²/6 - 1`.
- `8`: `2·4` in the good-height margin `δ = 1/(4(N+1))` with `N+1 ≤ 2(C+1)`.
- `π/4`: the Gamma exponential `e^{-π|im s|/4}` at `Γ(s/2+1)`, absorbed into `e^{‖s‖}`.

So the chain is explicit *up to* `(C_Γ, T_Γ, M)`. Any numeral in a final statement
would be a claimed bound on TauCeti's Stirling error, which this repo does not own.

### CORRECTION: the Z2 count is for `Λ₀`, not for `ξ`

`completedRiemannZeta₀_divisor_le` counts the zeros of `Λ₀`, and `Λ₀` does **not**
vanish at a non-trivial zero: at such `ρ`, `Λ ρ = 0` and
`Λ₀ ρ = 1/ρ + 1/(1-ρ) = 1/(ρ(1-ρ))` (`completedRiemannZeta₀_ne_zero_of_nontrivialZero`).
So that count is not the count of the zeros of `ζ`, and it does not feed the
Li/Robin tracks.

The correct object is `ξ s = 1/2 + 1/2 s (s-1) Λ₀ s = 1/2 s (s-1) Λ s`
(`riemannXi`, `riemannXi_eq`), whose zeros are the non-trivial zeros
(`riemannXi_eq_zero_of_nontrivialZero`). It is entire, `ξ 0 = ξ 1 = 1/2`, and
`‖ξ z‖ ≤ exp (A' ‖z‖ log ‖z‖ + B')` follows from the `Λ₀` growth
(`exists_riemannXi_growth`). Rerunning the Jensen count on `ξ` gives
`riemannXi_divisor_le` : `Σ divisor ξ (ball T) ≤ C T (log T + 1)`.

Also: `‖ζ‖ ≤ C |im s|²` is a polynomial strip bound, not the convexity exponent;
the good-height margin is `δ = 1/(8(C+1))` with `N+1 ≤ 2(C+1)`, i.e. the
`1/(4(N+1))` argument with slack.

### CORRECTIONS (review pass)

- **The Li split label.** `trivialLiCoeff` is the sum of `liTerm (-2(k+1)) n + liTerm (1 + 2(k+1)) n`. The point `1 + 2(k+1)` is *not* a zero of `ζ` (the trivial zeros are `-2, -4, …`), so this is not "the trivial-zero part of Li's sum" as line 171 says: Li's `λₙ` sums over non-trivial zeros only. The pair is closed under `s ↦ 1 - s`. If the term is an archimedean/explicit part of the arithmetic formula for `λₙ`, it must be named as that, not as a trivial-zero contribution.
- **The explicit-formula interface.** `ExplicitFormulaWithError.err` and `zeroSum_bound` were quantified over all `T ≥ 1`, which is false for `T ≫ x` (Montgomery–Vaughan has a `min(1, x/(T⟨x⟩))` term; Koukoulopoulos carries `log²(xT)/T + log x`). Both fields now require `T ≤ x`; the only use is `T = √x`.
- **The good height in use.** `exists_good_height` avoids only the zeros in `S`. When applying it, `S` must contain every zero with `|im ρ - T| ≤ 1 + δ`; the count should be taken centered at `T + 1/2`.
- **The θ-route constants are not results.** `exp (½ R log R + 2.2)` came from a numerical scan and is unproved. What is formalized is the ported bound with existential `A, B`; the θ-route paragraph is superseded.
- **`‖ζ‖ ≤ C |im s|²` is a polynomial strip bound**, not the convexity exponent.
- **Dependency pins** for the current build: Mathlib `fc4f59e5`, TauCeti `d91980bd`, PrimeNumberTheoremAnd `471f10c8`. The `nicholasbulka` port is Apache-2.0 and its notice must be retained.

### X2: the good height carried into the contour shift

`exists_height_avoiding_border` : for `T ≥ 5` and a finite set `Z` of non-trivial
zeros with `|im ρ| ∈ [T - 1/2, T + 3/2]`, some `t ∈ [T, T+1]` makes the border of
the rectangle `[-1 - t i, 2 + t i]` zero-free. The positive half and the
conjugated negative half are both fed to `exists_good_height` (centered at
`T + 1/2`); a zero `ρ` with `0 < re ρ < 1` can only meet that border at
`im ρ = ±t`.

That border condition is exactly the hypothesis `hZ : ∀ ρ ∈ Z, ρ ∉ RectangleBorder z w`
of `Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul`, the rectangle residue
theorem already in the repo. So the height selection is now wired to the shift;
what is still missing for the explicit formula is the principal-part bookkeeping
of `ζ'/ζ` and the horizontal-segment estimate.

### X2: the principal part of `ζ'/ζ` at a zero

`exists_analyticAt_logDeriv_sub` : if `ρ ≠ 1` and `ζ ρ = 0`, then

`ζ'/ζ - m/(s - ρ)` extends analytically at `ρ`, where `m = analyticOrderNatAt ζ ρ`.

The factorization `ζ z = (z - ρ)^m · g z` with `g` analytic and `g ρ ≠ 0` comes
from `AnalyticAt.analyticOrderAt_eq_natCast`; splitting `logDeriv` across the
product (`logDeriv_mul`, `logDeriv_fun_pow`) leaves `m/(z-ρ) + (logDeriv g) z`,
and `logDeriv g` is analytic at `ρ` because `g ρ ≠ 0`. This is the local
bookkeeping the contour shift needs at every zero: the pole of `ζ'/ζ` is exactly
the divisor term, with no remainder.

### Z2: the `ξ` count is a count of non-trivial zeros

`exists_nontrivialZero_card_le` : for any finite set `S` of non-trivial zeros with
`‖ρ‖ ≤ T`, `S.card ≤ C T (log T + 1)`. The divisor of `ξ` at a zero is at least
`1` (`one_le_divisor_riemannXi_closedBall`), which uses
`false_of_frequently_zero_xi` (identity principle on `ℂ`, `ξ 0 = 1/2`) to rule
out infinite order; the Jensen count `riemannXi_divisor_le` then bounds
`S.card`. This is the statement the `Λ₀` count could not make.

### X2: the two bases of the Klein qubit

`zeroOscillator_pair_re_eq` : for `x ≥ 0` and any `ρ`, the real oscillator sum is
the same whether the four orbit points are paired along `conj` or along
`kleinTumble`:

`(x^ρ/ρ + x^(1-ρ)/(1-ρ)).re = (x^ρ/ρ + x^(1-conj ρ)/(1-conj ρ)).re`.

The two pairings are the two bases of the Klein four-group (`V₄ = Z₂ × Z₂`); the
orbit has one real address (`mem_kleinOrbit_iff`), so the choice of basis cannot
change a real-valued quantity. This is the symmetry bookkeeping, not the analytic
gap: it does not supply a sign or a lower bound for `ζ`.

### X2: the two addresses of the all-ones model

`riemannZeta_sum_eq_eulerProduct` : for `re s > 1`,

`Σ_{n ≥ 1} n^{-s} = ∏_p (1 - p^{-s})⁻¹`.

The all-`n` address is `zeta_eq_tsum_one_div_nat_add_one_cpow` (equivalently
`LSeries_one_eq_riemannZeta`); the prime address is Mathlib's
`riemannZeta_eulerProduct_tprod` (`Mathlib.NumberTheory.EulerProduct.DirichletLSeries`).
A previous note said the analytic Euler product was missing at this pin; that was
wrong, it is upstream, and the repo now imports it and records the identity.

### X2: a full scan closes

`exp_mul_I_add_int_mul_two_pi` : `e^{i(θ + 2πk)} = e^{iθ}` for `k ∈ ℤ`, and
`integral_exp_mul_I` : `∫₀^{2π} e^{iθ} dθ = 0`. A complete turn of the prime
oscillation returns to itself and averages to zero. This is exact periodicity,
not an estimate: it does not shorten the path to `H_bridge`, and `π^e` / `e^π`
are not full turns (they are not rational multiples of `π`).

### X2: where the two mechanisms stop

- **Bounded height (no rotation needed).** `exists_min_norm_riemannZeta`: on a
  compact `K` avoiding the pole and the zeros, `|ζ|` has a positive minimum.
  Compactness suffices; nothing is missing there.
- **Left half-plane (inversion).** `Mathlib`'s
  `riemannZeta_eq_zero_iff_of_re_nonpos` classifies the zeros with `re ≤ 0`:
  they are exactly `-2(n+1)`. The inversion `s ↦ 1-s` plus the Euler product on
  `re ≥ 1` is what makes the left half-plane behave; the trivial zeros are the
  only ones.
- **The middle `0 < re < 1`** is what neither mechanism reaches: the inversion
  preserves the strip and rotation only avoids zeros. A positive lower bound
  for `|ζ|` there is a zero-free region, and the best known ones stop short of
  `1/2`.

### Orbit: forcing `re ≠ 1/2`

`re_ne_half_of_mem_kleinOrbit` : if `s.re ≠ 1/2`, every point of `kleinOrbit s`
also has real part `≠ 1/2`. The scan preserves `Wobble`, so it can never rotate a
point onto the reference line: an off-line point's orbit stays off it, split
across the two sides `σ` and `1 - σ` (the half-turn swaps them, conjugation
keeps them). For a zero this is the counterexample side of the bridge, and the
twin exclusion records the same pair.

### Bridge: the two sides are the same type

`nontrivialZeroAboveEquivBelow` : `{s // NontrivialZero s ∧ 1/2 < s.re} ≃
{s // NontrivialZero s ∧ s.re < 1/2}`, via the mirror `s ↦ 1 - s`. The zeros above
and below the reference line are literally the same type up to the involution, so
no mirror-invariant property can tell them apart - only the accounting (which
side a point is on) can. `H_bridge` is the statement that both sides are empty.

### The reference pair is a pair of turns

`tumble_eq_half_turn` : `tumble s = 1/2 + (s - 1/2)·e^{iπ}`, i.e. the tumble is the
half-turn about `1/2` (multiplication by `-1`). `one_eq_exp_two_pi_mul_I` :
`1 = e^{2πi}`. So the reference pair `{0, 1}` is the two ends of a diameter of the
circle centered at `1/2`, and `0, 1` are expressed by `π` and `e` rather than being
primitive. This ties the Klein involution to the period of the scan; it does not
add arithmetic, since `π` and `e` are the constants already present in the Γ
factor.

### Bridge: the target in explicit form

`h_pos_iff_re_eq_half` : `H_pos ↔ ∀ s, NontrivialZero s → s.re = 1/2`. This is the
literal form of "there are no non-trivial zeros without wobble": `Wobble s = 0`
is `s.re = 1/2`. It is the same proposition as `H_bridge` and as RH
(`h_bridge_iff_zeros_on_line`).

### Frame reference versus null set

The frame reference is the point `0`; the wobble's null set is the line
`re = 1/2`. They are different objects, and the line is derived:
`dist_zero_eq_dist_one` : `dist s 0 = dist s 1 ↔ s.re = 1/2` - the reference line
is the perpendicular bisector of the null point and its tumble partner.

### Strip = wobble band

`wobble_lt_half_of_nontrivialZero` : `0 < re < 1` is `Wobble < 1/2`. So a
non-trivial zero's address has departure strictly inside the band `(-1/2, 1/2)`,
and the bridge is exactly the boundary step from `< 1/2` to `= 0`. The strip
gives the open band; it does not give the sign or the endpoint.

### X2: `ζ'/ζ` on the right edge

`exists_norm_logDeriv_le_on_re_two` : `ζ'/ζ` is bounded (uniformly in height) on
`re = 2`. The ball of radius `1/2` about a point of `re = 2` stays in `re ≥ 3/2`,
where the Dirichlet series bounds `ζ` (`norm_riemannZeta_le_tsum_of_three_halves`,
finite constant `Σ n^{-3/2}`), and `‖ζ‖ ≥ 2 - π²/6` on `re = 2`. Cauchy's
estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) bounds `ζ'`, and
dividing by the lower bound bounds `ζ'/ζ`.

This is one vertical side of the shift. The horizontal segments are still the
gap: there the lower bound for `ζ` is not available.

### Bridge: wobble is conserved

`sum_departure_eq_zero` : on a finite mirror-invariant set `S` of zeros,
`Σ_{ρ∈S} Departure ρ = 0`. An off-line zero is matched by its mirror with the
opposite departure (`departure_one_sub`), so wobble cannot appear on one side
only: the signed displacements balance. The real parts of a mirror pair sum to
`1`, with one on each side of `1/2` - they never leave the strip (`re ≥ 1` is
zero-free), so "wobble" spreads zeros inside `(0,1)`, it does not push them past
`1`.

### 42i: the orbit space is solved

The Klein action `V₄` on `ℂ` is completely classified by the invariant map
`Φ s = (Wobble s, |im s|)`:

- `orbit_eq_fiber` : `kleinOrbit s = {t | Φ t = Φ s}` - the orbits are exactly
  the fibers;
- `exists_wobble_abs_im` : `Φ` is surjective onto the quadrant `[0,∞) × [0,∞)`.

So `ℂ / V₄ ≃ [0,∞) × [0,∞)` as a set, with the reference line `Wobble = 0` as one
edge and the real axis `|im| = 0` as the other. This is 42i's own target, solved
independently of anything about `ζ`. What the classification does *not* say is
where the zeros of `ζ` sit in the quadrant - that is the bridge, and it remains
open.

### Positioning: two personas (durable framing)

Not a result - a framing, kept here so it doesn't get re-litigated in chat.

**Upstream, the set-first persona.**
Starts from the whole object: the completed zeta, the L-functions, the full
analytic apparatus. The proof is a construction *over the entire set*, so it is
large because the set is large. Its virtue is that it proves, and it is the
proof of record. Its cost is that the size hides the shape: the reader cannot
see which part of the proof is the mirror and which is the barrier.

**42i, the null-first persona.**
Starts from the null reference: the frame point `0`, the involution that fixes
`1/2`, and the four-copy orbit. `1/2` is *derived* (`tumble_fixes_iff`,
`tumble_midpoint`, `dist_zero_eq_dist_one`), never assumed. The development is
small because it is a coordinate choice plus exact equivalences - not because
it skips the hard part. The hard part is carried openly as `H_bridge`.

**The honest pitch.**
Upstream *proves the theorem*; 42i *makes the theorem's shape auditable*. Small
is not stronger - it is navigable, and it localizes the difficulty:

- exactness: `Is42iBalanced P ↔ P ⊆ {re = 1/2}` - the reformulation is not a
  weakening;
- completeness: the orbit space is classified (`ℂ/V₄ ≃ [0,∞)²`);
- limit: no mirror-invariant predicate decides the side
  (`no_invariant_separates_half`).

**Where the "built from null" story must stop.**
The null-first choice does explain why the geometry is short: the classification
is a handful of lines once the involution is the primitive. It does *not*
explain away the proof's size upstream, and it does not make the bridge any
closer. The size difference is mostly that 42i assumes the bridge and upstream
discharges it. Any pitch that says "small therefore close" is the crank shape
and should be cut.

### What the tree holds without the bridge

Everything here is proved unconditionally (no `H_bridge`, no `sorry`, no custom
axiom); the bridge appears only as a named hypothesis in the `h_pos` chain and in
`HBridgeRequirements`.

**The mirror structure (42i's own mathematics).**
- `mem_kleinOrbit_iff`, `orbit_eq_fiber` : the orbit is exactly the fiber of
  `(Wobble, |im|)`.
- `exists_wobble_abs_im` : the orbit space is the whole quadrant, `ℂ/V₄ ≃ [0,∞)²`.
- `norm_sub_half_mem_kleinOrbit` : the orbit lies on a circle about the null point.
- `kleinOrbit_centroid`, `sum_departure_eq_zero` : the centroid is `1/2`; signed
  charges balance on any mirror-invariant set.
- `tumble_midpoint`, `dist_zero_eq_dist_one`, `tumble_fixes_iff` : `1/2` is derived
  as the midpoint / bisector / fixed point, not assumed.
- `departure_zero`, `departure_one`, `abs_departure_lt_half_of_nontrivialZero` :
  the charge band and its endpoints.

**Exactness and limits.**
- `is42iBalanced_iff_subset_half` : for every mirror-closed `P`,
  `Is42iBalanced P ↔ P ⊆ {re = 1/2}` - the reformulation is not a weakening.
- `no_invariant_separates_half` : no mirror-invariant predicate agrees with
  one-signedness on the strip.

**The interface (an equivalence, not a claim).**
- `H_bridge ↔ RH` (`h_bridge_iff_zeros_on_line`), `H_pos ↔ ∀ s, NontrivialZero s →
  s.re = 1/2` (`h_pos_iff_re_eq_half`), `nontrivialZeroAboveEquivBelow`
  (the two sides are the same type).

**The analytic estimates (about `ζ`, independent of the bridge).**
- Strip bound on `ζ` (`exists_norm_riemannZeta_le_on_strip`), growth and
  Phragmén-Lindelöf for `stripG`, the local zero count and the `O(log T)` window
  count, the oscillator block and its sum over both halves, the good height, the
  zero-free rectangle border, the principal part of `ζ'/ζ` at a zero, the `ξ`
  zero count, and `ζ'/ζ` bounded on `re = 2`.

**What is not held.** One proposition: `H_bridge`. Everything conditional in the
tree is conditional on it, and it is equivalent to RH. So the held corpus is a
structural audit of RH plus a body of analytic estimates - a different kind of
result from the upstream proof, not a weaker copy of it.

## 42i-prep handoff (next)

```text
42i-prep handoff (next)
shape:       prep → one wave (the Perron rectangle identity) + one decision (the err field)
goal:        state and prove the rectangle identity for -ζ'/ζ(s)·xˢ/s; decide
             the shape of ExplicitFormulaWithError.err; then the truncation error

env:         cwd=/Users/dev/projects/lean-42i   branch=main
             toolchain=leanprover/lean4:v4.36.0  mathlib=fc4f59e5
             TauCeti=d91980bd   PrimeNumberTheoremAnd=471f10c8
             note: TauCeti main is ahead (newer Mathlib) - do not bump

have:        - ζ'/ζ bounded on all three Perron edges (right C/(σ-1)+C, left C log t
               at every height, horizontal C x log²T/T at the assembled height);
             - the principal parts at s = 1 (value γ), s = 0 (-log 2π), s = ρ;
             - the coefficient rectangle residue theorem;
             - ζ'/ζ = P' + Σ'_ρ (1/(z-ρ) + 1/ρ) - 1/z - 1/(z-1) - Γℝ'/Γℝ (re z > 0);
             - the arithmetic Perron formula for Λ and the far half of its error.

next:        (1) split Σ'_ρ at the rectangle over Hadamard.divisorZeroIndex₀ and prove
                 the tail analytic on it (Weierstrass: 1/|z-ρ| ≤ 2/|ρ| and Σ 1/|ρ|² < ∞)
             (2) move 1/z and 1/(z-1) into the coefficient multiset and assemble
                 RectangleIntegral (-ζ'/ζ · xˢ/s) from the coefficient theorem
             (3) DECISION: ExplicitFormulaWithError.err carries C x log²x / T, but the
                 pin's kernel bound is lossy at n = x (Montgomery-Vaughan carry
                 min(1, x/(T⟨x⟩))). Choose: add the min term to the field, or prove
                 a min-style kernel estimate. Nothing downstream can be stated
                 correctly until this is chosen.
             (4) then the truncation error sum and the explicit formula.

done-when:   each item compiles with zero `sorry` and a receipt of
             [propext, Classical.choice, Quot.sound], or is recorded as a stall naming
             the first missing lemma
```

The one decision that should not be deferred is (3): the `err` field currently claims
more than the pin's Perron estimate gives near `n = x`, so the interface has to change
or the kernel estimate has to improve before the explicit formula is stated.

## Progress log (2026-12-18, session)

| ID | outcome | name in the tree |
| --- | --- | --- |
| (3) err decision | **done** — `ExplicitFormulaWithError.err` now requires half-integer `x` (`∀ n : ℕ, 1/2 ≤ |x - (n:ℝ)|`), the form provable from the pin's Perron kernel bound (`TauCeti.norm_truncatedPerron_LSeries_sub_sum_le`, per-term `‖f n‖*(x/n)^c/(π*T*|log(x/n)|)`; the classical Montgomery–Vaughan `min(1,x/(T⟨x⟩))` near-integer carry is absorbed by the distance hypothesis). Added `PrimeSideVonKochBoundOnHalfIntegers` and the half-integer endgame/contradiction chain (`primeSideVonKochBound_of_explicitFormulaWithError`, `resonance_contradicts_vonKochOnHalfIntegers`, `wobble_eq_zero_of_bounds_onHalfIntegers`, `riemann_invariance_42i_of_bounds_onHalfIntegers`). The unrestricted `PrimeSideVonKochBound` still needs a separate `ψ`-monotonicity bridge. | `WobbleWavePipeline.lean` |
| (1) rectangle split | **partial** — three ingredients compiled: `finite_riemannXi_zeroIndex₀_mem_rectangle` (rectangle zeros finite), `norm_one_div_sub_add_one_div_le` (Weierstrass term bound `‖1/(z-ρ)+1/ρ‖ ≤ 2‖z‖/‖ρ‖²` when `2‖z‖ ≤ ‖ρ‖`), `tsum_riemannXi_zeroIndex₀_split_rectangle` (summable tsum split at rectangle into finset + complement). Remaining: tail holomorphy on the rectangle (M-test against `summable_riemannXi_divisorZeroIndex₀_norm_inv_sq`) and packaging for the actual Hadamard term `1/(s-val p)+1/val p` with the `RectangleBorder` exclusion the residue theorem needs. | `WobbleBridge.HadamardRectangle` |
| (2) rectangle assembly | **open** — blocked on (1) tail-holomorphy/decomposition shape. Note: `(-ζ'/ζ(s)) * x^s/s` carries `1/s` both in the `ζ'/ζ` identity and in the Perron multiplier (0-pole care), so the assembly must be stated against the full integrand. | — |
| (4) truncation/explicit formula | **open** | — |

Builds: `~/.elan/bin/lake build FortyTwoI.WobbleWavePipeline` and `~/.elan/bin/lake build FortyTwoI.WobbleBridge` pass (lean v4.36.0). No `sorry` added.

Next (still): close (1) tail-holomorphy + Hadamard-term packaging, then assemble (2) via `rectangleIntegral_multiset_sum_inv_sub_add_mul`.

### Monotonicity bridge: half-integer von Koch ⇒ unrestricted (2026-12-22)

`PrimeSideVonKochBoundOnHalfIntegers` is all the pinned Perron kernel bound
gives. If the prime-counting side `x ↦ M.psiError x + x` is monotone and
nonnegative, any `x` is trapped between the half-integers `⌊x⌋ - 1/2` and
`⌊x⌋ + 3/2`, and the half-integer bound carries over:

- `sqrt_log_sq_add_two_le`: `√(x+2)·log²(x+2) ≤ 8·√x·log²x` for `x ≥ 2`;
- `half_le_sqrt_mul_log_sq`: the von Koch envelope is `≥ 1/2` on `x ≥ 2`;
- `primeSideVonKochBound_of_onHalfIntegers`: the bridge itself;
- for the Chebyshev model (`ψ = Chebyshev.psi`, monotone and nonnegative):
  `chebyshev_psi_monotone`, `chebyshev_psi_nonneg`, and
  `primeSideVonKochBound_chebyshev_of_wobble` - under zero wobble the explicit
  formula with error now yields the **unrestricted** `PrimeSideVonKochBound`.

Receipts: both Check files print `[propext, Classical.choice, Quot.sound]`.
Remaining in the interface: the arbitrary-real-`x` Montgomery–Vaughan
`min(1, x/(T⟨x⟩))` refinement (the `err` field keeps the half-integer distance
hypothesis).

### Li: the zero sum converges (2026-12-23)

The zero-counting measure was the last input needed to state Li's `λₙ` as an
infinite zero sum. Over `divisorZeroIndex₀ riemannXi` with `Σ ‖ρ‖⁻² < ∞` from
the Hadamard order-one product:

- `summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub`:
  `Σ ‖ρ(1-ρ)‖⁻¹ < ∞` (off `‖ρ‖ ≤ 2`, `‖1-ρ‖ ≥ ‖ρ‖/2`);
- `summable_liTerm_add_one_sub_one`: the order-one pair is the Hadamard weight
  `1/(ρ(1-ρ))`;
- `norm_liTerm_add_one_sub_le` and `summable_liTerm_add_one_sub`: for **every**
  `n` the pair `liTerm ρ n + liTerm (1-ρ) n` is summable, with the explicit bound
  `‖pair n‖ ≤ n² 8ⁿ ‖ρ‖⁻²` off the unit circle (`z = 1-1/ρ`,
  `2 - zⁿ - z⁻ⁿ = -(zⁿ-1)²/zⁿ`);
- `liCoeffPair n`: the paired, absolutely convergent `λₙ`.

The Li converse (all `λₙ ≥ 0` ⇒ RH) remains open: it needs a dominance
argument over the `z_ρ`, since the pair with the largest `|z_ρ|` can mask the
negative contribution of a smaller one.

### Li: the single-pair step (2026-12-24)

`FortyTwoI/Analytic/LiConverse.lean` (checked by `FortyTwoI.CheckLiConverse`,
standard axioms only) proves the single-pair blocker of L3 in its correct modal
form — **frequently**, not eventually, since the sign oscillates (e.g. `z = -2`):

- `liPair_re_eq`: `(2 - w - w⁻¹).re = 2 - w.re * (1 + (‖w‖²)⁻¹)`;
- `liPair_re_nonneg_of_norm_eq_one`: unit-circle pairs are nonnegative;
- `cos_nat_mul_frequently_ge_half`: for every real `θ`, `cos (nθ) ≥ 1/2`
  frequently, by Dirichlet's approximation theorem (rational angles use
  multiples of the denominator);
- `re_pow_eq_norm_pow_mul_cos`: `(zⁿ).re = ‖z‖ⁿ cos (n arg z)`;
- `liPair_re_frequently_neg`: for `z ≠ 0` with `‖z‖ ≠ 1`,
  `∃ᶠ n in atTop, (liPair z n).re < 0`.
- `two_lt_add_inv_of_pos_of_ne_one`: `x + x⁻¹ > 2` for `x > 0`, `x ≠ 1`.
- `liPair_re_neg_of_arg_mod_pi_zero` and
  `liPair_re_neg_at_two_pow_63_65_of_arg_mod_pi_zero`: when
  `arg z ≡ 0 (mod π)` and `n` is positive even, `cos (n arg z) = 1` exactly,
  so `(liPair z n).re < 0` for every `‖z‖ ≠ 1` — no Dirichlet approximation
  or high-precision angle needed.
- `two_pow_64_is_rat_sq`, `two_pow_odd_class`, `prime_not_rat_sq`:
  square-class reduction in `ℚ*/(ℚ*)²`. A prime is never a rational square;
  `2^64 = (2^32)²` is the trivial class (ignored), while `2^63 = 2·(2^31)²`
  and `2^65 = 2·(2^32)²` are the same class `[2]`, so the index triple
  collapses to the two representatives `2^63`, `2^65`.
- `liPair_re_neg_of_one_lt_real` and `liPair_re_neg_at_two_pow_63_65`:
  pointwise negativity for a positive real base `a > 1` and every `n ≥ 1`.
- `liPair` is `irreducible_def` so unification at exponents like `2^63` does
  not unfold `z ^ n` into `npowRec` recursion.
- Primes at a variation of `π^e` (three readings):
  - square-class `π^e·q²` (`q ∈ ℚ*`): **at most one** (`at_most_one_prime_pi_pow_e_square_class`,
    by `padicValRat p₁ (p₁/p₂) = 1` odd); zero if `π^e` is irrational (open);
  - phase shifts `π^e + nπ` (`n ∈ ℤ`): **at most one**
    (`at_most_one_prime_pi_pow_e_phase_shift`, by `irrational_pi`), and **none at
    `n = 0`** since `pi_rpow_exp_bounds` proves `22 < π^e < 23`; a hit at
    `n ≠ 0` forces `π^e = p − nπ` transcendental (expected, not proved);
  - asymptotic constant class `O(π^e·n^k)`: **infinitely many** (all primes),
    via `WobbleBridge.pi_rpow_exp_absorbed` and `polyScale_eq_prime`.
- The same results hold with `e^π` in place of `π^e`: the "at most one"
  theorems are generalized over any real constant `c`
  (`at_most_one_prime_square_class`, `at_most_one_prime_phase_shift`) and
  specialized to `exp π`. `exp_pi_bounds` proves `23 < e^π < 24`, so no prime
  lands at the unshifted phase. With Gelfond's theorem (`Irrational (exp π)`,
  classical, not in mathlib), `zero_primes_square_class_of_irrational` makes
  the `e^π·q²` square-class count **unconditionally zero** — unlike `π^e`, whose
  irrationality is open. A prime on `e^π + nπ` with `n ≠ 0` remains open.
- Collapse: `square_class_collapse` puts all nonzero `c·q²` in one class of
  `ℝ*/(ℚ*)²` and `phase_class_collapse` puts all `c + nπ` in one coset of `πℤ`;
  `square_class_primes_subsingleton` and `phase_class_primes_subsingleton`
  bound each class at ≤ 1 prime, and
  `exp_pi_square_class_primes_empty_of_irrational` makes the `e^π` square class
  empty given Gelfond's irrationality.

### Li: finite dominance step (2026-12-24)

`liPair_re_le_of_one_le_norm`, `liPair_re_le_of_dominant`, and
`liPair_sum_re_frequently_neg_of_dominant` prove the finite dominance bound:
with a dominant subset `S` of common modulus `R > 1`, all `1 ≤ ‖z i‖` and
non-dominant `‖z i‖ ≤ r < R`, and the explicit Diophantine hypothesis
`∃ᶠ n, ∀ i ∈ S, 1/2 ≤ cos (n · arg (z i))`, the finite Li sum is frequently
negative. `liPair_sum_re_frequently_neg_of_unique_dominant` discharges the
hypothesis unconditionally when `S` is a singleton (via `cos_nat_mul_frequently_ge_half`).

### Li: multidimensional Kronecker closed (2026-12-24)

`angleErr_frequently_lt` and `cos_nat_mul_frequently_ge_half_fin` prove the
Diophantine input **unconditionally** for any nonempty finite index type `ι`,
with no independence hypothesis on the angles: for every finite family `θ`,
`∃ᶠ n in atTop, ∀ i, 1/2 ≤ cos (n · θ_i)`. Since only approximation of the
*origin* of the torus is needed, mathlib's finite-dimensional Dirichlet
(`exists_pi_nat_abs_mul_sub_lt`) plus a finite-minimum/recurrence split suffices:
either some positive `q` has `q·ξ ∈ ℤ^ι` (all multiples of `q` work), or the
minimum of `angleErr` on `1..M` is positive and a Dirichlet step with error
below that minimum must exceed `M`. This closes the `|S| ≥ 2` gap:
`liPair_sum_re_frequently_neg_of_dominant_unconditional` gives the finite
dominance lemma with no Diophantine hypothesis.

### Li: maximal-modulus subset closed (2026-12-24)

`FortyTwoI/Analytic/LiModulusSubset.lean` proves `zval_norm_le_one_add_inv`
(`‖z_ρ‖ ≤ 1 + ‖ρ‖⁻¹`, triangle inequality) and
`exists_finite_dominant_modulus_subset`: if one zero has `‖z_ρ‖ > 1` (an
off-line zero), choose `B = 2/(‖z_{p₀}‖ − 1)` so `1 + B⁻¹ < ‖z_{p₀}‖`; the
finitely many zeros with `‖ρ‖ ≤ B` (`finite_divisorZeroIndex₀_subtype_norm_le`)
attain the global maximum `R > 1` on a finite nonempty subset `S`, and every
other zero has `‖z_ρ‖ ≤ r < R`. The maximal-modulus subset of the infinite zero
set is therefore finite and strictly separated.

### Li: infinite-sum assembly (2026-12-24)

`FortyTwoI/Analytic/LiConverseAssembly.lean` proves `pairOf_eq_liPair`
(`liTerm ρ n + liTerm (1−ρ) n = liPair (1 − 1/ρ) n`), the explicit finite
bound `pairOf_sum_frequently_le_of_dominant`, and `li_converse_of_tail_small` /
`li_converse_xi`: via `Summable.sum_add_tsum_subtype_compl` on
`summable_liTerm_add_one_sub`, if the complement tail of `liCoeffPair n` is
eventually `≤ (1/4)·Rⁿ` in real part absolute value, an off-line zero forces
some `(liCoeffPair n).re < 0` — i.e. Li's positivity fails.

### Li: tail estimate and converse closed (2026-12-24)

`FortyTwoI/Analytic/LiTail.lean` closes the full converse without quantitative
zero counting:

- `nontrivialZero_of_zeroIndex` / `zeroIndex_im_ne_zero`: every `ξ` zero index
  is a nontrivial `ζ` zero in the strip with nonzero imaginary part.
- `w_norm_le`: `w_ρ = max(‖z_ρ‖, ‖z_ρ‖⁻¹) ≤ 1 + 2/‖ρ‖²` for `‖ρ‖² ≥ 2`.
- `pairOf_norm_le`: `‖pairOf p n‖ ≤ n²(1 + 2/‖ρ‖²)^{3n}‖ρ‖⁻²`.
- `tail_eventually_le`: from `Σ ‖ρ‖⁻² < ∞`, split zeros at `‖ρ‖² < T` (finite),
  `T ≤ ‖ρ‖² ≤ 18n` (base `q = (1+2/T)³ < R`), and `‖ρ‖² > 18n` (`u^{3n} ≤ 2`);
  each piece is `o(Rⁿ)`, so the complement tail is eventually `≤ (1/4)Rⁿ`.
- `exists_finite_dominant_wval_subset`, `liPair_re_le_of_wval_eq` (mirror
  symmetry `arg z⁻¹ = ±arg z`), and `li_converse_full`:
  `(∀ n, 0 ≤ (liCoeffPair n).re) → ∀ p, Wobble (ρ_p) = 0` — Li's converse for
  the `ξ` zero set.
- `liCoeffPair_re_nonneg_of_all_wobble_zero` and `li_criterion_iff_wobble_zero`:
  the easy direction (`‖z_ρ‖ = 1` ⇒ every pair nonnegative, summed by
  `Complex.reCLM.map_tsum` on `summable_liTerm_add_one_sub`) gives the full
 Li criterion equivalence `(∀ n, 0 ≤ (liCoeffPair n).re) ↔ (∀ p, Wobble (ρ_p) = 0)`.
  Standard axioms; `H_bridge` and `riemann-invariance-42i` remain open
  (λₙ ≥ 0 is not established).
- `exists_zeroIndex_eq_of_nontrivialZero` (via `analyticOrderAt_ne_top_of_isPreconnected`
  and `divisor_univ_eq_analyticOrderNatAt_int`) and `li_criterion_iff_RhStatement`:
  `(∀ n, 0 ≤ (liCoeffPair n).re) ↔ RhStatement`, applying Li's criterion directly
  to the ledger's RH statement. Neither side is asserted; `H_bridge` is not
  added as an axiom.

### Euler-two nominal axis (2026-12-24)

`FortyTwoI/Analytic/EulerTwo.lean`: Euler's rotation
`exp (π · i) = −1` used as the exponent of `2` gives
`2 ^ exp (π · i) = 2⁻¹ = 1 / 2` — the nominal axis. At that point
`Wobble = 0`, `Departure = 0`, `reflect` and `kleinTumble` both fix it.
This is a coordinate identity locating the point where `RhStatement` asks
every nontrivial zero to sit; it is not a proof that zeros sit there.

### Quarter turn and `cos = 0` (2026-12-24)

Half of Euler's rotation is the quarter turn `exp (π·i/2) = i` with
`cos (π/2) = 0` (`half_euler_rotation`, `cos_half_euler_zero`). This is the
positive extreme, not zero wobble: `liPair_re_eq_two_of_cos_zero` shows that at
`‖z‖ = 1` with `cos (n·arg z) = 0`, `(liPair z n).re = 2`, whereas negative
dominance requires `cos (n·arg z) ≥ 1/2`. It aligns with
`QuarterTurn.no_quarterTurn_preserves_strip`: the quarter turn `±i` is not a
symmetry of the critical strip.

### Six-fold and higher folds (2026-12-24)

`zeta6_cos`: `cos(π/3) = 1/2` (not 0), and `zeta6_half`:
`(exp(πi/3) + exp(−πi/3))/2 = 1/2` — the six-fold rotation averages onto
the nominal axis, the `half_via_e_and_pi` identity from the shadow notes.
`no_fold_gt_two_preserves_strip` generalizes `no_quarterTurn_preserves_strip`:
for any `a^n = 1` with `0 < n` and `a² ≠ 1` (fold 6, fold 7, 7/6, …), `a`
has nonzero imaginary part, so `s ↦ a·s + b` sends the vertical strip outside
itself. Only the half-turn `±1` survives; no finite fold > 2 gives a strip
symmetry or zero wobble.

### Seam 7/13 and 14/13 (2026-12-24)

`strip_symm_of_re_formula`: a map with `(f s).re = 2a − s.re` preserves the
critical strip `(0,1)` iff `a = 1/2`. So seam `7/13` (duality-pair sum
`L + R = 14/13`) is free as plane geometry but not a strip symmetry;
`seam_7_13_not_strip_symm` gives the witness `1/100 ↦ 1387/1300 > 1`.
Nothing is gained at `14/13` toward `RhStatement`.

### Opposing tans and rotation by e (2026-12-24)

`opposing_tans_cancel`: `tan x + tan (−x) = 0` identically, so two opposing
tan groups cancel algebraically and carry no zero-locus information alone.
`tan_pi_div_e_ne_one`: replacing `4` by `e` in `tan(π/4) = 1` does not give
`tan = 1` (`arctan` injectivity on `(−π/2, π/2)` plus `2 < e < 3`). Trivial
zeros remain `−2(n+1)` and nontrivial zeros the strip `0 < re < 1`
(`zero_locus_partition`); no tan identity connects a rotation by `e` to that
classification. The shadow `PhaseRHLink` (tan phase ↔ RH) stays unproved.
