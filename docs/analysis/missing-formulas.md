# Missing formulas for the analytic core

Collected from primary sources for the three remaining gaps: the explicit
formula (X2/R2), the growth of ξ (Z2), and Γ/ζ estimates on vertical lines.
Each entry gives the formula, the source that owns it, and what it unlocks.

## 1. The von Mangoldt explicit formula

For `x > 1` not a prime power (and with `ψ₀` the half-value convention at jumps):

```
ψ₀(x) = x - Σ_ρ x^ρ/ρ - ζ'(0)/ζ(0) - ½ log(1 - x⁻²)
```

where the sum is over the nontrivial zeros. Source: von Mangoldt 1895; the
statement `ψ₀(x) = x - Σ x^ρ/ρ - ζ'(0)/ζ(0) - ½log(1-x⁻²)` is quoted on the
[Chebyshev function](https://en.wikipedia.org/wiki/Chebyshev_function) page and
in Davenport, *Multiplicative Number Theory*, Ch. 17.

**Truncated form with error (the X2 target).** For `|T|` cut at height `T`:

```
ψ(x) = x - Σ_{|γ| ≤ T} x^ρ/ρ + E(x, T),     E(x, T) = O(x log²x / T)
```

Source: the introduction of *[On the error term in the explicit formula of
Riemann–von Mangoldt](https://arxiv.org/abs/2111.10001)*, which quotes the
standard bound (1.2) from the literature and cites Davenport Ch. 17; it also
reviews Goldston's 1983 improvement of the error term.

**What this gives us.** `ExplicitFormulaWithError` already carries exactly the
shape `x log²x / T`, and its endgame (`primeSideVonKochBound_of_explicitFormulaWithError`)
turns `T = √x` into the von Koch envelope. So the formula above is the single
remaining analytic input for X1/X2 and for R2.

## 2. Zero counting

```
N(T) = (T/2π) log(T/2πe) + 7/8 + S(T) + O(1/T)
```

Source: Riemann–von Mangoldt; quoted with this precise form in the introduction
of *[Explicit extreme values of the argument of the Riemann zeta-function](https://arxiv.org/abs/2510.14309)*.
In particular `N(T) = O(T log T)`, which is the Z2 target, and `N(T) ~ (T/2π) log T`
is the "other log" that makes the count `T log T` rather than `T`.

## 3. Convexity bound for ζ in the strip

With `μ(σ) = inf{ξ : ζ(σ+it) = O(|t|^ξ)}` and `μ` convex:

```
μ(σ) ≤ (1-σ)/2      (0 ≤ σ ≤ 1),     i.e. ζ(σ+it) = O(t^{(1-σ)/2} log t)
```

Source: the convexity argument (`μ` is convex, `μ(0) = μ(1) = 0`) is standard;
it is stated e.g. in the *[Zero free regions](https://teorth.github.io/expdb/blueprint/zerofree-chapter.html)*
chapter of the Analysis of the Riemann Hypothesis blueprint ("Thanks to the
convexity bound μ(σ) ≤ (1-σ)/2"). Explicit versions with constants:
*[Explicit bounds on ζ(s) in the critical strip and a zero-free region](https://arxiv.org/abs/2301.03165)*,
and Ford's `ζ(σ+it) ≤ 76.2 |t|^{4.45(1-σ)^{3/2}} log^{2/3}|t|` for
`1/2 ≤ σ ≤ 1`, `|t| ≥ 3` (Kevin Ford, *Vinogradov's integral and bounds for the
Riemann zeta function*, Proc. LMS 85 (2002), 565-633,
[doi:10.1112/S0024611502013655](https://doi.org/10.1112/S0024611502013655),
[arXiv:1910.08209](https://arxiv.org/abs/1910.08209)).

**What this gives us.** On `-2 ≤ Re s ≤ 3` this bounds `|ζ(s)|` by a polynomial
in `|Im s|`, which is exactly the a priori growth hypothesis that
`vertical_strip` needs in Z2's remaining step.

## 4. Gamma on vertical lines (Stirling)

```
|Γ(σ + it)| ~ √(2π) |t|^{σ-1/2} e^{-π|t|/2}      (|t| → ∞)
log Γ(σ+it) = (σ+it-1/2) log(σ+it) - (σ+it) + ½log(2π) + O(1/|σ+it|)
```

Source: standard Stirling asymptotics (see e.g. the [RH technical report](https://seoulinside.substack.com/p/riemann-hypothesis-technical-report)
quoting the form, or any analytic number theory text). For real `x > 0`, the
sharper elementary bound `Γ(x+1) < √(2π) x^{x+1/2} e^{-x+1/(12x)}` is also
standard ([Stirling bound for Γ](https://ar5iv.labs.arxiv.org/html/1003.0511)).

**What this gives us.** The ratio `Γℝ(1-s)/Γℝ(s)` that appears when the
functional equation is used to move `ζ` from `Re ≤ -1` to `Re ≥ 2`.

## 5. Where each formula lands in the plan

| gap | formula needed | source |
| --- | --- | --- |
| X2 / R2 | `ψ(x) = x - Σ_{|γ|≤T} x^ρ/ρ + O(x log²x/T)` | Davenport Ch. 17; arXiv 2111.10001 |
| Z2 | `N(T) = O(T log T)`; `ζ(σ+it) = O(t^{(1-σ)/2} log t)`; Stirling for Γ | arXiv 2510.14309; convexity bound; Stirling |
| X2 residue step | argument principle / residue theorem on a rectangle | still not in Mathlib (Cauchy rectangle theorem only; Mathlib PR #29588 adds residues at isolated singularities but is open and has no residue theorem) |

## 6. Status

The formulas are collected; the formalization limit is unchanged:

- X2's explicit formula needs a residue theorem and the argument principle,
  neither in Mathlib. The smallest formalizable version is the special case:
  a rectangle with simple poles (the zeros `ρ` and the pole at `1`), subtracting
  the principal part `c/(s-ρ)`, applying Cauchy's rectangle theorem to the
  remainder and integrating `1/(s-ρ)` directly.
- Z2's growth estimate needs the strip bound for ζ, which the convexity
  argument above supplies on paper and which could now be formalized using
  `vertical_strip` (Mathlib) plus the already-landed Γ and ζ half-plane bounds.
