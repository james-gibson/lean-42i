-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5, FortyTwoI namespace)
-- from openai/math@a2bbc6f `lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean`
-- (Apache-2.0, OpenAI). Family 384, declarations
-- `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` and
-- `OAI.NumberTheory.ERH.extended_riemann_hypothesis`.
-- Statement bridge for adversarial testing of 42i invariants; NOT a proof of the
-- external theorem, NOT a 42i verified record, NO priority claim over external work.
-- The final `sorry` theorems are replaced by `def ... : Prop` carrying the exact
-- statements; zero sorry and standard axioms only.

import Mathlib

/-!
# Riemann Hypothesis and its generalizations

The Riemann Hypothesis asserts that all non-trivial zeros of the Riemann zeta function
`ζ(s)` have real part `1/2`. The Generalized Riemann Hypothesis extends this to
Dirichlet `L`-functions of primitive Dirichlet characters, and the Extended Riemann
Hypothesis to Dedekind zeta functions of number fields.

*References:*
- [The Clay Institute](https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf)
- [Wikipedia: Riemann hypothesis](https://en.wikipedia.org/wiki/Riemann_hypothesis)
- [Wikipedia: Dedekind zeta function](https://en.wikipedia.org/wiki/Dedekind_zeta_function)
- J. Neukirch, *Algebraic Number Theory*, Springer (Grundlehren 322), 1999, Chapter VII, §5.
- D. A. Marcus, *Number Fields*, Springer (GTM 81), 1977, Chapter VII.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory

namespace ExtendedRiemannHypothesis

/-- The **Riemann Hypothesis**: all non-trivial zeros of the Riemann zeta function have real
part `1/2`, excluding `s = 1` and the trivial zeros `-2(n+1)`. Uses Mathlib's
`RiemannHypothesis`. -/
def riemannHypothesis : Prop := RiemannHypothesis

end ExtendedRiemannHypothesis

namespace GRH

open scoped Classical

/-- Let `χ` be a Dirichlet character; `trivialZeros` is the set of trivial zeros of the
Dirichlet `L`-function of `χ`, always a set of non-positive integers. -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- The **Generalized Riemann Hypothesis** asserts that all non-trivial zeros of the Dirichlet
`L`-function `L(χ, s)` of a primitive Dirichlet character `χ` have real part `1/2`. -/
def generalized_riemann_hypothesis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ) : Prop :=
  s.re = 1 / 2

end GRH

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: holomorphic away from `s = 1`
and agreeing with the Dedekind zeta series on `Re s > 1`, where that series converges. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field `K`: every zero of (the analytic
continuation of) the Dedekind zeta function `ζ_K` in the critical strip `0 < Re s < 1` has
real part `1/2`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- The **Extended Riemann Hypothesis**: for every number field `K`, all zeros of the Dedekind
zeta function `ζ_K` in the critical strip have real part `1/2`. -/
def extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ExtendedRiemannHypothesis K

end ERH

end OAI.NumberTheory
