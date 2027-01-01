import FortyTwoI.LanglandsZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Step 5 falsifier: unit local data + functional equation do not force the barrier

The Langlands-side GRH arguments in `constantterm/gln`'s `Challenge.lean` pass
through Ramanujan/temperedness (`Model.Ramanujan`, `:23632`, Satake parameters of
norm 1) and purity (`Field.PureRepresentations`, `:24284`). A natural 42i bridge
would try to discharge `left_barrier` from such local bounds plus the completed
functional equation.

That bridge is false at the level of a `CompletedLFunction`: the symmetrized
product of two degree-one Euler factors with unit local data,
`Λ s = (1 - exp (-s)) * (1 - exp (-(1 - s)))`, satisfies the same functional
equation (`ω = 1`) and real-coefficient clauses as `completedZetaCarrier`, has
unit-modulus local parameter at its zero `s = 2πi`, and yet has a zero at
`Re s = 0`, strictly left of the nominal plane.

What kills it is not the local bound: the missing ingredient is the *global*
Euler-product / purity theorem that identifies the completed L-function with an
automorphic or motivic L-function (`Model.Riemann`, `:23629`). This file also
records the exact totalized-value obligation (P10) on `completedZetaCarrier`.

No `sorry`, no new axiom, no claim about RH.
-/

namespace FortyTwoI.LanglandsBridgeObstruction

open FortyTwoI.Plane
open FortyTwoI.LanglandsCarrier
open FortyTwoI.LanglandsZeta

/-- The symmetrized product of two unit-local-data degree-one Euler factors. -/
noncomputable def eulerΛ (s : ℂ) : ℂ :=
  (1 - Complex.exp (-s)) * (1 - Complex.exp (-(1 - s)))

/-- `Λ (1 - s) = Λ s` by commutativity of multiplication. -/
theorem eulerΛ_one_sub (s : ℂ) : eulerΛ (1 - s) = eulerΛ s := by
  unfold eulerΛ
  ring_nf

/-- Real coefficients, from `Complex.exp_conj`. -/
theorem eulerΛ_conj (s : ℂ) : eulerΛ (starRingEnd ℂ s) = starRingEnd ℂ (eulerΛ s) := by
  unfold eulerΛ
  simp only [map_mul, map_sub, map_one]
  rw [← Complex.exp_conj (-s), ← Complex.exp_conj (-(1 - s))]
  simp

/-- The symmetrized Euler-factor carrier `CompletedLFunction` with `ω = 1`. -/
noncomputable def eulerCarrier : CompletedLFunction where
  Λ := eulerΛ
  ω := 1
  ω_ne_zero := by norm_num
  fe := by
    intro s
    rw [one_mul]
    rw [eulerΛ_one_sub, eulerΛ_conj]
    simp
  real_coeff := eulerΛ_conj

/-- Its zero at `s = 2πi`, from `exp(-2πi) = 1`. -/
theorem eulerCarrier_off_line_zero : ZeroSet eulerCarrier (2 * (Real.pi : ℂ) * Complex.I) := by
  unfold ZeroSet eulerCarrier eulerΛ
  simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]

/-- The local parameter at that zero has norm 1 (the Ramanujan/Satake unitary bound). -/
theorem eulerCarrier_local_norm_one :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I))‖ = 1 := by
  rw [Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

/-- The zero lies strictly left of the nominal plane. -/
theorem eulerCarrier_zero_re_zero : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp

/-- Non-implication: unit local data and the completed functional equation do not
    imply the left barrier. -/
theorem unit_local_data_not_sufficient :
    ∃ F : CompletedLFunction, ∃ s : ℂ,
      ZeroSet F s ∧ ‖Complex.exp (-s)‖ = 1 ∧ s.re ≠ 1 / 2 := by
  refine ⟨eulerCarrier, 2 * (Real.pi : ℂ) * Complex.I, ?_, ?_, ?_⟩
  · exact eulerCarrier_off_line_zero
  · exact eulerCarrier_local_norm_one
  · rw [eulerCarrier_zero_re_zero]
    norm_num

/-- P10: Mathlib's totalized `completedRiemannZeta` satisfies `Λ 0 = Λ 1`. -/
theorem completedZeta_zero_eq_one : completedRiemannZeta 0 = completedRiemannZeta 1 := by
  simpa using completedRiemannZeta_one_sub 1

/-- P10: `CompletedZetaLeftBarrier` forces the totalized value at `1` to be nonzero,
    since `Λ 0 = Λ 1` would otherwise put a zero at `Re 0 = 0 < 1/2`. -/
theorem leftBarrier_imp_completedZeta_one_ne_zero (hb : CompletedZetaLeftBarrier) :
    completedRiemannZeta 1 ≠ 0 := by
  intro h1
  have h0 : CompletedZetaZeroSet 0 := by
    change completedRiemannZeta 0 = 0
    rw [completedZeta_zero_eq_one]
    exact h1
  have hb0 := hb 0 h0
  norm_num at hb0

end FortyTwoI.LanglandsBridgeObstruction
