import FortyTwoI.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


/-!
# Euler-periodicity: `u(x,t) = u(x + e_j, t)` rewritten as Euler identity (`0.27.0`)

`eulerPhase s = exp(2π i s)` is the phase of the fundamental spatial mode along
a basis axis `e_j`; `eulerMode j a (x,t) = a t * eulerPhase (x j)` is that mode.

- Euler's identity: `exp(π i) + 1 = 0`, so `eulerPhase (1/2) = -1`.
- Quarter-step `s = 1/4` is `+i` (one 90° tick); going to `1` returns `+1`.
- A `(1/2) e_j` shift inverts the mode: `eulerMode (x + (1/2)e_j) = - eulerMode x`,
  and `eulerMode (x + (1/2)e_j) + eulerMode x = 0`.
- Two half-steps are one unit step: `(1/2)e_j + (1/2)e_j = e_j`; the full shift is
  periodic: `eulerMode x = eulerMode (x + e_j)`, i.e. `u(x,t) = u(x + e_j, t)`.

This is `u(x, t) = u(x + e_j, t)` written through Euler's identity: the half-shift
carries the sign flip `e^(π i) = -1`, and two of them square back to `+1`. It is a
spatial-periodicity / Fourier statement, not a ζ/RH claim. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.EulerPeriodicity

open Complex

/-- Standard basis vector `e_j` in `ℝ^n`. -/
noncomputable def basisVec {n : ℕ} (j : Fin n) : Fin n → ℝ :=
  Pi.single j 1

/-- Half-step basis vector `(1/2) e_j` in `ℝ^n`. -/
noncomputable def halfBasisVec {n : ℕ} (j : Fin n) : Fin n → ℝ :=
  Pi.single j (1 / 2)

/-- Euler phase at fraction `s`: `exp(2π i s)`. -/
noncomputable def eulerPhase (s : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * s)

/-- Euler's identity: `e^(iπ) + 1 = 0`. -/
theorem euler_identity :
    Complex.exp (Real.pi * Complex.I) + 1 = 0 := by
  rw [Complex.exp_pi_mul_I]
  ring

/-- Quarter-period (1 tick, `s = 1/4`) is `+i`. -/
theorem eulerPhase_quarter :
    eulerPhase (1 / 4 : ℂ) = Complex.I := by
  unfold eulerPhase
  have h : (2 : ℂ) * Real.pi * Complex.I * (1 / 4 : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I := by
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Half-period (the 42i nominal center `s = 1/2`) is `e^(iπ) = -1`. -/
theorem eulerPhase_half :
    eulerPhase (1 / 2 : ℂ) = -1 := by
  unfold eulerPhase
  have h : (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I := by
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- Half-period phase satisfies Euler's identity `eulerPhase (1/2) + 1 = 0`. -/
theorem eulerPhase_half_add_one :
    eulerPhase (1 / 2 : ℂ) + 1 = 0 := by
  rw [eulerPhase_half]
  ring

/-- Full unit period (`s = 1`, i.e. `2 * (1/2)`) is `(e^(iπ))^2 = 1`. -/
theorem eulerPhase_one :
    eulerPhase 1 = 1 := by
  unfold eulerPhase
  have h : (2 : ℂ) * Real.pi * Complex.I * 1 = 2 * Real.pi * Complex.I := by
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Two half-steps equal the full unit basis vector: `(1/2) e_j + (1/2) e_j = e_j`. -/
theorem two_halfBasisVec {n : ℕ} (j : Fin n) :
    halfBasisVec j + halfBasisVec j = basisVec j := by
  ext k
  simp only [halfBasisVec, basisVec, Pi.add_apply]
  by_cases h : k = j
  · subst h
    simp [Pi.single_eq_same]
    ring
  · simp [Pi.single_eq_of_ne h]

/-- Fundamental spatial mode along coordinate `j`: `u(x, t) = a(t) * eulerPhase (x j)`. -/
noncomputable def eulerMode {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  a t * eulerPhase (x j : ℂ)

/-- Euler phase addition: shifting by `s₁ + s₂` multiplies phases. -/
theorem eulerPhase_add (s₁ s₂ : ℂ) :
    eulerPhase (s₁ + s₂) = eulerPhase s₁ * eulerPhase s₂ := by
  unfold eulerPhase
  rw [← Complex.exp_add]
  ring_nf

/-- At the 42i half-step `(1/2) e_j`, the mode inverts by Euler's identity (`e^(iπ) = -1`). -/
theorem eulerMode_half_shift {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    eulerMode j a (x + halfBasisVec j) t = - eulerMode j a x t := by
  unfold eulerMode halfBasisVec
  simp only [Pi.add_apply, Pi.single_eq_same, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [eulerPhase_add, eulerPhase_half]
  ring

/-- Half-step Euler sum vanishes: `u(x + (1/2)e_j, t) + u(x, t) = 0`. -/
theorem eulerMode_half_shift_sum_zero {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    eulerMode j a (x + halfBasisVec j) t + eulerMode j a x t = 0 := by
  rw [eulerMode_half_shift]
  ring

/-- At the full unit shift `e_j`, the mode is periodic: `u(x, t) = u(x + e_j, t)`. -/
theorem eulerMode_unit_periodic {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    eulerMode j a x t = eulerMode j a (x + basisVec j) t := by
  unfold eulerMode basisVec
  simp only [Pi.add_apply, Pi.single_eq_same, Complex.ofReal_add, Complex.ofReal_one]
  rw [eulerPhase_add, eulerPhase_one, mul_one]

/-- Periodicity rewritten directly in Euler form: `u(x + e_j, t) + e^(iπ) u(x, t) = 0`. -/
theorem eulerMode_unit_shift_euler_zero {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) :
    eulerMode j a (x + basisVec j) t + Complex.exp (Real.pi * Complex.I) * eulerMode j a x t = 0 := by
  rw [← eulerMode_unit_periodic, Complex.exp_pi_mul_I]
  ring

/-- The Euler-periodicity layer: Euler's identity, the quarter/half/full phase steps,
and the rewritten `u(x, t) = u(x + e_j, t)` as a vanishing half-step sum. -/
structure EulerPeriodicityLayer : Prop where
  euler_identity : Complex.exp (Real.pi * Complex.I) + 1 = 0
  eulerPhase_quarter : eulerPhase (1 / 4 : ℂ) = Complex.I
  eulerPhase_half : eulerPhase (1 / 2 : ℂ) = -1
  eulerPhase_half_add_one : eulerPhase (1 / 2 : ℂ) + 1 = 0
  eulerPhase_one : eulerPhase 1 = 1
  two_halfBasisVec : ∀ {n : ℕ} (j : Fin n),
    halfBasisVec j + halfBasisVec j = basisVec j
  eulerPhase_add : ∀ s₁ s₂ : ℂ,
    eulerPhase (s₁ + s₂) = eulerPhase s₁ * eulerPhase s₂
  eulerMode_half_shift : ∀ {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ),
    eulerMode j a (x + halfBasisVec j) t = - eulerMode j a x t
  eulerMode_half_shift_sum_zero : ∀ {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ),
    eulerMode j a (x + halfBasisVec j) t + eulerMode j a x t = 0
  eulerMode_unit_periodic : ∀ {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ),
    eulerMode j a x t = eulerMode j a (x + basisVec j) t
  eulerMode_unit_shift_euler_zero : ∀ {n : ℕ} (j : Fin n) (a : ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ),
    eulerMode j a (x + basisVec j) t
      + Complex.exp (Real.pi * Complex.I) * eulerMode j a x t = 0

/-- The assembled layer. -/
theorem euler_periodicity_layer : EulerPeriodicityLayer := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact euler_identity
  · exact eulerPhase_quarter
  · exact eulerPhase_half
  · exact eulerPhase_half_add_one
  · exact eulerPhase_one
  · intros n j; exact two_halfBasisVec j
  · intros s₁ s₂; exact eulerPhase_add s₁ s₂
  · intros n j a x t; exact eulerMode_half_shift j a x t
  · intros n j a x t; exact eulerMode_half_shift_sum_zero j a x t
  · intros n j a x t; exact eulerMode_unit_periodic j a x t
  · intros n j a x t; exact eulerMode_unit_shift_euler_zero j a x t

end FortyTwoI.EulerPeriodicity
