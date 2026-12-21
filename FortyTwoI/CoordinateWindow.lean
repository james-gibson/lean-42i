import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Coordinate window (`0.13.0`)

A neutral coordinate model of the `1`/`2` window:

- lower boundary `1`, upper boundary `2`;
- center `1/2` as `lower / upper`;
- geometric real-part reflections `s ↦ a - s.re - i s.im`;
- normalization by the upper boundary conjugates the upper reflection to the
  lower one;
- a three-way tag on naturals: below `1`, at `1`, at or above `2`.

The reflections are geometric real-part maps, **not** the analytic functional
equations of ζ or BSD. This module does not formalize L-functions, ranks, BSD,
or Faltings' theorem, and it claims none of them. No analytic bridge is
discharged; the repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.CoordinateWindow

/-- Lower window boundary. -/
noncomputable def windowLower : ℝ := 1

/-- Upper window boundary. -/
noncomputable def windowUpper : ℝ := 2

/-- The window center, `lower / upper`. -/
noncomputable def windowCenter : ℝ := windowLower / windowUpper

/-- Geometric real-part reflection across the line `Re(s) = a / 2`. -/
noncomputable def lineReflect (a : ℝ) (s : ℂ) : ℂ :=
  ⟨a - s.re, -s.im⟩

/-- Reflection attached to the lower boundary `1`. -/
noncomputable def lowerLineReflect (s : ℂ) : ℂ := lineReflect windowLower s

/-- Reflection attached to the upper boundary `2`. -/
noncomputable def upperLineReflect (s : ℂ) : ℂ := lineReflect windowUpper s

/-- Linear normalization by the upper boundary. -/
noncomputable def normalizeByUpper (s : ℂ) : ℂ :=
  ⟨s.re / windowUpper, s.im / windowUpper⟩

/-- Three-way tag for the natural window positions. -/
inductive WindowRegime where
  | belowLower
  | atLower
  | atOrAboveUpper
  deriving DecidableEq, Repr

/-- Classify a natural number relative to the `1` / `2` window. -/
noncomputable def classifyNat (n : ℕ) : WindowRegime :=
  if (n : ℝ) < windowLower then .belowLower
  else if (n : ℝ) = windowLower then .atLower
  else .atOrAboveUpper

/-- The window center is `1/2`. -/
theorem center_eq_half : windowCenter = 1 / 2 := by
  unfold windowCenter windowLower windowUpper
  norm_num

/-- The center times the upper boundary is the lower boundary. -/
theorem center_mul_upper : windowCenter * windowUpper = windowLower := by
  unfold windowCenter windowLower windowUpper
  norm_num

/-- The lower reflection center is the window center. -/
theorem lower_half_eq_center : windowLower / 2 = windowCenter := by
  unfold windowCenter windowLower windowUpper
  norm_num

/-- The upper reflection center is the lower boundary. -/
theorem upper_half_eq_lower : windowUpper / 2 = windowLower := by
  unfold windowLower windowUpper
  norm_num

/-- A geometric reflection fixes the real coordinate exactly at its center. -/
theorem lineReflect_re_fixed_iff (a : ℝ) (s : ℂ) :
    (lineReflect a s).re = s.re ↔ s.re = a / 2 := by
  unfold lineReflect
  simp
  constructor <;> intro h <;> linarith

/-- The lower reflection fixes the real coordinate at the window center. -/
theorem lower_reflect_center (s : ℂ) :
    (lowerLineReflect s).re = s.re ↔ s.re = windowCenter := by
  unfold lowerLineReflect
  rw [lineReflect_re_fixed_iff, lower_half_eq_center]

/-- The upper reflection fixes the real coordinate at the lower boundary. -/
theorem upper_reflect_center (s : ℂ) :
    (upperLineReflect s).re = s.re ↔ s.re = windowLower := by
  unfold upperLineReflect
  rw [lineReflect_re_fixed_iff, upper_half_eq_lower]

/-- Normalizing by the upper boundary conjugates the upper reflection to the
    lower reflection. -/
theorem normalize_upper_reflect (s : ℂ) :
    normalizeByUpper (upperLineReflect s) = lowerLineReflect (normalizeByUpper s) := by
  apply Complex.ext <;>
    simp [upperLineReflect, lowerLineReflect, lineReflect, normalizeByUpper,
      windowLower, windowUpper] <;>
    ring

/-- The upper center lands on `1/2` after normalization. -/
theorem normalize_upper_center (s : ℂ)
    (h : (upperLineReflect s).re = s.re) :
    (normalizeByUpper s).re = 1 / 2 := by
  have hh : (lineReflect windowUpper s).re = s.re := by
    simpa [upperLineReflect] using h
  have h' : s.re = windowUpper / 2 := (lineReflect_re_fixed_iff windowUpper s).mp hh
  unfold normalizeByUpper windowUpper at *
  simp at h' ⊢
  linarith

/-- `0` is below the lower boundary. -/
theorem classify_zero : classifyNat 0 = .belowLower := by
  unfold classifyNat windowLower
  norm_num

/-- `1` is the lower boundary. -/
theorem classify_one : classifyNat 1 = .atLower := by
  unfold classifyNat windowLower
  norm_num

/-- Every `n ≥ 2` is at or above the upper boundary. -/
theorem classify_ge_two (n : ℕ) (hn : 2 ≤ n) :
    classifyNat n = .atOrAboveUpper := by
  unfold classifyNat windowLower
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : ¬ ((n : ℝ) < 1) := by linarith
  have hne : (n : ℝ) ≠ 1 := by linarith
  simp [hlt, hne]

/-- The checked coordinate-window layer. -/
structure CoordinateWindowLayer : Prop where
  center_eq_half : windowCenter = 1 / 2
  center_mul_upper : windowCenter * windowUpper = windowLower
  lower_center : windowLower / 2 = windowCenter
  upper_center : windowUpper / 2 = windowLower
  line_reflect_fixed : ∀ (a : ℝ) (s : ℂ),
    (lineReflect a s).re = s.re ↔ s.re = a / 2
  lower_reflect_center : ∀ s : ℂ,
    (lowerLineReflect s).re = s.re ↔ s.re = windowCenter
  upper_reflect_center : ∀ s : ℂ,
    (upperLineReflect s).re = s.re ↔ s.re = windowLower
  normalize_conjugates : ∀ s : ℂ,
    normalizeByUpper (upperLineReflect s) = lowerLineReflect (normalizeByUpper s)
  normalize_upper_center : ∀ s : ℂ,
    (upperLineReflect s).re = s.re → (normalizeByUpper s).re = 1 / 2
  classify_zero : classifyNat 0 = .belowLower
  classify_one : classifyNat 1 = .atLower
  classify_ge_two : ∀ n : ℕ, 2 ≤ n → classifyNat n = .atOrAboveUpper

/-- Checked `0.13.0` coordinate-window layer. -/
theorem coordinate_window_layer : CoordinateWindowLayer where
  center_eq_half := center_eq_half
  center_mul_upper := center_mul_upper
  lower_center := lower_half_eq_center
  upper_center := upper_half_eq_lower
  line_reflect_fixed := lineReflect_re_fixed_iff
  lower_reflect_center := lower_reflect_center
  upper_reflect_center := upper_reflect_center
  normalize_conjugates := normalize_upper_reflect
  normalize_upper_center := normalize_upper_center
  classify_zero := classify_zero
  classify_one := classify_one
  classify_ge_two := classify_ge_two

end FortyTwoI.CoordinateWindow
