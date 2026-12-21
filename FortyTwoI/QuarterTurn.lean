import Mathlib

/-!
# No quarter turn survives the critical strip

The general form of `only_halfturn_survives` (`0.41.0`). That theorem says: among unit
phasors about the seam, only `±1` preserve the critical strip. Here the restriction to
the seam is removed: **no** quarter turn about **any** centre preserves the vertical
strip `0 < Re s < 1`, because a quarter turn sends the vertical strip to a horizontal
one, where the real part is unbounded.

The point is the inverse-universe route. If a quarter turn `R` acted on some region `U`
and `U` were the seam-preimage of the strip (`U s ↔ inStrip (1 - s)`), then tumbling back,
`τ R τ` with `τ s = 1 - s`, would be a quarter turn acting on the strip. It is not. So
"put the quarter turn in the inverse universe and then tumble" cannot produce an action
on the strip: the obstruction is carried back by conjugation.

This file is self-contained (`Mathlib` only). It makes no ζ/RH claim.
-/

namespace FortyTwoI.QuarterTurn

open Complex
open scoped ComplexConjugate

/-- The critical strip, as the open vertical band. -/
def inStrip (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1

/-- The seam involution `s ↦ 1 − s`. -/
def seam (s : ℂ) : ℂ := 1 - s

/-- The seam is an involution. -/
theorem seam_involutive (s : ℂ) : seam (seam s) = s := by
  unfold seam
  ring

/-- A holomorphic affine map. -/
def affine (a b : ℂ) (s : ℂ) : ℂ := a * s + b

/-- An anti-holomorphic affine map. -/
def antiaffine (a b : ℂ) (s : ℂ) : ℂ := a * conj s + b

/-- A quarter turn in the affine model has linear part `±I`: from `a⁴ = 1` and
`a² ≠ 1`, `(a² - 1)(a² + 1) = 0` forces `a² = -1`, and `a² + 1 = (a - I)(a + I)`. -/
theorem quarterTurn_linear (a : ℂ) (h4 : a ^ 4 = 1) (h2 : a ^ 2 ≠ 1) :
    a = I ∨ a = -I := by
  have hsq : a ^ 2 = -1 := by
    have h : (a ^ 2 - 1) * (a ^ 2 + 1) = 0 := by
      linear_combination h4
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd (by linear_combination h1) h2
    · linear_combination h1
  have hfac : (a - I) * (a + I) = 0 := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination hsq - hI
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

/-- **No quarter turn preserves the critical strip.** For any centre `b`, the quarter
turns `s ↦ ±I·s + b` send the strip outside itself: the real part of the image is
`∓ Im s + Re b`, unbounded as `Im s` ranges. -/
theorem no_quarterTurn_preserves_strip (a b : ℂ) (h4 : a ^ 4 = 1) (h2 : a ^ 2 ≠ 1) :
    ¬ ∀ s : ℂ, inStrip s → inStrip (affine a b s) := by
  intro h
  rcases quarterTurn_linear a h4 h2 with rfl | rfl
  · have hs : inStrip (((1 / 2 : ℝ) : ℂ) + ((b.re + 1 : ℝ) : ℂ) * I) := by
      constructor <;> norm_num [inStrip]
    have hre : (affine I b (((1 / 2 : ℝ) : ℂ) + ((b.re + 1 : ℝ) : ℂ) * I)).re = -1 := by
      simp [affine, Complex.mul_re, Complex.add_re]
    have hpos := (h _ hs).1
    rw [hre] at hpos
    norm_num at hpos
  · have hs : inStrip (((1 / 2 : ℝ) : ℂ) + ((-b.re + 2 : ℝ) : ℂ) * I) := by
      constructor <;> norm_num [inStrip]
    have hre : (affine (-I) b (((1 / 2 : ℝ) : ℂ) + ((-b.re + 2 : ℝ) : ℂ) * I)).re = 2 := by
      simp [affine, Complex.mul_re, Complex.add_re]
    have hlt := (h _ hs).2
    rw [hre] at hlt
    norm_num at hlt

/-- The square of an anti-holomorphic affine map with unit linear part is a translation. -/
theorem antiaffine_sq (a b s : ℂ) (ha : a * conj a = 1) :
    antiaffine a b (antiaffine a b s) = s + (a * conj b + b) := by
  unfold antiaffine
  rw [map_add, map_mul, Complex.conj_conj]
  rw [mul_add, ← mul_assoc, ha, one_mul]
  ring

/-- Its fourth power is the translation by twice that amount. -/
theorem antiaffine_fourth (a b s : ℂ) (ha : a * conj a = 1) :
    antiaffine a b (antiaffine a b (antiaffine a b (antiaffine a b s))) =
      s + 2 * (a * conj b + b) := by
  rw [antiaffine_sq _ _ _ ha, antiaffine_sq _ _ _ ha]
  ring

/-- An anti-holomorphic affine map with unit linear part is never a quarter turn: if its
fourth power is the identity, its square already is. So every quarter-turn isometry is a
`±90°` rotation, which is the holomorphic case above. -/
theorem antiaffine_not_quarter (a b : ℂ) (ha : a * conj a = 1)
    (h4 : ∀ s, antiaffine a b (antiaffine a b (antiaffine a b (antiaffine a b s))) = s) :
    ∀ s, antiaffine a b (antiaffine a b s) = s := by
  have hc : a * conj b + b = 0 := by
    have h := h4 0
    rw [antiaffine_fourth _ _ _ ha] at h
    have h2 : 2 * (a * conj b + b) = 0 := by simpa using h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  intro s
  rw [antiaffine_sq _ _ _ ha, hc, add_zero]

/-- **The inverse-universe route is closed.** Let `U` be any region that is the
seam-preimage of the strip, `U s ↔ inStrip (1 - s)`. If a quarter turn `R s = a·s + b`
acted on `U`, then `τ R τ` (with `τ s = 1 - s`) would act on the strip:
`τ (R (τ s)) = a·s + (1 - a - b)`, again a quarter turn. The previous theorem forbids it.
So a quarter turn can live in the inverse universe or act on the strip, never both. -/
theorem no_quarterTurn_via_inverse_universe
    (a b : ℂ) (U : ℂ → Prop) (h4 : a ^ 4 = 1) (h2 : a ^ 2 ≠ 1)
    (hU : ∀ s, U s → U (affine a b s))
    (hTU : ∀ s, U s ↔ inStrip (seam s)) : False := by
  have hpres : ∀ s, inStrip s → inStrip (affine a (1 - a - b) s) := by
    intro s hs
    have h1 : U (seam s) := (hTU (seam s)).mpr (by simpa [seam_involutive] using hs)
    have h2 : U (affine a b (seam s)) := hU _ h1
    have h3 : inStrip (seam (affine a b (seam s))) := (hTU _).mp h2
    have heq : seam (affine a b (seam s)) = affine a (1 - a - b) s := by
      unfold seam affine
      ring
    rw [heq] at h3
    exact h3
  exact no_quarterTurn_preserves_strip a (1 - a - b) h4 h2 hpres

end FortyTwoI.QuarterTurn
