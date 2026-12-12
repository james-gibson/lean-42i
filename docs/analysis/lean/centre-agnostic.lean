import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Does the fixed-point theorem say anything about `1/2`?
Same proof, arbitrary centre `c`. If it goes through, the theorem is
centre-agnostic: it restates the definition, not a property of `1/2`. -/

namespace PrepCentre

noncomputable def rotAbout (c z : ℂ) : ℂ := 2 * c - z

-- centre 1/2 (the snippet's claim)
theorem fixed_half : rotAbout (1 / 2) (1 / 2) = (1 / 2 : ℂ) := by
  simp [rotAbout]; norm_num

-- centre 1/3, same theorem, same proof shape
theorem fixed_third : rotAbout (1 / 3) (1 / 3) = (1 / 3 : ℂ) := by
  simp [rotAbout]; norm_num

-- centre 42i, same theorem
theorem fixed_42i : rotAbout (42 * Complex.I) (42 * Complex.I) = (42 : ℂ) * Complex.I := by
  simp [rotAbout]
  ring

end PrepCentre
