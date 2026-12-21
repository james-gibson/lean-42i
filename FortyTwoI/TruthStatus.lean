import FortyTwoI.Rotation
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


/-!
# 42i truth-status multiplication (`0.16.0`)

Four statuses aligned with the claim-plane registers:

- `verifiedTrue`  → R0, direction `+1`;
- `presumedTrue`  → R1, direction `+i`;
- `verifiedFalse` → R2, direction `-1`;
- `presumedFalse` → R3, direction `-i`.

Status multiplication is complex multiplication of the directions:

- `verifiedFalse × verifiedFalse = verifiedTrue`;
- `verifiedFalse × presumedFalse = presumedTrue`;
- `presumedFalse × presumedFalse = verifiedFalse`.

The real quotient `(-1)/(-2) = 1/2` is verified true, while
`(-1/2) × (-i) = +1/2 i` is presumed true. Zero has no status (`none`); it is
not null.

This is claim-plane/status nomenclature, not a ζ/RH bridge. No analytic bridge
is discharged; the repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.TruthStatus

open FortyTwoI.Rotation

inductive Status where
  | verifiedTrue
  | presumedTrue
  | verifiedFalse
  | presumedFalse
  deriving DecidableEq, Repr

noncomputable def dir : Status → ℂ
  | .verifiedTrue => 1
  | .presumedTrue => Complex.I
  | .verifiedFalse => -1
  | .presumedFalse => -Complex.I

noncomputable def mul : Status → Status → Status
  | .verifiedTrue, x => x
  | x, .verifiedTrue => x
  | .presumedTrue, .presumedTrue => .verifiedFalse
  | .presumedTrue, .verifiedFalse => .presumedFalse
  | .presumedTrue, .presumedFalse => .verifiedTrue
  | .verifiedFalse, .presumedTrue => .presumedFalse
  | .verifiedFalse, .verifiedFalse => .verifiedTrue
  | .verifiedFalse, .presumedFalse => .presumedTrue
  | .presumedFalse, .presumedTrue => .verifiedTrue
  | .presumedFalse, .verifiedFalse => .presumedTrue
  | .presumedFalse, .presumedFalse => .verifiedFalse

theorem dir_mul (a b : Status) : dir (mul a b) = dir a * dir b := by
  cases a <;> cases b <;> simp [mul, dir, Complex.I_mul_I]

def toRegister : Status → Register
  | .verifiedTrue => .R0
  | .presumedTrue => .R1
  | .verifiedFalse => .R2
  | .presumedFalse => .R3

theorem plane_toRegister (s : Status) :
    plane (toRegister s) = (42 : ℂ) * dir s := by
  cases s <;> apply Complex.ext <;> simp [toRegister, plane, dir]

noncomputable def statusOfReal (x : ℝ) : Option Status :=
  if x = 0 then none
  else if 0 < x then some .verifiedTrue
  else some .verifiedFalse

theorem statusOfReal_zero : statusOfReal 0 = none := by
  simp [statusOfReal]

theorem statusOfReal_pos {x : ℝ} (h : 0 < x) :
    statusOfReal x = some .verifiedTrue := by
  simp [statusOfReal, h, ne_of_gt h]

theorem statusOfReal_neg {x : ℝ} (h : x < 0) :
    statusOfReal x = some .verifiedFalse := by
  have hne : x ≠ 0 := ne_of_lt h
  have hnot : ¬ 0 < x := not_lt.mpr (le_of_lt h)
  simp [statusOfReal, hne, hnot]

theorem statusOfReal_neg_half :
    statusOfReal (-(1 / 2) : ℝ) = some .verifiedFalse := by
  apply statusOfReal_neg
  norm_num

theorem statusOfReal_neg_ratio :
    statusOfReal ((-1 : ℝ) / -2) = some .verifiedTrue := by
  apply statusOfReal_pos
  norm_num

theorem half_product :
    (-(1 / 2) : ℂ) * dir .presumedFalse =
      (1 / 2 : ℂ) * dir .presumedTrue := by
  simp [dir]

theorem mul_verifiedFalse_presumedFalse :
    mul .verifiedFalse .presumedFalse = .presumedTrue := rfl

theorem mul_verifiedFalse_verifiedFalse :
    mul .verifiedFalse .verifiedFalse = .verifiedTrue := rfl

theorem mul_presumedFalse_presumedFalse :
    mul .presumedFalse .presumedFalse = .verifiedFalse := rfl

def isVerified : Status → Prop
  | .verifiedTrue => True
  | .verifiedFalse => True
  | .presumedTrue => False
  | .presumedFalse => False

theorem presumedFalse_not_verified : ¬ isVerified .presumedFalse := by
  simp [isVerified]

structure StatusLayer : Prop where
  dir_mul : ∀ a b : Status, dir (mul a b) = dir a * dir b
  mul_verifiedFalse_presumedFalse :
    mul .verifiedFalse .presumedFalse = .presumedTrue
  mul_verifiedFalse_verifiedFalse :
    mul .verifiedFalse .verifiedFalse = .verifiedTrue
  mul_presumedFalse_presumedFalse :
    mul .presumedFalse .presumedFalse = .verifiedFalse
  status_zero : statusOfReal 0 = none
  status_neg_half : statusOfReal (-(1 / 2) : ℝ) = some .verifiedFalse
  status_neg_ratio : statusOfReal ((-1 : ℝ) / -2) = some .verifiedTrue
  half_product :
    (-(1 / 2) : ℂ) * dir .presumedFalse =
      (1 / 2 : ℂ) * dir .presumedTrue
  plane_toRegister : ∀ s : Status, plane (toRegister s) = (42 : ℂ) * dir s
  presumedFalse_not_verified : ¬ isVerified .presumedFalse

theorem truth_status_layer : StatusLayer where
  dir_mul := dir_mul
  mul_verifiedFalse_presumedFalse := mul_verifiedFalse_presumedFalse
  mul_verifiedFalse_verifiedFalse := mul_verifiedFalse_verifiedFalse
  mul_presumedFalse_presumedFalse := mul_presumedFalse_presumedFalse
  status_zero := statusOfReal_zero
  status_neg_half := statusOfReal_neg_half
  status_neg_ratio := statusOfReal_neg_ratio
  half_product := half_product
  plane_toRegister := plane_toRegister
  presumedFalse_not_verified := presumedFalse_not_verified

end FortyTwoI.TruthStatus
