import FortyTwoI.TruthStatus
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Negative zero / oriented magnitude (`0.17.0`)

Ordinary `ℝ` and `ℂ` have `-0 = 0`, so the sign is lost. This layer keeps the
42i status when the magnitude is zero:

```text
OrientedMagnitude := magnitude : ℝ, nonneg : 0 ≤ magnitude, status : Status
```

- `toComplex x = magnitude * TruthStatus.dir status`;
- `negZero` has magnitude 0 and status `verifiedFalse`;
- `posZero` has magnitude 0 and status `verifiedTrue`.

So `toComplex negZero = 0`, but `negZero.status = verifiedFalse` and
`negZero ≠ posZero`. Multiplication multiplies magnitudes and combines statuses:
`negZero * presumedFalse` has magnitude 0 and status `presumedTrue`, while its
complex value remains 0. This is the negative-zero layer: zero magnitude, status
preserved.

Claim-plane/status nomenclature only: no ζ/RH bridge. The repo-wide `h_pos_sign`
`sorry` in `Analytic` remains.
-/

namespace FortyTwoI.NegativeZero

open FortyTwoI.TruthStatus

structure OrientedMagnitude where
  magnitude : ℝ
  nonneg : 0 ≤ magnitude
  status : Status

noncomputable def toComplex (x : OrientedMagnitude) : ℂ :=
  (x.magnitude : ℂ) * TruthStatus.dir x.status

def zero (s : Status) : OrientedMagnitude := ⟨0, le_rfl, s⟩

def negZero : OrientedMagnitude := zero .verifiedFalse
def posZero : OrientedMagnitude := zero .verifiedTrue

noncomputable def mul (x y : OrientedMagnitude) : OrientedMagnitude where
  magnitude := x.magnitude * y.magnitude
  nonneg := mul_nonneg x.nonneg y.nonneg
  status := TruthStatus.mul x.status y.status

theorem toComplex_zero (s : Status) : toComplex (zero s) = 0 := by
  simp [toComplex, zero]

theorem toComplex_negZero : toComplex negZero = 0 := by
  simpa [negZero] using toComplex_zero .verifiedFalse

theorem negZero_status : negZero.status = .verifiedFalse := rfl
theorem negZero_magnitude : negZero.magnitude = 0 := rfl
theorem posZero_status : posZero.status = .verifiedTrue := rfl

theorem negZero_ne_posZero : negZero ≠ posZero := by
  intro h
  have hs : negZero.status = posZero.status := congrArg OrientedMagnitude.status h
  simp [negZero, posZero, zero] at hs

theorem toComplex_mul (x y : OrientedMagnitude) :
    toComplex (mul x y) = toComplex x * toComplex y := by
  unfold toComplex mul
  rw [TruthStatus.dir_mul]
  push_cast
  ring

theorem toComplex_negZero_mul (x : OrientedMagnitude) :
    toComplex (mul negZero x) = 0 := by
  simp [toComplex, mul, negZero, zero]

theorem negZero_mul_status (x : OrientedMagnitude) :
    (mul negZero x).status = TruthStatus.mul .verifiedFalse x.status := rfl

noncomputable def verifiedFalseHalf : OrientedMagnitude := ⟨1 / 2, by norm_num, .verifiedFalse⟩
noncomputable def presumedFalseHalf : OrientedMagnitude := ⟨1 / 2, by norm_num, .presumedFalse⟩

theorem verifiedFalseHalf_value :
    toComplex verifiedFalseHalf = -(1 / 2 : ℂ) := by
  simp [toComplex, verifiedFalseHalf, TruthStatus.dir]

theorem presumedFalseHalf_value :
    toComplex presumedFalseHalf = -(1 / 2 : ℂ) * Complex.I := by
  simp [toComplex, presumedFalseHalf, TruthStatus.dir]

theorem negZero_mul_presumedFalse_status :
    (mul negZero presumedFalseHalf).status = .presumedTrue := by
  rfl

theorem negZero_mul_presumedFalse_value :
    toComplex (mul negZero presumedFalseHalf) = 0 := by
  apply toComplex_negZero_mul

structure NegativeZeroLayer : Prop where
  negZero_value : toComplex negZero = 0
  negZero_status : negZero.status = .verifiedFalse
  negZero_ne_posZero : negZero ≠ posZero
  mul_value : ∀ x y : OrientedMagnitude,
    toComplex (mul x y) = toComplex x * toComplex y
  negZero_mul_value : ∀ x : OrientedMagnitude, toComplex (mul negZero x) = 0
  negZero_mul_status : ∀ x : OrientedMagnitude,
    (mul negZero x).status = TruthStatus.mul .verifiedFalse x.status
  verifiedFalseHalf_value : toComplex verifiedFalseHalf = -(1 / 2 : ℂ)
  presumedFalseHalf_value :
    toComplex presumedFalseHalf = -(1 / 2 : ℂ) * Complex.I
  negZero_mul_presumedFalse_status :
    (mul negZero presumedFalseHalf).status = .presumedTrue
  negZero_mul_presumedFalse_value :
    toComplex (mul negZero presumedFalseHalf) = 0

theorem negative_zero_layer : NegativeZeroLayer where
  negZero_value := toComplex_negZero
  negZero_status := negZero_status
  negZero_ne_posZero := negZero_ne_posZero
  mul_value := toComplex_mul
  negZero_mul_value := toComplex_negZero_mul
  negZero_mul_status := negZero_mul_status
  verifiedFalseHalf_value := verifiedFalseHalf_value
  presumedFalseHalf_value := presumedFalseHalf_value
  negZero_mul_presumedFalse_status := negZero_mul_presumedFalse_status
  negZero_mul_presumedFalse_value := negZero_mul_presumedFalse_value

end FortyTwoI.NegativeZero
