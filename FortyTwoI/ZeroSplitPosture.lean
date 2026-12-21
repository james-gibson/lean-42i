import FortyTwoI.NegativeZero
import FortyTwoI.InversionPosture
import FortyTwoI.TickRotation
import FortyTwoI.TruthStatus
import Mathlib.Tactic.NormNum


/-!
# Zero-split posture (`0.22.0`)

Combines the 0.17.0 posZero/negZero split with the 0.18.0 tick rotation and
the 0.21.0 inversion parity:

- `posZero`: magnitude 0, `verifiedTrue`, R0;
- `negZero`: magnitude 0, `verifiedFalse`, R2;
- complement: `posZero³ → negZero`, `posZero⁴ → posZero`, and the mirror for `negZero`;
- `neg` on registers: `R0³ → R2`, `R0⁴ → R0`; `R2³ → R0`, `R2⁴ → R2`;
- `rotate`: `R0³ → R3` (opposing), `R0⁴ → R0`; `R2³ → R1`, `R2⁴ → R2`;
- real half-turn: `(1/2)³ → -1/2` (decry), `(1/2)⁴ → 1/2` (match).

This is a posture check, not an upstream proof and not a ζ/RH bridge. A model
whose zero split or rotation parity disagrees with these values decries. The
repo-wide `h_pos_sign` `sorry` in `Analytic` remains.
-/

namespace FortyTwoI.ZeroSplitPosture

open FortyTwoI.NegativeZero
open FortyTwoI.InversionPosture
open FortyTwoI.TickRotation
open FortyTwoI.TruthStatus

def rotate3 (r : FortyTwoI.Rotation.Register) : FortyTwoI.Rotation.Register :=
  TickRotation.rotate (TickRotation.rotate (TickRotation.rotate r))

def rotate4 (r : FortyTwoI.Rotation.Register) : FortyTwoI.Rotation.Register :=
  TickRotation.rotate (TickRotation.rotate (TickRotation.rotate (TickRotation.rotate r)))

def neg3 (r : FortyTwoI.Rotation.Register) : FortyTwoI.Rotation.Register :=
  TickRotation.neg (TickRotation.neg (TickRotation.neg r))

def neg4 (r : FortyTwoI.Rotation.Register) : FortyTwoI.Rotation.Register :=
  TickRotation.neg (TickRotation.neg (TickRotation.neg (TickRotation.neg r)))

def complement3 (s : Status) : Status :=
  TickRotation.complement (TickRotation.complement (TickRotation.complement s))

def complement4 (s : Status) : Status :=
  TickRotation.complement (TickRotation.complement (TickRotation.complement (TickRotation.complement s)))

/-- DUPLICATE of `FortyTwoI.NegativeZero.posZero_status` - kept for version
    compatibility, not part of the core loop. -/
theorem posZero_status : posZero.status = .verifiedTrue := rfl
/-- DUPLICATE of `FortyTwoI.NegativeZero.negZero_status`. -/
theorem negZero_status : negZero.status = .verifiedFalse := rfl
theorem posZero_magnitude : posZero.magnitude = 0 := rfl
/-- DUPLICATE of `FortyTwoI.NegativeZero.negZero_magnitude`. -/
theorem negZero_magnitude : negZero.magnitude = 0 := rfl
theorem posZero_ne_negZero : posZero ≠ negZero := Ne.symm negZero_ne_posZero

theorem posZero_register : toRegister posZero.status = .R0 := rfl
theorem negZero_register : toRegister negZero.status = .R2 := rfl

theorem complement3_posZero : complement3 posZero.status = negZero.status := rfl
theorem complement4_posZero : complement4 posZero.status = posZero.status := rfl
theorem complement3_negZero : complement3 negZero.status = posZero.status := rfl
theorem complement4_negZero : complement4 negZero.status = negZero.status := rfl

theorem neg3_posZero_register :
    neg3 (toRegister posZero.status) = toRegister negZero.status := by
  simp [neg3, negZero_register, posZero_register, TickRotation.neg]

theorem neg4_posZero_register :
    neg4 (toRegister posZero.status) = toRegister posZero.status := by
  simp [neg4, posZero_register, TickRotation.neg]

theorem neg3_negZero_register :
    neg3 (toRegister negZero.status) = toRegister posZero.status := by
  simp [neg3, negZero_register, posZero_register, TickRotation.neg]

theorem neg4_negZero_register :
    neg4 (toRegister negZero.status) = toRegister negZero.status := by
  simp [neg4, negZero_register, TickRotation.neg]

theorem rotate3_posZero_register :
    rotate3 (toRegister posZero.status) = .R3 := by
  simp [rotate3, posZero_register, TickRotation.rotate]

theorem rotate4_posZero_register :
    rotate4 (toRegister posZero.status) = .R0 := by
  simp [rotate4, posZero_register, TickRotation.rotate]

theorem rotate3_negZero_register :
    rotate3 (toRegister negZero.status) = .R1 := by
  simp [rotate3, negZero_register, TickRotation.rotate]

theorem rotate4_negZero_register :
    rotate4 (toRegister negZero.status) = .R2 := by
  simp [rotate4, negZero_register, TickRotation.rotate]

theorem rotate3_posZero_ne_negZero_register :
    rotate3 (toRegister posZero.status) ≠ toRegister negZero.status := by
  simp [rotate3_posZero_register, negZero_register]

theorem mirror3_half :
    (InversionPosture.invert3 (1 / 2 : ℂ)).re = -1 / 2 := by
  have h : Matches ((1 / 2 : ℂ).re) := by
    norm_num [Matches]
  exact InversionPosture.invert3_decries (1 / 2 : ℂ) h

theorem mirror4_half :
    (InversionPosture.invert4 (1 / 2 : ℂ)).re = 1 / 2 := by
  have h : Matches ((1 / 2 : ℂ).re) := by
    norm_num [Matches]
  exact InversionPosture.invert4_matches (1 / 2 : ℂ) h

structure ZeroSplitLayer : Prop where
  posZero_status : posZero.status = .verifiedTrue
  negZero_status : negZero.status = .verifiedFalse
  posZero_magnitude : posZero.magnitude = 0
  negZero_magnitude : negZero.magnitude = 0
  posZero_ne_negZero : posZero ≠ negZero
  posZero_register : toRegister posZero.status = .R0
  negZero_register : toRegister negZero.status = .R2
  complement3_posZero : complement3 posZero.status = negZero.status
  complement4_posZero : complement4 posZero.status = posZero.status
  complement3_negZero : complement3 negZero.status = posZero.status
  complement4_negZero : complement4 negZero.status = negZero.status
  neg3_posZero_register : neg3 (toRegister posZero.status) = toRegister negZero.status
  neg4_posZero_register : neg4 (toRegister posZero.status) = toRegister posZero.status
  neg3_negZero_register : neg3 (toRegister negZero.status) = toRegister posZero.status
  neg4_negZero_register : neg4 (toRegister negZero.status) = toRegister negZero.status
  rotate3_posZero_register : rotate3 (toRegister posZero.status) = .R3
  rotate4_posZero_register : rotate4 (toRegister posZero.status) = .R0
  rotate3_negZero_register : rotate3 (toRegister negZero.status) = .R1
  rotate4_negZero_register : rotate4 (toRegister negZero.status) = .R2
  rotate3_posZero_ne_negZero_register :
    rotate3 (toRegister posZero.status) ≠ toRegister negZero.status
  mirror3_half : (InversionPosture.invert3 (1 / 2 : ℂ)).re = -1 / 2
  mirror4_half : (InversionPosture.invert4 (1 / 2 : ℂ)).re = 1 / 2

theorem zero_split_posture : ZeroSplitLayer where
  posZero_status := FortyTwoI.NegativeZero.posZero_status
  negZero_status := FortyTwoI.NegativeZero.negZero_status
  posZero_magnitude := posZero_magnitude
  negZero_magnitude := FortyTwoI.NegativeZero.negZero_magnitude
  posZero_ne_negZero := posZero_ne_negZero
  posZero_register := posZero_register
  negZero_register := negZero_register
  complement3_posZero := complement3_posZero
  complement4_posZero := complement4_posZero
  complement3_negZero := complement3_negZero
  complement4_negZero := complement4_negZero
  neg3_posZero_register := neg3_posZero_register
  neg4_posZero_register := neg4_posZero_register
  neg3_negZero_register := neg3_negZero_register
  neg4_negZero_register := neg4_negZero_register
  rotate3_posZero_register := rotate3_posZero_register
  rotate4_posZero_register := rotate4_posZero_register
  rotate3_negZero_register := rotate3_negZero_register
  rotate4_negZero_register := rotate4_negZero_register
  rotate3_posZero_ne_negZero_register := rotate3_posZero_ne_negZero_register
  mirror3_half := mirror3_half
  mirror4_half := mirror4_half

end FortyTwoI.ZeroSplitPosture
