import FortyTwoI.Rotation
import FortyTwoI.TruthStatus
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


/-!
# Tick rotation, line invariance, and complement (`0.18.0`)

Formalizes the claim-plane tick rotation:

- `rotate`: R0 → R1 → R2 → R3 → R0, with `rotate⁴ = id`;
- `neg`: R0 ↔ R2, R1 ↔ R3, the 180° complement; `neg = rotate²`, involutive,
  and it commutes with `rotate`;
- `plane (rotate r) = i * plane r` and `plane (neg r) = -plane r`;
- status complement: `verifiedTrue ↔ verifiedFalse`, `presumedTrue ↔ presumedFalse`;
  `dir (complement s) = -dir s` and `toRegister (complement s) = neg (toRegister s)`;
- the image of a line under `z ↦ i z` is a line: `i * line d = line (i * d)`;
- a vector is its line: `vectorLine v = line v`, and rotation maps it to the line of
  the rotated vector.

This is the claim-plane geometric layer: a straight line remains a line under tick
rotation. It is not a ζ/RH bridge, and no analytic bridge is discharged. The
repo-wide `h_pos_sign` `sorry` in `Analytic` remains.
-/

namespace FortyTwoI.TickRotation

open FortyTwoI.Rotation
open FortyTwoI.TruthStatus

def rotate : Register → Register
  | .R0 => .R1
  | .R1 => .R2
  | .R2 => .R3
  | .R3 => .R0

def neg : Register → Register
  | .R0 => .R2
  | .R1 => .R3
  | .R2 => .R0
  | .R3 => .R1

theorem rotate_four (r : Register) :
    rotate (rotate (rotate (rotate r))) = r := by
  cases r <;> rfl

theorem neg_eq_rotate_two (r : Register) :
    neg r = rotate (rotate r) := by
  cases r <;> rfl

theorem neg_involutive (r : Register) : neg (neg r) = r := by
  cases r <;> rfl

theorem rotate_neg_comm (r : Register) :
    rotate (neg r) = neg (rotate r) := by
  cases r <;> rfl

theorem plane_rotate (r : Register) :
    plane (rotate r) = Complex.I * plane r := by
  cases r <;> apply Complex.ext <;> simp [rotate, plane]

theorem plane_neg (r : Register) :
    plane (neg r) = -plane r := by
  cases r <;> apply Complex.ext <;> simp [neg, plane]

def complement : Status → Status
  | .verifiedTrue => .verifiedFalse
  | .presumedTrue => .presumedFalse
  | .verifiedFalse => .verifiedTrue
  | .presumedFalse => .presumedTrue

theorem complement_involutive (s : Status) :
    complement (complement s) = s := by
  cases s <;> rfl

theorem complement_verifiedTrue :
    complement .verifiedTrue = .verifiedFalse := rfl

theorem dir_complement (s : Status) :
    dir (complement s) = -dir s := by
  cases s <;> simp [complement, dir]

theorem toRegister_complement (s : Status) :
    toRegister (complement s) = neg (toRegister s) := by
  cases s <;> rfl

def line (d : ℂ) : Set ℂ := {z | ∃ t : ℝ, z = (t : ℂ) * d}

theorem image_line_rotate (d : ℂ) :
    (fun z : ℂ => Complex.I * z) '' line d = line (Complex.I * d) := by
  ext z
  constructor
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ℂ) * d, ⟨t, rfl⟩, by ring⟩

def vectorLine (v : ℂ) : Set ℂ := line v

theorem vector_line_rotate (v : ℂ) :
    (fun z : ℂ => Complex.I * z) '' vectorLine v = vectorLine (Complex.I * v) :=
  image_line_rotate v

theorem direction_rotate_ne_zero {d : ℂ} (hd : d ≠ 0) :
    Complex.I * d ≠ 0 := by
  exact mul_ne_zero Complex.I_ne_zero hd

structure TickRotationLayer : Prop where
  rotate_four : ∀ r : Register, rotate (rotate (rotate (rotate r))) = r
  neg_eq_rotate_two : ∀ r : Register, neg r = rotate (rotate r)
  neg_involutive : ∀ r : Register, neg (neg r) = r
  rotate_neg_comm : ∀ r : Register, rotate (neg r) = neg (rotate r)
  plane_rotate : ∀ r : Register, plane (rotate r) = Complex.I * plane r
  plane_neg : ∀ r : Register, plane (neg r) = -plane r
  complement_involutive : ∀ s : Status, complement (complement s) = s
  complement_verifiedTrue : complement .verifiedTrue = .verifiedFalse
  dir_complement : ∀ s : Status, dir (complement s) = -dir s
  toRegister_complement : ∀ s : Status, toRegister (complement s) = neg (toRegister s)
  image_line_rotate : ∀ d : ℂ,
    (fun z : ℂ => Complex.I * z) '' line d = line (Complex.I * d)
  vector_line_rotate : ∀ v : ℂ,
    (fun z : ℂ => Complex.I * z) '' vectorLine v = vectorLine (Complex.I * v)

theorem tick_rotation_layer : TickRotationLayer where
  rotate_four := rotate_four
  neg_eq_rotate_two := neg_eq_rotate_two
  neg_involutive := neg_involutive
  rotate_neg_comm := rotate_neg_comm
  plane_rotate := plane_rotate
  plane_neg := plane_neg
  complement_involutive := complement_involutive
  complement_verifiedTrue := complement_verifiedTrue
  dir_complement := dir_complement
  toRegister_complement := toRegister_complement
  image_line_rotate := image_line_rotate
  vector_line_rotate := vector_line_rotate

/-! ## Euler's half turn — post-`0.18.0`, not in that receipt

`neg` is multiplication by `e^{iπ}`. The transport lives here because `plane` and
`neg` are this module's objects.

Attribution: `Complex.exp_pi_mul_I : Complex.exp (↑Real.pi * Complex.I) = -1`,
Mathlib at the `fc4f59e…` revision pinned in `lakefile.toml`. These three theorems
add no axiom beyond the standard three; `CheckTickRotation` prints them. They are
not covered by the `0.18.0` receipt, and they discharge no analytic bridge.
-/

/-- The half turn is multiplication by `-1`: Euler's identity on a plane coordinate. -/
theorem plane_neg_is_euler (r : Register) :
    plane (neg r) = Complex.exp ((Real.pi : ℂ) * Complex.I) * plane r := by
  rw [Complex.exp_pi_mul_I, plane_neg]
  ring

/-- Two half turns are `e^{2πi} = 1`. -/
theorem euler_squared :
    Complex.exp ((Real.pi : ℂ) * Complex.I) ^ 2 = 1 := by
  rw [Complex.exp_pi_mul_I]
  ring

/-- `euler_squared` on the plane: 2π closure is a statement about coordinates,
    not about a two-element label. -/
theorem plane_closure_two_half_turns (r : Register) :
    plane (neg (neg r)) = plane r := by
  rw [plane_neg, plane_neg]
  exact neg_neg (plane r)

end FortyTwoI.TickRotation
