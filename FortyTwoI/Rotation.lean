import FortyTwoI.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 42i claim-plane rotation registers (`0.15.0`)

Formalizes the projector's 42i claim-plane nomenclature without merging it into
the ζ plane:

- `Register`: R0..R3;
- `plane`: `42+0i`, `0+42i`, `-42+0i`, `-42i`;
- `anchor`: `42` or `42i`;
- `charge`: `+1` at R0, `-1` otherwise;
- `drift` / `distance`: signed and absolute `42i` departure;
- `PlaneState`: null (no plane) → null exists → 0 is not null → `-1 < 0 < 1`;
- `RealityRelation`: interpretation / fiction, kept epistemic and separate;
- `AdmissiblePair`: `q_a + q_b = 0` with no zero charge.

This is a checked nomenclature layer, not a proof of ζ, RH, or a bridge between
the 42i claim plane and the complex critical line. `realityRelation` is not the
real axis; `rotation` is metadata, not a plane label. No analytic bridge is
discharged; the repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.Rotation

open FortyTwoI

inductive Register where
  | R0
  | R1
  | R2
  | R3
  deriving DecidableEq, Repr

noncomputable def plane : Register → ℂ
  | .R0 => ⟨42, 0⟩
  | .R1 => ⟨0, 42⟩
  | .R2 => ⟨-42, 0⟩
  | .R3 => ⟨0, -42⟩

noncomputable def anchor : Register → ℂ
  | .R0 => ⟨42, 0⟩
  | .R1 => ⟨0, 42⟩
  | .R2 => ⟨42, 0⟩
  | .R3 => ⟨0, 42⟩

def charge : Register → ℤ
  | .R0 => 1
  | .R1 => -1
  | .R2 => -1
  | .R3 => -1

noncomputable def drift (r : Register) : ℝ := (plane r).im

noncomputable def distance (r : Register) : ℝ := |drift r|

theorem plane_R0 : plane .R0 = ⟨42, 0⟩ := rfl
theorem plane_R1 : plane .R1 = ⟨0, 42⟩ := rfl
theorem plane_R2 : plane .R2 = ⟨-42, 0⟩ := rfl
theorem plane_R3 : plane .R3 = ⟨0, -42⟩ := rfl

theorem anchor_R0 : anchor .R0 = ⟨42, 0⟩ := rfl
theorem anchor_R1 : anchor .R1 = ⟨0, 42⟩ := rfl
theorem anchor_R2 : anchor .R2 = ⟨42, 0⟩ := rfl
theorem anchor_R3 : anchor .R3 = ⟨0, 42⟩ := rfl

theorem charge_R0 : charge .R0 = 1 := rfl
theorem charge_R1 : charge .R1 = -1 := rfl
theorem charge_R2 : charge .R2 = -1 := rfl
theorem charge_R3 : charge .R3 = -1 := rfl

theorem distance_R0 : distance .R0 = 0 := by
  simp [distance, drift, plane]

theorem distance_R1 : distance .R1 = 42 := by
  simp [distance, drift, plane]

theorem distance_R2 : distance .R2 = 0 := by
  simp [distance, drift, plane]

theorem distance_R3 : distance .R3 = 42 := by
  simp [distance, drift, plane]

theorem sign_flip_R2 : plane .R2 = -plane .R0 := by
  apply Complex.ext <;> simp [plane]

theorem sign_flip_R3 : plane .R3 = -plane .R1 := by
  apply Complex.ext <;> simp [plane]

inductive PlaneState where
  | noPlane
  | emptyFact
  | zeroed
  | negative
  | positive
  deriving DecidableEq, Repr

theorem ladder_noPlane_ne_emptyFact : PlaneState.noPlane ≠ PlaneState.emptyFact := by decide
theorem ladder_emptyFact_ne_zeroed : PlaneState.emptyFact ≠ PlaneState.zeroed := by decide
theorem ladder_zeroed_ne_negative : PlaneState.zeroed ≠ PlaneState.negative := by decide
theorem ladder_zeroed_ne_positive : PlaneState.zeroed ≠ PlaneState.positive := by decide
theorem ladder_negative_ne_positive : PlaneState.negative ≠ PlaneState.positive := by decide

theorem charge_order : (-1 : ℤ) < 0 ∧ (0 : ℤ) < 1 := by norm_num

def AdmissiblePair (qa qb : ℤ) : Prop := qa + qb = 0 ∧ qa ≠ 0

theorem opposite_admissible : AdmissiblePair 1 (-1) := by
  unfold AdmissiblePair
  norm_num

theorem zero_not_admissible : ¬ AdmissiblePair 0 0 := by
  unfold AdmissiblePair
  norm_num

theorem lone_plus_not_admissible : ¬ AdmissiblePair 1 0 := by
  unfold AdmissiblePair
  norm_num

theorem involution_folded (c : PlaneChargeInvolution) : c.qa + c.qb = 0 := c.folded

inductive RealityRelation where
  | interpretation
  | fiction
  deriving DecidableEq, Repr

theorem reality_interpretation_ne_fiction :
    RealityRelation.interpretation ≠ RealityRelation.fiction := by decide

theorem reality_degree_bounds : 0 ≤ (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ 1 := by norm_num

structure RotationLayer : Prop where
  plane_R0 : plane .R0 = ⟨42, 0⟩
  plane_R1 : plane .R1 = ⟨0, 42⟩
  plane_R2 : plane .R2 = ⟨-42, 0⟩
  plane_R3 : plane .R3 = ⟨0, -42⟩
  anchor_R0 : anchor .R0 = ⟨42, 0⟩
  anchor_R1 : anchor .R1 = ⟨0, 42⟩
  anchor_R2 : anchor .R2 = ⟨42, 0⟩
  anchor_R3 : anchor .R3 = ⟨0, 42⟩
  charge_R0 : charge .R0 = 1
  charge_R1 : charge .R1 = -1
  charge_R2 : charge .R2 = -1
  charge_R3 : charge .R3 = -1
  distance_R0 : distance .R0 = 0
  distance_R1 : distance .R1 = 42
  distance_R2 : distance .R2 = 0
  distance_R3 : distance .R3 = 42
  sign_flip_R2 : plane .R2 = -plane .R0
  sign_flip_R3 : plane .R3 = -plane .R1
  ladder_noPlane_ne_emptyFact : PlaneState.noPlane ≠ PlaneState.emptyFact
  ladder_emptyFact_ne_zeroed : PlaneState.emptyFact ≠ PlaneState.zeroed
  ladder_zeroed_ne_negative : PlaneState.zeroed ≠ PlaneState.negative
  ladder_zeroed_ne_positive : PlaneState.zeroed ≠ PlaneState.positive
  ladder_negative_ne_positive : PlaneState.negative ≠ PlaneState.positive
  charge_order : (-1 : ℤ) < 0 ∧ (0 : ℤ) < 1
  opposite_admissible : AdmissiblePair 1 (-1)
  zero_not_admissible : ¬ AdmissiblePair 0 0
  lone_plus_not_admissible : ¬ AdmissiblePair 1 0
  reality_interpretation_ne_fiction :
    RealityRelation.interpretation ≠ RealityRelation.fiction
  reality_degree_bounds : 0 ≤ (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ 1

theorem rotation_layer : RotationLayer where
  plane_R0 := plane_R0
  plane_R1 := plane_R1
  plane_R2 := plane_R2
  plane_R3 := plane_R3
  anchor_R0 := anchor_R0
  anchor_R1 := anchor_R1
  anchor_R2 := anchor_R2
  anchor_R3 := anchor_R3
  charge_R0 := charge_R0
  charge_R1 := charge_R1
  charge_R2 := charge_R2
  charge_R3 := charge_R3
  distance_R0 := distance_R0
  distance_R1 := distance_R1
  distance_R2 := distance_R2
  distance_R3 := distance_R3
  sign_flip_R2 := sign_flip_R2
  sign_flip_R3 := sign_flip_R3
  ladder_noPlane_ne_emptyFact := ladder_noPlane_ne_emptyFact
  ladder_emptyFact_ne_zeroed := ladder_emptyFact_ne_zeroed
  ladder_zeroed_ne_negative := ladder_zeroed_ne_negative
  ladder_zeroed_ne_positive := ladder_zeroed_ne_positive
  ladder_negative_ne_positive := ladder_negative_ne_positive
  charge_order := charge_order
  opposite_admissible := opposite_admissible
  zero_not_admissible := zero_not_admissible
  lone_plus_not_admissible := lone_plus_not_admissible
  reality_interpretation_ne_fiction := reality_interpretation_ne_fiction
  reality_degree_bounds := reality_degree_bounds

end FortyTwoI.Rotation
