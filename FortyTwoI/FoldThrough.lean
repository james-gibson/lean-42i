import FortyTwoI.CarrierBridge
import FortyTwoI.ParabolicVertex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-!
# Fold comparison (`0.24.0`)

Checks which “through 42i space and back” operations preserve zero wobble:

- `T(s) = 1 - s`: `T² = id`, `wobble (T s) = wobble s`, and
  `ParadoxicalStationary σ (T s) ↔ ParadoxicalStationary σ s`;
- `N(s) = -s`: `N² = id`, but `wobble (-1/2) = 1` and `-1/2` is not the
  stationary vertex of the positive potential;
- the 90° tick `R(s) = i s`: `R⁴ = id`, so four ticks restore the wobble,
  while one tick sends `1/2` to `1/2 i` with wobble `1/2`;
- a carrier zero is reflect-closed: `CarrierZero c (1-s) ↔ CarrierZero c s`.

So the functional-equation fold behaves the same; the half-turn about zero and
the single 90° tick do not. The “paradox” is demanding a single 90° tick fix a
nonzero line. No ζ/RH bridge is claimed; the repo-wide `h_pos_sign` sorry remains.
-/

namespace FortyTwoI.Fold

open FortyTwoI.Plane
open FortyTwoI.ParabolicVertex
open FortyTwoI.CarrierBridge

/-- The analytic shadow of the 42i departure, restated locally to avoid
    importing the analytic `h_pos_sign` sorry. -/
noncomputable def wobble (s : ℂ) : ℝ := |s.re - 1 / 2|

theorem fold_T_involutive (s : ℂ) : 1 - (1 - s) = s := by ring

theorem wobble_T (s : ℂ) : wobble (1 - s) = wobble s := by
  unfold wobble
  have h : (1 - s).re = 1 - s.re := by simp
  rw [h]
  have h' : 1 - s.re - 1 / 2 = -(s.re - 1 / 2) := by ring
  rw [h', abs_neg]

theorem zero_wobble_T_iff (s : ℂ) : wobble (1 - s) = 0 ↔ wobble s = 0 := by
  rw [wobble_T]

theorem stationary_T (σ : SignOrdinality) (s : ℂ) :
    ParadoxicalStationary σ (1 - s) ↔ ParadoxicalStationary σ s := by
  unfold ParadoxicalStationary timeGradient operationalZero SignOrdinality.toReal
  have h : (1 - s).re = 1 - s.re := by simp
  rw [h]
  constructor <;> intro hz <;> linarith

theorem fold_N_involutive (s : ℂ) : -(-s) = s := by ring

theorem wobble_N_half : wobble (-(1 / 2 : ℂ)) = 1 := by
  norm_num [wobble]

theorem not_stationary_N_half :
    ¬ ParadoxicalStationary .positive (-(1 / 2 : ℂ)) := by
  unfold ParadoxicalStationary timeGradient operationalZero SignOrdinality.toReal
  norm_num

theorem tick_four (s : ℂ) :
    Complex.I * (Complex.I * (Complex.I * (Complex.I * s))) = s := by
  calc
    Complex.I * (Complex.I * (Complex.I * (Complex.I * s)))
        = (Complex.I * Complex.I) * (Complex.I * Complex.I) * s := by ring
    _ = (-1 : ℂ) * (-1 : ℂ) * s := by rw [Complex.I_mul_I]
    _ = s := by ring

theorem wobble_tick_four (s : ℂ) :
    wobble (Complex.I * (Complex.I * (Complex.I * (Complex.I * s)))) = wobble s := by
  rw [tick_four]

theorem wobble_tick_one_half :
    wobble (Complex.I * (1 / 2 : ℂ)) = 1 / 2 := by
  norm_num [wobble]

theorem carrier_reflect_iff (c : FoldedCarrier) (s : ℂ) :
    CarrierZero c (1 - s) ↔ CarrierZero c s := by
  constructor
  · intro h
    have h' := carrierZero_reflect c (1 - s) h
    simpa [reflect] using h'
  · intro h
    exact carrierZero_reflect c s h

structure FoldLayer : Prop where
  fold_T_involutive : ∀ s : ℂ, 1 - (1 - s) = s
  wobble_T : ∀ s : ℂ, wobble (1 - s) = wobble s
  zero_wobble_T_iff : ∀ s : ℂ, wobble (1 - s) = 0 ↔ wobble s = 0
  stationary_T : ∀ (σ : SignOrdinality) (s : ℂ),
    ParadoxicalStationary σ (1 - s) ↔ ParadoxicalStationary σ s
  fold_N_involutive : ∀ s : ℂ, -(-s) = s
  wobble_N_half : wobble (-(1 / 2 : ℂ)) = 1
  not_stationary_N_half : ¬ ParadoxicalStationary .positive (-(1 / 2 : ℂ))
  tick_four : ∀ s : ℂ,
    Complex.I * (Complex.I * (Complex.I * (Complex.I * s))) = s
  wobble_tick_four : ∀ s : ℂ,
    wobble (Complex.I * (Complex.I * (Complex.I * (Complex.I * s)))) = wobble s
  wobble_tick_one_half : wobble (Complex.I * (1 / 2 : ℂ)) = 1 / 2
  carrier_reflect_iff : ∀ (c : FoldedCarrier) (s : ℂ),
    CarrierZero c (1 - s) ↔ CarrierZero c s

theorem fold_through_42i_layer : FoldLayer where
  fold_T_involutive := fold_T_involutive
  wobble_T := wobble_T
  zero_wobble_T_iff := zero_wobble_T_iff
  stationary_T := stationary_T
  fold_N_involutive := fold_N_involutive
  wobble_N_half := wobble_N_half
  not_stationary_N_half := not_stationary_N_half
  tick_four := tick_four
  wobble_tick_four := wobble_tick_four
  wobble_tick_one_half := wobble_tick_one_half
  carrier_reflect_iff := carrier_reflect_iff

end FortyTwoI.Fold
