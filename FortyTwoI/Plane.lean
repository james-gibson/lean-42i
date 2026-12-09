import FortyTwoI.Ordinal
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FortyTwoI.Plane

open FortyTwoI.Ordinal

/-- The 42i nominal plane declared at Re(s) = 1/2. -/
def OnNominalPlane (s : ℂ) : Prop :=
  s.re = 1 / 2

/-- Reflection across the nominal plane s ↦ 1 - s. -/
def reflect (s : ℂ) : ℂ :=
  1 - s

/-- Signed departure from the nominal plane. -/
noncomputable def signedDeparture (s : ℂ) : ℝ :=
  s.re - 1 / 2

/-- Unsigned departure (wobble) from the nominal plane. -/
noncomputable def Wobble (s : ℂ) : ℝ :=
  |signedDeparture s|

/-- Ordinal reading: `null` exactly when `Wobble` vanishes, `witnessNull` otherwise. -/
noncomputable def ordinalState (s : ℂ) : FortyTwoI.Ordinal.GroundOrdinal :=
  if Wobble s = 0 then .null else .witnessNull

/-- Reflection is an involution on ℂ. -/
theorem reflect_involutive (s : ℂ) : reflect (reflect s) = s := by
  unfold reflect
  ring

/-- Reflection negates the signed departure across 1/2. -/
theorem signedDeparture_reflect (s : ℂ) :
    signedDeparture (reflect s) = -signedDeparture s := by
  unfold signedDeparture reflect
  simp
  ring

/-- Reflection preserves the unsigned wobble. -/
theorem wobble_reflect (s : ℂ) : Wobble (reflect s) = Wobble s := by
  unfold Wobble
  rw [signedDeparture_reflect, abs_neg]

/-- A point lies on the nominal plane iff its real part is invariant under reflection. -/
theorem onNominalPlane_iff_re_fixed (s : ℂ) :
    OnNominalPlane s ↔ (reflect s).re = s.re := by
  unfold OnNominalPlane reflect
  simp
  constructor <;> intro h <;> linarith

/-- A point lies on the nominal plane iff its wobble is zero. -/
theorem onNominalPlane_iff_wobble_zero (s : ℂ) :
    OnNominalPlane s ↔ Wobble s = 0 := by
  unfold OnNominalPlane Wobble signedDeparture
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- A predicate on ℂ is 42i-balanced if it is closed under reflection
    and cannot hold strictly to the left of the nominal plane (Re(s) < 1/2). -/
structure Is42iBalanced (P : ℂ → Prop) : Prop where
  reflect_closed : ∀ s : ℂ, P s → P (reflect s)
  left_barrier : ∀ s : ℂ, P s → 1 / 2 ≤ s.re

/-- Core 42i plane theorem: any 42i-balanced predicate forces all members onto Re(s) = 1/2. -/
theorem onNominalPlane_of_balanced {P : ℂ → Prop} (hbal : Is42iBalanced P)
    {s : ℂ} (hs : P s) : OnNominalPlane s := by
  have hleft : 1 / 2 ≤ s.re := hbal.left_barrier s hs
  have href : 1 / 2 ≤ (reflect s).re := hbal.left_barrier (reflect s) (hbal.reflect_closed s hs)
  unfold OnNominalPlane reflect at *
  simp at href
  linarith

end FortyTwoI.Plane
