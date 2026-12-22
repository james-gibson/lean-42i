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

/-- Balance is a property of the predicate's meaning, not its spelling:
    pointwise-equivalent predicates are balanced together. -/
theorem is42iBalanced_congr {P Q : ℂ → Prop} (h : ∀ s : ℂ, P s ↔ Q s) :
    Is42iBalanced P ↔ Is42iBalanced Q := by
  constructor
  · intro hb
    exact ⟨fun s hs => (h _).mp (hb.reflect_closed s ((h s).mpr hs)),
      fun s hs => hb.left_barrier s ((h s).mpr hs)⟩
  · intro hb
    exact ⟨fun s hs => (h _).mpr (hb.reflect_closed s ((h s).mp hs)),
      fun s hs => hb.left_barrier s ((h s).mp hs)⟩

/-- A mirror-closed sub-predicate of a balanced one is balanced: the barrier is
    inherited, and the mirror closure is supplied by the caller. This is how one
    guest's theorem is used for another. -/
theorem Is42iBalanced.of_subset {P Q : ℂ → Prop} (hQ : Is42iBalanced Q)
    (hsub : ∀ s : ℂ, P s → Q s) (hrefl : ∀ s : ℂ, P s → P (reflect s)) :
    Is42iBalanced P where
  reflect_closed := hrefl
  left_barrier := fun s hs => hQ.left_barrier s (hsub s hs)

/-- Centering the origin on the null linearizes the mirror: in units
    `u = s - 1/2` the reflection is the sign flip `u ↦ -u`. -/
theorem reflect_centered (u : ℂ) : reflect (1 / 2 + u) - 1 / 2 = -u := by
  unfold reflect
  ring

/-- An odd function vanishes at the fixed point of the reflection. The parity
    does the nulling exactly: a quantity that is odd under the mirror is zero at
    the null without any assumption that it is absent. -/
theorem odd_at_fixed_eq_zero {f : ℂ → ℂ} (hodd : ∀ s, f (reflect s) = -f s) :
    f (1 / 2) = 0 := by
  have h := hodd (1 / 2)
  rw [show reflect (1 / 2) = 1 / 2 from by unfold reflect; ring] at h
  have h2 : f (1 / 2) + f (1 / 2) = 0 := by
    have h3 := congrArg (fun x => x + f (1 / 2)) h
    simpa using h3
  exact add_self_eq_zero.mp h2

/-- The half-turn `z ↦ -z` has the unique fixed point `0`: the null of the sign
    is the origin, not `1/2` (which is the mirror's null). -/
theorem neg_fixed_iff (z : ℂ) : -z = z ↔ z = 0 := by
  constructor
  · intro h
    have h2 : z + z = 0 := neg_eq_iff_add_eq_zero.mp h
    exact add_self_eq_zero.mp h2
  · intro h
    rw [h]
    ring

/-- The number one is odd in the exact sense: the half-turn moves it. -/
theorem neg_one_ne_one : (-(1 : ℂ)) ≠ 1 := by
  norm_num

/-- Every value is traced by the sign flip: `z` and `-z` are one orbit, and the
    orbit is a singleton only at the null. -/
theorem neg_orbit_singleton_iff (z : ℂ) : ({z, -z} : Set ℂ) = {z} ↔ z = 0 := by
  constructor
  · intro h
    have h1 : -z ∈ ({z, -z} : Set ℂ) := by simp
    rw [h] at h1
    exact (neg_fixed_iff z).mp (by simpa using h1)
  · intro h
    rw [h]
    simp

/-- The square does not determine the vector: it is invariant under the half-turn,
    so `a² = b²` leaves exactly the two candidates `b = a` and `b = -a`. -/
theorem sq_eq_sq_iff_eq_or_eq_neg (a b : ℂ) : a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have h2 : (a - b) * (a + b) = 0 := by
      have h3 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      rw [h3, h, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      rwa [sub_eq_zero] at h3
    · right
      rw [add_eq_zero_iff_eq_neg] at h3
      exact h3
  · rintro (rfl | rfl) <;> ring

/-- "Squaring forces you back onto the real" is exact on the two axes: the square of
    a complex number is real exactly when the vector lies on the real or the
    imaginary axis. -/
theorem im_sq_eq_zero_iff (z : ℂ) : (z ^ 2).im = 0 ↔ z.re = 0 ∨ z.im = 0 := by
  rw [pow_two, Complex.mul_im, mul_comm z.im z.re]
  constructor
  · intro h
    exact mul_eq_zero.mp (add_self_eq_zero.mp h)
  · rintro (h | h) <;> simp [h]

end FortyTwoI.Plane
