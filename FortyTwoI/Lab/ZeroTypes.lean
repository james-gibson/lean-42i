import Mathlib

/-!
# The zero slot is type-dependent (`exp/zero-types`)

"we could declare the RH zero different than the null and signed zero, while also postulating
Navier–Stokes value is not null"

The four-slot language is shared, but the **zero slot** is filled by different *types*:

| zeroth | type | the zero |
| --- | --- | --- |
| the null | `Set ℕ` | `∅`, the bottom of `⊆` |
| the signed zero | `SignedZero` | the sign carrier |
| the RH zero | `ℂ` | a point, the zero of `ζ` |
| the Navier–Stokes value | `FlowField` | **not null** — a field with a nonzero point |

So the RH zero is *different* from the null and the signed zero (a point, not a set or a
carrier), and the Navier–Stokes value is **not null** (a field, not a zero). The shared language
comments on each, but does not identify them — which is the honest sense in which 42i is a
commentary, not an equation.

No `sorry`, no external import.
-/

namespace FortyTwoI.Lab.ZeroTypes

/-- The set-zero: `∅`. -/
def setZero : Set ℕ := ∅

/-- The carrier-zero: a signed zero. -/
structure SignedZero where
  sign : ℤ
  hsign : sign = 1 ∨ sign = -1

/-- The carrier-zero instance. -/
def carrierZero : SignedZero := ⟨1, Or.inl rfl⟩

/-- The point-zero: `0 : ℂ` (the RH zero's home). -/
def pointZero : ℂ := 0

/-- A flow field: the Navier–Stokes value is not null. -/
structure FlowField where
  velocity : ℝ → ℝ
  not_null : ∃ x, velocity x ≠ 0

/-- The four zeros live in four different types; the shared language applies to each. -/
theorem zeros_live_in_types :
    (setZero : Set ℕ) = ∅ ∧ (carrierZero : SignedZero).sign = 1 ∧ (pointZero : ℂ) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The Navier–Stokes value is not null: the field has a nonzero point. -/
theorem navier_stokes_not_null (f : FlowField) : ∃ x, f.velocity x ≠ 0 :=
  f.not_null

end FortyTwoI.Lab.ZeroTypes
