import FortyTwoI.Ordinal
import FortyTwoI.TruthValue
import Mathlib.Order.WithBot

/-!
# Null below zero (`0.12.0`)

A chosen embedding places `GroundOrdinal.null` at the bottom of `WithBot Nat`
and the non-null witness at `0`:

- `null`        ↦ `⊥`
- `witnessNull` ↦ `0`

Under that embedding `null < 0` holds. This is the **information order**, not the
numeric order: the bottom is below false, not a negative number and not a zero
sign.

The module also separates two orders on the 0.11.0 truth layer:

- `infoLe`: `nullable` is the bottom; `falsum` and `verum` are incomparable.
- `truthLe`: on `Bool`, `false < true`, so `0 > 1` is false.

This is a checked component, not the `riemann-invariance-42i` target. The
embedding is a model choice, not an order already present on `GroundOrdinal`.
No analytic bridge is discharged here; the repo-wide `H_bridge` hypothesis in
`Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.NullOrder

open FortyTwoI.Ordinal
open FortyTwoI.Truth

/-- The chosen `WithBot Nat` embedding: null is the bottom, the witness is 0. -/
def toWithBotNat : GroundOrdinal → WithBot Nat
  | .null => ⊥
  | .witnessNull => ((0 : Nat) : WithBot Nat)

/-- The non-null witness is read as zero. -/
theorem witnessNull_eq_zero :
    toWithBotNat .witnessNull = ((0 : Nat) : WithBot Nat) := rfl

/-- Under the information-order embedding, null is strictly below zero. -/
theorem null_lt_zero :
    toWithBotNat .null < ((0 : Nat) : WithBot Nat) := by
  simp [toWithBotNat]

/-- Null is below zero, not equal to it. -/
theorem null_ne_zero :
    toWithBotNat .null ≠ ((0 : Nat) : WithBot Nat) := by
  simp [toWithBotNat]

/-- Information order on the three truth values: nullable is the bottom,
    and false / true are incomparable. -/
def infoLe : TruthValue → TruthValue → Prop
  | .nullable, _ => True
  | .falsum, .nullable => False
  | .falsum, .falsum => True
  | .falsum, .verum => False
  | .verum, .nullable => False
  | .verum, .falsum => False
  | .verum, .verum => True

/-- `nullable` is below every truth value in the information order. -/
theorem nullable_info_bottom (t : TruthValue) : infoLe .nullable t := by
  cases t <;> trivial

/-- `false` is not below `true` in the information order. -/
theorem falsum_not_info_le_verum : ¬ infoLe .falsum .verum := by
  simp [infoLe]

/-- `true` is not below `false` in the information order. -/
theorem verum_not_info_le_falsum : ¬ infoLe .verum .falsum := by
  simp [infoLe]

/-- Information order is reflexive. -/
theorem infoLe_refl (t : TruthValue) : infoLe t t := by
  cases t <;> simp [infoLe]

/-- Information order is antisymmetric. -/
theorem infoLe_antisymm {a b : TruthValue} (hab : infoLe a b) (hba : infoLe b a) :
    a = b := by
  cases a <;> cases b <;> simp [infoLe] at *

/-- Truth order on Booleans: false is below true. -/
def truthLe : Bool → Bool → Prop
  | false, _ => True
  | true, true => True
  | true, false => False

/-- `false < true` in the truth order. -/
theorem truth_false_below_true : truthLe false true := by
  simp [truthLe]

/-- `true < false` fails: `0 > 1` is false in the truth order. -/
theorem truth_true_not_below_false : ¬ truthLe true false := by
  simp [truthLe]

/-- The checked null-order component. -/
structure NullOrderLayer where
  witness_is_zero : toWithBotNat .witnessNull = ((0 : Nat) : WithBot Nat)
  null_below_zero : toWithBotNat .null < ((0 : Nat) : WithBot Nat)
  null_not_zero : toWithBotNat .null ≠ ((0 : Nat) : WithBot Nat)
  nullable_bottom : ∀ t : TruthValue, infoLe .nullable t
  falsum_not_info_le_verum : ¬ infoLe .falsum .verum
  verum_not_info_le_falsum : ¬ infoLe .verum .falsum
  info_refl : ∀ t : TruthValue, infoLe t t
  info_antisymm : ∀ a b : TruthValue, infoLe a b → infoLe b a → a = b
  truth_false_below_true : truthLe false true
  truth_true_not_below_false : ¬ truthLe true false

/-- Checked `0.12.0` null-below-zero layer. -/
theorem null_order_layer : NullOrderLayer where
  witness_is_zero := witnessNull_eq_zero
  null_below_zero := null_lt_zero
  null_not_zero := null_ne_zero
  nullable_bottom := nullable_info_bottom
  falsum_not_info_le_verum := falsum_not_info_le_verum
  verum_not_info_le_falsum := verum_not_info_le_falsum
  info_refl := infoLe_refl
  info_antisymm := fun _ _ => infoLe_antisymm
  truth_false_below_true := truth_false_below_true
  truth_true_not_below_false := truth_true_not_below_false

end FortyTwoI.NullOrder
