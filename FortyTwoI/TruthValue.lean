import Mathlib.Data.Option.Basic

/-!
# Three-valued truth layer (`0.11.0`)

The `nullable / false / true` layer is `Option Bool`, not `Nat`:

- `none`        → `nullable` (no truth value)
- `some false`  → `falsum`   (ordinal `0`)
- `some true`   → `verum`    (ordinal `1`)

`lt3` is the three-valued comparison on `Option Nat`: it is `nullable` when
either side is absent, and otherwise returns `verum` / `falsum` by `<`.

This is a checked component, not the `riemann-invariance-42i` target. It does
not identify `nullable` with `GroundOrdinal.null` or with `AssumedTrue`; the
nullable value is an absent truth value, while the ordinal floor is a present
value. No analytic bridge is discharged here; the repo-wide `H_bridge`
hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.Truth

/-- The three truth values: no value, false, true. -/
inductive TruthValue where
  | nullable
  | falsum
  | verum
  deriving DecidableEq, Repr

/-- `Option Bool` is exactly the nullable Boolean layer. -/
def ofOptionBool : Option Bool → TruthValue
  | none => .nullable
  | some false => .falsum
  | some true => .verum

/-- The inverse reading: a truth value is an optional Boolean. -/
def toOptionBool : TruthValue → Option Bool
  | .nullable => none
  | .falsum => some false
  | .verum => some true

/-- Every truth value is nullable, false, or true. -/
theorem three_values (t : TruthValue) :
    t = .nullable ∨ t = .falsum ∨ t = .verum := by
  cases t <;> simp

/-- The `Option Bool` reading round-trips in one direction. -/
theorem toOptionBool_ofOptionBool (o : Option Bool) :
    toOptionBool (ofOptionBool o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- The `Option Bool` reading round-trips in the other direction. -/
theorem ofOptionBool_toOptionBool (t : TruthValue) :
    ofOptionBool (toOptionBool t) = t := by
  cases t <;> rfl

/-- Three-valued negation: absent stays absent, false and true swap. -/
def not3 : TruthValue → TruthValue
  | .nullable => .nullable
  | .falsum => .verum
  | .verum => .falsum

/-- Negation is an involution on the three values. -/
theorem not3_involutive (t : TruthValue) : not3 (not3 t) = t := by
  cases t <;> rfl

/-- Negation commutes with the optional-Boolean reading. -/
theorem not3_ofOptionBool (o : Option Bool) :
    not3 (ofOptionBool o) = ofOptionBool (o.map Bool.not) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Three-valued comparison on optional naturals.
    `nullable` if either side is absent; otherwise `verum` / `falsum` by `<`. -/
def lt3 : Option Nat → Option Nat → TruthValue
  | none, _ => .nullable
  | _, none => .nullable
  | some a, some b => if a < b then .verum else .falsum

/-- `0 < 1` is true. -/
theorem zero_lt_one_true : lt3 (some 0) (some 1) = .verum := by
  decide

/-- `0 > 1` is false (equivalently `1 < 0` is false). -/
theorem zero_gt_one_false : lt3 (some 1) (some 0) = .falsum := by
  decide

/-- Comparing against an absent value is nullable. -/
theorem lt3_none_left (y : Option Nat) : lt3 none y = .nullable := by
  cases y <;> rfl

/-- Comparing an absent value is nullable. -/
theorem lt3_none_right (x : Option Nat) : lt3 x none = .nullable := by
  cases x <;> rfl

/-- On present values, `lt3` is true exactly when `<` holds. -/
theorem lt3_some_verum_iff (a b : Nat) :
    lt3 (some a) (some b) = .verum ↔ a < b := by
  by_cases h : a < b <;> simp [lt3, h]

/-- On present values, `lt3` is false exactly when `<` fails. -/
theorem lt3_some_falsum_iff (a b : Nat) :
    lt3 (some a) (some b) = .falsum ↔ ¬ a < b := by
  by_cases h : a < b <;> simp [lt3, h]

/-- The checked three-valued layer. -/
structure TruthValueLayer where
  three_values : ∀ t : TruthValue, t = .nullable ∨ t = .falsum ∨ t = .verum
  option_roundtrip : ∀ o : Option Bool, toOptionBool (ofOptionBool o) = o
  value_roundtrip : ∀ t : TruthValue, ofOptionBool (toOptionBool t) = t
  negation_involutive : ∀ t : TruthValue, not3 (not3 t) = t
  negation_option :
    ∀ o : Option Bool, not3 (ofOptionBool o) = ofOptionBool (o.map Bool.not)
  zero_lt_one : lt3 (some 0) (some 1) = .verum
  zero_gt_one : lt3 (some 1) (some 0) = .falsum
  none_left : ∀ y : Option Nat, lt3 none y = .nullable
  none_right : ∀ x : Option Nat, lt3 x none = .nullable
  some_verum_iff : ∀ a b : Nat, lt3 (some a) (some b) = .verum ↔ a < b
  some_falsum_iff : ∀ a b : Nat, lt3 (some a) (some b) = .falsum ↔ ¬ a < b

/-- Checked `0.11.0` three-valued truth layer. -/
theorem truth_value_layer : TruthValueLayer where
  three_values := three_values
  option_roundtrip := toOptionBool_ofOptionBool
  value_roundtrip := ofOptionBool_toOptionBool
  negation_involutive := not3_involutive
  negation_option := not3_ofOptionBool
  zero_lt_one := zero_lt_one_true
  zero_gt_one := zero_gt_one_false
  none_left := lt3_none_left
  none_right := lt3_none_right
  some_verum_iff := lt3_some_verum_iff
  some_falsum_iff := lt3_some_falsum_iff

end FortyTwoI.Truth
