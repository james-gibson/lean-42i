import Mathlib.Tactic.NormNum

/-!
`42 / 42 = 1` and `42 - 42 = 0`, then a "qubit".

The two arithmetic facts are true and unequal in strength: division needs `42` to
be a unit, subtraction needs only an additive group. The Boolean reading is not
symmetric: `1 && !0` is true, `0 && !1` is false, so as conjunctions they are not
a parallel pair.

What survives is the two-element set of identities with `1 ≠ 0`, and the map from
that pair to the sign pair of the claim plane.
-/

namespace PrepQubit

/-- Division cancels `42` to the multiplicative identity. -/
theorem div_self_42 : (42 : ℚ) / 42 = 1 := by norm_num

/-- Subtraction cancels `42` to the additive identity. -/
theorem sub_self_42 : (42 : ℚ) - 42 = 0 := by norm_num

/-- The two identities are distinct: a field is nontrivial. Without this, the
    "qubit" has one state. -/
theorem identities_differ : (1 : ℚ) ≠ 0 := one_ne_zero

/-- The conjunction reading is not a symmetric pair: the two sides have
    different truth values. This is the part of the comment that is wrong. -/
theorem conjunction_is_not_symmetric :
    (true && !false) ≠ (false && !true) := by
  decide

/-- The identity pair `{0, 1}` mapped to the sign pair `{-1, 1}`. This is the map
    the comment is missing: `ε ↦ 2ε - 1`. -/
def signOf : Bool → ℤ
  | false => -1
  | true => 1

theorem signOf_true : signOf true = 1 := rfl
theorem signOf_false : signOf false = -1 := rfl

/-- The sign pair is the identity pair under `2ε - 1`; it is a bijection. -/
theorem signOf_injective : Function.Injective signOf := by
  intro a b h
  cases a <;> cases b <;> simp [signOf] at h ⊢

/-- And no member of the sign pair is the additive identity, which is what makes
    the pair a *charge* rather than a *zero*. -/
theorem signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by
  cases b <;> decide

end PrepQubit
