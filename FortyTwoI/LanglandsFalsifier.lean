import FortyTwoI.LanglandsCarrier

/-!
# Falsifier for the symmetry-only Langlands route

The functional equation and real coefficients of `CompletedLFunction` are not
sufficient for GRH. The polynomial `(s - 3)(s + 2)` satisfies both clauses with
`ω = 1` and has zeros at `3` and `-2`, off and to the left of the nominal plane.

So any Langlands-side derivation of GRH must supply the one-sided barrier
(`∀ s, Λ s = 0 → 1 / 2 ≤ s.re`), not just the functional equation. This is the
generalized-carrier form of the lab's `exp/converse-shape` finding, stated
against the exact interface that `Challenge.lean`'s GRH clauses use.
-/

namespace FortyTwoI.LanglandsFalsifier

open FortyTwoI.Plane
open FortyTwoI.LanglandsCarrier

private lemma conj_three : starRingEnd ℂ (3 : ℂ) = 3 := by
  rw [← Complex.ofReal_ofNat]
  exact Complex.conj_ofReal 3

private lemma conj_two : starRingEnd ℂ (2 : ℂ) = 2 := by
  rw [← Complex.ofReal_ofNat]
  exact Complex.conj_ofReal 2

/-- The simplest completed-L-function-shaped counterexample: `(s - 3)(s + 2)`. -/
def toyCompletedLFunction : CompletedLFunction where
  Λ s := (s - 3) * (s + 2)
  ω := 1
  ω_ne_zero := by norm_num
  real_coeff := by
    intro s
    simp [map_mul, map_add, map_sub, conj_three, conj_two]
  fe := by
    intro s
    simp [map_mul, map_add, map_sub, conj_three, conj_two]
    ring

/-- It has a zero strictly right of the critical line. -/
theorem toy_zero_off_line : ZeroSet toyCompletedLFunction 3 := by
  norm_num [ZeroSet, toyCompletedLFunction]

/-- And a zero strictly left of it. -/
theorem toy_zero_left : ZeroSet toyCompletedLFunction (-2) := by
  norm_num [ZeroSet, toyCompletedLFunction]

/-- The functional equation plus real coefficients do not imply GRH. -/
theorem fe_real_coeff_not_sufficient :
    ∃ F : CompletedLFunction, ¬ (∀ s : ℂ, ZeroSet F s → s.re = 1 / 2) := by
  refine ⟨toyCompletedLFunction, ?_⟩
  intro h
  have h3 := h 3 toy_zero_off_line
  norm_num at h3

/-- The same witness refutes 42i balance: reflection closure is free, the left
    barrier is the whole content. -/
theorem fe_real_coeff_not_balanced :
    ∃ F : CompletedLFunction, ¬ Is42iBalanced (ZeroSet F) := by
  refine ⟨toyCompletedLFunction, ?_⟩
  intro h
  have hb := (zeroSet_balanced_iff_left_barrier toyCompletedLFunction).mp h (-2) toy_zero_left
  norm_num at hb

end FortyTwoI.LanglandsFalsifier
