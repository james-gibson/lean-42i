import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
"A perfect wobble that starts on real zeros should continue on real zeros."

The functional-equation involution `s ↦ 1 - s` is the symmetry the corpus
proves, and a set can carry a point on the line beside a point off it while
staying closed under it. So one zero on the line does not propagate to the set.
-/

namespace PrepContinue

def Q (s : ℂ) : Prop := s.re = 1 / 4 ∨ s.re = 3 / 4 ∨ s.re = 1 / 2

theorem Q_sym (s : ℂ) (h : Q s) : Q (1 - s) := by
  rcases h with h | h | h <;> simp [Q, h] <;> norm_num

theorem Q_on_the_line : ∃ s : ℂ, Q s ∧ s.re = 1 / 2 := by
  refine ⟨(1 / 2 : ℂ), Or.inr (Or.inr ?_), ?_⟩
  · norm_num
  · norm_num

theorem Q_off_the_line : ∃ s : ℂ, Q s ∧ s.re ≠ 1 / 2 := by
  refine ⟨(1 / 4 : ℂ), Or.inl ?_, ?_⟩
  · norm_num
  · norm_num

/-- Closed under the involution, and still holds a point on the line next to a
    point off it: "continues on the line" is not a consequence of symmetry. -/
theorem one_on_line_does_not_propagate :
    (∀ s : ℂ, Q s → Q (1 - s)) ∧
      (∃ s : ℂ, Q s ∧ s.re = 1 / 2) ∧
      (∃ s : ℂ, Q s ∧ s.re ≠ 1 / 2) :=
  ⟨Q_sym, Q_on_the_line, Q_off_the_line⟩

end PrepContinue
