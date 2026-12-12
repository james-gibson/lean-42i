import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
Does the functional-equation symmetry pin the line?

`H_zero_symmetry` says the zero set is closed under `s ↦ 1 - s`. That is a
symmetry about `1/2`, and a symmetry about `1/2` is satisfied by sets nowhere
near `1/2`. The counter-model below is closed under the involution and disjoint
from the nominal line, so no argument that uses symmetry alone can conclude
`s.re = 1/2`.
-/

namespace PrepSymmetry

/-- Two vertical lines, mirror images of one another about `1/2`. -/
def P (s : ℂ) : Prop := s.re = 1 / 4 ∨ s.re = 3 / 4

theorem P_sym (s : ℂ) (h : P s) : P (1 - s) := by
  rcases h with h | h
  · right
    simp only [Complex.sub_re, Complex.one_re, h]
    norm_num
  · left
    simp only [Complex.sub_re, Complex.one_re, h]
    norm_num

theorem P_off_the_line : ∃ s : ℂ, P s ∧ s.re ≠ 1 / 2 := by
  refine ⟨(1 / 4 : ℂ), Or.inl ?_, ?_⟩
  · norm_num
  · norm_num

/-- Symmetry about `1/2` does not imply the line: a closed, off-line model. -/
theorem symmetry_alone_does_not_pin_the_line :
    (∀ s : ℂ, P s → P (1 - s)) ∧ ∃ s : ℂ, P s ∧ s.re ≠ 1 / 2 :=
  ⟨P_sym, P_off_the_line⟩

end PrepSymmetry
