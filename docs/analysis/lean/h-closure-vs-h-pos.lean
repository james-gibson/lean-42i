import FortyTwoI.Analytic
import FortyTwoI.Quadrature

/-!
Is `h_closure` the same statement as `H_pos`?

`h_closure` is an implication whose antecedent is *proved* (`two_pi_closure`).
An implication with a proved antecedent is the consequent — so `h_closure` is
`s.re = 1/2` at one point, which is the target, not a step toward it.
Universalising it over the zeros gives `H_pos`; universalising it over all of `ℂ`
would be false.

The lemma that does the work is the schema: `(P → Q) ↔ Q` when `P` is proved.
-/

namespace PrepCollapse

open FortyTwoI.Analytic
open FortyTwoI.Quadrature

/-- An assumption whose antecedent is a theorem is the goal, not an assumption. -/
theorem proved_antecedent_collapses (P Q : Prop) (hP : P) : (P → Q) ↔ Q :=
  ⟨fun h => h hP, fun h => fun _ => h⟩

/-- Wobble zero is the nominal line, exactly. -/
theorem wobble_zero_iff (s : ℂ) : Wobble s = 0 ↔ s.re = 1 / 2 := by
  unfold Wobble
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- `H_pos` says nothing more than: every nontrivial zero has real part `1/2`. -/
theorem H_pos_as_a_line_statement :
    H_pos ↔ ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  unfold H_pos
  simp only [wobble_zero_iff]

/-- `h_closure` at a point is that point's conclusion: the antecedent is proved. -/
theorem h_closure_is_the_conclusion (s : ℂ) :
    (tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) ↔
      s.re = 1 / 2 :=
  proved_antecedent_collapses _ _ two_pi_closure

/-- And it cannot be universalised over `ℂ`: there it is false. -/
theorem h_closure_universal_is_false :
    ¬ ∀ s : ℂ, tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2 := by
  intro h
  have := h 1 (by rw [two_pi_closure])
  norm_num at this

end PrepCollapse
