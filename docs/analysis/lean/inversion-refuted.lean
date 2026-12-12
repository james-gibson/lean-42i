import FortyTwoI.Analytic
import FortyTwoI.Quadrature

/-!
Can `H_pos` and `h_closure` be inverted — `h_pos : h_closure` and
`h_closure : h_pos`?

They are not the same proposition, and the difference is not stylistic.

`h_closure` at a point is `s.re = 1/2` for *that point*, because its antecedent
is proved. `H_pos` is that claim *restricted to the nontrivial zeros*. The
unrestricted form is false at `s = 1`, so identifying the two does not make
`H_pos` true — it makes `H_pos` false, which is the assertion that some
nontrivial zero lies off the line.

The domain restriction is the whole content.
-/

namespace PrepInvert

open FortyTwoI.Analytic
open FortyTwoI.Quadrature

/-- An assumption whose antecedent is a theorem is the consequent. -/
theorem proved_antecedent_collapses (P Q : Prop) (hP : P) : (P → Q) ↔ Q :=
  ⟨fun h => h hP, fun h => fun _ => h⟩

/-- `Wobble 0` is the line. -/
theorem wobble_zero_iff (s : ℂ) : Wobble s = 0 ↔ s.re = 1 / 2 := by
  unfold Wobble
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- Unrestricted, the closure claim is false: `s = 1` refutes it. -/
theorem unrestricted_closure_is_false :
    ¬ ∀ s : ℂ,
      tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2 := by
  intro h
  have := h 1 (by rw [two_pi_closure])
  norm_num at this

/-- Identifying `H_pos` with the *unrestricted* closure claim makes `H_pos` false.
    Since `¬ H_pos` says some nontrivial zero is off the line, the identification
    is equivalent to asserting that the Riemann Hypothesis fails. -/
theorem identifying_them_refutes_H_pos
    (h : H_pos ↔ ∀ s : ℂ,
      tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) :
    ¬ H_pos := by
  intro hp
  exact unrestricted_closure_is_false (h.mp hp)

/-- Restricted to the zeros, the two are the same statement. This is the only
    level at which the inversion holds. -/
theorem H_pos_is_the_restricted_closure :
    H_pos ↔ ∀ s : ℂ, NontrivialZero s →
      (tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) := by
  have collapse : ∀ s : ℂ,
      (tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) ↔
        s.re = 1 / 2 :=
    fun s => proved_antecedent_collapses _ _ two_pi_closure
  unfold H_pos
  constructor
  · intro h s hs
    exact (collapse s).mpr ((wobble_zero_iff s).mp (h s hs))
  · intro h s hs
    exact (wobble_zero_iff s).mpr (h s hs (by rw [two_pi_closure]))

/-- The witness that separates them: a point that is off the line and is not a
    zero. The restriction excludes exactly these. -/
theorem the_difference_is_the_domain :
    ¬ NontrivialZero 1 ∧ (1 : ℂ).re ≠ 1 / 2 := by
  refine ⟨fun h => h.2.1 rfl, ?_⟩
  norm_num

end PrepInvert
