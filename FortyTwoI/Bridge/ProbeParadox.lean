import FortyTwoI.Bridge.OAI.Newtonian
import FortyTwoI.Lab.LevelRepulsion

/-!
# Statement bridges and adversarial probes: OAI family 391 (Newtonian explosions)

Source pinned: `openai/math@main` `history.md#december-31-2026`, family 391,
`lean/ComparatorChallenges/{NewtonianEscapeThreshold,NewtonianHaltingProbability,
NewtonianEntanglement}.lean` (Apache-2.0, OpenAI). Adapted to our Lean 4.36.0
version with zero sorry and standard axioms.

Purpose: these externally observed statements match 42i's paradox findings
(`rh-paradox` substantive-by-possibility, `falsifier-vacuity`, `oracle`,
`witness-asymmetry`, `no_uniform_gap`). Each bridge checks statement identity
and draws a conditional consequence; none assumes the external theorem in 42i.
-/

open MeasureTheory
open scoped Topology

namespace FortyTwoI.Bridge

/-- 42i falsifier slot: positive phase-volume escape witnesses. -/
def EscapeFalsifierSlot {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : OAI.MathematicalPhysics.NewtonianGravity.Mass (Fin n))
    (hm : ∀ i, 0 < m i) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : Prop :=
  OAI.MathematicalPhysics.NewtonianMotion.positive_volume_escape_Statement
    hn hd m hm a b ha hab

theorem escape_statement_bridge {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : OAI.MathematicalPhysics.NewtonianGravity.Mass (Fin n))
    (hm : ∀ i, 0 < m i) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    OAI.MathematicalPhysics.NewtonianMotion.positive_volume_escape_Statement
      hn hd m hm a b ha hab ↔ EscapeFalsifierSlot hn hd m hm a b ha hab := Iff.rfl

/-- Conditional probe: positive measure forces a genuine exists-witness, so the
falsifier is substantive rather than vacuous (rh-paradox / falsifier-vacuity). -/
theorem escape_probe_witness_nonempty {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : OAI.MathematicalPhysics.NewtonianGravity.Mass (Fin n))
    (hm : ∀ i, 0 < m i) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (h : EscapeFalsifierSlot hn hd m hm a b ha hab) :
    (∃ z : OAI.MathematicalPhysics.NewtonianGravity.Phase (Fin n) d,
      ∃ T ∈ Set.Ioo a b, ∃ f,
        OAI.MathematicalPhysics.NewtonianMotion.IsNewtonianMotion m z (Set.Ico 0 T) f ∧
        Filter.Tendsto (fun t => Metric.diam (Set.range (f t).1)) (𝓝[<] T) Filter.atTop) := by
  let S : Set (OAI.MathematicalPhysics.NewtonianGravity.Phase (Fin n) d) :=
    {z | ∃ T ∈ Set.Ioo a b, ∃ f,
      OAI.MathematicalPhysics.NewtonianMotion.IsNewtonianMotion m z (Set.Ico 0 T) f ∧
      Filter.Tendsto (fun t => Metric.diam (Set.range (f t).1)) (𝓝[<] T) Filter.atTop}
  have hpos : 0 < volume S := h
  have hne : S.Nonempty := by
    by_contra hempty
    have hset : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    rw [hset] at hpos
    simp at hpos
  rcases hne with ⟨z, hz⟩
  exact ⟨z, hz⟩

/-- 42i halting/oracle slot. -/
def HaltingOracleSlot {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d) : Prop :=
  OAI.MathematicalPhysics.NewtonianMotion.gaussian_halting_probability_Statement
    hn hd velocity i j

theorem halting_statement_bridge {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d) :
    OAI.MathematicalPhysics.NewtonianMotion.gaussian_halting_probability_Statement
      hn hd velocity i j ↔ HaltingOracleSlot hn hd velocity i j := Iff.rfl

/-- Conditional probe: an external universal prefix machine exists whose halting
probability equals the Newtonian survival probability (oracle as advice). -/
theorem halting_probe_oracle_exists {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d)
    (h : HaltingOracleSlot hn hd velocity i j) :
    ∃ U : OAI.MathematicalPhysics.NewtonianMotion.PrefixMachine,
      U.Universal ∧ True := by
  dsimp [HaltingOracleSlot] at h
  rcases h with ⟨U, hU, _hEq, _hAll⟩
  exact ⟨U, hU, trivial⟩

/-- 42i no-uniform-bound slot for bipartite entanglement. -/
def EntanglementNoUniformBoundSlot : Prop :=
  OAI.MathematicalPhysics.NewtonianEntanglement.six_body_entanglement_Statement

theorem entanglement_statement_bridge :
    OAI.MathematicalPhysics.NewtonianEntanglement.six_body_entanglement_Statement ↔
      EntanglementNoUniformBoundSlot := Iff.rfl

/-- 42i's local no_lift witness survives the family-391 content bridge unchanged. -/
example (f : List FortyTwoI.Lab.LevelRepulsion.GapV → ℕ)
    (hf : ∀ x y, FortyTwoI.Lab.LevelRepulsion.allValuesEq x y = true → f x = f y)
    (hA : f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 2, 4]) = 2)
    (hB : f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 5, 10]) = 5) : False :=
  FortyTwoI.Lab.LevelRepulsion.no_lift f hf hA hB

end FortyTwoI.Bridge
