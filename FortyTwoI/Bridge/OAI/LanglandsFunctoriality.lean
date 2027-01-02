-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5, FortyTwoI namespace)
-- from openai/math@a2bbc6f `lean/ComparatorChallenges/LanglandsFunctoriality.lean`
-- (Apache-2.0, Formal Conjectures Authors / OpenAI). Family 389 spine,
-- declaration `OAI.NumberTheory.Langlands.Challenges.langlandsFunctoriality`.
-- Shared Langlands apparatus (Completions, Atlas, GLC, roots, Unramified,
-- Regular, ...) is deduplicated against FortyTwoI.Bridge.OAI.StrongArtin and
-- FortyTwoI.Bridge.OAI.GRH; this file adds only ConjugateUnitary and the
-- functoriality statement.
-- Statement bridge for adversarial testing of 42i invariants; NOT a proof of the
-- external theorem, NOT a 42i verified record, NO priority claim over external work.
-- The final `sorry` theorem is replaced by a `def ... : Prop` carrying the exact
-- statement; zero sorry and standard axioms only.

import FortyTwoI.Bridge.OAI.StrongArtin

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix

namespace OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

def ConjugateUnitary (g : GLC n) : Prop :=
  ∃ p : GLC n, (p * g * p⁻¹).val ∈ unitary _

/-- Transfer along a continuous homomorphism from a product of general linear groups.
The target is an isobaric sum of cusps with the prescribed Satake parameters. -/
def langlandsFunctoriality (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
    (∀ n, n ≠ 0 → ∃ π, (A n).Cusp π) ∧
    ∀ (d : ℕ) (n : Fin d → ℕ) (m : ℕ) (π : ∀ j, Global C (n j))
      (r : (∀ j, GLC (n j)) →ₜ* GLC m),
      (∀ j, n j ≠ 0) → m ≠ 0 → (∀ j, (A (n j)).Cusp (π j)) →
      ∃ (k : ℕ) (b : Fin k → ℕ) (τ : ∀ i, Global C (b i)),
        (∀ i, b i ≠ 0) ∧ ∑ i, b i = m ∧ (∀ i, (A (b i)).Cusp (τ i)) ∧
        ∀ v, (∀ j, Unramified (A (n j)) (π j) v) →
          ∃ (S : ∀ j, GLC (n j)) (α : Fin k → Multiset ℂ),
            (∀ j, ConjugateUnitary (S j) ∧ (A (n j)).SatakeMatch (π j) v (roots (S j))) ∧
            ConjugateUnitary (r S) ∧ roots (r S) = ∑ i, α i ∧
            ∀ i, (A (b i)).SatakeMatch (τ i) v (α i)

end OAI.NumberTheory.Langlands.Challenges
