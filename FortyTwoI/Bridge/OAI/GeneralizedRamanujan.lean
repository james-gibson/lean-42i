-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5, FortyTwoI namespace)
-- from openai/math@a2bbc6f `lean/ComparatorChallenges/GeneralizedRamanujan.lean`
-- (Apache-2.0, Formal Conjectures Authors / OpenAI). Family 389 spine,
-- declaration `OAI.NumberTheory.Langlands.Challenges.generalizedRamanujan`.
-- Shared Langlands apparatus (Completions, Atlas, GLC, roots, Unramified,
-- Regular, ...) is deduplicated against FortyTwoI.Bridge.OAI.GRH and
-- FortyTwoI.Bridge.OAI.StrongArtin; this file adds only AlmostL2, ShellEstimate
-- and the Ramanujan statement.
-- Statement bridge for adversarial testing of 42i invariants; NOT a proof of the
-- external theorem, NOT a 42i verified record, NO priority claim over external work.
-- The final `sorry` theorem is replaced by a `def ... : Prop` carrying the exact
-- statement; zero sorry and standard axioms only.

import FortyTwoI.Bridge.OAI.StrongArtin

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

namespace OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-- L^{2+} estimate on a shell (one period for the powers of z, for n > 0). -/
def ShellEstimate (C : Completions F) (v : Place F) (σ : Local C n v) : Prop :=
  ∃ z : (C.K v)ˣ, ‖(z : (C.K v))‖ < 1 ∧
  ∃ D : Set σ, Dense D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ p : ℝ, 2 < p →
    ∀ μ : Measure (MGL n (C.K v)), [μ.IsHaarMeasure] →
      IntegrableOn (fun g => ‖⟪x, σ.ρ g y⟫_ℂ‖ ^ p)
        {g | ‖g.val.det‖ ∈ Set.Ioc (‖(z : (C.K v))‖ ^ n) 1} μ

structure AlmostL2 (C : Completions F) (v : Place F) (σ : Local C n v) : Prop where
  borel : BorelSpace (MGL n (C.K v))
  haar : ∃ μ : Measure (MGL n (C.K v)), μ.IsHaarMeasure
  central (z : (C.K v)ˣ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, σ.ρ (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = c • x
  estimate : ShellEstimate C v σ

/-- Generalized Ramanujan over all number fields. Every cuspidal representation
is tempered at every place. At each spherical finite place all normalized
Satake parameters have modulus one. -/
def generalizedRamanujan (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (C : Completions F) (A : ∀ n, Atlas C n), ∀ n, n ≠ 0 →
    (A n).Sound ∧ (∃ π, (A n).Cusp π) ∧
    ∀ π, (A n).Cusp π →
      (∀ v, ∃ σ, (A n).Component π v σ) ∧
      (∀ v σ, (A n).Component π v σ → AlmostL2 C v σ) ∧
      (∀ᶠ v in cofinite, ∃ α, (A n).SatakeMatch π v α) ∧
      ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ →
        ∃ α : Multiset ℂ, (∀ z ∈ α, ‖z‖ = 1) ∧ ∀ β, (A n).Hecke v σ β ↔ β = α

end OAI.NumberTheory.Langlands.Challenges
