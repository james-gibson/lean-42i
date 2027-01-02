-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5, FortyTwoI namespace)
-- from openai/math@a2bbc6f `lean/ComparatorChallenges/StrongArtin.lean`
-- (Apache-2.0, Formal Conjectures Authors / OpenAI). Family 389 spine,
-- declaration `OAI.NumberTheory.Langlands.Challenges.strongArtin`.
-- Shared Langlands apparatus (FinPlace, Place, Completions, Atlas, Sound,
-- SatakeMatch, ...) is deduplicated against FortyTwoI.Bridge.OAI.GRH; this file
-- adds only the nine declarations specific to strong Artin.
-- Statement bridge for adversarial testing of 42i invariants; NOT a proof of the
-- external theorem, NOT a 42i verified record, NO priority claim over external work.
-- The final `sorry` theorem is replaced by a `def ... : Prop` carrying the exact
-- statement; zero sorry and standard axioms only.

import FortyTwoI.Bridge.OAI.GRH

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open Filter

namespace OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

/-- Raw test for no proper nontrivial invariant subspaces;
used at positive rank, where this means irreducible. -/
def Irreducible {G : Type} [Group G] (ρ : G →* GLC n) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V) →
      V = ⊥ ∨ V = ⊤

def Unramified (B : Atlas C n) (π : Global C n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

def Above (w : FinPlace E) (v : FinPlace F) : Prop := w.asIdeal.LiesOver v.asIdeal

def Inertia (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ • x - x ∈ w.asIdeal

/-- Geometric Frobenius lift (in a Galois extension, with w above v). -/
def Geometric (v : FinPlace F) (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ⁻¹ • x - x ^ v.q ∈ w.asIdeal
end

/-- All cusps have Hecke data almost everywhere, and at every spherical place. -/
def Regular (A : ∀ n, Atlas C n) : Prop :=
  ∀ n, n ≠ 0 → (A n).Sound ∧ ∀ π, (A n).Cusp π →
    (∀ᶠ v in cofinite, Unramified (A n) π v) ∧
    ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ → Unramified (A n) π v

/-- Strong Artin over a number field, including the exact unramified locus
and equality of Satake parameters with geometric Frobenius eigenvalues. -/
def strongArtin (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
    ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
      (∀ v : FinPlace F, ∃ w : FinPlace E, Above w v) ∧
      (∀ (v : FinPlace F) (w : FinPlace E), Above w v → ∃ σ, Geometric v w σ) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ ρ : Gal(E/F) →* GLC n, Irreducible ρ →
        ∃ π, (A n).Cusp π ∧
          ∀ v (w : FinPlace E), Above w v →
            (Unramified (A n) π v ↔ ∀ σ, Inertia w σ → ρ σ = 1) ∧
            (Unramified (A n) π v → ∀ σ, Geometric v w σ →
              (A n).SatakeMatch π v (roots (ρ σ)))

end OAI.NumberTheory.Langlands.Challenges
