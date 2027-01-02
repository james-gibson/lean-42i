-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5, FortyTwoI namespace)
-- from openai/math@a2bbc6f `lean/ComparatorChallenges/GlobalLanglandsGroup.lean`
-- (Apache-2.0, Formal Conjectures Authors / OpenAI). Family 389 spine,
-- declaration `OAI.NumberTheory.Langlands.Challenges.globalLanglandsGroup`.
-- Shared Langlands apparatus deduplicated against FortyTwoI.Bridge.OAI.GRH and
-- FortyTwoI.Bridge.OAI.StrongArtin; this file adds only the declarations specific
-- to the global Langlands group and its cuspidal correspondence.
-- Statement bridge for adversarial testing of 42i invariants; NOT a proof of the
-- external theorem, NOT a 42i verified record, NO priority claim over external work.
-- The final `sorry` theorem is replaced by a `def ... : Prop` carrying the exact
-- statement; zero sorry and standard axioms only.

import FortyTwoI.Bridge.OAI.StrongArtin

universe u

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

namespace OAI.NumberTheory.Langlands

namespace HilbRep

variable {G : Type u} [Group G] [TopologicalSpace G] (π σ : HilbRep G)

/-- Equivariance. Unbundled, so it can be used e.g. on a CLM or a linear isometry. -/
def Intertwines (f : π → σ) : Prop :=
  ∀ (g : G) (x : π), f (π.ρ g x) = σ.ρ g (f x)

/-- The representations are isometrically equivalent. -/
def IsIso : Prop :=
  ∃ e : π ≃ₗᵢ[ℂ] σ, π.Intertwines σ e

end HilbRep

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-- Irreducible and unitarizable; used at positive rank. -/
def Eligible {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* GLC n) : Prop :=
  Irreducible ρ.toMonoidHom ∧ ∃ p : GLC n, ∀ g, (p * ρ g * p⁻¹).val ∈ unitary _

variable (A : ∀ n, Atlas C n)

abbrev Z (K : Type) := Multiplicative ℝ × K

section

variable {K : Type} [Group K] [TopologicalSpace K]
  (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))

/-- Matching by Satake parameters at almost every place. -/
def Matches (π : Global C n) (ρ : Z K →ₜ* GLC n) : Prop :=
  (A n).Cusp π ∧ Eligible ρ ∧ ∀ᶠ v in cofinite, (A n).SatakeMatch π v (roots (ρ (φ v)))

/-- Gives a bijection of isomorphism classes and exact comparison at unramified places. -/
structure Correspondence (n : ℕ) : Prop where
  toMatrix (π) : (A n).Cusp π → ∃ ρ, Matches A φ π ρ
  toCusp (ρ : Z K →ₜ* GLC n) : Eligible ρ → ∃ π, Matches A φ π ρ
  classes (π π' : Global C n) (ρ ρ') :
    Matches A φ π ρ → Matches A φ π' ρ' →
      (π.IsIso π' ↔ ∃ p : GLC n, ∀ x, p * ρ x * p⁻¹ = ρ' x)
  unramified (π : Global C n) (ρ) : Matches A φ π ρ →
    ∀ v, (Unramified (A n) π v ↔ ∀ x ∈ I v, ρ x = 1) ∧
      (Unramified (A n) π v → (A n).SatakeMatch π v (roots (ρ (φ v))))

/-- Compact inertia-like subgroups and Frobenius elements really compatible with those
in Galois theory, as tested in all finite Galois extensions. -/
def Compatible {L : Type} [Field L] [Algebra F L] (gal : Z K →ₜ* Gal(L/F)) : Prop :=
  (∀ v,
    (φ v).1.toAdd = -Real.log v.q ∧
    (∀ x ∈ I v, x.1 = 1) ∧ IsCompact (I v : Set (Z K)) ∧ φ v ∈ Subgroup.normalizer (I v)) ∧
  Function.Surjective gal ∧
  (∀ x, gal x = 1 ↔ x ∈ connectedComponent 1) ∧
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
    ∃ (i : E →ₐ[F] L) (r : Gal(L/F) →ₜ* Gal(E/F)),
      Function.Surjective r ∧ (∀ σ x, i (r σ x) = σ (i x)) ∧
      ∀ v, ∃ w : FinPlace E, Above w v ∧ Geometric v w (r (gal (φ v))) ∧
        ∀ σ, Inertia w σ ↔ ∃ x ∈ I v, r (gal x) = σ

end

/-- The global Langlands group and its cuspidal correspondence, including
inertia and Frobenius compatibility at the unramified places. -/
def globalLanglandsGroup (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : T2Space K) (_ : CompactSpace K)
      (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))
      (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsAlgClosure F L)
      (gal : Z K →ₜ* Gal(L/F)),
      Compatible φ I gal ∧ ∀ n, n ≠ 0 → Correspondence A φ I n

end OAI.NumberTheory.Langlands.Challenges
