import FortyTwoI.Lab.LevelRepulsion

/-!
# Ledger inversion witness: section-degree recovery vs 42i's no_lift

External inversion inputs (Apache-2.0, OpenAI, `openai/math` family 389,
"The arithmetic tensor curve", December 30 2026):

- Paper I, `The arithmetic tensor curve and the zeros of Euler products`
  (`preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.pdf`): a
  finite place of norm q gives an orbit of period log q; returns give Euler
  factors; degrees of spaces of sections determine the zeros with multiplicities,
  all on Re s = 1/2. Citation key
  `OAI:The-arithmetic-tensor-curve-I-December-30-2026`.
- Paper IX, `Higgs bundles, logarithmic connections, and orders of vanishing`
  (`preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.pdf`,
  statement in `lean/ComparatorChallenges/BlochKato.lean`): dim Ext(1, M) minus
  dim Hom(1, M) equals the order at zero of the finite L-function of the Tate
  dual of M with S omitted. Citation key
  `OAI:The-arithmetic-tensor-curve-IX-December-30-2026`.

Purpose: these are **ledger inversions / falsifiers**, not correspondences.
42i's `exp/address-ring:no_lift` is proved on one toy finite configuration;
it is not a universal prohibition on shadow-to-place sections. This module
gives a minimal finite countermodel showing both behaviours coexist: a geometry
with no value-respecting section and one where a shadow-invariant section
recovers the target. No arithmetic tensor curve is formalized here; this is a
shape-level inversion witness about the ledger's quantifier scope only.

No external theorem is assumed or proved here; zero sorry, standard axioms.
-/

namespace FortyTwoI.Bridge

/-- A finite geometry: required (shadow, floor) assignments for a section. -/
structure InversionGeometry where
  assignments : List (List FortyTwoI.Lab.LevelRepulsion.GapV × Nat)

/-- A value-respecting section is constant on `allValuesEq` shadows and realizes
every required assignment. -/
def HasSection (g : InversionGeometry) : Prop :=
  ∃ f : List FortyTwoI.Lab.LevelRepulsion.GapV → Nat,
    (∀ x y, FortyTwoI.Lab.LevelRepulsion.allValuesEq x y = true → f x = f y) ∧
    ∀ s n, (s, n) ∈ g.assignments → f s = n

/-- The 42i toy configuration: one shadow reads floors 2 and 5. -/
def toyNoSection : InversionGeometry where
  assignments := [(FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 2, 4], 2),
                  (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 5, 10], 5)]

theorem toy_no_section : ¬ HasSection toyNoSection := by
  rintro ⟨f, hf, hassign⟩
  have h1 : f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 2, 4]) = 2 :=
    hassign _ 2 (by simp [toyNoSection])
  have h2 : f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 5, 10]) = 5 :=
    hassign _ 5 (by simp [toyNoSection])
  have heq : f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 2, 4]) =
      f (FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 5, 10]) :=
    hf _ _ FortyTwoI.Lab.LevelRepulsion.shadow_shared
  omega

/-- Section-degree configuration (abstracting the Paper I / Paper IX inversion):
the floor is determined by a shadow invariant, so a section exists. -/
def sectionDegreeGeometry : InversionGeometry where
  assignments := [(FortyTwoI.Lab.LevelRepulsion.normSpacings [0, 2, 4],
    FortyTwoI.Lab.LevelRepulsion.minGap [0, 2, 4])]

theorem section_degree_has_section : HasSection sectionDegreeGeometry := by
  refine ⟨fun _ => FortyTwoI.Lab.LevelRepulsion.minGap [0, 2, 4], ?_, ?_⟩
  · intro x y _; rfl
  · intro s n h
    simp [sectionDegreeGeometry] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- Ledger inversion witness: a geometry without a section and a geometry with
one coexist, so `no_lift` is configuration-local, not universal. -/
theorem ledger_inversion_witness :
    (∃ g : InversionGeometry, ¬ HasSection g) ∧
    (∃ g : InversionGeometry, HasSection g) :=
  ⟨⟨toyNoSection, toy_no_section⟩, ⟨sectionDegreeGeometry, section_degree_has_section⟩⟩

/-- The universal reading `∀ g, ¬ HasSection g` is refuted by an explicit witness. -/
theorem universal_no_lift_refuted : ¬ ∀ g : InversionGeometry, ¬ HasSection g := by
  intro h
  exact h sectionDegreeGeometry section_degree_has_section

end FortyTwoI.Bridge
