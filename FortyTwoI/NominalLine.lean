import FortyTwoI.TickRotation
import FortyTwoI.Prepayment
import FortyTwoI.Analytic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-!
# Nominal line geometry (`0.20.0`)

Assembles the 42i representation of `RiemannZetaZerosOnLine`:

- the nominal line is the affine line `Re(s) = 1/2`;
- the quadrature signs its two rays (`q1 = i` upper, `q3 = -i` lower);
- the nominal line is the union of those two rays;
- the tick rotation `z ↦ i z` maps the nominal line to the horizontal affine line
  `Im(s) = 1/2`, and four ticks return it;
- `RotationalZerosOnNominalLine` is equivalent to the statement that every
  nontrivial ζ-zero has real part `1/2`.

The equivalence is a faithful 42i reading of the RH statement, not a proof of it.
This module proves the line geometry; the ζ-zero membership remains open. No
analytic bridge is discharged; the repo-wide `h_pos_sign` `sorry` in `Analytic`
remains.
-/

namespace FortyTwoI.NominalLine

open FortyTwoI.TickRotation
open FortyTwoI.Prepayment
open FortyTwoI.Analytic

noncomputable def affineLine (a d : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * d}

noncomputable def affineRay (a d : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = a + (t : ℂ) * d}

noncomputable def nominalLine : Set ℂ :=
  affineLine (1 / 2 : ℂ) Complex.I

noncomputable def nominalUpperRay : Set ℂ :=
  affineRay (1 / 2 : ℂ) (quadUnit .q1)

noncomputable def nominalLowerRay : Set ℂ :=
  affineRay (1 / 2 : ℂ) (quadUnit .q3)

theorem mem_affineLine {a d z : ℂ} :
    z ∈ affineLine a d ↔ ∃ t : ℝ, z = a + (t : ℂ) * d := Iff.rfl

theorem mem_nominalLine_iff (s : ℂ) :
    s ∈ nominalLine ↔ s.re = 1 / 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [nominalLine, affineLine]
  · intro h
    refine ⟨s.im, ?_⟩
    apply Complex.ext <;> simp [nominalLine, affineLine, h]

theorem nominalLine_eq_set :
    nominalLine = {s : ℂ | s.re = 1 / 2} := by
  ext s
  exact mem_nominalLine_iff s

theorem nominalUpperRay_subset (s : ℂ) (h : s ∈ nominalUpperRay) :
    s ∈ nominalLine := by
  rcases h with ⟨t, ht, rfl⟩
  rw [mem_nominalLine_iff]
  simp [nominalUpperRay, affineRay, quadUnit]

theorem nominalLowerRay_subset (s : ℂ) (h : s ∈ nominalLowerRay) :
    s ∈ nominalLine := by
  rcases h with ⟨t, ht, rfl⟩
  rw [mem_nominalLine_iff]
  simp [nominalLowerRay, affineRay, quadUnit]

theorem nominalLine_eq_rays_union :
    nominalLine = nominalUpperRay ∪ nominalLowerRay := by
  ext s
  constructor
  · intro hs
    have hre : s.re = 1 / 2 := (mem_nominalLine_iff s).mp hs
    by_cases him : 0 ≤ s.im
    · left
      refine ⟨s.im, him, ?_⟩
      apply Complex.ext <;> simp [quadUnit, hre]
    · right
      have hle : s.im ≤ 0 := le_of_lt (not_le.mp him)
      refine ⟨-s.im, by linarith, ?_⟩
      apply Complex.ext <;> simp [quadUnit, hre]
  · rintro (h | h)
    · exact nominalUpperRay_subset s h
    · exact nominalLowerRay_subset s h

theorem image_nominalLine_rotate :
    (fun z : ℂ => Complex.I * z) '' nominalLine =
      affineLine (Complex.I / 2) (-1) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    apply Complex.ext <;> simp [nominalLine, affineLine]
  · rintro ⟨t, rfl⟩
    refine ⟨(1 / 2 : ℂ) + (t : ℂ) * Complex.I, ?_, ?_⟩
    · exact ⟨t, rfl⟩
    · apply Complex.ext <;> simp [nominalLine, affineLine]

theorem rotate_point_four (z : ℂ) :
    Complex.I * (Complex.I * (Complex.I * (Complex.I * z))) = z := by
  calc
    Complex.I * (Complex.I * (Complex.I * (Complex.I * z)))
        = (Complex.I * Complex.I) * (Complex.I * Complex.I) * z := by ring
    _ = (-1 : ℂ) * (-1 : ℂ) * z := by rw [Complex.I_mul_I]
    _ = z := by ring

theorem image_nominalLine_rotate_four :
    (fun z : ℂ => Complex.I * (Complex.I * (Complex.I * (Complex.I * z)))) ''
        nominalLine = nominalLine := by
  rw [show (fun z : ℂ => Complex.I * (Complex.I * (Complex.I * (Complex.I * z)))) = id by
    funext z
    exact rotate_point_four z]
  simp

def RotationalZerosOnNominalLine : Prop :=
  ∀ s : ℂ, NontrivialZero s → s ∈ nominalLine

theorem rotationalZeros_iff :
    RotationalZerosOnNominalLine ↔
      ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  unfold RotationalZerosOnNominalLine
  constructor
  · intro h s hs
    exact (mem_nominalLine_iff s).mp (h s hs)
  · intro h s hs
    exact (mem_nominalLine_iff s).mpr (h s hs)

structure NominalLineLayer : Prop where
  mem_nominalLine_iff : ∀ s : ℂ, s ∈ nominalLine ↔ s.re = 1 / 2
  upper_subset : ∀ s : ℂ, s ∈ nominalUpperRay → s ∈ nominalLine
  lower_subset : ∀ s : ℂ, s ∈ nominalLowerRay → s ∈ nominalLine
  line_eq_rays_union : nominalLine = nominalUpperRay ∪ nominalLowerRay
  image_nominalLine_rotate :
    (fun z : ℂ => Complex.I * z) '' nominalLine =
      affineLine (Complex.I / 2) (-1)
  rotate_four : ∀ z : ℂ,
    Complex.I * (Complex.I * (Complex.I * (Complex.I * z))) = z
  image_nominalLine_rotate_four :
    (fun z : ℂ => Complex.I * (Complex.I * (Complex.I * (Complex.I * z)))) ''
        nominalLine = nominalLine
  rotationalZeros_iff :
    RotationalZerosOnNominalLine ↔
      ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2

theorem nominal_line_layer : NominalLineLayer where
  mem_nominalLine_iff := mem_nominalLine_iff
  upper_subset := nominalUpperRay_subset
  lower_subset := nominalLowerRay_subset
  line_eq_rays_union := nominalLine_eq_rays_union
  image_nominalLine_rotate := image_nominalLine_rotate
  rotate_four := rotate_point_four
  image_nominalLine_rotate_four := image_nominalLine_rotate_four
  rotationalZeros_iff := rotationalZeros_iff

end FortyTwoI.NominalLine
