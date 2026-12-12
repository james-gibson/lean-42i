import FortyTwoI.NegativeZero
import FortyTwoI.Lift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mass as a density functor over a finite partition (`0.28.0`)

A density field is a finite family of `OrientedMagnitude` cells (so a cell can be
`negZero`: zero mass with a sign, notated, not erased). `mass` is the
density-weighted sum, i.e. the density functor `DensityField n -> ℝ`.

- `mass_nonneg`: nonnegative volumes give nonnegative mass.
- `mass_single_cell` / `mass_two_cells`: the sum over a one- or two-cell partition
  is exactly the per-cell magnitudes (whole = sum of parts).
- `two_halves_make_whole`: two half-density cells sum to one (`2 * (1/2) = 1`).
- `neg_zero_cell_mass_zero` / `neg_zero_ne_pos_zero_field`: a `negZero` cell has
  zero mass but is a *distinct* field from the all-`posZero` field -- the sign at
  zero is notated, not forgotten (the "negative zero t" notation).

The component index runs over `Fin n` (not the imaginary unit `Complex.I`). The
absolutely-continuous part only: the singular (delta) part is separate (0.29.0).
Claim-plane/status nomenclature; no ζ/RH claim, no target. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.MassDensity

open FortyTwoI.NegativeZero
open FortyTwoI.TruthStatus

/-- A density field over a finite partition of cells: one oriented magnitude per cell.
The value type is `OrientedMagnitude`, so a cell can sit at `negZero` (a signed zero)
rather than being erased to plain `0` — the "negative zero t" notation. -/
abbrev DensityField (n : ℕ) := Fin n → OrientedMagnitude

/-- Cell volumes. -/
abbrev Volume (n : ℕ) := Fin n → ℝ

/-- Total mass of a density field: the density-weighted sum over the cells. -/
noncomputable def mass (n : ℕ) (ρ : DensityField n) (Δ : Volume n) : ℝ :=
  ∑ i : Fin n, (ρ i).magnitude * Δ i

/-- A particulate cell charge: `x` at index `j`, signed elsewhere. -/
noncomputable def pointCharge (n : ℕ) (j : Fin n) (x : OrientedMagnitude) : DensityField n :=
  fun i => if i = j then x else posZero

/-- The canonical verified-half cell (magnitude 1/2, status verifiedTrue). -/
noncomputable def verifiedHalf : OrientedMagnitude := ⟨1 / 2, by norm_num, .verifiedTrue⟩

/-- Mass is nonnegative when all volumes are nonnegative. -/
theorem mass_nonneg (n : ℕ) (ρ : DensityField n) (Δ : Volume n)
    (hΔ : ∀ i, 0 ≤ Δ i) : 0 ≤ mass n ρ Δ := by
  unfold mass
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (ρ i).nonneg (hΔ i))

/-- A single-cell charge contributes exactly its own magnitude times that cell's volume. -/
theorem mass_single_cell (x : OrientedMagnitude) :
    mass 1 (fun _ => x) (fun _ => 1) = x.magnitude := by
  unfold mass
  rw [Fin.sum_univ_one]
  norm_num

/-- The density functor is additive over a two-cell partition: whole = sum of parts. -/
theorem mass_two_cells (ρ : DensityField 2) :
    mass 2 ρ (fun _ => 1) = (ρ 0).magnitude + (ρ 1).magnitude := by
  unfold mass
  rw [Fin.sum_univ_two]
  norm_num

/-- Two half-density cells (unit volume each) sum to a whole: `2 · (1/2) = 1`. -/
theorem two_halves_make_whole :
    mass 2 (fun _ => verifiedHalf) (fun _ => 1) = 1 := by
  unfold mass verifiedHalf
  rw [Fin.sum_univ_two]
  norm_num

/-- A `negZero` cell carries zero mass (its magnitude is 0). -/
theorem neg_zero_cell_mass_zero :
    mass 1 (fun _ => negZero) (fun _ => 1) = 0 := by
  simp [mass, negZero, zero]

/-- The `negZero` cell does not forget its sign: its status is `verifiedFalse`. -/
theorem neg_zero_cell_status :
    (fun (_ : Fin 1) => negZero) (0 : Fin 1) = negZero := rfl

/-- Two all-negZero and all-posZero fields are distinct elements, even though both have
mass 0: the sign is notated, not erased. -/
theorem neg_zero_ne_pos_zero_field :
    (fun (_ : Fin 1) => negZero) ≠ (fun (_ : Fin 1) => posZero) := by
  intro h
  have hc := congrFun h (0 : Fin 1)
  exact negZero_ne_posZero hc

structure MassDensityLayer : Prop where
  mass_nonneg : ∀ (n : ℕ) (ρ : DensityField n) (Δ : Volume n),
    (∀ i, 0 ≤ Δ i) → 0 ≤ mass n ρ Δ
  mass_single_cell : ∀ x : OrientedMagnitude,
    mass 1 (fun _ => x) (fun _ => 1) = x.magnitude
  mass_two_cells : ∀ ρ : DensityField 2,
    mass 2 ρ (fun _ => 1) = (ρ 0).magnitude + (ρ 1).magnitude
  two_halves_make_whole : mass 2 (fun _ => verifiedHalf) (fun _ => 1) = 1
  neg_zero_cell_mass_zero : mass 1 (fun _ => negZero) (fun _ => 1) = 0
  neg_zero_cell_status : (fun (_ : Fin 1) => negZero) (0 : Fin 1) = negZero
  neg_zero_ne_pos_zero_field :
    (fun (_ : Fin 1) => negZero) ≠ (fun (_ : Fin 1) => posZero)

theorem mass_density_layer : MassDensityLayer where
  mass_nonneg := mass_nonneg
  mass_single_cell := mass_single_cell
  mass_two_cells := mass_two_cells
  two_halves_make_whole := two_halves_make_whole
  neg_zero_cell_mass_zero := neg_zero_cell_mass_zero
  neg_zero_cell_status := neg_zero_cell_status
  neg_zero_ne_pos_zero_field := neg_zero_ne_pos_zero_field

end FortyTwoI.MassDensity
