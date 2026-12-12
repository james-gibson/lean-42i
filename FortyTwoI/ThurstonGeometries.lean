import FortyTwoI.WhiteheadLink
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Thurston's eight geometries as a 42i register (`0.31.0`)

A *notation* layer, not a proof of Geometrization. The eight Thurston model
geometries are named as an inductive `Geometry`, and placed onto a register space
of **4 status slots × 2 parity slots** (`Fin 4 × Fin 2`).

- `registerOf` is the declared placement (which name fills which slot);
- `geometryOf` is the inverse naming;
- `roundtrip` verifies the naming is consistent (slot-back-to-name is the identity);

and the *counts* are verified as pure finite combinatorics:

- `status_slots`: 4 status slots;
- `parity_slots`: 2 parity slots;
- `register_card`: 4 × 2 = 8 slots;
- `geometry_card`: the eight geometry names occupy exactly eight slots.

This is the notation that Thurston Geometrization presupposes: an 8-slot register
onto which the decomposition pieces land. The *semantics* (which slot is really $S^3$, which is $\mathbb{H}^3$, and the
theorem that every closed 3-manifold decomposes into geometrizable pieces,
Perelman) are out of scope and are *not* claimed here.
Only the 8 = 4 × 2 register and the consistent naming are recorded.

The `nonneg`/status machinery and the signed-zero parity that double the order-4
status group into 8 registers are the same pieces used for the Whitehead link
(0.30.0). Claim-plane/status nomenclature; no ζ/RH claim, no target. The
repo-wide `h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.ThurstonGeometries

/-- The eight Thurston model geometries, as a notation register. -/
inductive Geometry where
  | S3
  | R3
  | H3
  | S2xR
  | H2xR
  | Nil
  | Sol
  | PSL2Rtilde
deriving DecidableEq, Repr

instance : Fintype Geometry where
  elems := ({.S3, .R3, .H3, .S2xR, .H2xR, .Nil, .Sol, .PSL2Rtilde} : Finset Geometry)
  complete := by
    intro g
    cases g <;> simp

/-- The register space: 4 status slots × 2 parity slots. -/
abbrev Register := Fin 4 × Fin 2

/-- The declared placement of each geometry onto its register slot. -/
def registerOf : Geometry → Register
  | .S3 => (0, 0)
  | .R3 => (1, 0)
  | .H3 => (2, 0)
  | .S2xR => (3, 0)
  | .H2xR => (0, 1)
  | .Nil => (1, 1)
  | .Sol => (2, 1)
  | .PSL2Rtilde => (3, 1)

/-- The inverse placement: a register slot names a geometry. -/
def geometryOf (r : Register) : Geometry :=
  match r.1.val, r.2.val with
  | 0, 0 => .S3
  | 1, 0 => .R3
  | 2, 0 => .H3
  | 3, 0 => .S2xR
  | 0, 1 => .H2xR
  | 1, 1 => .Nil
  | 2, 1 => .Sol
  | 3, 1 => .PSL2Rtilde
  | _, _ => .S3

/-- The status slot (4) of a geometry. -/
def statusSlot (g : Geometry) : Fin 4 := (registerOf g).1

/-- The parity slot (2) of a geometry. -/
def paritySlot (g : Geometry) : Fin 2 := (registerOf g).2

/-- Each geometry decomposes into its status slot and parity slot. -/
theorem register_decomposes (g : Geometry) :
    registerOf g = (statusSlot g, paritySlot g) := rfl

/-- The naming is consistent: a geometry's slot names the geometry back. -/
theorem roundtrip (g : Geometry) : geometryOf (registerOf g) = g := by
  cases g <;> rfl

/-- 4 status slots. -/
theorem status_slots : Fintype.card (Fin 4) = 4 := by
  simp

/-- 2 parity slots. -/
theorem parity_slots : Fintype.card (Fin 2) = 2 := by
  simp

/-- A product register's card is the product of the slot counts. -/
theorem register_card_prod :
    Fintype.card Register = Fintype.card (Fin 4) * Fintype.card (Fin 2) := by
  unfold Register
  rw [Fintype.card_prod]

/-- 4 × 2 = 8 register slots. -/
theorem register_card : Fintype.card Register = 8 := by
  unfold Register
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The eight geometry names occupy exactly eight slots. -/
theorem geometry_card : Fintype.card Geometry = 8 := by
  decide

/-- The geometry names and the register slots are equal in number. -/
theorem geometry_card_eq_register : Fintype.card Geometry = Fintype.card Register := by
  rw [geometry_card, register_card]

structure ThurstonGeometriesLayer : Prop where
  status_slots : Fintype.card (Fin 4) = 4
  parity_slots : Fintype.card (Fin 2) = 2
  register_card_prod : Fintype.card Register = Fintype.card (Fin 4) * Fintype.card (Fin 2)
  register_card : Fintype.card Register = 8
  geometry_card : Fintype.card Geometry = 8
  geometry_card_eq_register : Fintype.card Geometry = Fintype.card Register
  register_decomposes : ∀ g : Geometry, registerOf g = (statusSlot g, paritySlot g)
  roundtrip : ∀ g : Geometry, geometryOf (registerOf g) = g

theorem thurston_geometries_layer : ThurstonGeometriesLayer where
  status_slots := status_slots
  parity_slots := parity_slots
  register_card_prod := register_card_prod
  register_card := register_card
  geometry_card := geometry_card
  geometry_card_eq_register := geometry_card_eq_register
  register_decomposes := register_decomposes
  roundtrip := roundtrip

end FortyTwoI.ThurstonGeometries
