import FortyTwoI.DeltaMass

/-!
# The Whitehead link as the signed-zero link (`0.30.0`)

A two-component carrier holds one oriented magnitude per component.
`linkingCharge` is their product; a component is `IsUnknotted` when its charge
magnitude vanishes.

- `unlink := ⟨posZero, posZero⟩` — no signed zeros, even parity, status `verifiedTrue`.
- `whitehead := ⟨negZero, posZero⟩` — one signed zero, odd parity, status `verifiedFalse`.

Both have **linking number 0** (the charge magnitude vanishes), but they are
**distinct**: the Whitehead link carries a nontrivial status (`verifiedFalse`)
that survives the vanishing charge, exactly the signed-zero layer
(`negZero ≠ posZero`, 0.17.0).

The correspondence is *supplied, not proved*: actual link nontriviality and the
linking number are topological invariants that no 42i arithmetic can reach. Here
"nontrivial but charge-0" is modeled as odd vs even parity under the antipodal
involution, and "each component unknotted" as magnitude-0 balanced carriers. The
topological facts that motivate the model — an unknotted solid torus has a solid
torus as complement (a fixed point of the complement involution), and Whitehead's
contractible-but-not-ℝ³ manifold — are recorded here only as the supplied
reading, not as Lean theorems.

Claim-plane/status nomenclature; no ζ/RH claim, no target. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.WhiteheadLink

open FortyTwoI.NegativeZero
open FortyTwoI.TruthStatus

/-- A two-component carrier: each component is an oriented magnitude (a signed charge). -/
structure TwoComponentCarrier where
  left : OrientedMagnitude
  right : OrientedMagnitude

/-- The linking charge of a two-component carrier: the product of the two charges. -/
noncomputable def linkingCharge (c : TwoComponentCarrier) : OrientedMagnitude :=
  mul c.left c.right

/-- A component is unknotted (balanced) when its charge magnitude vanishes. -/
def IsUnknotted (x : OrientedMagnitude) : Prop := x.magnitude = 0

/-- The trivial unlink: two positive-zero components (no signed zeros, even parity). -/
noncomputable def unlink : TwoComponentCarrier := ⟨posZero, posZero⟩

/-- The Whitehead link model: one signed zero (odd parity) paired with the unknot. -/
noncomputable def whitehead : TwoComponentCarrier := ⟨negZero, posZero⟩

/-- Linking number 0 for the Whitehead link: the charge magnitude vanishes. -/
theorem whitehead_linking_zero : (linkingCharge whitehead).magnitude = 0 := by
  unfold linkingCharge whitehead
  simp [NegativeZero.mul, negZero, posZero, zero]

/-- Linking number 0 for the unlink. -/
theorem unlink_linking_zero : (linkingCharge unlink).magnitude = 0 := by
  unfold linkingCharge unlink
  simp [NegativeZero.mul, posZero, zero]

/-- The Whitehead link's status is nontrivial (verifiedFalse), even though its charge is 0. -/
theorem whitehead_status : (linkingCharge whitehead).status = .verifiedFalse := by
  unfold linkingCharge whitehead
  simp [NegativeZero.mul, negZero, posZero, zero, TruthStatus.mul]

/-- The unlink's status is trivial (verifiedTrue). -/
theorem unlink_status : (linkingCharge unlink).status = .verifiedTrue := by
  unfold linkingCharge unlink
  simp [NegativeZero.mul, posZero, zero, TruthStatus.mul]

/-- Both Whitehead components are individually unknotted. -/
theorem whitehead_components_unknotted :
    IsUnknotted whitehead.left ∧ IsUnknotted whitehead.right := by
  constructor <;> simp [IsUnknotted, whitehead, negZero, posZero, zero]

/-- The Whitehead link is distinct from the unlink, even though both have linking
number 0: the signed-zero status is not erased. -/
theorem whitehead_ne_unlink : whitehead ≠ unlink := by
  intro h
  have hL := congrArg linkingCharge h
  have hs := congrArg OrientedMagnitude.status hL
  rw [whitehead_status, unlink_status] at hs
  cases hs

structure WhiteheadLinkLayer : Prop where
  whitehead_linking_zero : (linkingCharge whitehead).magnitude = 0
  unlink_linking_zero : (linkingCharge unlink).magnitude = 0
  whitehead_status : (linkingCharge whitehead).status = .verifiedFalse
  unlink_status : (linkingCharge unlink).status = .verifiedTrue
  whitehead_components_unknotted :
    IsUnknotted whitehead.left ∧ IsUnknotted whitehead.right
  whitehead_ne_unlink : whitehead ≠ unlink

theorem whitehead_link_layer : WhiteheadLinkLayer where
  whitehead_linking_zero := whitehead_linking_zero
  unlink_linking_zero := unlink_linking_zero
  whitehead_status := whitehead_status
  unlink_status := unlink_status
  whitehead_components_unknotted := whitehead_components_unknotted
  whitehead_ne_unlink := whitehead_ne_unlink

end FortyTwoI.WhiteheadLink
