/-!
# Ordinal ground

A two-value ordinal ground with an irreducible `null` floor. `witnessNull`
names a non-null witness; it does not create anything below `null`. The only
`Precedes` edge is `null → witnessNull`. In particular `(witnessNull, null)`
is invalid. No coordinates, charges, or analytic claims are defined here.
-/

namespace FortyTwoI.Ordinal

/-- Irreducible `null`, plus one non-null witness. -/
inductive GroundOrdinal where
  | null
  | witnessNull
deriving DecidableEq, Repr

/-- Precedence on the two-value ordinal ground. No edge targets `null`. -/
inductive Precedes : GroundOrdinal → GroundOrdinal → Prop where
  | null_witness : Precedes .null .witnessNull

/-- Validity guard banning reversed `(witnessNull, null)`. -/
def ValidOrdinalPair (a b : GroundOrdinal) : Prop :=
  ¬ (a = .witnessNull ∧ b = .null)

/-- Nothing precedes `null`. -/
theorem nothing_under_null (a : GroundOrdinal) : ¬ Precedes a .null := by
  intro h
  cases h

/-- `(witnessNull, null)` is paradoxical / invalid. -/
theorem reversed_paradox : ¬ Precedes .witnessNull .null :=
  nothing_under_null .witnessNull

/-- Reverse pair rejected by `ValidOrdinalPair`. -/
theorem reversed_pair_invalid : ¬ ValidOrdinalPair .witnessNull .null := by
  intro h
  exact h ⟨rfl, rfl⟩

/-- The allowed forward pair is valid. -/
theorem forward_pair_valid : ValidOrdinalPair .null .witnessNull := by
  intro h
  cases h.1

end FortyTwoI.Ordinal
