/-!
# 42i — the formal skeleton

This file is an **interface**, not the analytic proof. The carrier, the zero predicate and
the departure function are parameters: the real formalization will instantiate them with
the completed zeta function and the `42i` distance. `H_pos` and `H_cal` are the named open
hypotheses; the theorem below only checks that the interface composes.

The ledger target (`riemann-invariance-42i`) is the analytic statement. This skeleton does
not match it yet, and must not be recorded as a proof of it.
-/

namespace FortyTwoI

/-- A point is on the nominal axis exactly when its `42i` departure is zero. -/
def OnNominalAxis (Carrier : Type) (departure : Carrier → Int) (z : Carrier) : Prop :=
  departure z = 0

/-- `H_pos`: the folded charges agree at every zero; the wobble is zero. -/
def H_pos (Carrier : Type) (IsZero : Carrier → Prop) (departure : Carrier → Int) : Prop :=
  ∀ z : Carrier, IsZero z → departure z = 0

/-- `H_cal`: the weight calibration. It is a parameter here, not a proof. -/
def H_cal : Prop := True

/-- An ordinal prime step. The analytic instance fixes the ordinal and the phase. -/
structure OrdinalPrimeChain where
  ordinal : Nat
  prime : Nat
  phase : Int
  deriving Repr

/-- A folded pair of plane charges. `folded` is the invariance condition, not a score. -/
structure PlaneChargeInvolution where
  qa : Int
  qb : Int
  folded : qa + qb = 0
  deriving Repr

/-- A deduplicated quorum. `hF` is the Byzantine tolerance `F = ⌊(N − 1)/3⌋`. -/
structure DeduplicatedQuorum where
  nodes : Nat
  faulty : Nat
  hF : faulty = (nodes - 1) / 3
  deriving Repr

/--
The conditional interface theorem.

If the folded charges agree at every zero (`H_pos`), then every zero has zero departure.
The proof is the interface unfolding; the analytic content is `H_pos`, which is not proved
here.
-/
theorem riemann_invariance_42i
    (Carrier : Type) (IsZero : Carrier → Prop) (departure : Carrier → Int)
    (hpos : H_pos Carrier IsZero departure) (hcal : H_cal) :
    ∀ z : Carrier, IsZero z → OnNominalAxis Carrier departure z := by
  intro z hz
  simpa [OnNominalAxis] using hpos z hz

end FortyTwoI
