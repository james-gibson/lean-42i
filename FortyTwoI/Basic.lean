/-!
# 42i — the formal skeleton

This file is an **interface**, not the analytic proof. The carrier, the zero predicate and
the departure function are parameters: the real formalization will instantiate them with
the completed zeta function and the `42i` distance. `H_pos` and `H_cal` are the named open
hypotheses; the theorem below only checks that the interface composes.

The 42i primitives the bridge may use are also declared here: the per-ordinal `LocalZeroAnchor`
(the declared `0·42i` origin, a gauge choice with its on-axis witness), `OrdinalCoherence`
(the well-ordered, constant-step chain), and `PhaseCoherent` for finite walks. The
`isotope#9` one-way tests (`multiset_does_not_determine_coherence`,
`duplicate_prime_zero_step`) show that dropping the ordinal order loses exactly the
structure the coherence needs. All of this file is `sorry`-free.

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
The declared local zero. At each ordinal step `42i` announces an explicit origin (`0·42i`)
on the nominal axis, so the symmetric plane charges measure a balanced reflection. The
anchor is a **gauge choice** — declared, not found — so it is a structure field carrying
its own on-axis witness, never a bare `∃`.
-/
structure LocalZeroAnchor (Carrier : Type) (departure : Carrier → Int) where
  ordinal : Nat
  anchor : Carrier
  anchor_on_axis : departure anchor = 0

/-- The phase step between two consecutive readings. -/
def phaseStep (a b : Nat × Int) : Int := b.2 - a.2

/--
`PhaseCoherent w`: every consecutive phase step in a finite walk equals the first step.
The chain of authority is phase-coherent; the ordinal order is what carries the step.
-/
def PhaseCoherent (w : List (Nat × Int)) : Prop :=
  match w with
  | [] => True
  | [_] => True
  | x :: y :: rest =>
      match rest with
      | [] => True
      | z :: _ => phaseStep y z = phaseStep x y ∧ PhaseCoherent (y :: rest)

/--
`OrdinalCoherence`: the chain is strictly well-ordered and its phase advances by a
constant step. Removing the ordinal indexing collapses the chain into an unordered
multiset and this step relation is lost (`isotope#9`).
-/
def OrdinalCoherence (chain : Nat → OrdinalPrimeChain) : Prop :=
  (∀ n, (chain n).ordinal = n) ∧
    ∃ s : Int, ∀ n, (chain (n + 1)).phase - (chain n).phase = s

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

/--
`isotope#9`, the unordered-multiset failure. The multiset of primes does **not**
determine phase coherence: both walks below visit the prime multiset `{2, 3, 5}`, the
first is phase-coherent and the second is not. The ordinal order carries the coherence,
so the multiset projection forgets exactly the structure the chain needs.
-/
theorem multiset_does_not_determine_coherence :
    ∃ w1 w2 : List (Nat × Int),
      List.Perm (w1.map Prod.fst) (w2.map Prod.fst) ∧ PhaseCoherent w1 ∧ ¬ PhaseCoherent w2 := by
  refine ⟨[(2, 0), (3, 1), (5, 2)], [(2, 0), (5, 2), (3, 1)], ?_, ?_, ?_⟩
  · decide
  · unfold PhaseCoherent phaseStep
    constructor
    · rfl
    · trivial
  · unfold PhaseCoherent phaseStep
    intro h
    nomatch h.1

/--
The duplicate-multiset fixture `{2, 2, 3, 5, 5}` from the brief's Addendum A: the prime
`2` is read at two ordinals, so the phase step between the two readings is zero — the
ordinal advance carries no phase at the repeat.
-/
theorem duplicate_prime_zero_step (f : Nat → Int) :
    phaseStep (2, f 2) (2, f 2) = 0 := by
  simp [phaseStep]

end FortyTwoI
