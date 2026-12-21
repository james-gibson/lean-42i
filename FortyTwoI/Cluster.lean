/-!
# Cluster design — players, ticks, receipts

A *description*, not a correctness proof. The structures carry the invariants as
fields; the theorems are interface unfoldings. The live instance fixes the plane
count, the tick width and the signature scheme.

Three quantities are kept apart on purpose:

* the **quantum** — one rotation per tick;
* the **budget** — one tick per node;
* the **allowance** — one tick per boundary (the grace).

The target is not "no wobble" but **silent wobble zero**: a declared wobble may be
non-zero, an undeclared one may not exist.
-/

namespace Cluster

/-! ## The rotation -/

/-- The anchor: no net rotation. `42 + 0i` on the wire reads as `0`. -/
def anchor : Int := 0

/-- A rotation is a vector, one entry per priced plane. -/
abbrev Rotation (planes : Nat) := Fin planes → Int

/-- Balanced: every plane sits at the anchor. Silence is the default. -/
def Balanced {planes : Nat} (r : Rotation planes) : Prop :=
  ∀ p, r p = anchor

/-- The planes a node says it expects to move. -/
structure Declaration (planes : Nat) where
  expected : Fin planes → Bool

/-- Silence is the licence; the obligation is to declare what moved. -/
def SilentWobbleZero {planes : Nat} (r : Rotation planes) (d : Declaration planes) : Prop :=
  ∀ p, r p ≠ anchor → d.expected p = true

/-- A node that declares nothing must be balanced. -/
theorem silent_iff_balanced {planes : Nat} (r : Rotation planes) :
    SilentWobbleZero r ⟨fun _ => false⟩ ↔ Balanced r := by
  constructor
  · intro h p
    by_cases hp : r p = anchor
    · exact hp
    · have := h p hp
      simp at this
  · intro h p hne
    exact absurd (h p) hne

/-! ## The clock: quantum, budget, grace -/

def quantum : Nat := 1
def budget : Nat := 1
def grace : Nat := 1

/-- The grace covers one boundary between two nodes, not the work between them. -/
def withinGrace (issued now : Nat) : Prop :=
  issued ≤ now ∧ now - issued ≤ 1

/-- A second boundary is not a longer thought. -/
theorem grace_refuses_a_second_boundary (issued : Nat) :
    ¬ withinGrace issued (issued + 2) := by
  intro h
  have : issued + 2 - issued ≤ 1 := h.2
  omega

/-- N nodes are N ticks of work; the grace does not pay for depth. -/
def work (depth : Nat) : Nat := depth * budget

theorem depth_costs (d : Nat) : work d = d := by
  simp [work, budget]

/-- A complex rotation announces; the ledger adds one and the extra is declared. -/
def allowance (announced : Bool) : Nat := budget + (if announced then 1 else 0)

/-! ## Triple entry: no two commit -/

/-- The receipt is the third entry, and the only thing that makes a pair a commit. -/
structure Receipt where
  digest : Nat

/-- Debit and credit alone are an agreement. -/
structure Posting where
  debit : Int
  credit : Int

/-- `receipt = none` is provisional: visible, not accepted. -/
structure Entry where
  posting : Posting
  receipt : Option Receipt

def Committed (e : Entry) : Prop := e.receipt.isSome = true

/-- Two entries with no receipt can still be rewritten by either side. -/
theorem no_receipt_no_commit (e : Entry) (h : e.receipt = none) : ¬ Committed e := by
  unfold Committed
  simp [h]

/-! ## Promotion is a self-claim -/

/-- A node may claim a class; it cannot accept its own claim. -/
structure Claim where
  class_ : Nat
  tick : Nat

structure Acceptance where
  claim : Claim
  signer : Nat

/-- Promoted = a claim that carries an acceptance. -/
def Promoted (c : Claim) (a : Option Acceptance) : Prop :=
  ∃ acc, a = some acc ∧ acc.claim = c

/-- The claim alone is local; without the ledger's entry it is not a promotion. -/
theorem claim_alone_is_not_promoted (c : Claim) : ¬ Promoted c none := by
  intro h
  rcases h with ⟨acc, hsome, _⟩
  simp at hsome

/-! ## Burning is coarser than the path -/

/-- Revocation lands on the derivation grain. There is no `path` constructor. -/
inductive BurnGrain where
  | plane
  | seed
  deriving DecidableEq

theorem burn_is_plane_or_seed (g : BurnGrain) :
    g = BurnGrain.plane ∨ g = BurnGrain.seed := by
  cases g <;> simp

/-- A path is a reading, not an authority: it is revoked only through its grain. -/
def burn (g : BurnGrain) : BurnGrain := g

/-! ## Only the alarm is unauthenticated -/

/-- What an unauthenticated caller may send: one rotation, or a record. -/
inductive Unauthenticated where
  | alarm (r : Rotation 1)
  | record (payload : Nat)

/-- The rotation is admitted; the record is refused before it is read. -/
def admitted : Unauthenticated → Bool
  | .alarm _ => true
  | .record _ => false

/-- The largest unauthenticated input is an alarm. -/
theorem only_the_alarm_is_admitted (u : Unauthenticated) :
    admitted u = true → ∃ r, u = .alarm r := by
  intro h
  cases u with
  | alarm r => exact ⟨r, rfl⟩
  | record _ => exact absurd h (by simp [admitted])

/-! ## The ladder: one grammar, a helix -/

/-- Stalks into atoms, atoms into skills, skills into stalks and scripts, scripts
    into tools and back into atoms. The last step is why it is a helix. -/
inductive Layer where
  | stalk
  | atom
  | skill
  | script
  deriving DecidableEq

/-- A promotion moves one layer up; a served script is an atom again. -/
def promote : Layer → Layer
  | .stalk => .atom
  | .atom => .skill
  | .skill => .script
  | .script => .atom

theorem ladder_is_a_helix : promote .script = .atom := rfl

/-- Composition is an edge, not a hash: a preferred address and its stalks. -/
structure Stalk where
  source : Layer
  target : Layer
  claim : Option Nat

/-- A graft across lineage without a claim is the refusal the format names. -/
def GraftValid (s : Stalk) : Prop := s.claim ≠ none

/-- An unclaimed graft is not a valid composition. -/
theorem unclaimed_graft_is_refused (s : Stalk) (h : s.claim = none) : ¬ GraftValid s := by
  unfold GraftValid
  simp [h]

end Cluster
