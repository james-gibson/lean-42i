-- No imports needed.

/-!
The trio: intake, verify, commit. `Cluster.lean` already models it as triple
entry — two postings plus a receipt — and that part is sound. Two properties the
prose claims are **not** in the types, and both are fixable in a few lines.

1. Separation of duties. "A node may claim a class; it cannot accept its own
   claim" cannot be *stated* when `Claim` has no owner: the weak predicate accepts
   any signer, including the claimant.
2. Verification. `Committed` consults the receipt's presence, not whether anyone
   checked. A signature is authority; it is not a verification. So a monitor that
   misses the window is indistinguishable from one that approves.
-/

namespace PrepTrio

/-! ## The weak model: what the prose promises is unstatable -/

structure WClaim where
  class_ : Nat
  tick : Nat

structure WAcceptance where
  claim : WClaim
  signer : Nat

def WPromoted (c : WClaim) (a : Option WAcceptance) : Prop :=
  ∃ acc, a = some acc ∧ acc.claim = c

/-- Without an owner field, promotion accepts any signer — there is no way to say
    "this signer is the claimant". -/
theorem weak_promotion_accepts_any_signer (c : WClaim) (n : Nat) :
    WPromoted c (some ⟨c, n⟩) :=
  ⟨⟨c, n⟩, rfl, rfl⟩

/-! ## Separation of duties, when the owner is carried -/

structure Claim where
  owner : Nat
  class_ : Nat
  tick : Nat

structure Acceptance where
  claim : Claim
  signer : Nat

def Promoted (c : Claim) (a : Option Acceptance) : Prop :=
  ∃ acc, a = some acc ∧ acc.claim = c ∧ acc.signer ≠ c.owner

/-- The node that claims cannot accept its own claim. This is the property the
    load-shedding handoff needs: the node that peels off cannot authorise itself,
    the third node must sign. -/
theorem no_self_promotion (c : Claim) : ¬ Promoted c (some ⟨c, c.owner⟩) := by
  rintro ⟨acc, h, _, hne⟩
  rw [Option.some.injEq] at h
  subst h
  exact hne rfl

/-! ## Authority is not verification -/

structure Receipt where
  signer : Nat
  verified : Bool

structure Entry where
  debit : Int
  credit : Int
  receipt : Option Receipt

/-- Committing only asks whether a receipt is present. -/
def Committed (e : Entry) : Prop := e.receipt.isSome = true

/-- Committing asks that the receipt say the check ran. -/
def VerifiedCommit (e : Entry) : Prop :=
  ∃ r, e.receipt = some r ∧ r.verified = true

/-- The weak predicate cannot see the flag: two receipts differing only in
    `verified` commit identically. -/
theorem commit_cannot_see_verification (e : Entry) (r : Receipt) :
    (Committed { e with receipt := some r } ↔
        Committed { e with receipt := some { r with verified := false } }) :=
  Iff.rfl

/-- So a missed check commits exactly what a passed check commits. Silence is not
    approval, but this predicate cannot tell the difference. -/
theorem weak_commits_what_strict_refuses (e : Entry) (r : Receipt)
    (h : r.verified = false) :
    Committed { e with receipt := some r } ∧
      ¬ VerifiedCommit { e with receipt := some r } := by
  refine ⟨rfl, ?_⟩
  rintro ⟨r', hr, hv⟩
  rw [Option.some.injEq] at hr
  subst hr
  rw [h] at hv
  exact Bool.false_ne_true hv

end PrepTrio
