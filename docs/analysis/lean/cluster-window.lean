/-!
The cluster tick window, as arithmetic.

Mirrors `Cluster.withinGrace` locally so the result does not depend on the
untracked `Cluster.lean`. Grace is one tick; leaders are two ticks apart because
the phase is doubled. Those two numbers give the safety property: no leader can
claim an address a later leader also holds, so a missed handshake expires
instead of being re-addressed.
-/

namespace PrepWindow

/-- A signer at `issued` may address `now` if it is the issued tick or the next. -/
def withinGrace (issued now : Nat) : Prop :=
  issued ≤ now ∧ now - issued ≤ 1

/-- The window is exactly two addresses: `issued` and `issued + 1`. -/
theorem window_is_two_addresses (issued now : Nat) :
    withinGrace issued now ↔ issued ≤ now ∧ now ≤ issued + 1 := by
  unfold withinGrace
  omega

/-- A second boundary is out of window: a miss expires, it is not re-addressed. -/
theorem a_miss_is_not_readdressed (issued : Nat) :
    ¬ withinGrace issued (issued + 2) := by
  unfold withinGrace
  omega

/-- Leaders two ticks apart cannot hold the same address. -/
theorem separated_leaders_are_disjoint (t u a : Nat) (h : t + 2 ≤ u) :
    ¬ (withinGrace t a ∧ withinGrace u a) := by
  unfold withinGrace at *
  omega

/-- Contrapositive: one address, at most consecutive issuers. -/
theorem one_address_one_epoch (t u a : Nat) (ht : withinGrace t a) (hu : withinGrace u a) :
    u ≤ t + 1 := by
  unfold withinGrace at *
  omega

/-- Distinct doubled-phase leaders are at least two ticks apart, so their
    address windows never intersect. -/
theorem doubled_leaders_never_collide (k m a : Nat) (h : k ≠ m) :
    ¬ (withinGrace (2 * k) a ∧ withinGrace (2 * m) a) := by
  unfold withinGrace at *
  omega

end PrepWindow
