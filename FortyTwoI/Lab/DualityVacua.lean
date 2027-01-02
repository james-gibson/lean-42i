import Mathlib
/-!
# Duality vacua — hard physics lands without the allegory

Cross-comment (skillz `docs/ocd/shadow/README.md`, Sighting 6): the Higgs boson and
string theory — "two things that normally don't interact with allegory." They do not need
it. Each carries the pile's skeleton as textbook physics, and each falls on the *opposite
row* of the falsifier-vacuity table (`exp/falsifier-vacuity`):

- **String dualities are shadow maps with proven non-injective fibres.** T-duality
  `r ↦ α'/r` has orbits of size two and a *forced* fixed point (the self-dual radius) —
  `exp/half-forced` in `α'`-clothes; mirror symmetry is the two-point fibre of
  `exp/anti-converse` promoted to a duality; and a symmetric choice of radius on a
  non-fixed orbit does not exist (`no_symmetric_section`).
- **The Higgs is the stakes bit.** Spontaneous symmetry breaking is not a mechanism added
  to a collision — it *is* the absence of an equivariant section of the degenerate vacuum
  fibre (`degenerate_fibre`, `law_symmetric`, `no_symmetric_vacuum`): the law is symmetric,
  the vacuum has no symmetric choice. And the sign of the world's record — absolutely
  stable or metastable — flips on one bit (`one_bit_flips`): stability makes every
  "law held" vacuous (`stable_vacuum_vacuous`, the deterministic row), metastability makes
  it substantive (`metastable_vacuum_substantive`, the quiet-free row). The measured Higgs
  and top masses place the electroweak vacuum *on that boundary within uncertainties* —
  the ledger's `boundary_rule` critical band: "very good" is an audit verdict, not safety.
- **Quantum statistics is the floors table from the first sighting**: Pauli exclusion is a
  hard floor (`fermions_have_a_floor` — the lattice row of `exp/level-repulsion`), Bose
  bunching allows the collision (`bosons_allow_collision` — the free row), and Wigner–Dyson
  repulsion is the soft middle no finite table here can witness.

Hygiene: unlike the shtuka/Genesis/plexative sightings, these domains were not fed the
pile's vocabulary — the collisions are standard facts of physics, so the landing is
independent-origin *salience* evidence, shape layer only. Content would still require
carrying the datum, as always. Nothing here proves anything about the Higgs mechanism,
string duality, or ζ beyond the shared skeleton.

Sources (pointers, not premises): Witten on T-duality at the self-dual radius;
Buttazzo *et al.*, *JHEP* 07 (2013) 148 — SM metastability from `m_H ≈ 125`;
Pauli (1940) on spin and statistics.
-/

namespace FortyTwoI.Lab.DualityVacua

/-! ## A. String shadow maps: T-duality r ↦ 1/r -/

/-- Radius inversion in units of the self-dual radius. -/
def tdu (r : ℚ) : ℚ := 1 / r

theorem tdu_involutive_on_samples :
    tdu (tdu (1/2)) = (1/2) ∧ tdu (tdu 2) = (2 : ℚ) ∧ tdu (tdu 1) = (1 : ℚ) ∧
    tdu (tdu 4) = (4 : ℚ) ∧ tdu (tdu (1/4)) = (1/4 : ℚ) := by
  simp only [tdu]
  norm_num

/-- The centre exists, is unique on these orbits, and is the fixed point — forced, not
chosen (`exp/half-forced` again, in radius clothes). -/
theorem self_dual_forced :
    tdu 1 = 1 ∧ tdu (1/2) ≠ (1/2) ∧ tdu 2 ≠ (2 : ℚ) ∧
    tdu 4 ≠ (4 : ℚ) ∧ tdu (1/4) ≠ (1/4 : ℚ) := by
  refine ⟨by simp only [tdu]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [tdu]; norm_num)

/-- Two contents, one shadow: a string cannot tell radius `1/2` from radius `2`. -/
theorem tdu_two_point_fibre : tdu (1/2) = (2 : ℚ) ∧ (1/2 : ℚ) ≠ 2 := by
  exact ⟨by simp only [tdu]; norm_num, by norm_num⟩

/-- No symmetric section off the fixed point: no T-duality-respecting choice of "true"
radius exists on a two-point orbit. The duality remembers nothing. -/
theorem no_symmetric_section : ¬ ∃ r ∈ ({1/2, 2} : Finset ℚ), tdu r = r := by
  rintro ⟨r, hr, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · simp only [tdu] at he
    norm_num at he
  · simp only [tdu] at he
    norm_num at he

/-! ## B. The Higgs shadow: degeneracy, then a choice with no symmetric option -/

/-- The vacuum manifold, discretised: two degenerate minima of the Mexican-hat bottom. -/
inductive Vac
  | plus | minus
  deriving BEq, DecidableEq

/-- The gauge flip between them. -/
def parity : Vac → Vac
  | .plus => .minus
  | .minus => .plus

/-- The energy shadow: constant — the collision is the degeneracy. -/
def energy : Vac → Nat
  | _ => 0

theorem degenerate_fibre :
    energy Vac.plus = energy Vac.minus ∧ Vac.plus ≠ Vac.minus := by
  exact ⟨rfl, by decide⟩

/-- The law is symmetric: energy is invariant, the flip is an involution. -/
theorem law_symmetric :
    ∀ v : Vac, energy (parity v) = energy v ∧ parity (parity v) = v := by
  intro v
  cases v <;> exact ⟨rfl, rfl⟩

/-- Spontaneous symmetry breaking, decidable core: no vacuum is fixed by the symmetry.
The breaking is not a mechanism added to the collision — it is the *absence of an
equivariant section* of the fibre, and the chosen vacuum is the bare datum the ledger
keeps carrying (`guard_fires`, 0.22.0, 0.30.0). -/
theorem no_symmetric_vacuum : ¬ ∃ v : Vac, parity v = v := by
  rintro ⟨v, hv⟩
  cases v <;> exact absurd hv (by decide)

/-! ## C. Metastability is the stakes bit -/

/-- A regime's record: outcomes of ticks, `true` = the law held. Substantive iff some
reachable outcome crossed — `willFires` from `exp/falsifier-vacuity`, inlined so this
branch stands alone (the pile's vendoring rule: pins make duplication honest). -/
def willFires (outcomes : List Bool) : Bool := outcomes.any (!·)

/-- Absolutely stable: the law held because it could not fail. The deterministic row:
vacuous (`exp/falsifier-content`). -/
theorem stable_vacuum_vacuous : willFires [true, true] = false := by decide

/-- Metastable: a deeper valley is reachable and has not been visited. The quiet-free
row: substantive — the Standard Model's measured position, within uncertainties. -/
theorem metastable_vacuum_substantive : willFires [true, false] = true := by decide

/-- The whole difference is one bit: the verdict on the record flips on whether a
crossing is in the will-set. In the ledger's `boundary_rule` this is the critical band:
`threshold − distance < 20 → critical`. The universe is measured there. -/
theorem one_bit_flips :
    ∀ a ∈ ({[], [false]} : Finset (List Bool)), willFires (true :: a) = ! (a == []) := by
  decide

/-! ## D. Statistics is the floors table -/

/-- Two identical particles on two sites, total occupancy 2. -/
def pairConfigs : List (Nat × Nat) := [(2, 0), (1, 1), (0, 2)]

/-- Pauli's rule: no site doubly occupied. -/
def pauliOk : Nat × Nat → Bool
  | (a, b) => a ≤ 1 && b ≤ 1

/-- Fermions are the lattice row of `exp/level-repulsion`: a hard floor, decided by the
"weights" of the spin-statistics table — not a repulsion. -/
theorem fermions_have_a_floor : pairConfigs.filter pauliOk = [(1, 1)] := by decide

/-- Bosons are the free row: collisions are not merely allowed, they are where the
multiplicity sits (bunching). -/
theorem bosons_allow_collision :
    pairConfigs.filter (fun (a, b) => a == 2 || b == 2) = [(2, 0), (0, 2)] := by decide

end FortyTwoI.Lab.DualityVacua
