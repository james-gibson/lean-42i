# The formal interface and the analytic target

This is the map from the 42i brief's Part II to the Lean scaffold. It is a statement of
obligations, not a proof.

RH itself is proved externally by the Alpöge–Claude Lean 4 release
(`leanprover-community/riemann-hypothesis` at `40e56bab026552e089d7afcfeff08d2defb9c005`);
[arXiv:2612.00887v1](https://arxiv.org/abs/2612.00887) is the historical analysis. What follows is
the 42i alternative, not the proof of record.

## The interface

| Name | Kind | What it is |
| --- | --- | --- |
| `Carrier` | parameter | a type of zero candidates; the analytic instance is the zeros of the completed zeta |
| `IsZero` | parameter | the zero predicate on `Carrier` |
| `departure` | parameter | the `42i` departure, an integer coordinate |
| `OnNominalAxis` | definition | `departure z = 0` |
| `H_pos` | definition | `∀ z, IsZero z → departure z = 0` |
| `H_cal` | definition | `True` in the skeleton; the calibration is a parameter |
| `OrdinalPrimeChain` | structure | ordinal, prime, phase |
| `PlaneChargeInvolution` | structure | `qa + qb = 0` |
| `DeduplicatedQuorum` | structure | `F = ⌊(N − 1)/3⌋` |

## The abstract theorem

```lean
theorem riemann_invariance_42i
    (Carrier : Type) (IsZero : Carrier → Prop) (departure : Carrier → Int)
    (hpos : H_pos Carrier IsZero departure) (hcal : H_cal) :
    ∀ z : Carrier, IsZero z → OnNominalAxis Carrier departure z
```

The proof is `intro` and `simpa`: `H_pos` is exactly the conclusion's hypothesis. The theorem has
no `sorry` and no non-standard axioms. It is a conditional interface, not the analytic result.

## The analytic target

`FortyTwoI/Analytic.lean` replaces the abstract carrier with mathlib's `riemannZeta` and states the
ledger target's exact theorem:

```lean
theorem riemann_invariance_42i (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2
```

The target theorem is **proved from `H_pos`**, and `H_pos` splits into two parts:

```lean
noncomputable def Wobble (s : ℂ) : ℝ := |s.re - 1 / 2|
noncomputable def Departure (s : ℂ) : ℝ := s.re - 1 / 2
def H_pos : Prop := ∀ s, NontrivialZero s → Wobble s = 0

def H_bridge : Prop := ∀ s, NontrivialZero s → 0 ≤ Departure s
def H_pos_sign : Prop := ∀ s, NontrivialZero s → 1 / 2 ≤ s.re
def H_zero_symmetry : Prop := ∀ s, NontrivialZero s → NontrivialZero (1 - s)

theorem h_pos_sign_of_bridge (hb : H_bridge) : H_pos_sign
theorem h_pos_of_parts (hsign : H_pos_sign) (hsym : H_zero_symmetry) : H_pos
theorem h_pos : H_pos := h_pos_of_parts h_pos_sign h_zero_symmetry
```

The assemblies are proved: `h_pos_sign_of_bridge` (the bridge discharges the sign by
arithmetic) and `h_pos_of_parts` (sign plus symmetry give the full departure).
`h_zero_symmetry` follows from mathlib's `completedRiemannZeta_one_sub`, with
`riemannZeta_def_of_ne_zero` transferring the zero; the `Gammaℝ` factor is nonzero inside
the critical strip. The one remaining `sorry` is `h_bridge` — the missing 42i derivation,
the hard analytic half.

The line and fault calculations (`wobble_on_line`, `wobble_fault`), the metric involution
(`wobble_one_sub`), the signed involution (`departure_one_sub`, odd under `s ↦ 1 - s`), the
twin exclusion (`twin_departure_neg`: an off-axis zero forces an opposite-side twin, the
`±δ·42i` pair the bridge excludes), and the limit test (`h_pos_limit`) are proved. So are
the harness fixtures: `fault_departure` (`0.75 + 14.134725i` reads `1/4` off-axis),
`not_nontrivial_zero_of_neg_re` (the trivial zeros `-2, -4, -6, …` are outside the strip),
`not_nontrivial_zero_one` (the pole is excluded), and `phase_distinct_primes` (distinct
primes carry distinct phases).

For a zero `σ + it`, the per-zero calculation is `|σ - 1/2|`. A known zero gives `0`; the fault
`0.75 + 14.134725i` gives `0.25`. That is the analytic shadow. The 42i side would compute the folded
charge readings at the zero and show they agree; that map is not formalized.

The statement hash matches the ledger target; the receipt targets `riemann-invariance-42i` and is a
**draft**. The ledger's `add-version` refuses it on `sorry` and `sorryAx`. The interface receipt
(`receipt-interface.json`) is the recordable conditional version: `Basic.lean` only, `sorry 0`,
no non-standard axioms.

## The 42i primitives

`FortyTwoI/Basic.lean` now declares the primitives the bridge may use without circularity:

```lean
structure LocalZeroAnchor (Carrier : Type) (departure : Carrier → Int) where
  ordinal : Nat
  anchor : Carrier
  anchor_on_axis : departure anchor = 0

def OrdinalCoherence (chain : Nat → OrdinalPrimeChain) : Prop :=
  (∀ n, (chain n).ordinal = n) ∧
    ∃ s : Int, ∀ n, (chain (n + 1)).phase - (chain n).phase = s

def PhaseCoherent (w : List (Nat × Int)) : Prop := ...
```

- **`LocalZeroAnchor`** is the per-ordinal declared origin `0·42i`. It is a **gauge choice**:
  a structure field with its own on-axis witness, never a bare `∃`. The analytic instance
  fixes the anchor to `1/2 + t_n·i`.
- **`OrdinalCoherence`** states the strict well-ordering plus a constant phase step: the
  chain of authority. **`PhaseCoherent`** is its finite-walk form.

Both one-way tests are proved, `sorry`-free:

- `multiset_does_not_determine_coherence` (`isotope#9`): two walks over the same prime
  multiset `{2, 3, 5}`, one phase-coherent and one not — the multiset projection forgets
  exactly the structure the coherence needs.
- `duplicate_prime_zero_step`: the brief's duplicate fixture `{2, 2, 3, 5, 5}` forces a
  zero phase step at the repeat, so the ordinal advance carries no phase there.

## The obligations

1. **`H_bridge`.** Folded-charge agreement at every zero forces the one-sided sign
   `0 ≤ Departure s`, i.e. `1/2 ≤ Re(s)`. The derivation may use only the four
   primitives — the `LocalZeroAnchor`, the `OrdinalCoherence`, the
   `PlaneChargeInvolution` and the `DeduplicatedQuorum` — and nothing circular. This is
   the missing formalization, not a numeric step; `h_pos_sign_of_bridge` already turns
   it into the sign.
2. **`H_zero_symmetry`.** The zero set is symmetric under `s ↦ 1 - s`. Proved from the
   completed functional equation `Λ(1 - s) = Λ s`; no `sorry` remains. Mathlib has the
   completed and uncompleted forms.
3. **`H_cal`.** The weight table is hand-chosen; the calibration is open. The skeleton does
   not pretend otherwise.
4. **The target match.** The analytic theorem's statement hashes to the target's formal
   statement. `h_zero_symmetry` already has no `sorry` and no non-standard axioms. A
   `sorry`-free `h_bridge`, with no non-standard axioms, is what can mark the target
   **verified**.
5. **The 42i bridge map.** Define the map from a zero to the folded charge readings
   (`LocalZeroAnchor` per ordinal, `OrdinalCoherence` along the chain) and prove that
   agreement discharges `H_bridge`. `h_pos_sign_of_bridge` and `h_pos_of_parts` do the rest.

## What the receipt means

The analytic receipt is a **draft**: it targets the exact theorem but reports `sorry_count: 1` and
`axioms: [sorryAx]`. The ledger refuses it. The recordable receipt is the abstract conditional
interface (`Basic.lean`, no `sorry`, no non-standard axioms); it is conditional, not the target.

The ledger's target status is derived: only a **verified** version with no open hypotheses and the
target's statement hash can mark it proved.

## Next increments

1. Prove `h_bridge` (the 42i derivation); `h_zero_symmetry`, `h_pos_sign_of_bridge` and
   `h_pos_of_parts` already assemble the rest. The line/fault calculations, the twin
   exclusion, the boundary fixtures, the small-prime phase distinctness and the limit test
   are proved.
2. Re-run CI; the receipt becomes a target-matching candidate with `sorry 0`.
3. Publish the interface receipt (`receipt-interface.json`, sorry 0) to the ledger as a
   conditional version; the analytic draft stays refused until `sorry 0`.
4. Keep the abstract interface as the conditional artifact until the analytic proof lands.
