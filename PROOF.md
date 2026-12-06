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
def H_pos : Prop := ∀ s, NontrivialZero s → Wobble s = 0

def H_pos_sign : Prop := ∀ s, NontrivialZero s → 1 / 2 ≤ s.re
def H_zero_symmetry : Prop := ∀ s, NontrivialZero s → NontrivialZero (1 - s)

theorem h_pos_of_parts (hsign : H_pos_sign) (hsym : H_zero_symmetry) : H_pos
theorem h_pos : H_pos := h_pos_of_parts h_pos_sign h_zero_symmetry
```

The assembly `h_pos_of_parts` is proved. The two remaining `sorry`s are `h_pos_sign` and
`h_zero_symmetry`. The one-sided sign is the hard analytic half; the zero symmetry is the
functional equation, and mathlib has `completedRiemannZeta_one_sub` / `riemannZeta_one_sub`.

The line and fault calculations (`wobble_on_line`, `wobble_fault`), the metric involution
(`wobble_one_sub`) and the limit test (`h_pos_limit`) are proved.

For a zero `σ + it`, the per-zero calculation is `|σ - 1/2|`. A known zero gives `0`; the fault
`0.75 + 14.134725i` gives `0.25`. That is the analytic shadow. The 42i side would compute the folded
charge readings at the zero and show they agree; that map is not formalized.

The statement hash matches the ledger target; the receipt targets `riemann-invariance-42i` and is a
**draft**. The ledger's `add-version` refuses it on `sorry` and `sorryAx`.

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

1. **`H_pos_sign`.** The one-sided half: every non-trivial zero has `1/2 ≤ Re(s)`. The analytic
   shadow `|Re(s) - 1/2| = 0` is equivalent to the target; the substantive work is the folded
   charge calculation. The audit's sign, host, order and estimate classes are the obligations
   inside this lemma.
2. **`H_zero_symmetry`.** The zero set is symmetric under `s ↦ 1 - s`. This is the functional
   equation; mathlib has the completed and uncompleted forms. It is tractable, not the hard half.
3. **`H_cal`.** The weight table is hand-chosen; the calibration is open. The skeleton does not
   pretend otherwise.
4. **The target match.** The analytic theorem's statement hashes to the target's formal statement.
   A `sorry`-free `h_pos_sign` and `h_zero_symmetry` with no non-standard axioms is what marks the
   target **verified**.
5. **The 42i bridge.** Define the map from a zero to the folded charge readings and prove that
   agreement forces the one-sided sign. That is the missing formalization, not a numeric step.

## What the receipt means

The analytic receipt is a **draft**: it targets the exact theorem but reports `sorry_count: 2` and
`axioms: [sorryAx]`. The ledger refuses it. The recordable receipt is the abstract conditional
interface (`Basic.lean`, no `sorry`, no non-standard axioms); it is conditional, not the target.

The ledger's target status is derived: only a **verified** version with no open hypotheses and the
target's statement hash can mark it proved.

## Next increments

1. Prove `h_pos_sign` and `h_zero_symmetry`; `h_pos_of_parts` already assembles them.
   The line/fault calculations and the limit test are proved.
2. Re-run CI; the receipt becomes a target-matching candidate with `sorry 0`.
3. Add the remaining one-way tests: the small-prime cases (the multiset failure is
   proved; the duplicate fixture has its zero-step lemma).
4. Keep the abstract interface as the conditional artifact until the analytic proof lands.
