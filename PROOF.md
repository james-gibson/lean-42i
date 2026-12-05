# The formal interface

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

## The theorem

```lean
theorem riemann_invariance_42i
    (Carrier : Type) (IsZero : Carrier → Prop) (departure : Carrier → Int)
    (hpos : H_pos Carrier IsZero departure) (hcal : H_cal) :
    ∀ z : Carrier, IsZero z → OnNominalAxis Carrier departure z
```

The proof is `intro` and `exact`/`simpa`: `H_pos` is exactly the conclusion's hypothesis. The
theorem has no `sorry` and no non-standard axioms. It is a conditional interface, not the analytic
result.

## The obligations

1. **Analytic instantiation.** `Carrier` must become the zeros of the completed zeta function;
   `IsZero` the zero predicate; `departure` the 42i distance. Until then the theorem speaks about
   an abstract carrier.
2. **`H_pos`.** The folded charges agree at every zero; the wobble is zero. The local readout in a
   direction is the proposed first step. The universal quantifier over every direction is the
   global lemma.
3. **`H_cal`.** The weight table is hand-chosen; the calibration is open. The skeleton does not
   pretend otherwise.
4. **The target match.** The ledger target `riemann-invariance-42i` pins a formal statement in
   terms of `riemannZeta` and `Re(s) = 1/2`. The skeleton's statement is not that statement. A
   version that targets it must pin the same text.

## What the receipt means

The receipt records a machine-checked conditional theorem on abstract carriers. It does not mean
the target is proved. The ledger's target status is derived: only a **verified** version with no
open hypotheses and the target's statement hash can mark it proved.

## Next increments

1. Add mathlib and replace the abstract carrier with the completed zeta.
2. State the target's exact formal text in the analytic file.
3. Prove `H_pos` or keep it as the named open hypothesis.
4. Add the one-way tests: the wobble limit, the small-prime cases, the multiset failure.
