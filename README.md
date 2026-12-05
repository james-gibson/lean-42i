# lean-42i — the Lean scaffold

A Lean 4 scaffold for the 42i proof effort. The abstract interface is recordable as a
conditional version; the analytic target is stated with a `sorry` for `H_pos`, and the ledger
refuses that draft.

The ledger that records verified versions is [james-gibson/42i](https://github.com/james-gibson/42i)
at <https://james-gibson.github.io/42i/>. This repository produces the receipt; the ledger decides
what it is allowed to claim.

## External proof

RH and GRH are proved externally by the Alpöge–Claude Lean 4 release:
[`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis)
at commit `40e56bab026552e089d7afcfeff08d2defb9c005`, theorem
`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`. The historical analysis is
[arXiv:2612.00887v1](https://arxiv.org/abs/2612.00887).

This repository is the 42i **alternative**, not the proof of record. Its `H_pos` is an alternative
positivity; the ledger target is a different formal statement and remains unproved by the ledger's
own receipt standard.

## Status

- **`Basic.lean` compiles** — the abstract interface has no `sorry`; `#print axioms` reports none.
  It is a conditional theorem with `H_pos` and `H_cal` as hypotheses.
- **`Analytic.lean` states the target** — mathlib's `riemannZeta`, the critical strip, and the
  ledger target's exact theorem. The target theorem is proved from the split `H_pos`: the
  one-sided `H_pos_sign` and the functional-equation `H_zero_symmetry`. Both parts are `sorry`;
  the assembly `h_pos_of_parts` is proved. The receipt is a `draft`, and the ledger's
  `add-version` refuses it.
- **The target is not proved.** The one-sided sign and the zero symmetry are open; the analytic
  statement is pinned.

## Calculating H_pos

In the analytic shadow, `Wobble(s) = |Re(s) - 1/2|`. For a zero `σ + it`, the value is
`|σ - 1/2|`:

- a known zero, `1/2 + 14.134725i` → `0`;
- the fault injection, `0.75 + 14.134725i` → `0.25`.

That is the per-zero calculation. `H_pos` is the universal: `∀ s, NontrivialZero s → Wobble s = 0`.

It splits cleanly:

- `H_pos_sign` — the one-sided half: every non-trivial zero has `1/2 ≤ Re(s)`.
- `H_zero_symmetry` — the zero set is symmetric under `s ↦ 1 - s`, from the functional equation.
- `h_pos_of_parts` — one-sided sign plus symmetry gives the full zero departure.

The one-sided sign is the hard analytic half; the audit's sign, host, order and estimate classes
are its proof obligations. The zero symmetry is the functional equation; mathlib has
`completedRiemannZeta_one_sub` and `riemannZeta_one_sub`, so that half is tractable.

This is the analytic shadow, **not** the 42i folded-charge calculation. The 42i side would
compute the folded charge readings at the zero; `H_pos` is the claim that they agree. That map is
not formalized yet. Defining `Wobble` as `|Re(s) - 1/2|` makes `H_pos` equivalent to the target in
different notation; the real work is deriving it from the 42i phase/charge structure, not assuming
it.

The per-point calculations are Lean theorems now: `wobble_on_line`, `wobble_fault`, and
`h_pos_limit` (`H_pos` ⇒ the wobble tends to zero along any sequence of zeros). The involution
`wobble_one_sub` (`s ↦ 1 - s` preserves the wobble) is proved too. They are `sorry`-free;
`h_pos_sign` and `h_zero_symmetry` are the remaining `sorry`s.

## External proof

RH and GRH are proved externally by the Alpöge–Claude Lean 4 release:
[`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis)
at commit `40e56bab026552e089d7afcfeff08d2defb9c005`, theorem
`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`. The historical analysis is
[arXiv:2612.00887v1](https://arxiv.org/abs/2612.00887).

This repository is an **alternative 42i interface**, not the proof of record. Its `H_pos` is an
alternative positivity, not the missing step for RH. The ledger target is a different formal
statement and remains unproved by the ledger's own receipt standard.

## What is here

| Path | What it is |
| --- | --- |
| `FortyTwoI/Basic.lean` | the abstract interface, `H_pos`, `H_cal`, and `riemann_invariance_42i` |
| `FortyTwoI/Analytic.lean` | the exact target on `riemannZeta`, with a `sorry` for `H_pos` |
| `FortyTwoI/Check.lean` | `#check` and `#print axioms` for the receipt |
| `statement.txt` | the exact theorem statement the receipt pins |
| `scripts/receipt.mjs` | turns a successful CI build into a ledger candidate or draft |
| `specs/` | the brief snapshot the receipt pins |
| `.github/workflows/verify.yml` | elan, mathlib cache, build, axiom check, receipt artifact |

## Build

```sh
# elan is the only toolchain assumption
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake update
lake exe cache get
lake build
lake env lean FortyTwoI/Check.lean
node scripts/receipt.mjs
```

The pinned toolchain is `leanprover/lean4:v4.36.0`; mathlib is pinned to its `v4.36.0` tag
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The cache makes the mathlib build minutes rather
than hours.

## What is missing

1. **Prove the two parts.** `h_pos_sign` is the one-sided half; `h_zero_symmetry` is the
   functional equation. `h_pos_of_parts` already assembles them into `H_pos`. The 42i side must
   derive the one-sided sign from the folded charges, not from the analytic shadow
   `|Re(s) - 1/2|`.
2. **Keep the abstract interface recordable.** `Basic.lean` is the conditional skeleton with no
   `sorry`; it is the version the ledger can record as conditional.
3. **Calibrate `H_cal`.** The weight table is hand-chosen; the calibration is open.
4. **Match the target in the ledger.** The analytic theorem's statement hashes to the target's
   formal statement. The `draft` receipt targets `riemann-invariance-42i`; the ledger refuses it on
   `sorry` and `sorryAx`, which is exactly the gate.

## Receipt

The workflow uploads `receipt.json` as an artifact. It records:

- the proof repository and commit;
- the Lean toolchain and the resolved mathlib commit;
- the exact theorem statement and its hash;
- the build result, `sorry` count, axioms, run URL, command and timestamp.

On the `analytic` branch the receipt is a **draft**: `status: draft`, `sorry_count: 1`, axioms
`[sorryAx]`. It targets `riemann-invariance-42i`, but the ledger's `add-version` refuses it. That
is the gate doing its job.

The recordable receipt is the abstract conditional interface (`Basic.lean`, no `sorry`, no
non-standard axioms). To record one:

```sh
gh run download <run-id> -R james-gibson/lean-42i -n receipt -D /tmp/lean-42i
cd ~/projects/42i
node scripts/add-version.mjs /tmp/lean-42i/receipt.json
npm run build
```

`add-version` refuses a failed build, a non-zero `sorry` count, an axiom outside
`propext` / `Classical.choice` / `Quot.sound`, and a `verified` status with open hypotheses. A
conditional skeleton version is labelled as such; the RH target stays unproved.

## What this does not prove

It does not prove RH, and it does not prove `H_pos`. The analytic theorem is a `sorry`; the
abstract theorem is the conditional interface. RH itself is proved externally by the Alpöge–Claude
Lean release; this repository is the 42i alternative. The ledger target remains unproved until a
`sorry`-free proof of the exact statement lands.
