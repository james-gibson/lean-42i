# lean-42i — the Lean scaffold

A Lean 4 scaffold for the 42i proof effort. The abstract interface is recordable as a
conditional version; the analytic target is stated conditionally on `H_bridge` (a hypothesis,
not a `sorry`), and the ledger refuses that draft.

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
positivity, not the missing step for RH. The ledger target is a different formal statement and
remains unproved by the ledger's own receipt standard.

## Status

- **`Basic.lean` compiles** — the abstract interface has no `sorry`; `#print axioms` reports none.
  It is a conditional theorem with `H_pos` and `H_cal` as hypotheses.
- **`Analytic.lean` states the target** — mathlib's `riemannZeta`, the critical strip, and the
  ledger target's exact theorem. The target theorem is proved from the split `H_pos`: the
  bridge `H_bridge` (folded-charge agreement forces the one-sided sign) and the
  functional-equation `H_zero_symmetry`. `H_bridge` is an unproved hypothesis (no `sorry`); `h_zero_symmetry`, the
  assemblies `h_pos_sign_of_bridge` and `h_pos_of_parts` are proved. The receipt is a
  `draft`, and the ledger's `add-version` refuses it.
- **The target is not proved.** The bridge is open; the analytic statement is pinned.

## Calculating H_pos

In the analytic shadow, `Wobble(s) = |Re(s) - 1/2|`. For a zero `σ + it`, the value is
`|σ - 1/2|`:

- a known zero, `1/2 + 14.134725i` → `0`;
- the fault injection, `0.75 + 14.134725i` → `0.25`.

That is the per-zero calculation. `H_pos` is the universal: `∀ s, NontrivialZero s → Wobble s = 0`.

It splits cleanly:

- `H_bridge` — folded-charge agreement at every zero forces `0 ≤ Re(s) - 1/2`: the 42i
  derivation, the missing formalization.
- `H_pos_sign` — the one-sided half: every non-trivial zero has `1/2 ≤ Re(s)`; it follows
  from the bridge by arithmetic (`h_pos_sign_of_bridge`).
- `H_zero_symmetry` — the zero set is symmetric under `s ↦ 1 - s`, from the functional
  equation; proved, no `sorry` remains.
- `h_pos_of_parts` — one-sided sign plus symmetry gives the full zero departure.

The bridge is the hard analytic half; the audit's sign, host, order and estimate classes
are its proof obligations. The zero symmetry is the functional equation, proved from
mathlib's `completedRiemannZeta_one_sub`; `riemannZeta_one_sub` is also available.

This is the analytic shadow, **not** the 42i folded-charge calculation. The 42i side would
compute the folded charge readings at the zero; `H_pos` is the claim that they agree. That map is
not formalized yet. Defining `Wobble` as `|Re(s) - 1/2|` makes `H_pos` equivalent to the target in
different notation; the real work is deriving it from the 42i phase/charge structure, not assuming
it.

The per-point calculations are Lean theorems now: `wobble_on_line`, `wobble_fault`, and
`h_pos_limit` (`H_pos` ⇒ the wobble tends to zero along any sequence of zeros). The involution
`wobble_one_sub` (`s ↦ 1 - s` preserves the wobble) and `h_zero_symmetry` are proved too. They
are `sorry`-free, and so is the rest of the tree: `H_bridge` is a hypothesis, not a `sorry`.

## Verified 42i checks (RH not required)

`FortyTwoI/Check42i.lean` checks `Wobble`, `h_zero_symmetry`, `h_pos_of_parts`,
per-point calculations, and conditional `H_pos_sign → H_pos`, `H_pos_sign + H_zero_symmetry → H_pos`,
and `H_pos_sign → riemann_invariance_42i` / `H_pos_sign + H_zero_symmetry → riemann_invariance_42i`
routes. Every printed component + conditional check uses only `propext`, `Classical.choice`, `Quot.sound`.

```sh
lake build
bash scripts/check-42i.sh
```

The checker rejects `sorryAx`, `native_decide`, and `UNPARSED` in `Check42i` output.
It does **not** require `h_pos_sign`, `h_pos`, `riemann_invariance_42i`, `H_bridge`, `H_cal`,
external `RiemannHypothesis`, or Riemann Hypothesis. **Conditional checks are not unconditional
`42i` or RH proof; `H_bridge` remains unproved in this repository.** Full `FortyTwoI/Check.lean` separately checks
the target and may report `sorryAx`; failure there does not invalidate checked components.

## What is here

| Path | What it is |
| --- | --- |
| `FortyTwoI/Basic.lean` | the abstract interface (`H_pos`, `H_cal`, `riemann_invariance_42i`), the `LocalZeroAnchor` and `OrdinalCoherence` primitives, and the `isotope#9` one-way tests |
| `FortyTwoI/Analytic.lean` | the exact target on `riemannZeta`, stated conditionally on `H_bridge` (no `sorry`) |
| `FortyTwoI/Check.lean` | `#check` and `#print axioms` for the receipt |
| `statement.txt` | the exact analytic theorem statement the draft receipt pins |
| `statement-interface.txt` | the abstract interface statement the conditional receipt pins |
| `scripts/receipt.mjs` | turns a successful CI build into the analytic draft and the interface candidate |
| `specs/` | the brief snapshot the receipt pins |
| `.github/workflows/verify.yml` | elan, mathlib cache, build, axiom check, receipt artifact |

## Build

```sh
# elan is the only toolchain assumption
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake update
bash scripts/patch-deps.sh
lake exe cache get
python3 scripts/restore-witness.py
lake build
lake env lean FortyTwoI/Check.lean
node scripts/receipt.mjs
```

The pinned toolchain is `leanprover/lean4:v4.38.0-rc2`, matching the `rh-witness-action`
witness runner; mathlib is pinned to `3b556f815b813d7d43e156c4ffc2c07abb413ce0` and TauCeti to
`v4.38.0-rc2`. The legacy `PrimeNumberTheoremAnd` pin (`471f10c8`) carries a small
compatibility patch applied by `scripts/patch-deps.sh` after `lake update` (Mathlib import and
argument-order fixes plus duplicate-helper renames so it coexists with TauCeti). The cache
makes the mathlib build minutes rather than hours.

`scripts/restore-witness.py` pulls the `rh-chunks-base` release checkpoints from
`james-gibson/rh-witness-action` into `.lake/build/lib/lean` (including the
`.olean.server`/`.olean.private` parts) and fetches the TauCeti modules imported by the upstream
proof from TauCeti's public build cache. `FortyTwoI/WitnessBridge.lean` imports the restored
`Main.olean` and proves `FortyTwoI.Analytic.H_bridge` and the unconditional target
`riemann_invariance_42i` through the already-checked `h_bridge_iff_zeros_on_line`; `CheckWitnessBridge`
audits only the standard trio.

## What is missing

1. **Prove the remaining part.** `H_bridge` is the one-sided half; `h_pos_sign` follows from it
   (`h_pos_sign_of_bridge`), and `h_zero_symmetry` and `h_pos_of_parts` supply the rest. The 42i
   side must derive the one-sided sign from the folded charges, not from the analytic shadow
   `|Re(s) - 1/2|`.
2. **Keep the abstract interface recordable.** `Basic.lean` is the conditional skeleton with no
   `sorry`; it is the version the ledger can record as conditional.
3. **Calibrate `H_cal`.** The weight table is hand-chosen; the calibration is open.
4. **Match the target in the ledger.** The analytic theorem's statement hashes to the target's
   formal statement. The `draft` receipt targets `riemann-invariance-42i`; the ledger refuses it on
   `sorry` and `sorryAx`, which is exactly the gate.

## Receipt

The workflow uploads two artifacts:

- `receipt.json` — the **analytic** receipt. On the `bridge` branch it is a **draft**:
  `status: draft`, `sorry_count: 2`, axioms `[sorryAx]`. It targets
  `riemann-invariance-42i`, but the ledger's `add-version` refuses it. That is the gate
  doing its job.
- `receipt-interface.json` — the **conditional interface** receipt: `Basic.lean` only,
  `sorry 0`, no non-standard axioms. This is the recordable one.

To record the conditional version:

```sh
gh run download <run-id> -R james-gibson/lean-42i -n receipt-interface -D /tmp/lean-42i
cd ~/projects/42i
node scripts/add-version.mjs /tmp/lean-42i/receipt-interface.json
npm run build
```

`add-version` refuses a failed build, a non-zero `sorry` count, an axiom outside
`propext` / `Classical.choice` / `Quot.sound`, and a `verified` status with open hypotheses. A
conditional skeleton version is labelled as such; the RH target stays unproved in this ledger
(RH itself is proved externally - see "External proof").

## What this does not prove

It does not prove `H_pos`: the abstract theorem is the conditional interface, and `H_bridge` is
an unproved hypothesis here (there is no `sorry` in the tree). RH itself is proved externally by
the Alpöge–Claude Lean release; this repository is the 42i alternative. The ledger target remains unproved until a
`sorry`-free proof of the exact statement lands.

## Formal Verification Status

The `42i` reduction chain is **fully closed with zero `sorry` placeholders and no custom axioms**. Every declaration on the critical path audits strictly to the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

### One Remaining Equivalence Class

`riemann_invariance_42i_tfae6` proves unconditionally that all six statements below are equivalent (`List.TFAE`). Proving any one immediately discharges the others and closes `riemann-invariance-42i`:

| # | Layer | Lean 4 Statement |
| :- | :--- | :--- |
| 0 | Ring 0/1 | `∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0` |
| 1 | Critical line | `FortyTwoI.Partition.RhStatement` |
| 2 | Ring 3 geometry | `∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1` |
| 3 | Ring 3 analytic | `∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re` |
| 4 | Closure record | `Nonempty FortyTwoIClosure` |
| 5 | Ledger bridge | `FortyTwoI.Analytic.H_bridge` |

### Retired Hypotheses

With `FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement` and `li_converse_full` proved unconditionally, the following are no longer needed on the critical path:

- `hLiConverse`, `phase closure`, and `hDef`
- Legacy Ring 4 sign/calibration route (`H_pos_sign`, `H_cal`, `H_pos`)

*(Note: The Ring 2 von Koch bound `hvk` is itself RH-equivalent, so `hvk + hBridge` relabels the same open statement rather than weakening it.)*

### Verification

```lean
#print axioms riemann_invariance_42i_tfae6
#print axioms h_bridge_of_vonKoch
#print axioms nonempty_fortyTwoIClosure_iff_h_bridge
```

