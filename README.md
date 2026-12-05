# lean-42i — the formal skeleton

A Lean 4 scaffold for the 42i proof effort. It is **not a proof of the Riemann hypothesis**,
and it is not the analytic formalization. It is the interface: a conditional theorem on abstract
carriers, with the open hypotheses named.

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

- **Compiles** — the core Lean file has no `sorry`; `#print axioms` is expected to report none.
- **Conditional** — the theorem takes `H_pos` and `H_cal` as hypotheses. It does not prove them.
- **Abstract** — `Carrier`, `IsZero` and `departure` are parameters. The analytic identification
  with ζ, its zeros and the `42i` distance is the missing work.

The ledger target `riemann-invariance-42i` is the analytic statement. This skeleton does **not**
match its formal statement, so it cannot mark the target proved. It can be recorded as a
`conditional` version, clearly labelled as a skeleton, if you choose to add its receipt.

## What is here

| Path | What it is |
| --- | --- |
| `FortyTwoI/Basic.lean` | the interface types, `H_pos`, `H_cal`, and `riemann_invariance_42i` |
| `FortyTwoI/Check.lean` | `#check` and `#print axioms` for the receipt |
| `statement.txt` | the exact theorem statement the receipt pins |
| `scripts/receipt.mjs` | turns a successful CI build into a ledger candidate |
| `specs/` | the brief snapshot the receipt pins |
| `.github/workflows/verify.yml` | elan, `lake build`, axiom check, receipt artifact |

## Build

```sh
# elan is the only toolchain assumption
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake build
lake env lean FortyTwoI/Check.lean
node scripts/receipt.mjs
```

The pinned toolchain is in `lean-toolchain`; there is no mathlib dependency yet. When the
analytic instantiation lands, this becomes a mathlib project and the receipt gains a `mathlib`
commit.

## What is missing

1. **Instantiate the carrier.** Replace `Carrier` with the zeros of the completed zeta function,
   `IsZero` with the zero predicate, and `departure` with the `42i` distance. That is the
   analytic content the skeleton abstracts.
2. **Prove `H_pos`.** The folded charges agree at a displaced zero; the wobble is zero. This is
   the positivity lemma, not a `sorry` in the interface.
3. **Calibrate `H_cal`.** The weight table is hand-chosen; the calibration is open.
4. **Match the ledger target.** The target's formal statement uses `riemannZeta` and the
   critical line. The skeleton's statement uses abstract carriers; they are different claims.

## Receipt

The workflow uploads `receipt.json` as an artifact. It records:

- the proof repository and commit;
- the Lean toolchain and the (currently null) mathlib commit;
- the exact theorem statement and its hash;
- the build result, `sorry` count, axioms, run URL, command and timestamp.

To record it in the ledger:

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

It does not prove RH, and it does not prove `H_pos`. It proves the interface: if the folded
charges agree at every zero, then every zero has zero departure. That implication is definitional
once `OnNominalAxis` is `departure = 0`; the analytic work is entirely in the instantiation and
`H_pos`.
