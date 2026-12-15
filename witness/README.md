# witness — running the upstream proof, and typechecking our interface inside it

`Witness.lean` is not built by this repository's own Lean tree. It is built inside a pinned checkout
of `leanprover-community/riemann-hypothesis`, by `witness.yml`.

| | lab (`lean-42i`) | upstream |
| --- | --- | --- |
| Lean | `v4.36.0` | `v4.37.0-rc1` |
| mathlib | `fc4f59e5…` | `31ce06ea…` |
| extra | — | Tau Ceti, literature-links |

Lake cannot hold both pins, so a dependency edge is impossible; the witness is instead built
*inside* their tree, at a pinned commit, using the public artifact caches their own `lakefile`
declares. Nothing here needs private infrastructure: it is one `ubuntu-latest` job.

## What it witnesses

1. their `riemannHypothesis : RiemannHypothesis` — a proof that already exists;
2. our interface, both ways — `strip_iff_mathlib`: Mathlib's `RiemannHypothesis` and the strip
   form the ledger uses are the same statement. Forward `strip_from_mathlib`; reverse
   `mathlib_from_strip`, using Mathlib's anchors for `re ≥ 1` (Euler product) and `re ≤ 0`
   (trivial zeros via the functional equation).

Together: the reduction's hypothesis is inhabited **in the upstream's own environment**.

## What it does not witness

- our proof of anything;
- the ledger's `proved` status. This statement hashes differently from
  `riemann-invariance-42i`, so a witness receipt is a **new record**, never a discharge of that
  target — and `H_bridge` is already known to be equivalent to RH, so citing RH past it would be
  circular;
- a repo-wide `sorry` count. The evidence is `#print axioms witness`: an absence of `sorryAx` in
  **this theorem's closure**. That is a narrower and stronger claim than a file count, and it is the
  only sorry claim made here.

## Reproduce it

```sh
gh workflow run witness.yml          # or push a change to Witness.lean
gh run watch
gh run download --name witness-receipt
node scripts/check-witness-receipt.mjs receipt.txt
```

The receipt records `upstream_sha`, `lean_toolchain`, `mathlib_rev`, `witness_sha256`, `axioms`.
`check-witness-receipt.mjs` grades completeness and pin agreement only; it does not run Lean, and it
does not decide whether the upstream proof is correct.

## Status

Verified at upstream `7a1b34bf` on two independent machines of different architecture, with
byte-identical receipts; the run in this repository's CI is the public one. `strip_from_mathlib`
typechecked **unmodified** after the mathlib drift from `fc4f59e5` to `31ce06ea` — that drift was
the open question, and it is what this file was written to test.
