# Receipts

A receipt is generated, never typed. `scripts/receipt.mjs` writes one from the
checkout, and `--verify` recomputes every value and refuses a receipt that
disagrees. See `james-gibson/lean-42i#8` for why this directory exists.

## Scope

`checks.sorry_count` covers the **import closure of the checked file** —
`proof.path` and everything it transitively imports under `FortyTwoI/`.
`checks.repo_sorry_count` reports the whole tree, so a known `sorry` elsewhere
(e.g. `h_pos_sign` in `Analytic`) is recorded rather than hidden.

`verified` is refused when the closure has a `sorry`, or when an axiom outside
`propext`, `Classical.choice`, `Quot.sound` appears in the evidence.

Receipts written before this rule carry no `checks.sorry_scope`; `--verify`
reports them as missing the field and counts them over the whole tree, which is
why they disagree with the version records. That is the ambiguity #8 records,
not a second defect.

## A version manifest

A component version branch carries `receipts/manifest.json`:

```json
{
  "schema": 1,
  "id": "0.23.0",
  "title": "…",
  "summary": "…",
  "status": "verified",
  "check": "FortyTwoI/CheckFoo.lean",
  "checkScript": "scripts/check-foo.sh",
  "evidence": "check.out",
  "scope": "import-closure",
  "theorem": "FortyTwoI.Foo.foo_layer",
  "statement": "theorem foo_layer : FortyTwoI.Foo.FooLayer",
  "hypotheses": [],
  "target": null
}
```

`verify.yml` runs `checkScript` and tees its output to `check.out`; the receipt
takes its axioms from that file, not from `Check.lean`. Then:

```sh
node scripts/receipt.mjs                       # reads receipts/manifest.json
node scripts/receipt.mjs --verify receipt.json # recompute and compare
```

Without a manifest the script keeps its original analytic-target behaviour, so
older branches are unaffected.
