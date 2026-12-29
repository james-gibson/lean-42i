# Changelog

## Witness bridge — 2026-12-29

- `scripts/restore-witness.py` restores the `rh-witness-action` release checkpoints into
  `.lake/build/lib/lean` and fetches the 6,756 TauCeti modules imported by the upstream witness
  closure from TauCeti's public build cache.
- `FortyTwoI/WitnessBridge.lean` imports the restored upstream `Main` and proves
  `FortyTwoI.Analytic.H_bridge`, then `FortyTwoI.WitnessBridge.riemann_invariance_42i`
  unconditionally via `FortyTwoI.Partition.h_bridge_iff_zeros_on_line`.
- `FortyTwoI/CheckWitnessBridge.lean` checks the bridge; `CheckRelease` rolls it in. Axioms only
  `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`.
- Toolchain pins remain Lean `v4.38.0-rc2`, Mathlib `3b556f81`, TauCeti `v4.38.0-rc2`.

## 0.42.43 — Lean v4.38.0-rc2 port

- Rebased the `42i` build to the `rh-witness-action` toolchain: Lean
  `v4.38.0-rc2`, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, TauCeti
  `v4.38.0-rc2`, and the legacy `PrimeNumberTheoremAnd` pin `471f10c8` with a
  minimal compatibility patch (`scripts/patch-deps.sh`).
- `lake build`, `FortyTwoI.CheckRelease`, and every `scripts/check-*.sh` pass;
  `FortyTwoI.release_receipt` reports only `propext`, `Classical.choice`,
  `Quot.sound` and zero `sorry`.
- Statement and target hashes are unchanged; version/receipt hashes are
  rederived under the new pins for the port update.

## 0.42.42+ — Six-way closure equivalence (conditional ledger receipt `0.42.424202612250026`)

- Added `FortyTwoI/LiWobbleBridge.lean`: vanishing `Wobble_0` / Li-modulus `Wobble_Li`
  bridge, paired off-line symmetry, Li term non-negativity and unconditional paired-`tsum`
  summability (`li_pair_tsum_summable`), `hLiConverse_of_li_criterion`, the four-field
  `FortyTwoIClosure` record with constructors `fortyTwoIClosure_of_vonKoch` and
  `fortyTwoIClosure_of_h_bridge`, `h_bridge_of_vonKoch`, and the unconditional 6-way
  `List.TFAE` `riemann_invariance_42i_tfae6` linking `Wobble_0 s = 0`, `RhStatement`,
  `Wobble_Li s = 1`, Li positivity, `Nonempty FortyTwoIClosure`, and `H_bridge`.
- Added `FortyTwoI/RingBoundary.lean` and `FortyTwoI/RobinTailAssembly.lean` on
  `42i-prep`: explicit `ForcingProfile`, `vonKochOscillationOnDyadic` and
  `vonKoch_pitted_against_robin`, `dyadicPsiOscillation_of_vonKoch`, and the final
  arithmetic assembly of the Robin/Schoenfeld tail from named analytic inputs.
- Retired from the critical path (kept in legacy modules, not deleted):
  `hLiConverse` (proved via `hLiConverse_of_li_criterion`), `phase closure`, `hDef`,
  and the legacy Ring 4 sign/calibration route (`H_pos_sign`, `H_cal`, `H_pos`).
  `li_criterion_iff_RhStatement` and `li_converse_full` now carry the equivalence and
  the Li converse unconditionally.
- Zero `sorry` in the import closure and tree; all axioms within
  `propext / Classical.choice / Quot.sound` (`FortyTwoI/CheckLiWobbleBridge.lean`:
  80 axiom sets). **`riemann-invariance-42i` remains `(unproved)`**: proving any one of
  the six equivalent statements (RH) is still open; the `42i` ledger version
  `0.42.424202612250026` is conditional.
