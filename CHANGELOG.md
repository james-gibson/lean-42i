# Changelog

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
