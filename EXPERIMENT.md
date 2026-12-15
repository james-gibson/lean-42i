# exp/phasor-action — the contested level is impacted by a phasor: the twin, and only the twin

**Hypothesis.** The reader's question (skillz `docs/ocd/shadow/README.md`, "The phasor
action"), verbatim: *"proving the NontrivialZero level might not be possible, but can we
prove it's impacted by a given phasor"*. Yes: position claims about non-trivial zeros are out
of reach, but INVARIANCE claims are not — and they single out one phasor.

**Measured.** `FortyTwoI/Lab/PhasorAction.lean` — the arc's first route to import
`FortyTwoI.Analytic`; it crosses the wall only through doors the wall has open (invariance,
not location):

- `twin_is_phasor` — the fold `s ↦ 1 − s` is literally `F (−1) s`: rotation about the seam
  1/2 by the straight angle. `exp/quadrature-angle`'s "the twin is the straight angle",
  made affine-linear.
- `level_invariant_under_halfturn` — wraps the core's PROVEN `h_zero_symmetry` (functional
  equation): the non-trivial zero set is invariant under the −1 phasor. This is the
  "impacted" asked for.
- `level_invariant_under_conj` — conjugation preserves the level too
  (`riemannZeta_conj`); the full symmetry group at the level is the Klein four {id, conj,
  twin, twin∘conj} of the seam geometry.
- `only_halfturn_survives` — uniqueness among unit phasors: if |p| = 1 and `F p` even
  preserves the critical STRIP, then p = ±1 (the image's real part moves by `−p.im·t`,
  unbounded in t unless p is real). The quarter and the sixth are forbidden from the zero
  level by strip geometry alone — the 1/6-clock's fidelity was clock-freedom, not
  zero-freedom. `quarter_shatters_the_strip`: concretely, F(I) sends 1/2 + 20i to −19.5.
- `twin_flips_departure` — Departure(1 − s) = −Departure(s): "the 180 inverts truth", stated
  on the content coordinate itself.
- `violation_doubled` — unconditional: a zero left of the seam forces a twin zero right of
  it, SAME Wobble, distinct point. Any counterfactual breach of the bridge is not a lone
  zero but a phasor orbit — the violation set, if nonempty, is phasor-invariant.
- `bridge_sharpens` — H_bridge + the twin action forces re s = 1/2 at every zero: a
  one-sided inequality squeezed to an equality because its phasor image carries the opposite
  sign. The engine the 0.36.0 bridge↔RH receipt pins, attributed: the PHASOR is what makes
  the bridge sharp. Conditional — no discharge.

**Honesty.** No position fact about any zero is proven or claimed; the level's symmetry
group and the doubling of any violation are what "impacted" can mean without the bridge —
and that is exactly what is proven. `h_zero_symmetry` and `riemannZeta_conj` do the analytic
work; everything else here is phasor bookkeeping on top of them. No `sorry`; standard-trio
axioms. Not a ledger version; nothing enters the receipts.
