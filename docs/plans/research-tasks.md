# Research tasks

Handoff queue for an agent continuing `lean-42i`. Each task states its goal, the
context it needs, the deliverable, and what would count as done. Tasks are
independent unless a dependency is named. The repo convention holds throughout:
no `sorry`, no custom axiom, and any unproved statement is carried as an explicit
hypothesis with an equivalence to the target where possible.

Base state: `b48f0f7` plus the X2/42i commits (strip bounds, zero counts,
oscillator sums, good height, principal part, `ξ` count, orbit classification).
Toolchain: Lean `v4.36.0`; Mathlib `fc4f59e5`; TauCeti `d91980bd`;
PrimeNumberTheoremAnd `471f10c8`.

---

## 1. Upstream audit: the Euler product and the L-function API

**Goal.** Determine exactly what the pinned Mathlib already provides for the
Euler product and for Dirichlet L-functions, so later tasks do not re-prove
upstream facts.

**Context.** `Mathlib.NumberTheory.EulerProduct.DirichletLSeries` contains
`riemannZeta_eulerProduct_tprod` and `riemannZeta_eulerProduct`. The repo now
imports it and records `riemannZeta_sum_eq_eulerProduct`. The same directory has
`DirichletLSeries.lean`, which likely contains the Euler product for `L(s, χ)`.

**Deliverable.** A short report (append to `docs/plans/analytic-core-prep.md`)
listing, with exact fully qualified names:
- the Euler product statements for `ζ` and for `L(s, χ)`;
- what exists for the completed L-function `Λ(s, χ)` and its functional
  equation (`Λ s χ = ε • Λ (1 - s) χ̄` or equivalent);
- whether `DirichletCharacter`, `LFunction` and the archimedean factor are
  available at this pin;
- any gaps that task 2 would have to fill.

**Done when.** Every claim is a `#check`-verified name in a scratch file, and the
report is committed.

---

## 2. Character-level mirror and the GRH-shaped plane statement

**Goal.** Instantiate the generic exactness theorem for Dirichlet characters:

`Is42iBalanced (zero predicate of L(·, χ)) ↔ (every non-trivial zero of L(·, χ)
has real part 1/2)`.

**Context.** `is42iBalanced_iff_subset_half` is generic in the predicate. The
mirror closure for `L(·, χ)` comes from the functional equation, which pairs
`χ` with `χ̄`; a two-character version may be needed when `χ ≠ χ̄`. The principal
character reduces to `ζ` (with a pole at `1`).

**Deliverable.** A Lean file (or additions to `WobbleBridge.lean`) containing:
- the zero predicate for `L(·, χ)` (non-trivial zeros: exclude the pole of the
  principal character and the trivial zeros);
- a proof of mirror closure (or a two-character formulation);
- the resulting `↔` statement;
- a `def GRH : Prop` (all `χ`, all conductors) and, if feasible, the statement
  `Is42iBalanced (all L-zero predicates) ↔ GRH`.

**Done when.** The equivalence compiles, `#print axioms` is clean, and the doc
records that this is an exact reformulation, not a proof of GRH.

**Dependency.** Task 1.

---

## 3. The Li split: what `trivialLiCoeff` actually is

**Goal.** Resolve whether `trivialLiCoeff` is a trivial-zero contribution (the
document's current label), an archimedean contribution, or something else.

**Context.** `trivialLiTerm n k = liTerm (-2(k+1)) n + liTerm (1 + 2(k+1)) n`.
Li's criterion sums over non-trivial zeros only; `1 + 2(k+1)` is not a zero of
`ζ`. The pair is closed under `s ↦ 1 - s`. `trivialLiCoeff_re_nonpos` is proved
for this object.

**Deliverable.** A written determination with the source that fixes it (Li's
criterion, the arithmetic formula for `λₙ`, or the repo's own derivation), plus
either a rename/redocumentation or a proof that the pair is the archimedean term.
Update the `λ_n = trivialLiCoeff n + liCoeff n` claim at
`docs/plans/analytic-core-prep.md` accordingly.

**Done when.** The label matches the mathematics, and the doc no longer claims a
trivial-zero split that Li's sum does not have.

---

## 4. `ExplicitFormulaWithError`: range conditions and vacuity

**Goal.** Ensure the explicit-formula interface is satisfiable and non-vacuous.

**Context.** The `err` and `zeroSum_bound` fields were recently restricted to
`T ≤ x`. Montgomery–Vaughan (Thm 12.5) and Koukoulopoulos carry extra terms and
range hypotheses. The consumer uses `T = √x` only.

**Deliverable.** A note comparing the field statements with the published forms,
and - if needed - a tightened statement (`2 ≤ T ≤ x`, or `log²(xT)` plus the
additional terms). Check whether the principal-character pole and the cut
`T = √x` are inside the stated range.

**Done when.** The fields hold at the only use site, the doc says which published
form is assumed, and no theorem in the tree depends on an unsatisfiable field.

---

## 5. The horizontal-segment estimate for `ζ'/ζ`

**Goal.** Bound `ζ'/ζ` on `im s = ±t`, `-1 ≤ re ≤ 2`, for a good height `t`, or
state precisely why the available inputs stop short.

**Context.** `ζ'/ζ` is bounded on `re = 2` (`exists_norm_logDeriv_le_on_re_two`)
using `‖ζ‖ ≥ 2 - π²/6` and Cauchy's estimate. On the horizontal segment the
missing ingredient is a lower bound for `‖ζ‖` in `-1 ≤ re < 1`.
`exists_height_avoiding_border` supplies a height at distance `≥ δ` from the
zeros, and `exists_analyticAt_logDeriv_sub` gives the principal part `m/(s-ρ)`.
The remainder `h = ζ'/ζ - Σ m/(s-ρ)` is holomorphic on the rectangle but its size
on the segment is not bounded by known inputs.

**Deliverable.** Either:
- a Lean theorem bounding `ζ'/ζ` on the segment at a good height, or
- a doc section naming the exact missing statement (a lower bound for `‖ζ‖` on
  the segment, or a Borel–Carathéodory input from `log ‖ζ‖`) and why each
  available mechanism (`re ≥ 1` Euler product, `re ≤ 0` trivial-zero
  classification, compactness at bounded height) fails in `0 < re < 1`.

**Done when.** One of the two is committed, with the axioms checked.

---

## 6. Document restructure

**Goal.** Make the plan note readable without reading the history.

**Context.** `docs/plans/analytic-core-prep.md` is an append-only log under a
stale header. It contains statements that are now false or superseded (the route
board, "Z2 complete" for `Λ₀`, "no residue theorem", dependency claims, the
`±2` window, "convexity bound", the θ-route constants).

**Deliverable.** A restructured document:
- a current-state table at the top (targets, what holds unconditionally, what is
  conditional on `H_bridge`, what is open);
- an `Archive` section holding superseded material, each entry prefixed with
  `SUPERSEDED by <section>`;
- the dependency pins and the Apache-2.0 attribution for the `nicholasbulka`
  port;
- no silently contradictory statements between the header and the body.

**Done when.** A reader who starts at the top cannot be misled by a stale claim,
and the git history still contains the old text.

---

## 7. Convexity exponent (optional, large)

**Goal.** Determine whether the edge bounds can be interpolated to the classical
exponent on the critical line.

**Context.** Edge bounds: `re = -1`, `C(|im|+1)^{3/2}`; `re = 2`, `2`. The
interpolation `θ = (σ+1)/3` gives exponent `(2-σ)/2`, i.e. `O(t^{1/4})` at
`σ = 1/2` only if the edges are used with height-dependent constants - the
available three-lines lemma takes constant edge bounds. Investigate whether a
normalized function (`ζ(s)/(s+2)^k`) or a per-height rectangle argument closes
the gap.

**Deliverable.** A doc verdict plus, if it works, a Lean theorem
`∃ C, ∀ s, 0 ≤ re s → re s ≤ 1 → ‖ζ s‖ ≤ C * (|im s| + 1) ^ (something)`.

**Done when.** Either a theorem is committed or the obstruction is written down
precisely.
