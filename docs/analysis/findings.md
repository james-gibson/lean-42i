# Analysis artefacts — what is checked, and what is not

These are working notes from a session that started with two unversioned Lean
snippets (`Null := Option Empty`, `Phase`, `rotatePi`) and ended up auditing the
receipt pipeline. They live outside `FortyTwoI/` on purpose: they are **not** part
of the library, they are not a version, and `lake build` does not see them.

Base: `FortyTwoI/` at `90e58d6`; re-verified on `main` at `1c89286`.
Toolchain `leanprover/lean4:v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## The rule

A statement may be labelled **checked** only if a pinned Lean build compiles it
*and* `#print axioms` reports no `sorryAx`. A theorem that compiles but cannot
fail is **trivial**, not checked. A statement whose negation compiles is
**refuted**. Anything else is a **definition**, a **naming choice**, or
**speculation** — and says so.

No statement in this directory is a proof of the Riemann Hypothesis, of the
`riemann-invariance-42i` target, or of a 42i bridge. The repo's own `h_pos_sign`
`sorry` remains at `FortyTwoI/Analytic.lean:41`; the tree's `sorry` count is 1
before and after everything here.

## Checked

Every file in `lean/` compiles under the pinned toolchain with no `sorryAx`.
`check.sh` enforces that. What each one *establishes*:

| File | Result |
| --- | --- |
| `falsify-v1.lean` | The snippet's `anchor_invariant` is false once `null` is a real constructor: `(rotatePi ⟨witnessNull⟩).anchor ≠ nullExists` |
| `corrected-v2.lean` | The half turn `z ↦ 1 - z` preserves `\|z.re - 1/2\|`, is involutive, and fixes the centre |
| `centre-agnostic.lean` | The fixed-point theorem holds for 1/2, 1/3 and 42i — it restates `2c - c = c`, so it cannot single out 1/2 |
| `two-register-closure.lean` | A quarter turn leaves `{R0, R2}` immediately; the half turn is closed on it; 2π closure on `plane` |
| `arrow-and-vertex.lean` | The gradient is `2σ(x - 1/2)`; reversing the arrow does not move the vertex |
| `paradoxical-opposite.lean` | The two ordinalities are negatives of each other; one locks, one unlocks; same vertex |
| `symmetry-countermodel.lean` | Functional-equation symmetry alone does not pin the line |
| `continuation-countermodel.lean` | A set closed under the involution can hold a point on the line beside a point off it |
| `origin-vs-zero.lean` | `¬ NontrivialZero 0`; every nontrivial zero is right of the origin; the origin is `nullGround` |
| `axis-charge.lean` | Charge flips under the half turn **on** the zero axis and fails **off** it (R1, R3 are both `-1`) |
| `order-follows-choice.lean` | Potential and gradient are the forward ones times `σ`; the choice vanishes at the vertex; four ticks return the register |
| `sync-and-half-turn.lean` | Four ticks return position *and* phase, two do not; two half turns compose to a translation; agreement is a fixed angle |
| `cluster-window.lean` | The window is `w + 1` addresses; a miss is not re-addressed; leaders two apart never collide; the doubling is what buys that |
| `pair-window.lean` | Safety is `window < spacing`; capacity is `burst ≤ period`; the structure has **no** field relating the two |
| `h-closure-vs-h-pos.lean` | `(P → Q) ↔ Q` when `P` is proved; `h_closure` at a point **is** `s.re = 1/2`; universal over zeros it is `H_pos`; universal over ℂ it is false |
| `inversion-refuted.lean` | `H_pos` restricted to zeros **is** the closure schema (`H_pos_is_the_restricted_closure`); the unrestricted form is false at `s = 1`; identifying the two entails `¬ H_pos`, i.e. RH fails |
| `qubit-comment.lean` | `42/42 = 1` and `42−42 = 0`; the identities differ; the identity pair maps to the sign pair by `ε ↦ 2ε−1`, injectively and never zero; the conjunction reading is **not** symmetric |
| `phase-drift.lean` | Detection latency is `window / drift`; a smaller drift surfaces later; the phase check is not injective, so a node that keeps time and lies about content passes it |
| `prediction.lean` | Verification by prediction is conformance to a model: contradictory models verify nothing (the pair catches itself), agreeing models are one check, and a wrong model verifies a wrong behaviour |
| `trio.lean` | Separation of duties is unstatable without an owner field (`weak_promotion_accepts_any_signer`); with one, `no_self_promotion`; and `Committed` consults the receipt's presence, not its `verified` flag, so `weak_commits_what_strict_refuses` |
| `sync-vs-orbit.lean` | Direction-sync does not imply the line: `(1/2)·s` shares the phase and has real part `1/4`. The two involutions `1−s` and conjugation coincide **iff** `s.re = 1/2`. A real point `1/4` still has a two-element orbit, so the orbit count and the involution agreement are the same only when `im ≠ 0` — which is why "nontrivial zeros" is load-bearing |

`evidence/axiom-audit.lean` is the positive control: it must still print
`sorryAx`, because the tree's only `sorry` has not closed. `check.sh` fails if it
stops, which is the signal either to update this document or to notice that the
audit stopped reading the right theorems.

Axiom table from `axiom-audit.lean`:

```
Ordinal.nothing_under_null     → no axioms
Ordinal.reversed_paradox       → no axioms
NullOrder.null_lt_zero         → propext, Classical.choice, Quot.sound
Complementarity.null_axis_exists → propext, Classical.choice, Quot.sound
Rotation.charge_order          → propext, Classical.choice, Quot.sound
Analytic.h_zero_symmetry       → propext, Classical.choice, Quot.sound
Analytic.h_pos_sign            → propext, sorryAx, Classical.choice, Quot.sound
```

## Checked but trivial

| File | Why it does not count |
| --- | --- |
| `snippet-v1.lean` | Compiles clean, zero `sorry` — and proves nothing. `Option Empty` has one inhabitant, so `anchor` cannot vary; the proof is `Empty.elim`, not a transition property. Its companion theorem is a Boolean not-not. |

## Refuted

| Claim | Evidence |
| --- | --- |
| The snippet's anchor theorem is structural | `falsify-v1.lean` proves its negation over `GroundOrdinal` |
| The snippet's "zero `sorry`" second version | `evidence/snippet-v2.lean.txt` — three errors: `\|·\|` is not a `Rat` operation, `decide` cannot reduce `Rat` equality, and the file ends in `sorry ()` |
| Functional-equation symmetry supplies the line | `symmetry-countermodel.lean`: `{1/4, 3/4}` is closed under `1 - s` and off the line |
| One zero on the line propagates to the set | `continuation-countermodel.lean`: `{1/4, 3/4, 1/2}` is closed and carries both |
| `h_closure` is a bridge | `h-closure-vs-h-pos.lean`: its antecedent is proved, so it is the consequent |
| `h_pos` and `h_closure` can be inverted | `inversion-refuted.lean`: they coincide only after restricting to the zeros; unrestricted, the identification entails `¬ H_pos`. The domain restriction is the content |
| `1 && !0` and `0 && !1` are a symmetric pair | `qubit-comment.lean`: `true && !false` and `false && !true` have different truth values. The pair is symmetric only as *pairing*, not as conjunction |
| "Two verifiers verify the third twice" | `prediction.lean`: only if their models differ somewhere. If they agree, `agreeing_models_are_one_check` — one check with two names |
| "An angle check catches an intruder" | `phase-drift.lean`: it catches one who breaks the clock. `phase_check_is_not_injective` — a synchronized lie passes |
| "Conformance is correctness" | `prediction.lean`: `a_wrong_model_verifies_a_wrong_behavior` |
| "Zero wobble is perfect phase sync" | `sync-vs-orbit.lean`: same direction survives scaling, the line does not. The correct sync is *orbit* agreement, which is equivalent to the line — a characterisation, not a bridge |
| 42i "almost forces a new axiom" at null and zero | the two boundary theorems depend on **no axioms**; the only non-standard axiom in the tree is `sorryAx` from `h_pos_sign` |
| `0 > 1` is an order | it is a charge parity on the zero axis; off the axis it fails |
| "The real zeros are at `42 + 0i = 0`" | `¬ NontrivialZero 0`; `NontrivialZero` carries `0 < s.re` |
| "Zero charge" as a foothold | no zero-charge state exists: `no_zero_sign`, `zero_not_admissible`, `null_sign_ne_zero` |
| A 90°-rotated tumble is still a mirror of the line | `quarterTumble_not_wobble_preserving`: `Wobble (quarterTumble s) = |Im s|`, so `s = 3/4` moves off the line. Conjugating instead gives `s ↦ i - s`, whose fixed point `i/2` has wobble `1/2` (`wobble_quarterTurn_conj_fixed`), not `0` |

## Definitions and naming choices, not theorems

- `axis : GroundOrdinal → Register` (null ↦ R0, witness ↦ R2). Four lines. It
  makes "the initial charge and its opposite" a theorem, but the identification
  itself is a definition.
- `withinGrace`, `PairAgreement`: models of a protocol, not corpus facts. The
  cluster's own `withinGrace` lives in the untracked `Cluster.lean`.
- `rotPi := 1 - z`: an identification with Mathlib's `exp(iπ)` transport, not a
  new identity. 0.7.0's `reactive_is_pi_offset` already made that attribution.
- `AdmissiblePair 1 (-1)`: the name under which Euler's pair is proved.
- `samePhase` (a positive real multiple) is a definition, and a deliberately weak
  one; `orbit collapse` (`1 - s = conj s`) is an *equivalent* characterisation of
  the line, not a step toward it — the same lesson as `h_closure`.
- `quarterTumble := 1/2 + i·(s - 1/2)`: the tumble is a half turn about the
  seam, and this is its square root (`quarterTumble_sq`), so "rotate a tumble by
  90°" is a choice: the square root about `1/2` (`quarterTumble_pow_four`) or
  conjugation by the quarter turn about `0`, which yields the half turn
  `s ↦ i - s` (`quarterTurn_conj_tumble`, `quarterTurn_eq_I`). Both are
  definitions of a new map, and both lose the wobble-preservation of `tumble`.

## Speculation — labelled, not checked

- "The qubit handoff gives a line of zero wobble." It gives a **shared centre**.
  Zero wobble is a property of a point; agreement is a relation between two.
- The 5 s / 10 s wall clock and `mod (utc, 5s)`. Ticks in the corpus are `Nat`;
  UTC is an external clock with a leap-second policy. `mod (utc, 5)` has five
  residues, the register has four phases, and no map connects them.
- "Four ticks give a moment to disagree." Four is also `lcm(4,2)`, which is
  proved; the *design* reason is a detection budget. Both hold — the second is a
  latency parameter, not a sync count.
- "The second tick monitors correctness." The shift is a **lead**, not a lag: the
  pair publishes its prediction before node three acts, which is what makes the
  check evidence rather than a story told afterwards. It is still conformance to
  the pair's model, and the model is unchecked inside the trio — the oracle
  regress in `prediction.lean`.
- "Primes exist on a different 42i plane." A prime carrier exists
  (`QuadratureGroundedCarrier`, `quadrature_primes_orthogonal`); no theorem
  connects a prime to a zero.
- The Navier–Stokes resonance. External, unpinned, withdrawn as a claim earlier
  in the session.

## Corrections made elsewhere

- `james-gibson/lean-42i#8` — receipts counted `sorry` over the whole tree while
  the ledger's convention is per checked module. Fixed on `receipt-scope`: the
  scope is recorded (`sorry_scope`, `sorry_files`, `repo_sorry_count`), the count
  is over the checked file's import closure, `verified` is refused over a
  `sorry`, and `--verify` recomputes. CI run `48888132230`.
- `james-gibson/42i` `targets/riemann-invariance-42i.json` — `open_lemmas` listed
  two discharged obligations (`H_zero_symmetry`, `H_cal`) and omitted the open
  one. Corrected to `["H_bridge", "H_pos_sign"]` on `target-open-lemmas`.
- The ledger note cites `h_pos_sign_of_bridge`, which does not exist in the tree.
- `Rotation.PlaneState` is inert: it appears in `Rotation.lean` and one `#check`,
  nowhere else. The five-state ladder has no transition and no link to `Register`.
- `plane_neg_is_euler` (added this session) restates an attribution that 0.7.0
  already made. It adds a transport, not knowledge.

## What this does not claim

No RH. No proved target. No bridge. No new 42i version. The `sorry` count of the
tree is unchanged. The two claims that would matter — that a ζ zero sits on the
nominal line, and that the claim plane is the plane the zeros live on — remain
open, and are named in the corpus as `H_pos_sign` / `H_bridge`.

## Test log

Run at the base commit, `2026-12-11`:

| Command | Result |
| --- | --- |
| `bash docs/analysis/check.sh` | 22 artefacts compile, no `sorryAx`; audit control shows `sorryAx` as documented |
| `lake build` | success, 18,268 jobs; one pre-existing module-system warning on `Analytic.lean` |
| `for s in scripts/check-*.sh; do bash "$s"; done` | 19 of 19 pass |
| `gh run watch 48888132230` (`receipt-scope`) | success, including the new `--verify` step |

## Re-running

```sh
bash docs/analysis/check.sh          # every artefact, plus a sorryAx gate
lake build                           # the library itself
for s in scripts/check-*.sh; do bash "$s"; done
```
