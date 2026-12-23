---
title: 42i prep plan — experiment programme across open targets, upstream references, and the x-lean runner
status: prepped (no ledger version published)
shape: research + experiment design (prep) → gated branch/module execution
attribution_id: 42i-prep-experiments-20261217
created: 2026-12-17
---

# 42i prep plan — experiments across the wobble bridge, open targets, and upstream proofs

> **This is a prep plan, not a ledger version.** It changes no target status on
> `james-gibson/42i`, introduces no custom axioms or `sorry`, and claims no
> credit for theorems proved upstream. Every experiment below is designed under
> one premise: **the headline conjectures (RH, Beal/FLT, abc, PNT/Euler/Li) are
> solved or claimed with formal artifacts upstream**, so 42i's job is **not** to
> re-invent analytic number theory inside a private notation. 42i's job is to
> test **lossless interfaces, exact folds, local algebraic kernels, comparator
> witnesses, and no-go boundaries**.

## 0. `42i-prep` handoff

```text
42i-prep handoff
shape:       prep → gated experiment waves (Tracks A–F); no ledger release
goal:        run falsifiable Lean 4 experiments against the new Wobble/Chain/Bridge/Ledger
             layer and the upstream reference proofs without breaking the zero-sorry boundary
             or leaving 42i

env:         cwd=/Users/dev/projects/lean-42i   repo=james-gibson/lean-42i
             branch=main (ahead of origin by 2 local commits: 1c8909d, e8ca5ef; not pushed)
             toolchain=leanprover/lean4:v4.36.0   mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
             x_lean=http://127.0.0.1:9092/mcp (live, PID 69678, lean 4.36.0/611c117b, node=macos, max_parallel=8)
             ledger_repo=/Users/dev/projects/42i (43 versions through 0.42.0; uncommitted SDS in sheets/)
             lab_repo=/Users/dev/projects/lean-42i-lab (126 exp/* branches; witness receipt 7a1b34bf)
             tick=2026-12-17

sources:     FortyTwoI/{Analytic,WobbleWavePipeline,WobbleChain,WobbleBridge,LedgerBridge}.lean
             FortyTwoI/Check{WobbleWavePipeline,WobbleChain,WobbleBridge,LedgerBridge}.lean
             features/wobble_wave_pipeline.feature (isotope OYUED-9gJ-zrfvjFsQhjBn74QRpevqX9pJrWoiAQCYA)
             ~/projects/42i/sheets/lean-42i.md (isotope MGB1E4C3BfzybVh8JuZZOP4dlfyEhMhtQTGS4vL1cRo)
             upstream RH:   leanprover-community/riemann-hypothesis @ 40e56bab / 7a1b34bf (arXiv:2612.00887v1)
             upstream Beal: openai/math @ d8a83e95f2784780115951f4e26343f0de305676
                            (references.lock.json; lean/OAI/NumberTheory/Beal/Main.lean)
             upstream abc:  openai/math @ d8a83e95f2784780115951f4e26343f0de305676
                            (references.lock.json; comparator statements pending)

next:        the analytic core, by choice of route: explicit formula ψ from zeros, Li coefficients
             as an infinite zero sum, or Robin ↔ RH (ResidualBoundedByPNT now fully proven at C = 64)
done-when:   every experiment in the chosen wave compiles with zero `sorry`, its Check receipt
             prints only `[propext, Classical.choice, Quot.sound]`, and upstream claims remain
             strictly separated as references/witnesses rather than axioms
```

---

## 1. Project state and open targets (the board)

| layer | artifact / target | current state | open obligation | upstream status |
| --- | --- | --- | --- | --- |
| **42i ledger target 1** | `claim-plane-status-group` | **proved** (`0.19.0`) | none | N/A (internal 42i algebra) |
| **42i ledger target 2** | `riemann-invariance-42i` | **unproved** on ledger (`0.42.0`) | `H_bridge` (`∀ s, NontrivialZero s → 0 ≤ Departure s`) | **solved upstream** (`leanprover-community/riemann-hypothesis` @ `40e56bab` / `7a1b34bf`, `RiemannZetaZerosOnLine`) |
| **Wave pipeline** | `FortyTwoI/WobbleWavePipeline.lean` | **compiled**, receipt clean (`26` theorems) | `OffLineResonanceSpike`, `PrimeSideVonKochBound` | von Koch (1901) & Littlewood/Schmidt oscillation proved classically |
| **Primorial & chain** | `FortyTwoI/WobbleChain.lean` | **compiled**, receipt clean (`60+` theorems) | `BealStatement`, `ABCConjecture`, `ResidualBoundedByPNT`, `RobinSplitCriterion`, `List ℕ → Finset Nat.Primes` link | Beal/FLT & abc claimed in `openai/math` (Dec 2026); PNT & Robin (1984) proved classically |
| **Bridge & fold** | `FortyTwoI/WobbleBridge.lean` | **compiled**, receipt clean (`95+` theorems) | occupancy of the null line (`Occupies NontrivialZero ↔ H_pos`) | `0.40.0` witnessed `strip_iff_mathlib` in upstream tree |
| **Ledger bridge** | `FortyTwoI/LedgerBridge.lean` | **compiled**, receipt clean (`6` theorems) | `LedgerBridge.H_bridge` (`↔ Analytic.H_bridge`) | same as target 2 |

---

## 2. Why we run experiments when upstream has solved the targets

When a target conjecture is already solved (or has a machine-checked proof
artifact) upstream, trying to re-prove it inside 42i by hand is the wrong allocation
of work, and assuming the upstream result as an unchecked axiom violates the
ledger's zero-axiom rule. Given that upstream has the general solutions, our
experiments serve four concrete purposes:

1. **Lossless interface & facet testing (`Same-Statement` verification):**
   Prove `OurFacet ↔ UpstreamStatement` inside our pinned `v4.36.0` tree so that
   every 42i coordinate (`Wobble`, `kleinTumble`, `normalizedWobble`, `wobbleWave`,
   Li modulus, `BealStatement`, `ABCConjecture`) is a **verified detector** for the
   upstream theorem.
2. **Local decidable & algebraic kernels (`No-Upstream-Needed` closure):**
   Close the finite, structural, and algebraic parts that Mathlib `fc4f59e5` can
   prove outright: the `List ℕ` Euler-product limit link, the finite exception
   window below Robin's `7! = 5040`, the `n = 3` Eisenstein/mod-9 Fermat kernel,
   the `360`-click subgroup lattice, and the Cayley compactification of the
   zero-wobble line.
3. **No-go & place-separation theorems (`Anti-Crank` pruning):**
   Prove formally where two theories **cannot** discharge each other (e.g., why
   `ABCConjecture` does not imply `H_bridge` in the shadow layer, why modular
   shadows `ZMod m` cannot locate zeros, and why `K = 0` is the absorbing null
   branch).
4. **Isolated witness & comparator audits (`Four-Point Gate`):**
   Use the external-citation protocol (build in upstream's own toolchain,
   `sorry_count = 0`, standard three axioms, exact statement match) to grade
   upstream releases (`openai/math` Beal/FLT and abc, `riemann-hypothesis`
   `7a1b34bf`) as **witness receipts**, never as local axioms.

---

## 3. Experiment catalogue

Each experiment is scoped to a single falsifiable question, names the file it
touches, states its verifier, and grades its cost (`E` = easy / single-file
proof, `M` = medium / multi-lemma or witness script, `H` = heavy / external
toolchain build).

### Track A — `H_bridge` facets, Li positivity, and reverse-RH resonance

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-A1** | **Li unit-circle facet in `HBridgeRequirements`** | The Li modulus `‖1 - 1/s‖` is `< 1` right of `1/2`, `= 1` on `1/2`, and `> 1` left of `1/2`; so unit-circle membership is a 6th constitutive facet of `H_bridge`. | In `WobbleBridge.lean`, prove `norm_one_sub_inv_eq_one_iff : s ≠ 0 → (‖1 - 1 / s‖ = 1 ↔ Wobble s = 0)` and add `li_unit : ∀ s, NontrivialZero s → ‖1 - 1 / s‖ = 1` to `HBridgeRequirements`. | **Holds** (pure complex norm algebra; upgrades `exp/positivity-li-42i` into the main bridge receipt). | `E` |
| **E-A2** | **Two-way von Koch resonance equivalence** | `BoundedCoherentResonance` (forward) and `OffLineResonanceSpike` (contrapositive) combine into an exact equivalence between zero wobble and the `√x log² x` prime error envelope. | In `WobbleChain.lean`, define `CoherentResonanceAxioms M := BoundedCoherentResonance M ∧ OffLineResonanceSpike M` and prove `CoherentResonanceAxioms M → ((∀ s, M.isNontrivialZero s → Wobble s = 0) ↔ (∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * √x * (log x)^2))`. | **Holds** (combines `zero_wobble_of_resonance_bounds` with the forward implication in one `iff`). | `E` |
| **E-A3** | **Hardy `Z`-phase vs zero-count separation** | The tumble guarantees phase-cleanness on the critical line (`referenceWave (tumble s) = conj (referenceWave s)`), but cannot force zero-count balance `N_0(T) = N(T)` without `H_bridge`. | In `WobbleBridge.lean`, construct a toy zero set symmetric under `tumble` and `conj` that is phase-balanced on the line yet has `N_0(T) < N(T)` (an off-line 4-tuple ring), proving `PhaseBalanced Z ↛ Occupies Z`. | **Holds** (sharp no-go separating wave symmetry from zero occupancy). | `E` |

### Track B — Primorial chain, Euler product closure, and Robin's `7! = 5040` split

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-B1** | **Close the `List ℕ` to `Finset Nat.Primes` Euler link** | The remaining gap between `primes_prod_tendsto` (`Finset Nat.Primes`) and `invZeta2Product ps` (`List ℕ`) is purely a subtype-finset bijection. | In `WobbleChain.lean`, define `toPrimesFinset (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : Finset Nat.Primes` and prove `invZeta2Product_tendsto : ∀ ε > 0, ∃ S : Finset Nat.Primes, ∀ ps, ps.Nodup → (∀ p ∈ ps, p.Prime) → (∀ q ∈ S, (q : ℕ) ∈ ps) → |(invZeta2Product ps : ℝ) - 6 / π²| < ε`. | **Holds** (completes the Gherkin spec's Scenario 5 end-to-end with zero gap). | `E` |
| **E-B2** | **Robin's `7! = 5040` exception witnesses** | The guard `n > 7!` in `RobinSplitCriterion` is sharp because known colossally abundant / superabundant numbers `≤ 5040` violate `σ(n) < e^γ n log log n`. | In `WobbleWavePipeline.lean`, prove `sigma 5040 = 19344` and `sigma 12 = 28`, and prove that for any ceiling constant `c` with `c * 12 * log(log 12) ≤ 28`, the unguarded criterion `∀ n ≥ 2, σ(n) < robinCeiling γ n` is false. | **Holds** (replaces the `n = 1` degeneracy witness `robin_inequality_fails_at_one` with interior witnesses up to `5040`). | `E` |
| **E-B3** | **Rational milestone audit of `ResidualBoundedByPNT`** | Across `first100Primes` prefixes `k ∈ [5, 10, 25, 50, 100]`, the ratio `residualGap (take k) / pntTailScale p_k` is bounded by an explicit rational constant `C` once `6 / π²` is bracketed by rational bounds. | Prove rational upper/lower brackets for `6 / π²` from `3.1415 < π < 3.1416` (or `pi_gt_d4` / `pi_lt_d4` in Mathlib) and verify positivity of `residualGap` at the 5 milestones. | **Holds** on the 5 finite milestones (turns `ResidualBoundedByPNT` from an uninspected `Prop` into a checked finite-milestone theorem). | `M` |

### Track C — Upstream-solved number theory bridges (Beal, FLT, abc)

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-C1** | **Comparator equivalence for `BealStatement`** | Our `PrimorialRecurrence.BealStatement` is definitionally/logically identical to `OAI.NumberTheory.Beal.conjecture` and equivalent to the `gcd > 1` formulation. | In `WobbleChain.lean`, prove `beal_iff_gcd_gt_one : BealStatement ↔ ∀ a b c x y z, 0 < a → 0 < b → 0 < c → 3 ≤ x → 3 ≤ y → 3 ≤ z → a^x + b^y = c^z → 1 < Nat.gcd (Nat.gcd a b) c`. | **Holds** (matches both `Main.lean` and `GCD.lean` in `openai/math/lean/OAI/NumberTheory/Beal/`). | `E` |
| **E-C2** | **Cubic Fermat (`n = 3`) mod-9 & `ℤ[ω]` norm kernel** | Just as `n = 4` rests on `x² ≠ 2y²` (`two_mul_sq_not_sq`), `n = 3` starts from the mod-9 cubic residue lock (`x³ % 9 ∈ {0, 1, 8}`) and the Eisenstein norm `a² - ab + b² = ‖a + bω‖²`. | In `WobbleChain.lean`, prove `cube_mod_nine (x : ZMod 9) : x^3 = 0 ∨ x^3 = 1 ∨ x^3 = 8`, deduce `fermat_three_three_dvd : a^3 + b^3 = c^3 → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c`, and prove `normSq_add_cubeRootUnity (a b : ℝ) : ‖(a : ℂ) + b * cubeRootUnity‖^2 = a^2 - a * b + b^2`. | **Holds** (gives the exact `n = 3` algebraic companions to `two_mul_sq_not_sq` and `sum_cubes_factor`). | `M` |
| **E-C3** | **Conditional bridge `EffectiveABC → AsymptoticFLT & Beal`** | If `c < rad(abc)^2` holds for coprime `a + b = c` (the `K = 1, ε = 1` effective abc case), then `a^n + b^n = c^n` has no coprime solutions for `n ≥ 6` (and for `n ≥ 4` under `rad(abc)^(4/3)`). | In `WobbleChain.lean`, prove `rad_pow_dvd : radical (a^x * b^y * c^z) ≤ a * b * c` (for nonzero `a, b, c`) and deduce that `c^n ≤ K * (a * b * c)^(1+ε)` forces `c^(n - 3 - 3ε) ≤ K`, bounding both `c` and `n`. | **Holds** (makes the `rad(abc)` → FLT/Beal reduction a checked theorem in our repo). | `M` |
| **E-C4** | **Place-separation no-go: `ABCConjecture` vs `H_bridge`** | Because `radical` is a non-archimedean support functional on `ℕ` while `Wobble` is an archimedean real-part functional on `ℂ`, neither implies the other at the carrier/shadow level. | In `WobbleBridge.lean`, define an abstract `RadicalWobbleModel` pairing a zero set `Z : ℂ → Prop` with a triple radical bound, and prove they vary independently (`∃ M₁ M₂`, one with `Occupies Z ∧ ¬ABCBound`, one with `¬Occupies Z ∧ ABCBound`). | **Holds** (formalizes why the mutual-collapse intuition is a conjecture rather than an algebraic identity). | `E` |
| **E-C5** | **Out-of-tree witness audit of `openai/math` Beal/abc** | The `openai/math` Lean files (`lean/OAI/NumberTheory/Beal/Main.lean`) can be audited by the same 4-point mechanical gate used for `riemann-hypothesis`. | Write a read-only audit script `scripts/check-external-witness.mjs` (or `x-lean` probe) that checks a target repo's toolchain pin, scans its module closure for `sorry` / `axiom` / `native_decide`, and emits a candidate witness receipt only if all 4 checks pass. | **Settles** whether the upstream Beal/abc Lean directories are self-contained proofs or carry upstream `sorry`s in their dependencies. | `H` (out-of-tree only) |

### Track D — 42i geometry: Cayley circle, 360-click lattice, and 4D priority

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-D1** | **Cayley compactification of the zero-wobble tube** | The Möbius map `cayleyHalf s := (s - 1/2 - 1) / (s - 1/2 + 1)` sends the unbounded zero-wobble line `{s | Wobble s = 0}` into the unit circle `‖z‖ = 1` and sends `t → ±∞` to `1`, turning the open line into a closed loop without losing the Klein mirror (`cayleyHalf (tumble s) = (cayleyHalf s)⁻¹`). | In `WobbleBridge.lean`, define `cayleyHalf` and prove `norm_cayleyHalf_eq_one_iff : s ≠ 1/2 - 1 → (‖cayleyHalf s‖ = 1 ↔ Wobble s = 0)` and `cayleyHalf_tumble : cayleyHalf (tumble s) = (cayleyHalf s)⁻¹`. | **Holds** (gives the exact compactified circle where the line's `±∞` ends meet at `1` and the tumble becomes inversion on `S¹`). | `M` |
| **E-D2** | **360-click divisor lattice vs coprime prime permutations** | A click step `k` closes a sub-ring of size `d` in `⟨degreeTurn⟩` iff `d = 360 / gcd(k, 360)`, while every prime `p ≥ 7` is coprime to `360` (`2³ · 3² · 5`) and therefore permutes `ZMod 360` without collapsing any residue class. | In `WobbleBridge.lean`, prove `coprime_360_of_prime_ge_seven {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : Nat.Coprime p 360` and deduce `∀ W : ZMod 360 → ℝ, ∑ z, W ((p : ZMod 360) * z) = ∑ z, W z`. | **Holds** (connects the `360`-click ring directly to the prime-rotation non-interference theorem for all primes `≥ 7`). | `E` |
| **E-D3** | **4D twin-pair priority character** | On the twin-pair hyperplane `{p : ℂ × ℂ | p.1 + p.2 = 1}`, the difference `twinPriority p := p.1.re - p.2.re` equals `2 * Departure p.1`, flips sign under the pair swap `Prod.swap`, and vanishes iff `p.1` sits on the reference line. | In `WobbleBridge.lean`, define `twinPriority` and prove `twinPriority_swap`, `abs_twinPriority_eq_two_wobble`, and `twinPriority_eq_zero_iff_on_line`. | **Holds** (proves that the 4D pair view carries the exact signed priority `2 · Departure` that the 2D orbit quotient discards). | `E` |

### Track E — Complexity seam & Ladner 3-zone skeleton

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-E1** | **Three-zone partition of `NP` (`P`, `NPC`, `NPI`)** | Given `P ⊆ NP` and the completeness closure `∀ l ∈ NPC, l ∈ P → NP ⊆ P`, if `P ≠ NP` then `P` and `NPC` are disjoint (`P ∩ NPC = ∅`) and `NP` partitions into `P ⊔ NPC ⊔ NPI` where `NPI = NP \ (P ∪ NPC)`. | In `WobbleBridge.lean`, prove `disjoint_P_NPC_of_ne : P ≠ NP → Disjoint P NPC` and `np_three_zone_partition` from `collapse_iff_complete_in_P`. | **Holds** (completes the set-theoretic seam skeleton around `collapse_iff_complete_in_P`). | `E` |

### Track F — `x-lean` witnessed recompile wave

| ID | experiment | hypothesis | falsifiable test (Lean / script) | expected outcome | cost |
| --- | --- | --- | --- | --- | --- |
| **E-F1** | **Adopt and reassemble the 4 new 42i modules in `x-lean`** | Because `.lake/build/lib/lean/FortyTwoI/*.olean` are already built and small (`39 MB` total; new modules `5.2 MB`), `lean.adopt` + `lean.reassemble` + `lean.claim` on `127.0.0.1:9092` can register their witnesses and receipt claims in `state/x-lean/ledger.db` without copying Mathlib's `6.2 GB`. | Run a client script against `http://127.0.0.1:9092/mcp` calling `lean.adopt` for `WobbleWavePipeline`, `WobbleChain`, `WobbleBridge`, `LedgerBridge` and their 4 `Check*` modules, then `lean.reassemble` and `lean.claim`. | **Holds** if `lean.adopt` accepts workspace-built oleans with toolchain `v4.36.0`; **Refuses** with `TOOLCHAIN_MISMATCH` if the daemon's default `lean` resolved to `v4.37.0` outside the repo directory (which tests step 3's stop condition!). | `M` |

---

## 4. Presumptions ledger (settle before or during execution)

| ID | presumption | how to settle | current status |
| --- | --- | --- | --- |
| **P1** | Upstream proofs of RH (`riemann-hypothesis`) and Beal/abc (`openai/math`) mean we can mark `riemann-invariance-42i` proved on the 42i ledger. | Read `~/projects/42i/README.md` & `targets/riemann-invariance-42i.json`. | **Refuted.** External proofs are *references*, not ledger versions; a ledger version requires a receipt for the target's exact `formal_sha256` with zero open hypotheses. |
| **P2** | The running `x-lean` daemon (`PID 43435`) is using `v4.36.0` because `lean-42i` pins `v4.36.0`. | Inspect `lean.status` output from the smoke test. | **Refuted & caught.** Because `x-lean` was launched from `packages/x-lean` (which has no `lean-toolchain`), `elan`'s `~/.elan/bin/lean` shim resolved to the global default **`4.37.0` (`8ace68f1`)**, whereas `lean-42i` pins **`4.36.0` (`611c117b`)**. Adopting or compiling `lean-42i` modules requires launching `x-lean` with `--lean ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`! |
| **P3** | `x-lean`'s protocol version is `2024-11-05` as written in `lab-safety/sheets/x-lean.md`. | Inspect `initialize` response from `127.0.0.1:9092/mcp`. | **Refuted.** Live `initialize` returns `protocolVersion: "2025-11-25"`. Recorded as a sheet drift finding. |
| **P4** | `[2, π, 7²e]` vs `[2, π, 7^(2e)]` can be distinguished by strip containment (`normalizedWobble < 1`). | `normalizedWobble_lt_one_of_capacity` in `WobbleWavePipeline.lean`. | **Settled (negative).** Any margin vector with capacity `> 1/2` satisfies strip containment and shares the exact same zero set (`normalizedWobble_eq_zero_iff`). Distinguishing them requires an explicit numerical/PNT residual test (`E-B3`). |
| **P5** | Primes `p ≥ 7` interfere with the `360`-click phase ring. | Factor `360 = 2³ · 3² · 5` and apply `prime_rotation_permutes`. | **Settled (negative).** Only `{2, 3, 5}` divide `360`; every prime `p ≥ 7` is a unit in `ZMod 360` (`E-D2`). |
| **P6** | `ABCConjecture` and `H_bridge` algebraically imply each other in the 42i carrier layer. | Construct independent toy models (`E-C4`). | **Refuted at the carrier layer.** Radical support (`ℕ`) and strip departure (`ℂ`) live at different places (`exp/two-places`). |

---

## 5. Requirements (`bob` / `janitor` shape) and gates

| ID | statement | scope | invariant | verifier | source | permission | gate |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **R1** | Zero-sorry, standard-axiom receipt per module | `FortyTwoI/{WobbleWavePipeline,WobbleChain,WobbleBridge,LedgerBridge}.lean` | `sorry_count = 0`; axioms `⊆ {propext, Classical.choice, Quot.sound}`; 1 receipt theorem per `Check*.lean` file | `lake build && lake env lean FortyTwoI/Check*.lean` | `~/projects/42i/sheets/lean-42i.md` §5, §15 | `standard` | **G1** |
| **R2** | Toolchain pin alignment on `x-lean` | `127.0.0.1:9092/mcp` witness runner | `lean.status` reports `version: "4.36.0"` when witnessing `lean-42i` modules; loopback bind only | `lean.status` + `lsof -nP -iTCP:9092 -sTCP:LISTEN` | `x-lean.md` §1, §4 (`TOOLCHAIN_MISMATCH`) | `standard` | **G2** |
| **R3** | Upstream proofs remain references, never silent axioms | `lean-42i` and `42i` | No `axiom` or `sorry` stands in for upstream RH, Beal, or abc; conditional bridges take explicit theorem hypotheses (`H_bridge`, `BealStatement`, `ABCConjecture`) | `grep -rn "^axiom \|sorry" FortyTwoI/` returns empty | `42i/README.md` (*External proof*, *The rule*) | `standard` | **G3** |
| **R4** | No ledger version published until explicitly requested | `~/projects/42i/versions/` and `receipts/` | Version count stays at `43` (`0.42.0`); no `add-version.mjs` run during prep/experiment waves | `ls ~/projects/42i/versions/*.json \| wc -l` is `42` | Operator instruction | `none` (prohibited in this plan) | **G4** |

---

## 6. `x-lean` bring-up runbook and live status

**Statement.** Start the `x-lean` witness runner on this node, on loopback, with
the pinned `v4.36.0` Lean binary so batches of `lean-42i` recompiles can be
witnessed without `TOOLCHAIN_MISMATCH`.

### Step 0. Pre-flight (`R`) — **DONE (51/51 OK)**

```sh
cd ~/projects/personal/lemon-x-files/packages/x-lean
python3 tests/test_server.py
```

### Step 1. Roots (`W`) — **DONE**

```sh
mkdir -p ~/projects/personal/lemon-x-files/state/x-lean/{work,store,artifacts}
```

### Step 2. Launch with explicit `v4.36.0` toolchain (`X`) — **DONE (P2 resolved)**

The initial launch used `--lean "$HOME/.elan/bin/lean"`, which resolved to
`4.37.0` (`P2`). The daemon was restarted on 2026-12-17 with the explicit
`v4.36.0` binary (`lean.status`: `version 4.36.0`, `commit 611c117b`,
`arm64-apple-darwin24.6.0`, loopback `127.0.0.1:9092`).

```sh
kill 43435 2>/dev/null || true
cd ~/projects/personal/lemon-x-files/packages/x-lean
python3 server.py \
  --listen 127.0.0.1:9092 \
  --node macos \
  --work      ~/projects/personal/lemon-x-files/state/x-lean/work \
  --store     ~/projects/personal/lemon-x-files/state/x-lean/store \
  --artifacts ~/projects/personal/lemon-x-files/state/x-lean/artifacts \
  --ledger    ~/projects/personal/lemon-x-files/state/x-lean/ledger.db \
  --lean      "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" \
  --max-parallel 8
```

### Step 3. Verify (`R`)

Confirm `lsof -nP -iTCP:9092 -sTCP:LISTEN` is `127.0.0.1:9092` and `lean.status`
reports `version: "4.36.0"`, `commit: "611c117b..."`.

### Step 4. Smoke witness (`X`/`W`) — **DONE on 4.37.0; re-run on 4.36.0 after Step 2**

Compile `Smoke` (`def smoke : Nat := 42`), verify `errors: 0, sorries: 0`, and
run `lean.reassemble`.

### Step 5. Execute the experiment waves (`E-B1` → `E-A1..A3` → `E-D1..D3` → `E-C1..C4` → `E-E1` → `E-F1`)

Recommended execution order (cheapest, highest-yield local closures first):

1. **Wave 1 (Primorial & Euler closure):** `E-B1` (`invZeta2Product_tendsto` list-to-finset link), `E-B2` (Robin `5040` interior witnesses), `E-B3` (rational milestone brackets).
2. **Wave 2 (Bridge facets & resonance):** `E-A1` (Li unit-circle facet in `HBridgeRequirements`), `E-A2` (two-way von Koch resonance `iff`), `E-A3` (Hardy phase vs zero-count separation).
3. **Wave 3 (42i geometry & clicks):** `E-D1` (Cayley circle compactification of the zero-wobble tube), `E-D2` (`360`-click divisor lattice & `p ≥ 7` coprime invariance), `E-D3` (4D twin-pair priority character).
4. **Wave 4 (Beal / FLT / abc bridges & separation):** `E-C1` (`beal_iff_gcd_gt_one`), `E-C2` (`n = 3` mod-9 & `ℤ[ω]` norm kernel), `E-C3` (`EffectiveABC → AsymptoticFLT`), `E-C4` (`ABCConjecture` vs `H_bridge` place-separation no-go), `E-E1` (Ladner 3-zone seam partition).
5. **Wave 5 (`x-lean` adoption & DAG witness):** `E-F1` (restart `x-lean` on `v4.36.0`, adopt and reassemble the updated `FortyTwoI` oleans and `Check*` receipts into `state/x-lean/ledger.db`).

### Step 6. Teardown (`W`)

Stop the `x-lean` listener when the wave finishes. `work` and `store` are
disposable scratch; `artifacts` and `ledger.db` remain as the durable local
record.

---

## 7. Next step (exactly one after the threshold)

**None in-tree.** All fifteen in-tree experiments
(`E-B1–B3`, `E-A1–A3`, `E-D1–D3`, `E-C1–C4`, `E-E1`, `E-F1`) are implemented and
verified: the three Check receipts print `[propext, Classical.choice,
Quot.sound]`, and `E-F1` adopted, reassembled and claimed the four receipt
theorems on the `x-lean` daemon running the pinned `v4.36.0` toolchain.

Latest re-witness after the explicit-formula and half-turn-alignment commits
(`9ed79ac`):

- `CheckWobbleWavePipeline.wave_pipeline_receipt` -> `lean-claim:49ddcbd4f7d3e83b`
- `CheckWobbleChain.wobble_chain_receipt` -> `lean-claim:a42a67d6767ccc7b`
- `CheckWobbleBridge.bridge_receipt` -> `lean-claim:46f534d6d6d570dc`
- `CheckLedgerBridge.ledger_bridge_receipt` -> `lean-claim:f8691d9e14f298da`

All four are `full: true` (`sorries: 0`, axioms
`[propext, Classical.choice, Quot.sound]`). Earlier claims
(`6f21e6f8af03d65f`, `51f82205700771dd`, `054de350ad6063bc`) are superseded
by this re-adoption; the ledger-bridge claim is unchanged.

**Stale after the 2026-12-23 commits.** `9e758a0` (monotonicity bridge) and
`62ca3b6` (Li pair summability) changed `CheckWobbleWavePipeline.lean` and
`CheckWobbleBridge.lean`, and the follow-up organisation put every receipt in
its module namespace (`FortyTwoI.CheckX.<name>_receipt`) and added the
`FortyTwoI/Analytic/*` skeleton modules. Every claim hash above is therefore
stale: the receipt declarations were renamed, and a rename changes the
declaration hash even where the proof is unchanged. Re-run E-F1 (`lean.adopt` /
`lean.reassemble` / `lean.claim`) on the daemon to refresh them. The local
builds and `#print axioms` receipts are current (`[propext, Classical.choice,
Quot.sound]`).

`E-C5` (out-of-tree witness audit of `openai/math` Beal/abc) ran in CI
(`e-c5-witness-audit`, run `50141908997`, 27m34s): `openai/math @ d8a83e95`,
`leanprover/lean4:v4.34.1`, build exit `0`, scan `sorry 0 / axiom 0 /
native_decide 0` for `OAI/NumberTheory/{Beal,ABC}`; the candidate receipt is the
`e-c5-witness-receipt` artifact. Exact statement matching against our statements
is the comparator step. The upstream commit, key file hashes, toolchain, and
audit record are locked in `references.lock.json`; the comparator remains
pending, so the lock does not discharge a ledger target.

*After the programme:* `residualBoundedByPNT_first100Primes` proves
`ResidualBoundedByPNT first100Primes` for **all** `k ∈ [5, 99]` with `C = 64`
(`WobbleChain.lean`; the 5-milestone audit keeps `C = 3` at its five points),
and the Li kernel (`liTerm`, `liTerm_re_nonneg`, `liSum_re_nonneg`) is checked in
`WobbleBridge.lean`. The remaining analytic tasks are the ones the routes stall
on: the ψ explicit formula from the zeros, a zero-counting measure to state Li's
λ_n, `Robin ↔ RH` both ways, and discharging `PrimeSideVonKochBound` /
`OffLineResonanceSpike` (the latter's contrapositive is proved).

*The daemon (PID 69678) was left running on loopback; Step 6 teardown is a
single `kill` when the operator wants the listener gone.*

