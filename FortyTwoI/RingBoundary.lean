import FortyTwoI.Analytic.LiTail
import FortyTwoI.Analytic.LiConverse
import FortyTwoI.Analytic.EulerTwo
import FortyTwoI.QuarterTurn
import FortyTwoI.Analytic
import FortyTwoI.CarrierBridge
import FortyTwoI.Quadrature
import FortyTwoI.WobbleWavePipeline
import FortyTwoI.ThetaBridge
import FortyTwoI.ParabolicVertex

/-!
# Ring-ordered boundary nodes for 42i's verification rule

42i's `llms.txt` rule: a verified version needs a pinned build with `sorry_count = 0`,
standard axioms only, and named hypotheses are not proofs of the target. This file keeps
every added node isolated and ordered from the self-contained bottom rings outward to
the unproved boundary:

- **Ring 0/1** (`exp/phasor-action`, Passes 84–85): `trivialZeroMap s = 1 + 1/s`
  (`trivialZeroMap 0 = 1/2` at `s = -2`, image `[1/2, 1)`, `s = -1 ↦ 0`) and the
  derivative checks `r' = -1`, `w' = 2(x − 1/2)`, `f' = -1/s² < 0` for `s ≤ -2`.
  Zero dependence on `H_pos_sign` or `liCoeffPair`; kept in the base layer there.
- **Ring 2 → Ring 3**: `ForcingProfile` / `primeStepPhase` with all three parts explicit
  (`sorted_desc + all_prime`, the `fold_gate` `a² ≠ 1` breaks the strip,
  `pi_e_unique` / `e^π` lattice uniqueness, `sq_class_sep` by `p`-adic valuation),
  a concrete `π^e`-based `stepAngle`, the finite `[7, 5, 3, 2]` test, and the unproved
  prime-to-Li arrow named explicitly as
  `hBridge : hRevChain → ∀ n, 0 ≤ (liCoeffPair n).re`.
- **Ring 3**: the `‖z‖ ≠ 1` Li branch at `2^63`, `2^65`, with `2^64 = (2^32)²`
  documented as the trivial square-class drop rather than a sign change; separated
  from `H_pos_sign` and from the `π^e` / `e^π` lattices.
- **Ring 4**: exact Lean definitions of `H_pos_sign`, `calibration`, `cancellation`
  (`H_cal`), `phase closure`, and the `(x, 2x]` oscillation bound as its own named
  conditional node on the von Koch route. `∀ n, 0 ≤ (liCoeffPair n).re` stays the
  single unproved premise feeding `li_converse_full`; the Dirichlet angle gap is
  already proved and is not rebuilt here.

**`riemann_invariance_42i` remains `(unproved)`**: no Ring 4 hypothesis is discharged
unconditionally under the standard axioms. No `sorry`, no new axiom.
-/

namespace FortyTwoI.RingBoundary

open FortyTwoI.Analytic.LiConverse

/-! ## Ring 2 → Ring 3 — conditional reverse-prime forcing node -/

/-- Strictly descending order of a step list. -/
def SortedDesc (L : List ℕ) : Prop := L.Pairwise (· > ·)

/-- Every entry of a step list is prime. -/
def AllPrime (L : List ℕ) : Prop := ∀ p ∈ L, p.Prime

/-- Descending prime steps for finite-case checks. -/
def primeStepList : List ℕ := [7, 5, 3, 2]

theorem primeStepList_sorted_desc_all_prime : SortedDesc primeStepList ∧ AllPrime primeStepList := by
  unfold SortedDesc AllPrime
  constructor <;> decide

/-- **Fold gate**: a holomorphic affine map `s ↦ a·s + b` preserves the strip. -/
def foldGate (a b : ℂ) : Prop :=
  ∀ s : ℂ, FortyTwoI.QuarterTurn.inStrip s → FortyTwoI.QuarterTurn.inStrip (FortyTwoI.QuarterTurn.affine a b s)

/-- Two nonzero rationals are in the same square class iff their ratio is a square. -/
def SameSqClass (q r : ℚ) : Prop := ∃ c : ℚ, c ≠ 0 ∧ r = c ^ 2 * q

/-- **`sq_class_sep` (p-adic valuation)**: differing `padicValNat p` parity separates
square classes, since the `padicValRat` of a rational square is even. -/
theorem sq_class_sep {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (_hb : b ≠ 0)
    (hpar : padicValNat p a % 2 ≠ padicValNat p b % 2) :
    ¬ SameSqClass (a : ℚ) (b : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro ⟨c, hc, hcb⟩
  have hval := congrArg (padicValRat p) hcb
  rw [padicValRat.mul (pow_ne_zero 2 hc) (by exact_mod_cast ha), padicValRat.pow] at hval
  rw [padicValRat.of_nat, padicValRat.of_nat, ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hval
  have hmod : (padicValNat p b : ℤ) % 2 = (padicValNat p a : ℤ) % 2 := by omega
  have hcastb : (padicValNat p b : ℤ) % 2 = (padicValNat p b % 2 : ℕ) := by omega
  have hcasta : (padicValNat p a : ℤ) % 2 = (padicValNat p a % 2 : ℕ) := by omega
  omega

/-- Part 1 of the forcing profile: descending order and primality of the steps. -/
def ForcingPart1 (L : List ℕ) : Prop := SortedDesc L ∧ AllPrime L

/-- The fold-gate part: `a² ≠ 1` breaks the strip for a finite-order affine map. -/
def FoldGatePart : Prop :=
  ∀ a b : ℂ, (∃ n : ℕ, 0 < n ∧ a ^ n = 1) → a ^ 2 ≠ 1 → ¬ foldGate a b

/-- `π^e` square-class lattice uniqueness (the statement of
`at_most_one_prime_pi_pow_e_square_class`). -/
def PiESquareUnique : Prop :=
  ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
    (∃ q₁ : ℚ, (p₁ : ℝ) = Real.pi ^ Real.exp 1 * (q₁ : ℝ) ^ 2) →
    (∃ q₂ : ℚ, (p₂ : ℝ) = Real.pi ^ Real.exp 1 * (q₂ : ℝ) ^ 2) → p₁ = p₂

/-- `π^e` phase-lattice uniqueness (the statement of
`at_most_one_prime_pi_pow_e_phase_shift`). -/
def PiEPhaseUnique : Prop :=
  ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
    (∃ n₁ : ℤ, (p₁ : ℝ) = Real.pi ^ Real.exp 1 + (n₁ : ℝ) * Real.pi) →
    (∃ n₂ : ℤ, (p₂ : ℝ) = Real.pi ^ Real.exp 1 + (n₂ : ℝ) * Real.pi) → p₁ = p₂

/-- `e^π` square-class lattice uniqueness. -/
def ExpPiSquareUnique : Prop :=
  ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
    (∃ q₁ : ℚ, (p₁ : ℝ) = Real.exp Real.pi * (q₁ : ℝ) ^ 2) →
    (∃ q₂ : ℚ, (p₂ : ℝ) = Real.exp Real.pi * (q₂ : ℝ) ^ 2) → p₁ = p₂

/-- `e^π` phase-lattice uniqueness. -/
def ExpPiPhaseUnique : Prop :=
  ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
    (∃ n₁ : ℤ, (p₁ : ℝ) = Real.exp Real.pi + (n₁ : ℝ) * Real.pi) →
    (∃ n₂ : ℤ, (p₂ : ℝ) = Real.exp Real.pi + (n₂ : ℝ) * Real.pi) → p₁ = p₂

/-- Part 2 of the forcing profile: the `fold_gate` (`a² ≠ 1` breaks the strip) and the
`pi_e_unique` / `e^π` lattice uniqueness, all witnessed by proved theorems. -/
def ForcingPart2 : Prop :=
  FoldGatePart ∧ PiESquareUnique ∧ PiEPhaseUnique ∧ ExpPiSquareUnique ∧
    ExpPiPhaseUnique ∧ 22 < Real.pi ^ Real.exp 1 ∧ Real.pi ^ Real.exp 1 < 23 ∧
    23 < Real.exp Real.pi ∧ Real.exp Real.pi < 24

/-- Part 3 of the forcing profile: `sq_class_sep` by `p`-adic valuation parity. -/
def ForcingPart3 : Prop :=
  ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
    padicValNat p p % 2 ≠ padicValNat p q % 2 → ¬ SameSqClass (p : ℚ) (q : ℚ)

/-- **`ForcingProfile`** on a list of prime steps, keeping all three parts explicit. -/
def ForcingProfile (L : List ℕ) : Prop := ForcingPart1 L ∧ ForcingPart2 ∧ ForcingPart3

theorem padicValNat_self_odd {p : ℕ} (hp : p.Prime) : padicValNat p p % 2 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpp : padicValNat p p = 1 := by
    rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  rw [hpp]

theorem padicValNat_prime_other_even {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    padicValNat p q = 0 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (fun hdvd =>
    hpq ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm)))

/-- The concrete forcing profile on `[7, 5, 3, 2]`. -/
theorem forcingProfile_primeSteps : ForcingProfile primeStepList := by
  refine ⟨primeStepList_sorted_desc_all_prime, ?_, ?_⟩
  · refine ⟨?_, at_most_one_prime_pi_pow_e_square_class,
      at_most_one_prime_pi_pow_e_phase_shift, at_most_one_prime_exp_pi_square_class,
      at_most_one_prime_exp_pi_phase_shift, pi_rpow_exp_bounds.1, pi_rpow_exp_bounds.2,
      exp_pi_bounds.1, exp_pi_bounds.2⟩
    intro a b hn h2
    rcases hn with ⟨n, hnpos, hnpow⟩
    exact FortyTwoI.Analytic.EulerTwo.no_fold_gt_two_preserves_strip hnpos hnpow h2
  · intro p q hp hq hpq hpar
    exact sq_class_sep hp (hp.ne_zero) (hq.ne_zero) hpar

/-- The unit phasor of a prime step `p` at height `t`: `p^(-it) = exp(-i t log p)`. -/
noncomputable def primeStepPhase (p : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-((t * Real.log p : ℝ) : ℂ) * Complex.I)

theorem primeStepPhase_norm (p : ℕ) (t : ℝ) : ‖primeStepPhase p t‖ = 1 := by
  unfold primeStepPhase
  simpa using Complex.norm_exp_ofReal_mul_I (-(t * Real.log p))

/-- The phase lattice of a prime step: `primeStepPhase p t = 1 ↔ t log p ∈ 2πℤ`. -/
theorem primeStepPhase_eq_one_iff (p : ℕ) (t : ℝ) :
    primeStepPhase p t = 1 ↔ ∃ k : ℤ, t * Real.log p = k * (2 * Real.pi) := by
  unfold primeStepPhase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := congrArg Complex.im hk
    have hlhs : (-↑(t * Real.log (p : ℝ)) * Complex.I).im = -(t * Real.log (p : ℝ)) := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.ofReal_re]
    have hrhs : (↑k * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    rw [hlhs, hrhs] at h
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    push_cast
    ring

/-- A concrete `π^e`-based step angle for finite-case checks. -/
noncomputable def stepAngle : ℝ := Real.pi ^ Real.exp 1

/-- The unproved reverse-prime forcing chain at a concrete angle: the explicit profile,
positivity of the step angle, and the `[2]` square-class representatives `2^63`, `2^65`
separated from the trivial class by `p`-adic valuation. -/
def hRevChain (L : List ℕ) (θ : ℝ) : Prop :=
  ForcingProfile L ∧ 0 < θ ∧
    SameSqClass ((2 ^ 63 : ℕ) : ℚ) ((2 ^ 65 : ℕ) : ℚ) ∧
    ¬ SameSqClass (1 : ℚ) ((2 ^ 63 : ℕ) : ℚ)

/-- Finite-case test on `[7, 5, 3, 2]` at `stepAngle = π^e`, before any analytic proof:
`22 < stepAngle < 23`, all three profile parts hold, and `2^63`, `2^65` share the `[2]`
square class while `1` does not. -/
theorem stepAngle_finite_test : hRevChain primeStepList stepAngle := by
  refine ⟨forcingProfile_primeSteps,
    lt_trans (by norm_num : (0 : ℝ) < 22) pi_rpow_exp_bounds.1, ?_, ?_⟩
  · refine ⟨(2 : ℚ), by norm_num, ?_⟩
    norm_cast
  · have h1 : padicValNat 2 1 % 2 = 0 := by
      simp [Nat.padicValNat_def]
    have h63 : padicValNat 2 (2 ^ 63) % 2 = 1 := by
      rw [Nat.padicValNat_def, multiplicity_base_pow (by norm_num : 1 < 2)]
    have hpar : padicValNat 2 1 % 2 ≠ padicValNat 2 (2 ^ 63) % 2 := by
      rw [h1, h63]
      norm_num
    exact sq_class_sep (by norm_num : Nat.Prime 2) (by norm_num) (by norm_num) hpar

/-- **Conditional reverse-prime forcing node.** The unproved prime-to-Li arrow is named
explicitly in the signature and feeds the single unproved premise of Li's converse for
the xi zero set (`li_converse_full`). It asserts neither `hBridge` nor RH. -/
theorem reversePrimeLi_conditional
    (hBridge : hRevChain primeStepList stepAngle →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re)
    (hchain : hRevChain primeStepList stepAngle)
    (p : FortyTwoI.Analytic.LiTail.zeroIdx) :
    FortyTwoI.Analytic.Wobble (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 :=
  FortyTwoI.Analytic.LiTail.li_converse_full (hBridge hchain) p

/-! ## Ring 3 — the `‖z‖ ≠ 1` Li branch, separated from `H_pos_sign` and the π/e lattices -/

/-- **`2^64 = (2^32)²` is the trivial square-class drop**, not a sign change: it lies in
the trivial class of `ℚ*/(ℚ*)²` and is ignored when passing from `{2^63, 2^64, 2^65}`
to the two `[2]` representatives `2^63`, `2^65`. This branch uses neither
`H_pos_sign` nor the `π^e` / `e^π` lattices. -/
theorem two_pow_64_trivial_square_class_drop :
    (2 : ℕ) ^ 64 = ((2 : ℕ) ^ 32) ^ 2 ∧ IsSquare ((2 : ℚ) ^ 64) := by
  constructor
  · norm_num [pow_mul]
  · exact two_pow_64_is_rat_sq

/-- The `‖z‖ ≠ 1` Li branch at the `[2]` square-class representatives `2^63`, `2^65`
(existing proved result, kept separate from `H_pos_sign` and the `π/e` lattices). -/
theorem li_square_class_branch_separated {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    (harg : ∃ k : ℤ, Complex.arg z = (k : ℝ) * Real.pi) :
    (liPair z (2 ^ 63)).re < 0 ∧ (liPair z (2 ^ 65)).re < 0 :=
  liPair_re_neg_at_two_pow_63_65_of_arg_mod_pi_zero hz0 hz1 harg

/-! ## Ring 4 — open analytic hypotheses, isolated and unproved -/

/-! **Theta route, exact definitions (all open).** -/
namespace ThetaRoute

/-- The one-sided sign hypothesis `H_pos_sign : ∀ s, NontrivialZero s → 1/2 ≤ s.re`. -/
def hPosSign : Prop := FortyTwoI.Analytic.H_pos_sign

/-- Calibration of a folded carrier: signed departure equals the charge discrepancy. -/
def calibration (c : FortyTwoI.CarrierBridge.FoldedCarrier) : Prop :=
  ∀ s : ℂ, FortyTwoI.Plane.signedDeparture s = c.charge s - c.dualCharge s

/-- Cancellation (`H_cal` together with the parabolic carrier's calibration and
cancellation fields). -/
def cancellation (c : FortyTwoI.ParabolicVertex.ParabolicCarrier) : Prop :=
  c.calibrated ∧ c.cancellationHolds ∧ FortyTwoI.Analytic.H_cal

/-- Phase closure: `(phase proactive + phase reactive = 0) → s.re = 1/2`. -/
def phaseClosure (s : ℂ) : Prop :=
  FortyTwoI.Quadrature.tickPhaseFactor .proactive +
      FortyTwoI.Quadrature.tickPhaseFactor .reactive = 0 → s.re = 1 / 2

end ThetaRoute

/-- **Real-space route, named conditional node**: the `(x, 2x]` oscillation bound on
the von Koch bound route, kept next to `normalizedWobble` and the Robin boundary.
It is a weakening of the global prime-side von Koch bound, not a discharge of it. -/
def vonKochOscillationOnDyadic
    (M : FortyTwoI.WobbleWavePipeline.PrimeResonanceModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ y ∈ Set.Ioc x (2 * x),
    |M.psiError y| ≤ C * Real.sqrt y * (Real.log y) ^ 2

/-- The global prime-side von Koch bound implies its `(x, 2x]` oscillation node. -/
theorem vonKochOscillationOnDyadic_of_global
    {M : FortyTwoI.WobbleWavePipeline.PrimeResonanceModel}
    (h : FortyTwoI.WobbleWavePipeline.PrimeSideVonKochBound M) :
    vonKochOscillationOnDyadic M := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun x hx y hy => hbound y (le_trans hx hy.1.le)⟩

/-- **Ring 4 search-space reduction for Robin's `7! = 5040` criterion (conditional).**
If the asymptotic von Koch route supplies a cutoff `N₀` above which
`σ(n) < e^γ n log log n` holds, then checking the finite window `5040 < n ≤ N₀`
discharges `RobinSplitCriterion`. Neither `N₀` nor either bound is asserted here:
all Ring 4 hypotheses remain open, so no unconditional bound on the search space
is obtained. -/
theorem robin_search_space_reduction (eulerGamma : ℝ) (N₀ : ℕ)
    (htail : ∀ n : ℕ, N₀ < n →
      (FortyTwoI.WobbleWavePipeline.sigma n : ℝ) <
        FortyTwoI.WobbleWavePipeline.robinCeiling eulerGamma n)
    (hfin : ∀ n : ℕ, Nat.factorial 7 < n → n ≤ N₀ →
      (FortyTwoI.WobbleWavePipeline.sigma n : ℝ) <
        FortyTwoI.WobbleWavePipeline.robinCeiling eulerGamma n) :
    FortyTwoI.WobbleWavePipeline.RobinSplitCriterion eulerGamma := by
  intro n hn
  by_cases hle : n ≤ N₀
  · exact hfin n hn hle
  · exact htail n (lt_of_not_ge hle)

/-- **Pitting the von Koch bound `|ψ(x) − x| ≪ √x log²x` against both Ring 4 bounds.**
The global upper bound `PrimeSideVonKochBound` (a) kills any off-line resonance lower
bound `c·x^(1/2+δ) ≤ |ψ(x) − x|` (`resonance_contradicts_vonKoch`), and (b) once an
explicit cutoff `N₀` is supplied for its Robin tail, reduces `RobinSplitCriterion` to
the finite window `5040 < n ≤ N₀` (`robin_search_space_reduction`). The classical
Robin/Schoenfeld step from `PrimeSideVonKochBound` to `htail` is **not** asserted here. -/
theorem vonKoch_pitted_against_robin (eulerGamma : ℝ) (N₀ : ℕ)
    (M : FortyTwoI.WobbleWavePipeline.PrimeResonanceModel)
    (hkoch : FortyTwoI.WobbleWavePipeline.PrimeSideVonKochBound M)
    (htail : ∀ n : ℕ, N₀ < n →
      (FortyTwoI.WobbleWavePipeline.sigma n : ℝ) <
        FortyTwoI.WobbleWavePipeline.robinCeiling eulerGamma n)
    (hfin : ∀ n : ℕ, Nat.factorial 7 < n → n ≤ N₀ →
      (FortyTwoI.WobbleWavePipeline.sigma n : ℝ) <
        FortyTwoI.WobbleWavePipeline.robinCeiling eulerGamma n) :
    FortyTwoI.WobbleWavePipeline.RobinSplitCriterion eulerGamma ∧
      ¬ FortyTwoI.WobbleWavePipeline.OffLineResonanceSpike M :=
  ⟨robin_search_space_reduction eulerGamma N₀ htail hfin,
    fun hs => FortyTwoI.WobbleWavePipeline.resonance_contradicts_vonKoch M hs hkoch⟩

/-- Li route: `∀ n, 0 ≤ (liCoeffPair n).re` remains the single unproved premise feeding
`li_converse_full` (see `reversePrimeLi_conditional`); the multidimensional Dirichlet
angle gap is already proved and is not rebuilt here. -/
theorem li_route_single_premise
    (hpos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re)
    (p : FortyTwoI.Analytic.LiTail.zeroIdx) :
    FortyTwoI.Analytic.Wobble (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 :=
  FortyTwoI.Analytic.LiTail.li_converse_full hpos p

end FortyTwoI.RingBoundary
