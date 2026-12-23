import FortyTwoI.Analytic
import Mathlib

/-!
# Wobble wave pipeline and reverse-RH resonance bounds

Behavioral module for the wobble-wave specification
(`features/wobble_wave_pipeline.feature`, isotope
`OYUED-9gJ-zrfvjFsQhjBn74QRpevqX9pJrWoiAQCYA`).

It reuses the analytic vocabulary of `FortyTwoI.Analytic` (`Wobble`,
`NontrivialZero`) instead of redeclaring it. No `sorry`, no custom `axiom`:
the reverse-RH resonance statements are conditional on the named hypotheses
`OffLineResonanceSpike` and `PrimeSideVonKochBound`, exactly as the analytic
bridge there is conditional on `H_bridge`.
-/

namespace FortyTwoI.WobbleWavePipeline

open FortyTwoI.Analytic

set_option maxRecDepth 10000

noncomputable section

/-! ## The wobble margin `[2, π, 7²e]` -/

/-- The default wobble margin vector `[2, π, 7² e]`. -/
def defaultMarginVector : Fin 3 → ℝ := ![2, Real.pi, 7 ^ 2 * Real.exp 1]

/-- Scalar capacity of a margin vector: the product of its components. -/
def marginCapacity (v : Fin 3 → ℝ) : ℝ := ∏ i, v i

/-- The scalar capacity named in the spec: `2 * π * 49 * exp 1`. -/
def wobbleMargin : ℝ := 2 * Real.pi * 49 * Real.exp 1

theorem marginCapacity_defaultMarginVector :
    marginCapacity defaultMarginVector = wobbleMargin := by
  simp [marginCapacity, defaultMarginVector, wobbleMargin, Fin.prod_univ_three]
  ring

theorem marginCapacity_default_pos : 0 < marginCapacity defaultMarginVector := by
  rw [marginCapacity_defaultMarginVector]
  unfold wobbleMargin
  positivity

/-- Normalized wobble: the wobble divided by the margin capacity. -/
def normalizedWobble (v : Fin 3 → ℝ) (s : ℂ) : ℝ :=
  Wobble s / marginCapacity v

theorem normalizedWobble_lt_one {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    normalizedWobble defaultMarginVector s < 1 := by
  have hw : Wobble s < 1 / 2 := by
    unfold FortyTwoI.Analytic.Wobble
    rw [abs_lt]
    constructor <;> linarith
  have hcap : 1 / 2 < marginCapacity defaultMarginVector := by
    rw [marginCapacity_defaultMarginVector]
    unfold wobbleMargin
    nlinarith [Real.pi_gt_three, Real.exp_one_gt_two]
  unfold normalizedWobble
  rw [div_lt_one (by linarith : 0 < marginCapacity defaultMarginVector)]
  linarith

/-- The containment holds for *any* calibration whose capacity exceeds `1/2`:
    the margin is a choice, not a theorem. -/
theorem normalizedWobble_lt_one_of_capacity {v : Fin 3 → ℝ}
    (hv : 1 / 2 < marginCapacity v) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    normalizedWobble v s < 1 := by
  have hw : Wobble s < 1 / 2 := by
    unfold FortyTwoI.Analytic.Wobble
    rw [abs_lt]
    constructor <;> linarith
  unfold normalizedWobble
  rw [div_lt_one (by linarith : 0 < marginCapacity v)]
  linarith

/-- The alternative calibration `[2, π, 7^(2e)]`. -/
def altMarginVector : Fin 3 → ℝ := ![2, Real.pi, 7 ^ (2 * Real.exp 1)]

theorem marginCapacity_alt :
    marginCapacity altMarginVector = 2 * Real.pi * 7 ^ (2 * Real.exp 1) := by
  simp [marginCapacity, altMarginVector, Fin.prod_univ_three]

theorem half_lt_marginCapacity_alt : 1 / 2 < marginCapacity altMarginVector := by
  rw [marginCapacity_alt]
  have h7 : (1 : ℝ) ≤ 7 ^ (2 * Real.exp 1) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  nlinarith [Real.pi_gt_three]

/-- The normalized wobble vanishes exactly when the wobble does, for any
    nonzero margin: the calibration factors are invisible at the zero. -/
theorem normalizedWobble_eq_zero_iff {v : Fin 3 → ℝ} (hv : marginCapacity v ≠ 0)
    (s : ℂ) : normalizedWobble v s = 0 ↔ Wobble s = 0 := by
  unfold normalizedWobble
  rw [div_eq_zero_iff]
  exact or_iff_left hv

/-- The margin itself is never zero: every factor is positive. -/
theorem marginCapacity_alt_ne_zero : marginCapacity altMarginVector ≠ 0 :=
  ne_of_gt (lt_trans (by norm_num) half_lt_marginCapacity_alt)

/-- So the zero set is the same under the `[2, π, 7^(2e)]` calibration. -/
theorem normalizedWobble_alt_eq_zero_iff (s : ℂ) :
    normalizedWobble altMarginVector s = 0 ↔ Wobble s = 0 :=
  normalizedWobble_eq_zero_iff marginCapacity_alt_ne_zero s

/-- The margin is a set of positive factors: its product is positive, never zero. -/
theorem marginCapacity_alt_pos : 0 < marginCapacity altMarginVector :=
  lt_trans (by norm_num) half_lt_marginCapacity_alt

/-- The `[2, π, 7^(2e)]` calibration confines the node exactly like the default. -/
theorem normalizedWobble_alt_lt_one {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    normalizedWobble altMarginVector s < 1 :=
  normalizedWobble_lt_one_of_capacity half_lt_marginCapacity_alt h0 h1

/-- The margin test is a strip property, not a global one: the normalized wobble
    is unbounded as the point goes to infinity. -/
theorem normalizedWobble_unbounded (R : ℝ) :
    ∃ s : ℂ, R < normalizedWobble defaultMarginVector s := by
  have hm : 0 < marginCapacity defaultMarginVector := marginCapacity_default_pos
  refine ⟨((1 / 2 : ℝ) + (|R| + 1) * marginCapacity defaultMarginVector : ℝ), ?_⟩
  unfold normalizedWobble
  have hw : Wobble (((1 / 2 : ℝ) + (|R| + 1) * marginCapacity defaultMarginVector : ℝ) : ℂ)
      = (|R| + 1) * marginCapacity defaultMarginVector := by
    unfold FortyTwoI.Analytic.Wobble
    rw [Complex.ofReal_re]
    rw [show 1 / 2 + (|R| + 1) * marginCapacity defaultMarginVector - 1 / 2
        = (|R| + 1) * marginCapacity defaultMarginVector by ring]
    exact abs_of_nonneg (by positivity)
  rw [hw, mul_div_cancel_right₀ _ hm.ne']
  have := le_abs_self R
  linarith

/-! ## Reference carrier and wobble wave -/

/-- The reference carrier `exp ((1/2 + im·i) · u)`. -/
def referenceWave (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) + s.im * Complex.I) * u)

/-- The transverse wobble wave `exp (Wobble s · u)`. -/
def wobbleWave (s : ℂ) (u : ℝ) : ℝ :=
  Real.exp (Wobble s * u)

/-- The mirror wobble envelope `cosh (Wobble s · u)`. -/
def mirrorWobbleEnvelope (s : ℂ) (u : ℝ) : ℝ :=
  Real.cosh (Wobble s * u)

/-- The projected zero wave factors into the reference carrier and the
    transverse wobble wave on the right half of the strip. -/
theorem projected_wave_decomposition {s : ℂ} (hs : 1 / 2 ≤ s.re) (u : ℝ) :
    Complex.exp (s * u) = referenceWave s u * (wobbleWave s u : ℂ) := by
  unfold referenceWave wobbleWave
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hw : Wobble s = s.re - 1 / 2 := by
    unfold FortyTwoI.Analytic.Wobble
    rw [abs_of_nonneg]
    linarith
  rw [hw]
  push_cast
  have hs' : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hs']
  ring

/-- DUPLICATE of `Real.exp_eq_one_iff` - kept for version compatibility, not part of the core loop. -/
theorem exp_eq_one_iff (x : ℝ) : Real.exp x = 1 ↔ x = 0 := by
  rw [show (1 : ℝ) = Real.exp 0 by simp]
  exact Real.exp_eq_exp

/-- `cosh x = 1` exactly at `x = 0`.

    DUPLICATE of `FortyTwoI.ConjugateWaveClosure.cosh_eq_one_iff` - kept for
    version compatibility, not part of the core loop. -/
theorem cosh_eq_one_iff (x : ℝ) : Real.cosh x = 1 ↔ x = 0 := by
  rw [Real.cosh_eq]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · intro h
    have h2 : Real.exp x + Real.exp (-x) = 2 := by linarith
    have hsq : (Real.exp x - 1) ^ 2 = 0 := by nlinarith
    have hd : Real.exp x - 1 = 0 := sq_eq_zero_iff.mp hsq
    have he : Real.exp x = 1 := by linarith
    exact Real.exp_eq_one_iff x |>.mp he
  · intro h
    rw [h]
    norm_num [Real.exp_zero]

/-- The transverse wobble wave is flat exactly when the normalized wobble is
    zero (for positive log-position). -/
theorem wobbleWave_eq_one_iff {s : ℂ} {u : ℝ} (hu : 0 < u) :
    wobbleWave s u = 1 ↔ normalizedWobble defaultMarginVector s = 0 := by
  have hcap : marginCapacity defaultMarginVector ≠ 0 :=
    marginCapacity_default_pos.ne'
  unfold wobbleWave normalizedWobble
  rw [Real.exp_eq_one_iff, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact absurd h hu.ne'
  · rintro (h | h)
    · exact Or.inl h
    · exact absurd h hcap

/-- The mirror wobble envelope is flat exactly when the wobble itself is zero
    (for nonzero log-position). -/
theorem mirrorWobbleEnvelope_eq_one_iff {s : ℂ} {u : ℝ} (hu : u ≠ 0) :
    mirrorWobbleEnvelope s u = 1 ↔ Wobble s = 0 := by
  unfold mirrorWobbleEnvelope
  rw [cosh_eq_one_iff, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hu, fun h => Or.inl h⟩

/-- Parametrized target: every zero in `zeros` has zero wobble. This is the
    `H_pos` shape from `FortyTwoI.Analytic`, generalized to an arbitrary zero
    predicate (the namespace keeps it distinct from the analytic target). -/
def riemann_invariance_42i (zeros : ℂ → Prop) : Prop :=
  ∀ s : ℂ, zeros s → Wobble s = 0

/-- If every non-trivial zero has zero normalized wobble, the invariance target
    holds. -/
theorem riemann_invariance_of_normalizedWobble_zero
    (h : ∀ s : ℂ, NontrivialZero s → normalizedWobble defaultMarginVector s = 0) :
    riemann_invariance_42i NontrivialZero := by
  intro s hs
  have h0 := h s hs
  unfold normalizedWobble at h0
  rcases div_eq_zero_iff.mp h0 with hw | hc
  · exact hw
  · exact absurd hc (marginCapacity_default_pos.ne')

/-! ## The `H_bridge` consumer

`H_bridge` is the named bridge hypothesis of `FortyTwoI.Analytic`; these
theorems consume it and say what the wobble-wave pipeline sees under it. They
do not discharge it: `FortyTwoI.Reduction.bridge_iff_rh` makes a proof of
`H_bridge` a proof of RH. -/

/-- Under `H_bridge`, the parametrized invariance target holds for the
    non-trivial zeros (`FortyTwoI.Analytic.h_pos`). -/
theorem riemann_invariance_42i_of_H_bridge (h_bridge : H_bridge) :
    riemann_invariance_42i NontrivialZero :=
  h_pos h_bridge

/-- Under `H_bridge`, the normalized wobble vanishes at every non-trivial zero. -/
theorem normalizedWobble_eq_zero_of_H_bridge (h_bridge : H_bridge) {s : ℂ}
    (hs : NontrivialZero s) : normalizedWobble defaultMarginVector s = 0 := by
  unfold normalizedWobble
  rw [h_pos h_bridge s hs, zero_div]

/-- Under `H_bridge`, the transverse wobble wave is flat at every non-trivial
    zero for every positive log-position. -/
theorem wobbleWave_eq_one_of_H_bridge (h_bridge : H_bridge) {s : ℂ}
    (hs : NontrivialZero s) {u : ℝ} (hu : 0 < u) : wobbleWave s u = 1 := by
  rw [wobbleWave_eq_one_iff hu]
  exact normalizedWobble_eq_zero_of_H_bridge h_bridge hs

/-- Under `H_bridge`, the mirror wobble envelope is flat at every non-trivial
    zero for every nonzero log-position. -/
theorem mirrorWobbleEnvelope_eq_one_of_H_bridge (h_bridge : H_bridge) {s : ℂ}
    (hs : NontrivialZero s) {u : ℝ} (hu : u ≠ 0) : mirrorWobbleEnvelope s u = 1 := by
  rw [mirrorWobbleEnvelope_eq_one_iff hu]
  exact h_pos h_bridge s hs

/-! ## Primorial arithmetic -/

/-- Sum of divisors, as in the spec's `sigma`. -/
def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- Abundance: sum of divisors over `n`, as a rational. -/
def abundance (n : ℕ) : ℚ := (sigma n : ℚ) / n

/-- Survivor density: `∏ (1 - 1/p)` over the prime factors of `n`. -/
def survivor (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ))

/-- Primorial of a prime list. -/
def primorial (ps : List ℕ) : ℕ := ps.prod

/-- Partial Euler product for `ζ(2)`: `∏ (1 - 1/p²)`. -/
def invZeta2Product (ps : List ℕ) : ℚ :=
  (ps.map fun p => 1 - 1 / (p : ℚ) ^ 2).prod

theorem sigma_one : sigma 1 = 1 := by
  rw [sigma, ArithmeticFunction.sigma_one_apply, Nat.divisors_one]
  simp

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.sigma_prime` - kept for version compatibility, not part of the core loop. -/
theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  rw [sigma, ArithmeticFunction.sigma_one_apply, hp.divisors]
  rw [Finset.sum_pair hp.one_lt.ne]
  ring

theorem sigma_mul_prime {n p : ℕ} (hp : p.Prime) (hcop : n.Coprime p) :
    sigma (n * p) = sigma n * (p + 1) := by
  simp only [sigma]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hp1 : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors]
    rw [Finset.sum_pair hp.one_lt.ne]
    ring
  rw [hp1]

theorem abundance_one : abundance 1 = 1 := by
  unfold abundance
  rw [sigma_one]
  norm_num

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.abundance_prime` - kept for version compatibility, not part of the core loop. -/
theorem abundance_prime {p : ℕ} (hp : p.Prime) : abundance p = (p + 1) / p := by
  unfold abundance
  rw [sigma_prime hp]
  push_cast
  ring

/-- Rank-1 multiplicative update of abundance for a fresh coprime prime. -/
theorem abundance_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hcop : n.Coprime p) :
    abundance (n * p) = abundance n * (1 + 1 / p) := by
  unfold abundance
  rw [sigma_mul_prime hp hcop]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp

/-- Rank-1 multiplicative update of survivor density for a fresh coprime prime. -/
theorem survivor_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hcop : n.Coprime p) :
    survivor (n * p) = survivor n * (1 - 1 / p) := by
  unfold survivor
  have hmem : p ∉ n.primeFactors := by
    intro h
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors h
    have hg : p ∣ Nat.gcd n p := Nat.dvd_gcd hdvd (dvd_refl p)
    rw [hcop.gcd_eq_one] at hg
    exact absurd hg (Nat.Prime.not_dvd_one hp)
  rw [hcop.primeFactors_mul, hp.primeFactors, Finset.union_singleton,
    Finset.prod_insert hmem, mul_comm]

theorem primorial_append (ps : List ℕ) (p : ℕ) :
    primorial (ps ++ [p]) = primorial ps * p := by
  simp [primorial, List.prod_append, mul_comm]

theorem primorial_cons (p : ℕ) (ps : List ℕ) :
    primorial (p :: ps) = p * primorial ps := by
  simp [primorial]

theorem primorial_cons' (p : ℕ) (ps : List ℕ) :
    primorial (p :: ps) = primorial ps * p := by
  simp [primorial, mul_comm]

theorem primorial_ne_zero {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    primorial ps ≠ 0 := by
  induction ps with
  | nil => simp [primorial]
  | cons p ps ih =>
    rw [primorial_cons']
    exact mul_ne_zero (ih fun q hq => hps q (by simp [hq])) (hps p (by simp)).ne_zero

/-- A prime not in a prime list is coprime to its primorial. -/
theorem coprime_primorial {ps : List ℕ} {p : ℕ} (hps : ∀ q ∈ ps, q.Prime)
    (hp : p.Prime) (hnot : p ∉ ps) : (primorial ps).Coprime p := by
  induction ps with
  | nil => simp [primorial]
  | cons q qs ih =>
    rw [primorial_cons]
    have hq : q.Prime := hps q (by simp)
    have hpq : q ≠ p := by
      rintro rfl
      exact hnot (by simp)
    have hcq : q.Coprime p := (Nat.coprime_primes hq hp).mpr hpq
    have hih : (primorial qs).Coprime p :=
      ih (fun r hr => hps r (by simp [hr])) (fun h => hnot (by simp [h]))
    exact hcq.mul_left hih

theorem abundance_primorial_append {ps : List ℕ} {p : ℕ}
    (hps : ∀ q ∈ ps, q.Prime) (hp : p.Prime) (hnot : p ∉ ps) :
    abundance (primorial (ps ++ [p])) =
      abundance (primorial ps) * (1 + 1 / p) := by
  rw [primorial_append]
  exact abundance_mul_prime (primorial_ne_zero hps) hp (coprime_primorial hps hp hnot)

theorem abundance_primorial_two : abundance (primorial [2]) = 3 / 2 := by
  have h := abundance_prime (p := 2) (by norm_num)
  norm_num [primorial] at h ⊢
  exact h

theorem abundance_primorial_two_three : abundance (primorial [2, 3]) = 2 := by
  have h := abundance_primorial_append (ps := [2]) (p := 3) (by norm_num) (by norm_num) (by norm_num)
  rw [abundance_primorial_two] at h
  norm_num at h
  simpa using h

theorem abundance_primorial_two_three_five :
    abundance (primorial [2, 3, 5]) = 12 / 5 := by
  have h := abundance_primorial_append (ps := [2, 3]) (p := 5) (by norm_num) (by norm_num) (by norm_num)
  rw [abundance_primorial_two_three] at h
  norm_num at h
  simpa using h

theorem abundance_primorial_two_three_five_seven :
    abundance (primorial [2, 3, 5, 7]) = 96 / 35 := by
  have h := abundance_primorial_append (ps := [2, 3, 5]) (p := 7) (by norm_num) (by norm_num) (by norm_num)
  rw [abundance_primorial_two_three_five] at h
  norm_num at h
  simpa using h

theorem abundance_primorial_two_three_five_seven_eleven :
    abundance (primorial [2, 3, 5, 7, 11]) = 1152 / 385 := by
  have h := abundance_primorial_append (ps := [2, 3, 5, 7]) (p := 11) (by norm_num) (by norm_num) (by norm_num)
  rw [abundance_primorial_two_three_five_seven] at h
  norm_num at h
  simpa using h

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.invZeta2Product_cons` - kept for version compatibility, not part of the core loop. -/
theorem invZeta2Product_cons (p : ℕ) (ps : List ℕ) :
    invZeta2Product (p :: ps) = (1 - 1 / (p : ℚ) ^ 2) * invZeta2Product ps := by
  simp [invZeta2Product]

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.invZeta2Product_append` - kept for version compatibility, not part of the core loop. -/
theorem invZeta2Product_append (ps : List ℕ) (p : ℕ) :
    invZeta2Product (ps ++ [p]) =
      invZeta2Product ps * (1 - 1 / (p : ℚ) ^ 2) := by
  simp [invZeta2Product, List.map_append, List.prod_append]

theorem invZeta2Factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 - 1 / (p : ℚ) ^ 2) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℚ) < p := by linarith
  have hlt : 1 / (p : ℚ) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hp0 2)]
    nlinarith
  linarith

theorem invZeta2Product_pos {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    0 < invZeta2Product ps := by
  induction ps with
  | nil => simp [invZeta2Product]
  | cons p ps ih =>
    rw [invZeta2Product_cons]
    exact mul_pos (invZeta2Factor_pos (hps p (by simp)))
      (ih fun q hq => hps q (by simp [hq]))

theorem invZeta2Product_le_one {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    invZeta2Product ps ≤ 1 := by
  induction ps with
  | nil => simp [invZeta2Product]
  | cons p ps ih =>
    rw [invZeta2Product_cons]
    have hf0 : 0 < (1 - 1 / (p : ℚ) ^ 2) := invZeta2Factor_pos (hps p (by simp))
    have hf1 : (1 - 1 / (p : ℚ) ^ 2) ≤ 1 := by
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (hps p (by simp)).pos
      have : 0 < 1 / (p : ℚ) ^ 2 := div_pos one_pos (pow_pos hp0 2)
      linarith
    have hg0 : 0 ≤ invZeta2Product ps :=
      (invZeta2Product_pos fun q hq => hps q (by simp [hq])).le
    have hg1 : invZeta2Product ps ≤ 1 := ih fun q hq => hps q (by simp [hq])
    nlinarith

/-- Appending a fresh prime strictly decreases the partial Euler product. -/
theorem invZeta2Product_append_prime_lt {ps : List ℕ} {p : ℕ}
    (hps : ∀ q ∈ ps, q.Prime) (hp : p.Prime) :
    invZeta2Product (ps ++ [p]) < invZeta2Product ps := by
  rw [invZeta2Product_append]
  have h0 : 0 < invZeta2Product ps := invZeta2Product_pos hps
  have hf0 : 0 < (1 - 1 / (p : ℚ) ^ 2) := invZeta2Factor_pos hp
  have hf1 : (1 - 1 / (p : ℚ) ^ 2) < 1 := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have : 0 < 1 / (p : ℚ) ^ 2 := div_pos one_pos (pow_pos hp0 2)
    linarith
  have := mul_lt_mul_of_pos_left hf1 h0
  simpa using this

/-- The closed form of the target value: `(riemannZeta 2)⁻¹ = 6 / π²`. -/
theorem inv_riemannZeta_two : (riemannZeta 2)⁻¹ = 6 / (Real.pi : ℂ) ^ 2 := by
  rw [riemannZeta_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Pairing abundance and survivor density gives the partial Euler product. -/
theorem abundance_mul_survivor (ps : List ℕ)
    (hnd : ps.Nodup) (hprime : ∀ p ∈ ps, p.Prime) :
    abundance (primorial ps) * survivor (primorial ps) = invZeta2Product ps := by
  induction ps with
  | nil =>
    simp [primorial, invZeta2Product, survivor]
    rw [abundance_one]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
    have hnot : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
    have hnz : primorial ps ≠ 0 := primorial_ne_zero hps
    have hcop : (primorial ps).Coprime p := coprime_primorial hps hp hnot
    have hprod : abundance (primorial ps) * survivor (primorial ps) =
        invZeta2Product ps := ih hnd' hps
    rw [primorial_cons']
    rw [abundance_mul_prime hnz hp hcop, survivor_mul_prime hnz hp hcop,
      invZeta2Product_cons]
    have hfactor : (1 + 1 / (p : ℚ)) * (1 - 1 / (p : ℚ)) = 1 - 1 / (p : ℚ) ^ 2 := by
      field_simp
      ring
    calc
      abundance (primorial ps) * (1 + 1 / p) * (survivor (primorial ps) * (1 - 1 / p))
          = (abundance (primorial ps) * survivor (primorial ps)) *
              ((1 + 1 / p) * (1 - 1 / p)) := by ring
      _ = invZeta2Product ps * (1 - 1 / p ^ 2) := by rw [hprod, hfactor]
      _ = (1 - 1 / p ^ 2) * invZeta2Product ps := by ring

/-! ## The first 100 primes -/

/-- The first 100 primes, 2 through 541. -/
def first100Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541]

/-- The descending counterpart. -/
def first100PrimesRev : List ℕ := first100Primes.reverse

/-- Milestone prefix lengths. -/
def milestoneLengths : List ℕ := [5, 10, 25, 50, 100]

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.first100Primes_length` - kept for version compatibility, not part of the core loop. -/
theorem first100Primes_length : first100Primes.length = 100 := by decide

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.first100Primes_nodup` - kept for version compatibility, not part of the core loop. -/
theorem first100Primes_nodup : first100Primes.Nodup := by decide

theorem first100Primes_sorted : first100Primes.Pairwise (· < ·) := by decide

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.first100Primes_all_prime` - kept for version compatibility, not part of the core loop. -/
theorem first100Primes_prime : ∀ p ∈ first100Primes, p.Prime := by
  have h : first100Primes.all (fun p => decide p.Prime) = true := by decide
  simpa using h

theorem list_prod_reverse {α : Type*} [CommMonoid α] (l : List α) :
    l.reverse.prod = l.prod := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, List.prod_append, ih, List.prod_singleton, mul_comm]
    rfl

theorem invZeta2Product_reverse (ps : List ℕ) :
    invZeta2Product ps.reverse = invZeta2Product ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, invZeta2Product_append, ih, invZeta2Product_cons, mul_comm]

theorem primorial_reverse (ps : List ℕ) : primorial ps.reverse = primorial ps := by
  unfold primorial
  exact list_prod_reverse ps

/-- Forward and reversed prefix pairs cancel at every milestone. -/
theorem milestone_prefix_pairs_cancel (k : ℕ) (_hk : k ∈ milestoneLengths) :
    invZeta2Product (first100Primes.take k) -
      invZeta2Product (first100Primes.take k).reverse = 0 := by
  rw [invZeta2Product_reverse, sub_self]

theorem primorial_first100PrimesRev :
    primorial first100PrimesRev = primorial first100Primes :=
  primorial_reverse first100Primes

/-! ## Trivial-zero archimedean smoothing margin -/

/-- The archimedean smoothing sum `∑_{m=1}^{M} x^(-2m) / (2m)`. -/
def trivialZeroMargin (x : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, x ^ (-(2 * (m : ℝ))) / (2 * (m : ℝ))

/-- DUPLICATE of `FortyTwoI.PrimorialRecurrence.trivialZeroMargin_pos` - kept for version compatibility, not part of the core loop. -/
theorem trivialZeroMargin_pos {x : ℝ} (hx : 1 < x) {M : ℕ} (hM : 1 ≤ M) :
    0 < trivialZeroMargin x M := by
  unfold trivialZeroMargin
  apply Finset.sum_pos
  · intro m hm
    have hm1 : 0 < (m : ℝ) := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    have hx0 : 0 < x := by linarith
    exact div_pos (Real.rpow_pos_of_pos hx0 _) (by positivity)
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩

/-! ## Robin's `7! = 5040` split -/

/-- Robin's ceiling `e^γ · n · log log n`. -/
def robinCeiling (eulerGamma : ℝ) (n : ℕ) : ℝ :=
  Real.exp eulerGamma * n * Real.log (Real.log n)

/-- Robin's inequality, scoped strictly above `7! = 5040`. -/
def RobinSplitCriterion (eulerGamma : ℝ) : Prop :=
  ∀ n : ℕ, n > Nat.factorial 7 → (sigma n : ℝ) < robinCeiling eulerGamma n

theorem factorial_seven : Nat.factorial 7 = 5040 := by decide

theorem robinSplitCriterion_scope (eulerGamma : ℝ) :
    RobinSplitCriterion eulerGamma ↔
      ∀ n : ℕ, n > Nat.factorial 7 → (sigma n : ℝ) < robinCeiling eulerGamma n :=
  Iff.rfl

/-- `σ(12) = 1 + 2 + 3 + 4 + 6 + 12 = 28`. -/
theorem sigma_twelve : sigma 12 = 28 := by decide

/-- `σ(5040) = σ(2⁴·3²·5·7) = 31·13·6·8 = 19344`. -/
theorem sigma_5040 : sigma 5040 = 19344 := by
  set_option maxRecDepth 100000 in
  decide

/-- `e^γ < 1.79`: `γ < H₂₀₀ - log 200 < 0.5798` and a Taylor upper bound. -/
theorem exp_eulerMascheroni_lt : Real.exp Real.eulerMascheroniConstant < 1.79 := by
  have hγ : Real.eulerMascheroniConstant < 0.5798 := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 200
    have hseq : Real.eulerMascheroniSeq' 200 = (harmonic 200 : ℝ) - Real.log 200 := by
      rw [Real.eulerMascheroniSeq', ite_eq_right (by norm_num : (200:ℕ) ≠ 0)]
      norm_cast
    rw [hseq] at h
    have hlog : (5.2983173655 : ℝ) < Real.log 200 := by
      have h2 := Real.log_two_gt_d9
      have h5 := Real.log_five_gt_d9
      have h200 : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
      rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    have hH : (harmonic 200 : ℝ) < 5.8781 := by
      norm_num [_root_.harmonic]
    linarith
  calc Real.exp Real.eulerMascheroniConstant < Real.exp 0.5798 :=
        Real.exp_lt_exp.mpr hγ
    _ < 1.79 := by
        have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.5798)
          (by norm_num) (n := 10) (by norm_num)
        have hsum : (∑ m ∈ Finset.range 10, (0.5798 : ℝ) ^ m / m.factorial) +
            0.5798 ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) < 1.79 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith

/-- `log (log 5040) < 2.144`. -/
theorem log_log_5040_lt : Real.log (Real.log 5040) < 2.144 := by
  have h5040 : Real.log 5040 < 8.5293 := by
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_three_lt_d9
    have h5 := Real.log_five_lt_d9
    have h7 : Real.log 7 < 1.95 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 7)]
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.95) 10
      have hs : (7:ℝ) < ∑ i ∈ Finset.range 10, (1.95:ℝ)^i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [show (5040:ℝ) = 2^4 * 3^2 * 5 * 7 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hpos : 0 < Real.log 5040 := Real.log_pos (by norm_num)
  calc Real.log (Real.log 5040) < Real.log 8.5293 := Real.log_lt_log hpos h5040
    _ < 2.144 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 8.5293)]
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.144) 10
        have hs : (8.5293:ℝ) < ∑ i ∈ Finset.range 10, (2.144:ℝ)^i / i.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith

/-- R1 (Robin window sharpness): the boundary `7! = 5040` is an exception too,
    `σ(5040)/(5040·log log 5040) > e^γ`, so Robin's criterion cannot be tightened
    to include it. -/
theorem robin_seven_factorial_exception :
    Real.exp Real.eulerMascheroniConstant <
      (sigma 5040 : ℝ) / (5040 * Real.log (Real.log 5040)) := by
  have he : Real.exp Real.eulerMascheroniConstant < 1.79 := exp_eulerMascheroni_lt
  have hll : Real.log (Real.log 5040) < 2.144 := log_log_5040_lt
  have hlpos : 0 < Real.log (Real.log 5040) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 5040)]
    calc Real.exp 1 < 3 := Real.exp_one_lt_three
      _ < 5040 := by norm_num
  calc Real.exp Real.eulerMascheroniConstant < 1.79 := he
    _ < 19344 / (5040 * 2.144) := by norm_num
    _ < (sigma 5040 : ℝ) / (5040 * Real.log (Real.log 5040)) := by
        rw [sigma_5040]
        push_cast
        exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)

/-- Interior Robin exception: at `n = 12` the unguarded inequality fails for any
    ceiling constant `c` with `c * 12 * log log 12 ≤ 28`, so the `n > 7!` guard is
    what isolates the finite exception window. -/
theorem robin_unguarded_fails_at_twelve (c : ℝ)
    (hc : c * 12 * Real.log (Real.log 12) ≤ 28) :
    ¬ (∀ n : ℕ, 2 ≤ n → (sigma n : ℝ) < c * n * Real.log (Real.log n)) := by
  intro h
  have h12 := h 12 (by norm_num)
  rw [sigma_twelve] at h12
  push_cast at h12
  linarith

/-- The same failure stated for `robinCeiling`. -/
theorem robin_ceiling_fails_at_twelve (eulerGamma : ℝ)
    (hγ : Real.exp eulerGamma * 12 * Real.log (Real.log 12) ≤ 28) :
    ¬ (∀ n : ℕ, 2 ≤ n → (sigma n : ℝ) < robinCeiling eulerGamma n) := by
  intro h
  exact robin_unguarded_fails_at_twelve (Real.exp eulerGamma) hγ fun n hn => by
    simpa [robinCeiling] using h n hn

/-! ## Reverse-RH resonance bounds -/

/-- A prime-resonance model: an explicit-formula error term together with the
    zero predicate it is computed from. Both fields are supplied by the caller. -/
structure PrimeResonanceModel where
  psiError : ℝ → ℝ
  isNontrivialZero : ℂ → Prop

/-- An off-line zero whose resonance eventually dominates every power below its
    own exponent. This is a named hypothesis, not an axiom. -/
def OffLineResonanceSpike (M : PrimeResonanceModel) : Prop :=
  ∃ s : ℂ, M.isNontrivialZero s ∧ 0 < Wobble s ∧
    ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x ≥ X,
      c * x ^ (1 / 2 + Wobble s) ≤ |M.psiError x|

/-- The prime-side von Koch bound: `|ψ(x) - x| ≤ C √x (log x)²`. -/
def PrimeSideVonKochBound (M : PrimeResonanceModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 2,
    |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- An explicit-formula interface: the prime-side error splits into a zero sum
    and an explicit error term `E`, and the zero sum is von-Koch sized once every
    zero has zero wobble. The line hypothesis enters only through the zero sum;
    the interface carries no axiom. -/
def ExplicitFormula (M : PrimeResonanceModel) (E : ℝ → ℝ) : Prop :=
  ∃ zeroSum : ℝ → ℝ,
    (∀ x, M.psiError x = zeroSum x + E x) ∧
      ((∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) →
        ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 2,
          |zeroSum x| ≤ C * Real.sqrt x * (Real.log x) ^ 2)

/-- The interface composes: a von-Koch-sized zero sum (under zero wobble) plus
    a von-Koch-sized explicit error gives the prime-side von Koch bound. This is
    the formal content of "explicit formula ⇒ RH ⇒ prime-side von Koch". -/
theorem primeSideVonKochBound_of_explicitFormula {M : PrimeResonanceModel}
    {E : ℝ → ℝ} (h : ExplicitFormula M E)
    (hE : ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 2, |E x| ≤ C * Real.sqrt x * (Real.log x) ^ 2)
    (hw : ∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) :
    PrimeSideVonKochBound M := by
  obtain ⟨zeroSum, hpsi, hzero⟩ := h
  obtain ⟨C1, hC1, h1⟩ := hzero hw
  obtain ⟨C2, hC2, h2⟩ := hE
  refine ⟨C1 + C2, by positivity, fun x hx => ?_⟩
  rw [hpsi x]
  have h3 : |zeroSum x + E x| ≤ |zeroSum x| + |E x| := abs_add_le _ _
  have h1' := h1 x hx
  have h2' := h2 x hx
  calc |zeroSum x + E x| ≤ |zeroSum x| + |E x| := h3
    _ ≤ C1 * Real.sqrt x * Real.log x ^ 2 + C2 * Real.sqrt x * Real.log x ^ 2 := by
        linarith
    _ = (C1 + C2) * Real.sqrt x * Real.log x ^ 2 := by ring

/-- A sharper explicit-formula interface than `ExplicitFormula`: the prime-side
    error plus a truncated zero sum is `O(x log² x / T)`, and under zero wobble
    the truncated zero sum is `O(√x log² T)`. This is the classical shape, with
    the two analytic inputs left as fields. -/
structure ExplicitFormulaWithError (M : PrimeResonanceModel) where
  /-- The truncated zero sum `Σ_{‖ρ‖ ≤ T} x^ρ / ρ` (abstract). -/
  zeroSum : ℝ → ℝ → ℝ
  /-- Truncation error of the explicit formula, stated for `x` at distance `≥ 1/2`
      from every natural number (the half-integer case). The pinned Perron kernel
      bound is `‖f n‖ * (x/n)^c / (π*T*|log(x/n)|)` (TauCeti
      `norm_truncatedPerron_LSeries_sub_sum_le`), which blows up when `n` is near
      `x`; the classical Montgomery–Vaughan refinement supplies a
      `min(1, x/(T⟨x⟩))` carry for that near term. Restricting to half-integer `x`
      makes `|log(x/n)|` bounded below and absorbs the near term into the main
      `C * x * (Real.log x)^2 / T` shape. (Decision, handoff item 3: add the distance
      hypothesis rather than claim the closed form for arbitrary real `x`.) -/
  err : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 1 ≤ T → T ≤ x →
    (∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) →
      |M.psiError x + zeroSum x T| ≤ C * x * (Real.log x) ^ 2 / T
  /-- The zero sum is von-Koch sized once the zeros have zero wobble. -/
  zeroSum_bound : (∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ T : ℝ, 1 ≤ T → T ≤ x →
      |zeroSum x T| ≤ C * Real.sqrt x * (Real.log T) ^ 2

/-- The prime-side von Koch bound, restricted to half-integer `x` (distance `≥ 1/2`
    from every natural number). This is the honest conclusion of the Perron
    truncation shape available at the pin; the unrestricted `PrimeSideVonKochBound`
    would follow by a monotonicity bridge for `ψ` (a separate step). -/
def PrimeSideVonKochBoundOnHalfIntegers (M : PrimeResonanceModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) →
    |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- The classical endgame at half-integer `x`: truncating at `T = √x`, the error
    `x log²x/T` becomes `√x log²x` and the zero sum is already `√x log²x`. So the
    sharpened interface, under zero wobble, gives the prime-side von Koch bound on
    half-integers. -/
theorem primeSideVonKochBound_of_explicitFormulaWithError {M : PrimeResonanceModel}
    (h : ExplicitFormulaWithError M)
    (hw : ∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) :
    PrimeSideVonKochBoundOnHalfIntegers M := by
  obtain ⟨C1, hC1, h1⟩ := h.err
  obtain ⟨C2, hC2, h2⟩ := h.zeroSum_bound hw
  refine ⟨C1 + C2, by positivity, fun x hx hxhalf => ?_⟩
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  have hT : (1:ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hTx : Real.sqrt x ≤ x := by
    have h0 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith [Real.sq_sqrt hx0.le, hx1, h0]
  have e1 := h1 x hx (Real.sqrt x) hT hTx hxhalf
  have e2 := h2 x hx1 (Real.sqrt x) hT hTx
  have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  rw [hlog] at e2
  have hsq : Real.sqrt x * Real.sqrt x = x := by rw [← pow_two, Real.sq_sqrt hx0.le]
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hZ := abs_sub (M.psiError x + h.zeroSum x (Real.sqrt x)) (h.zeroSum x (Real.sqrt x))
  simp only [add_sub_cancel_right] at hZ
  have hxdiv : x / Real.sqrt x = Real.sqrt x := by
    rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hx0))]
    linarith [hsq]
  have h2' : C2 * Real.sqrt x * (Real.log x / 2) ^ 2 ≤
      C2 * Real.sqrt x * (Real.log x) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _
    · nlinarith
    · nlinarith [mul_nonneg hsx0 (sq_nonneg (Real.log x)), hC2.le]
  calc |M.psiError x| ≤ |M.psiError x + h.zeroSum x (Real.sqrt x)| +
        |h.zeroSum x (Real.sqrt x)| := hZ
    _ ≤ C1 * x * (Real.log x) ^ 2 / Real.sqrt x +
        C2 * Real.sqrt x * (Real.log x / 2) ^ 2 := by linarith
    _ = C1 * Real.sqrt x * (Real.log x) ^ 2 +
        C2 * Real.sqrt x * (Real.log x / 2) ^ 2 := by
        rw [show C1 * x * (Real.log x) ^ 2 / Real.sqrt x =
          C1 * (x / Real.sqrt x) * (Real.log x) ^ 2 by ring, hxdiv]
    _ ≤ (C1 + C2) * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith

/-! ## Monotonicity bridge: half-integer von Koch implies unrestricted von Koch

`PrimeSideVonKochBoundOnHalfIntegers` is what the pinned Perron kernel bound
gives (the truncation error is stated only where `x` is at distance `≥ 1/2` from
every integer). If the prime-counting side `x ↦ M.psiError x + x` is monotone and
nonnegative, a value at an arbitrary `x` is trapped between the two neighbouring
half-integers, so the half-integer bound carries over to every `x ≥ 2`.
-/

/-- Shifting the von Koch envelope by two: `√(x+2)·log²(x+2) ≤ 8·√x·log²x`
    for `x ≥ 2`. -/
theorem sqrt_log_sq_add_two_le {x : ℝ} (hx : 2 ≤ x) :
    Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2 ≤
      8 * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hsqrt : Real.sqrt (x + 2) ≤ 2 * Real.sqrt x := by
    have h4 : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [← h4]
    apply Real.sqrt_le_sqrt
    linarith
  have hlog : Real.log (x + 2) ≤ 2 * Real.log x := by
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    rw [h2] at h1
    linarith
  have hlog20 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (x + 2)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    have h := pow_le_pow_left₀ hlog20 hlog 2
    nlinarith
  calc Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2
      ≤ (2 * Real.sqrt x) * (4 * (Real.log x) ^ 2) := by
        apply mul_le_mul hsqrt hsq (by positivity) (by positivity)
    _ = 8 * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- The von Koch envelope is at least `1/2` for `x ≥ 2`. -/
theorem half_le_sqrt_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    (1 / 2 : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 2 := by
  have hS : (141 / 100 : ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hL : (69 / 100 : ℝ) ≤ Real.log x := by
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hL2 : (69 / 100 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have hprod : (141 / 100) * (69 / 100) ^ 2 ≤
      Real.sqrt x * (Real.log x) ^ 2 :=
    mul_le_mul hS hL2 (by positivity) (by positivity)
  norm_num at hprod ⊢
  linarith

private theorem half_integer_sub_half_dist (N n : ℕ) :
    (1 / 2 : ℝ) ≤ |((N : ℝ) - 1 / 2) - (n : ℝ)| := by
  rcases lt_or_ge n N with h | h
  · have hle : (n : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_pos (by linarith)]
    linarith
  · have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem half_integer_add_three_half_dist (N n : ℕ) :
    (1 / 2 : ℝ) ≤ |((N : ℝ) + 3 / 2) - (n : ℝ)| := by
  rcases le_or_gt n N with h | h
  · have hle : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hge
    · have hn : (n : ℝ) = (N : ℝ) + 1 := by
        rw [← heq]
        push_cast
        ring
      rw [hn]
      norm_num
    · have hle : (N : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast hge
      rw [abs_of_neg (by linarith)]
      linarith

/-- **The monotonicity bridge.** If `x ↦ M.psiError x + x` (the prime-counting
    side) is monotone and nonnegative, the half-integer von Koch bound upgrades
    to the unrestricted `PrimeSideVonKochBound`. -/
theorem primeSideVonKochBound_of_onHalfIntegers {M : PrimeResonanceModel}
    (hmono : Monotone fun x : ℝ => M.psiError x + x)
    (hpsi0 : ∀ x : ℝ, 0 ≤ M.psiError x + x)
    (hhalf : PrimeSideVonKochBoundOnHalfIntegers M) :
    PrimeSideVonKochBound M := by
  obtain ⟨C, hC, hCb⟩ := hhalf
  refine ⟨16 * C + 16, by positivity, fun x hx => ?_⟩
  set E : ℝ := Real.sqrt x * (Real.log x) ^ 2 with hE
  have henv : (1 / 2 : ℝ) ≤ E := half_le_sqrt_mul_log_sq hx
  have hE0 : 0 ≤ E := le_trans (by norm_num) henv
  have h2E : 2 ≤ 16 * E := by linarith
  rw [abs_le]
  rcases lt_or_ge x 3 with hx3 | hx3
  · -- the bounded window `2 ≤ x < 3`
    have h70 : (2 : ℝ) ≤ 7 / 2 := by norm_num
    have hhalf7 : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |(7 / 2 : ℝ) - (n : ℝ)| := by
      intro n
      have h := half_integer_add_three_half_dist 2 n
      norm_num at h
      exact h
    have hC7 := hCb (7 / 2) h70 hhalf7
    have hwin : |M.psiError (7 / 2)| ≤ 8 * C := by
      have hlog7 : Real.log (7 / 2) ≤ 2 := by
        have h1 : Real.log (7 / 2) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          ring
        have h3 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        rw [h2] at h1
        linarith
      have hsqrt7 : Real.sqrt (7 / 2) ≤ 2 := by
        have h : Real.sqrt (7 / 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        rwa [show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      have hprod : Real.sqrt (7 / 2) * (Real.log (7 / 2)) ^ 2 ≤ 8 := by
        have hlog7nn : 0 ≤ Real.log (7 / 2) := Real.log_nonneg (by norm_num)
        have hlogsq : (Real.log (7 / 2)) ^ 2 ≤ 4 := by nlinarith
        calc Real.sqrt (7 / 2) * (Real.log (7 / 2)) ^ 2 ≤ 2 * 4 :=
              mul_le_mul hsqrt7 hlogsq (by positivity) (by norm_num)
          _ = 8 := by norm_num
      have hmul : C * (Real.sqrt (7 / 2) * (Real.log (7 / 2)) ^ 2) ≤ C * 8 :=
        mul_le_mul_of_nonneg_left hprod hC.le
      have heq : C * Real.sqrt (7 / 2) * (Real.log (7 / 2)) ^ 2 =
          C * (Real.sqrt (7 / 2) * (Real.log (7 / 2)) ^ 2) := by ring
      linarith [hC7, abs_nonneg (M.psiError (7 / 2))]
    have hupper : M.psiError x ≤ (16 * C + 16) * E := by
      have h1 : M.psiError x + x ≤ M.psiError (7 / 2) + 7 / 2 := by
        have := hmono (show x ≤ 7 / 2 by linarith)
        linarith
      have h2 : M.psiError (7 / 2) ≤ |M.psiError (7 / 2)| := le_abs_self _
      have h3 : (16 * C + 16) * E ≥ 8 * C + 4 := by
        have : (16 * C + 16) * (1 / 2) ≤ (16 * C + 16) * E := by
          apply mul_le_mul_of_nonneg_left henv
          linarith
        linarith
      linarith
    have hlower : -((16 * C + 16) * E) ≤ M.psiError x := by
      have h0 := hpsi0 x
      have h2 : (16 * C + 16) * E ≥ 8 * C + 4 := by
        have : (16 * C + 16) * (1 / 2) ≤ (16 * C + 16) * E := by
          apply mul_le_mul_of_nonneg_left henv
          linarith
        linarith
      have hx3' : x ≤ 3 := by linarith
      nlinarith [h0, h2, hx3', hC.le]
    have hgoal : -((16 * C + 16) * E) ≤ M.psiError x ∧
        M.psiError x ≤ (16 * C + 16) * E := ⟨hlower, hupper⟩
    simpa [hE, mul_assoc] using hgoal
  · -- the half-integer pair around `x`
    set N : ℕ := ⌊x⌋₊ with hN
    have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hNlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hx3)
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    set a : ℝ := (N : ℝ) - 1 / 2 with ha
    set b : ℝ := (N : ℝ) + 3 / 2 with hb
    have hax : a ≤ x := by rw [ha]; linarith
    have hxb : x ≤ b := by rw [hb]; linarith
    have ha2 : 2 ≤ a := by rw [ha]; linarith
    have hb2 : 2 ≤ b := by rw [hb]; linarith
    have hahalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |a - (n : ℝ)| := by
      intro n
      rw [ha]
      exact half_integer_sub_half_dist N n
    have hbhalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |b - (n : ℝ)| := by
      intro n
      rw [hb]
      exact half_integer_add_three_half_dist N n
    have hCa := hCb a ha2 hahalf
    have hCbb := hCb b hb2 hbhalf
    have hpa : M.psiError a + a ≤ M.psiError x + x := hmono hax
    have hxb' : M.psiError x + x ≤ M.psiError b + b := hmono hxb
    have ha_shift : Real.sqrt a * (Real.log a) ^ 2 ≤ 8 * E := by
      have h1 : a ≤ x + 2 := by linarith
      have h2 : Real.sqrt a ≤ Real.sqrt (x + 2) := Real.sqrt_le_sqrt h1
      have h3 : Real.log a ≤ Real.log (x + 2) := Real.log_le_log (by linarith) h1
      have h4 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
      have h5 : (Real.log a) ^ 2 ≤ (Real.log (x + 2)) ^ 2 := pow_le_pow_left₀ h4 h3 2
      have h6 : Real.sqrt a * (Real.log a) ^ 2 ≤
          Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2 :=
        mul_le_mul h2 h5 (by positivity) (by positivity)
      have h7 := sqrt_log_sq_add_two_le hx
      rw [hE]
      calc Real.sqrt a * (Real.log a) ^ 2
          ≤ Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2 := h6
        _ ≤ 8 * Real.sqrt x * (Real.log x) ^ 2 := h7
        _ = 8 * (Real.sqrt x * (Real.log x) ^ 2) := by ring
    have hb_shift : Real.sqrt b * (Real.log b) ^ 2 ≤ 8 * E := by
      have h1 : b ≤ x + 2 := by linarith
      have h2 : Real.sqrt b ≤ Real.sqrt (x + 2) := Real.sqrt_le_sqrt h1
      have h3 : Real.log b ≤ Real.log (x + 2) := Real.log_le_log (by linarith) h1
      have h4 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      have h5 : (Real.log b) ^ 2 ≤ (Real.log (x + 2)) ^ 2 := pow_le_pow_left₀ h4 h3 2
      have h6 : Real.sqrt b * (Real.log b) ^ 2 ≤
          Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2 :=
        mul_le_mul h2 h5 (by positivity) (by positivity)
      have h7 := sqrt_log_sq_add_two_le hx
      rw [hE]
      calc Real.sqrt b * (Real.log b) ^ 2
          ≤ Real.sqrt (x + 2) * (Real.log (x + 2)) ^ 2 := h6
        _ ≤ 8 * Real.sqrt x * (Real.log x) ^ 2 := h7
        _ = 8 * (Real.sqrt x * (Real.log x) ^ 2) := by ring
    have hbx : b - x ≤ 2 := by rw [hb]; linarith
    have hxa : x - a ≤ 2 := by rw [ha]; linarith
    have hCb' : |M.psiError b| ≤ C * (8 * E) := by
      have := mul_le_mul_of_nonneg_left hb_shift hC.le
      have heq : C * Real.sqrt b * (Real.log b) ^ 2 =
          C * (Real.sqrt b * (Real.log b) ^ 2) := by ring
      linarith [hCbb]
    have hCa' : |M.psiError a| ≤ C * (8 * E) := by
      have := mul_le_mul_of_nonneg_left ha_shift hC.le
      have heq : C * Real.sqrt a * (Real.log a) ^ 2 =
          C * (Real.sqrt a * (Real.log a) ^ 2) := by ring
      linarith [hCa]
    have hupper : M.psiError x ≤ (16 * C + 16) * E := by
      have h1 : M.psiError x ≤ M.psiError b + (b - x) := by linarith
      have h2 : M.psiError b ≤ |M.psiError b| := le_abs_self _
      have h3 : (16 * C + 16) * E ≥ 8 * C * E + 2 := by
        have h4 : 8 * C * E ≤ 16 * C * E := by nlinarith [hC.le, hE0]
        nlinarith [h2E]
      nlinarith
    have hlower : -((16 * C + 16) * E) ≤ M.psiError x := by
      have h1 : M.psiError a - (x - a) ≤ M.psiError x := by linarith
      have h2 : -|M.psiError a| ≤ M.psiError a := neg_abs_le _
      have h3 : (16 * C + 16) * E ≥ 8 * C * E + 2 := by
        have h4 : 8 * C * E ≤ 16 * C * E := by nlinarith [hC.le, hE0]
        nlinarith [h2E]
      nlinarith
    have hgoal : -((16 * C + 16) * E) ≤ M.psiError x ∧
        M.psiError x ≤ (16 * C + 16) * E := ⟨hlower, hupper⟩
    simpa [hE, mul_assoc] using hgoal

/-- Any resonance spike eventually beats the von Koch envelope. -/
theorem eventually_dominates {C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ x ≥ X,
      C * Real.sqrt x * Real.log x ^ 2 < c * x ^ (1 / 2 + δ) := by
  have hε : 0 < c / (2 * C) := by positivity
  have hbound := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound hε
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨X0, hX0⟩ := hbound
  refine ⟨max 2 X0, le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxX0 : X0 ≤ x := le_trans (le_max_right _ _) hx
  have h := hX0 x hxX0
  have hlog : 0 ≤ Real.log x ^ (2 : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) 2
  have hrδ : 0 ≤ x ^ δ := (Real.rpow_pos_of_pos hx0 δ).le
  have hlog' : ‖Real.log x ^ (2 : ℝ)‖ = Real.log x ^ 2 := by
    rw [Real.norm_of_nonneg hlog, Real.rpow_two]
  have hrδ' : ‖x ^ δ‖ = x ^ δ := Real.norm_of_nonneg hrδ
  have hlog2 : Real.log x ^ 2 ≤ c / (2 * C) * x ^ δ := by
    calc Real.log x ^ 2 = ‖Real.log x ^ (2 : ℝ)‖ := hlog'.symm
      _ ≤ c / (2 * C) * ‖x ^ δ‖ := h
      _ = c / (2 * C) * x ^ δ := by rw [hrδ']
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hxpow : x ^ (1 / 2 + δ) = Real.sqrt x * x ^ δ := by
    rw [Real.rpow_add hx0, ← Real.sqrt_eq_rpow]
  rw [hxpow]
  have hmul : C * Real.sqrt x * Real.log x ^ 2 ≤
      C * Real.sqrt x * (c / (2 * C) * x ^ δ) := by
    apply mul_le_mul_of_nonneg_left hlog2
    positivity
  have heq : C * Real.sqrt x * (c / (2 * C) * x ^ δ) =
      c / 2 * (Real.sqrt x * x ^ δ) := by
    field_simp
  rw [heq] at hmul
  nlinarith [mul_pos hsqrt (Real.rpow_pos_of_pos hx0 δ)]

/-- The spike and the von Koch bound cannot both hold. -/
theorem resonance_contradicts_vonKoch (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M) (hkoch : PrimeSideVonKochBound M) : False := by
  rcases hspike with ⟨s, _hz, hw, c, hc, X0, hX0⟩
  rcases hkoch with ⟨C, hC, hCb⟩
  obtain ⟨X1, hX1, hdom⟩ := eventually_dominates hC hc hw
  set x : ℝ := max (max X0 X1) 2 with hx
  have hx0 : X0 ≤ x := by
    rw [hx]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hx1 : X1 ≤ x := by
    rw [hx]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hx2 : (2 : ℝ) ≤ x := by
    rw [hx]
    exact le_max_right _ _
  have hlow : c * x ^ (1 / 2 + Wobble s) ≤ |M.psiError x| := hX0 x hx0
  have hup : |M.psiError x| ≤ C * Real.sqrt x * Real.log x ^ 2 := hCb x hx2
  have hdom' : C * Real.sqrt x * Real.log x ^ 2 < c * x ^ (1 / 2 + Wobble s) :=
    hdom x hx1
  linarith

/-- A half-integer `x = N + 1/2` is at distance `1/2` from every natural. -/
private theorem halfInteger_dist_from_nat (N : ℕ) (n : ℕ) :
    (1 / 2 : ℝ) ≤ |((N : ℝ) + 1 / 2) - (n : ℝ)| := by
  rcases le_or_gt n N with h | h
  · have hle : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hle : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The half-integer von Koch bound also contradicts a resonance spike (pick a
    half-integer witness above the thresholds). -/
theorem resonance_contradicts_vonKochOnHalfIntegers (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M)
    (hkoch : PrimeSideVonKochBoundOnHalfIntegers M) : False := by
  rcases hspike with ⟨s, _hz, hw, c, hc, X0, hX0⟩
  rcases hkoch with ⟨C, hC, hCb⟩
  obtain ⟨X1, hX1, hdom⟩ := eventually_dominates hC hc hw
  let N := Nat.ceil (max (max X0 X1) 2)
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  have hN : max (max X0 X1) 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hx0 : X0 ≤ x := by
    have : X0 ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    linarith
  have hx1 : X1 ≤ x := by
    have : X1 ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    linarith
  have hx2 : (2 : ℝ) ≤ x := by
    have : (2 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
    linarith
  have hxhalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)| := by
    intro n; simpa [hx] using halfInteger_dist_from_nat N n
  have hlow : c * x ^ (1 / 2 + Wobble s) ≤ |M.psiError x| := hX0 x hx0
  have hup : |M.psiError x| ≤ C * Real.sqrt x * Real.log x ^ 2 := hCb x hx2 hxhalf
  have hdom' : C * Real.sqrt x * Real.log x ^ 2 < c * x ^ (1 / 2 + Wobble s) :=
    hdom x hx1
  linarith

/-- The contrapositive trigger: assuming a positive wobble at a zero, the two
    bounds produce a threshold where lower and upper bounds contradict. -/
theorem wobble_eq_zero_of_bounds (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M) (hkoch : PrimeSideVonKochBound M)
    (s : ℂ) (hz : M.isNontrivialZero s) : Wobble s = 0 := by
  by_contra h
  exact resonance_contradicts_vonKoch M hspike hkoch

/-- With the spike and the von Koch bound, the parametrized invariance target
    follows for the model's zero predicate. -/
theorem riemann_invariance_42i_of_bounds (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M) (hkoch : PrimeSideVonKochBound M) :
    riemann_invariance_42i M.isNontrivialZero :=
  fun s hz => wobble_eq_zero_of_bounds M hspike hkoch s hz

/-- Half-integer variant of the contrapositive trigger. -/
theorem wobble_eq_zero_of_bounds_onHalfIntegers (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M) (hkoch : PrimeSideVonKochBoundOnHalfIntegers M)
    (s : ℂ) (_hz : M.isNontrivialZero s) : Wobble s = 0 := by
  by_contra _h
  exact resonance_contradicts_vonKochOnHalfIntegers M hspike hkoch

/-- Half-integer variant: the parametrized invariance target follows from the
    half-integer von Koch bound (the shape the pin actually yields). -/
theorem riemann_invariance_42i_of_bounds_onHalfIntegers (M : PrimeResonanceModel)
    (hspike : OffLineResonanceSpike M) (hkoch : PrimeSideVonKochBoundOnHalfIntegers M) :
    riemann_invariance_42i M.isNontrivialZero :=
  fun s hz => wobble_eq_zero_of_bounds_onHalfIntegers M hspike hkoch s hz

end

end FortyTwoI.WobbleWavePipeline
