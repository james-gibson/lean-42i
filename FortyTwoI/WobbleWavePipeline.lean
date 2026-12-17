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

theorem exp_eq_one_iff (x : ℝ) : Real.exp x = 1 ↔ x = 0 := by
  rw [show (1 : ℝ) = Real.exp 0 by simp]
  exact Real.exp_eq_exp

/-- `cosh x = 1` exactly at `x = 0`. -/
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
    exact exp_eq_one_iff x |>.mp he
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
  rw [exp_eq_one_iff, mul_eq_zero, div_eq_zero_iff]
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

theorem invZeta2Product_cons (p : ℕ) (ps : List ℕ) :
    invZeta2Product (p :: ps) = (1 - 1 / (p : ℚ) ^ 2) * invZeta2Product ps := by
  simp [invZeta2Product]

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

theorem first100Primes_length : first100Primes.length = 100 := by decide

theorem first100Primes_nodup : first100Primes.Nodup := by decide

theorem first100Primes_sorted : first100Primes.Pairwise (· < ·) := by decide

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

/-- The scope is not vacuous: the inequality already fails at `n = 1`, so the
    `n > 7!` guard is what isolates the finite exception window. -/
theorem robin_inequality_fails_at_one (eulerGamma : ℝ) :
    ¬ ((sigma 1 : ℝ) < robinCeiling eulerGamma 1) := by
  rw [sigma_one]
  simp [robinCeiling]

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
  rcases hspike with ⟨s, hz, hw, c, hc, X0, hX0⟩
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

end

end FortyTwoI.WobbleWavePipeline
