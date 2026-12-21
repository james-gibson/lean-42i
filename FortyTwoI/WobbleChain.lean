import Mathlib
import PrimeNumberTheoremAnd.ZetaBounds

/-!
# Wobble chain: primorial recurrence, margin closure, reverse-RH resonance

Self-contained development of the wobble chain: the horizontal mirror pair,
the 100-prime primorial chain with its Euler product, Robin's `7!` split, the
`[2, π, 7²e]` margin closure, and the reverse-RH resonance envelope.

No `sorry`, no custom `axiom`. The resonance section is conditional on the
named principles `BoundedCoherentResonance` / `OffLineResonanceSpike`, and the
contrapositive is proved: a spike plus the prime-side von Koch envelope forces
zero wobble.
-/

set_option maxRecDepth 10000

namespace FortyTwoI

/-! ### 1. Core Wobble & Quadrature Closure -/

/-- Distance off the critical line Re(s) = 1/2. -/
noncomputable def Wobble (s : ℂ) : ℝ := |s.re - 1 / 2|

lemma wobble_nonneg (s : ℂ) : 0 ≤ Wobble s := abs_nonneg _

/-- Horizontal functional-equation mirror pair (s, 1 - conj s). -/
def mirrorPair (s : ℂ) : ℂ × ℂ := (s, 1 - starRingEnd ℂ s)

/-- Horizontal mirror pairs collapse onto a single coordinate iff Re(s) = 1/2 (Wobble s = 0). -/
theorem mirror_collapse_iff_zero_wobble (s : ℂ) :
    s = 1 - starRingEnd ℂ s ↔ Wobble s = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    unfold Wobble
    have : s.re = 1 / 2 := by linarith
    rw [this, sub_self, abs_zero]
  · intro hw
    unfold Wobble at hw
    have hre : s.re = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp hw)
    apply Complex.ext
    · simp [hre]
      norm_num
    · simp

/-- Exact mirror separation norm: ‖s - (1 - conj s)‖ = 2 * Wobble s. -/
lemma mirror_norm_eq_two_wobble (s : ℂ) :
    ‖s - (1 - starRingEnd ℂ s)‖ = 2 * Wobble s := by
  have hdiff : s - (1 - starRingEnd ℂ s) = ((2 * s.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      ring
    · simp
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  unfold Wobble
  have h1 : 2 * s.re - 1 = 2 * (s.re - 1 / 2) := by ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Gaussian ramification of p = 2: 2 = -i * (1 + i)² and 2π phase closure. -/
theorem gaussian_two_ramification :
    (2 : ℂ) = -Complex.I * (1 + Complex.I) ^ 2 ∧
    Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  constructor
  · ring_nf
    simp [Complex.I_sq]
  · exact Complex.exp_two_pi_mul_I

/-! ### 2. Primorial Recurrence & 100-Prime Chain (Forward & Reversed) -/

namespace PrimorialRecurrence

/-- Sum of divisors σ(n). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- Rational abundance index σ(n) / n. -/
def abundance (n : ℕ) : ℚ := (sigma n : ℚ) / (n : ℚ)

/-- Rational sieve survivor density φ(n) / n. -/
def survivor (n : ℕ) : ℚ := (Nat.totient n : ℚ) / (n : ℚ)

/-- Rank-1 divisor update for adding a fresh coprime prime p. -/
theorem sigma_mul_fresh_prime {n p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime n p) :
    sigma (n * p) = sigma n * (p + 1) := by
  unfold sigma
  have h : ArithmeticFunction.sigma 1 (n * p) =
      ArithmeticFunction.sigma 1 n * ArithmeticFunction.sigma 1 p :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_one_apply] at h
  have hp1 : (∑ d ∈ Nat.divisors p, d) = p + 1 := by
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
    ring
  rw [hp1] at h
  exact h

theorem abundance_mul_fresh_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hcop : Nat.Coprime n p) :
    abundance (n * p) = abundance n * (1 + 1 / (p : ℚ)) := by
  unfold abundance
  rw [sigma_mul_fresh_prime hp hcop]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  field_simp

/-- Rank-1 totient survivor update for adding a fresh coprime prime p. -/
theorem survivor_mul_fresh_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hcop : Nat.Coprime n p) :
    survivor (n * p) = survivor n * (1 - 1 / (p : ℚ)) := by
  unfold survivor
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_ge : 1 ≤ p := hp.one_lt.le
  push_cast [hp_ge]
  field_simp

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  unfold sigma
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
  ring

theorem abundance_prime {p : ℕ} (hp : p.Prime) : abundance p = (p + 1) / p := by
  unfold abundance
  rw [sigma_prime hp]
  push_cast
  ring

theorem survivor_prime {p : ℕ} (hp : p.Prime) :
    survivor p = ((p - 1 : ℕ) : ℚ) / p := by
  unfold survivor
  rw [Nat.totient_prime hp]

/-- The Euler pair at one prime: abundance times survivor is `1 - 1/p²`. -/
theorem euler_pair (p : ℕ) :
    (1 + 1 / (p : ℚ)) * (1 - 1 / (p : ℚ)) = 1 - 1 / (p : ℚ) ^ 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · norm_num
  · have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    field_simp
    ring

/-- The reciprocal pairing: abundance at `2` is the inverse of survivor at `3`.
    It is the consecutive-prime case (`q = p + 1` forces `2, 3`). -/
theorem abundance_two_mul_survivor_three : abundance 2 * survivor 3 = 1 := by
  rw [abundance_prime (by norm_num), survivor_prime (by norm_num)]
  norm_num

/-- The orbit holds exactly one pair of primes: `abundance p * survivor q = 1`
    forces `p = 2` and `q = 3`. It has no predictive freedom. -/
theorem prime_pair_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : abundance p * survivor q = 1) : p = 2 ∧ q = 3 := by
  rw [abundance_prime hp, survivor_prime hq] at h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  field_simp at h
  have hq2 : q = p + 1 := by
    have h1 : (q : ℚ) = (p : ℚ) + 1 := by
      have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        push_cast [hq.one_lt.le]
        ring
      rw [hq1] at h
      nlinarith
    exact_mod_cast h1
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact h2
    · exfalso
      have hp2le := hp.two_le
      rcases hq.eq_two_or_odd with hq2' | hqodd
      · omega
      · omega
  omega

/-- For a twin cluster `p, p + 2` the reciprocal orbit never lands: its value is
    exactly one above the unit by `1/(p(p+2))`, approaching `1` as `p` grows.
    So the orbit carries no location information about the cluster. -/
theorem twin_pair_value {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    abundance p * survivor (p + 2) = 1 + 1 / ((p : ℚ) * (p + 2)) := by
  rw [abundance_prime hp, survivor_prime hp2]
  have h1 : ((p + 2 - 1 : ℕ) : ℚ) = (p : ℚ) + 1 := by
    push_cast [show 1 ≤ p + 2 by omega]
    ring
  rw [h1]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp20 : ((p : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem twin_pair_above_one {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    1 < abundance p * survivor (p + 2) := by
  rw [twin_pair_value hp hp2]
  have hpos : (0 : ℚ) < 1 / ((p : ℚ) * (p + 2)) := by
    have := hp.pos
    positivity
  linarith

/-- The `11, 13` cluster sits at `144/143`. -/
theorem twin_11_13 : abundance 11 * survivor 13 = 144 / 143 := by
  rw [twin_pair_value (by norm_num) (by norm_num)]
  norm_num

/-- The `41, 43` cluster sits at `1764/1763`. -/
theorem twin_41_43 : abundance 41 * survivor 43 = 1764 / 1763 := by
  rw [twin_pair_value (by norm_num) (by norm_num)]
  norm_num

/-! ## The radical

Mathlib owns the radical as `UniqueFactorizationMonoid.radical`, with
`Nat.radical_eq_prod_primeFactors`. The survivor density only sees it, and it
is bounded below by its reciprocal. The abc conjecture is then a named
proposition, not proved. -/

open UniqueFactorizationMonoid

/-- Euler's product form of the survivor density. -/
theorem survivor_eq_prod {n : ℕ} (hn : n ≠ 0) :
    survivor n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ)) := by
  unfold survivor
  rw [Nat.totient_eq_mul_prod_factors]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- The survivor density only sees the radical. -/
theorem survivor_radical {n : ℕ} (hn : n ≠ 0) :
    survivor (radical n) = survivor n := by
  rw [survivor_eq_prod (n := radical n) radical_ne_zero, survivor_eq_prod hn,
    Nat.primeFactors_radical]

/-- The survivor density is at least the reciprocal radical:
    `1 / rad n ≤ survivor n`. From Euler's identity
    `φ(n) · rad(n) = n · ∏(p - 1)` and `∏(p - 1) ≥ 1`. -/
theorem one_div_radical_le_survivor {n : ℕ} (hn : n ≠ 0) :
    (1 : ℚ) / ((radical n : ℕ) : ℚ) ≤ survivor n := by
  unfold survivor
  have hn0 : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrad0 : (0 : ℚ) < ((radical n : ℕ) : ℚ) := by
    exact_mod_cast Nat.radical_pos n
  have hprod_ge : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (1 : ℕ) ≤ ∏ p ∈ s, (p - 1) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ a - 1 := by
        have := (hs a (Finset.mem_insert_self a s)).two_le
        omega
      have ihs : 1 ≤ ∏ p ∈ s, (p - 1) :=
        ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      calc 1 = 1 * 1 := by ring
        _ ≤ (a - 1) * ∏ p ∈ s, (p - 1) := Nat.mul_le_mul ha1 ihs
  have htot := Nat.totient_mul_prod_primeFactors n
  rw [← Nat.radical_eq_prod_primeFactors] at htot
  have hbound : n ≤ Nat.totient n * radical n := by
    rw [htot]
    calc n = n * 1 := by ring
      _ ≤ n * ∏ p ∈ n.primeFactors, (p - 1) :=
          Nat.mul_le_mul_left n
            (hprod_ge n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hboundq : (n : ℚ) ≤ (Nat.totient n : ℚ) * ((radical n : ℕ) : ℚ) := by
    exact_mod_cast hbound
  have hgoal : (1 : ℚ) / ((radical n : ℕ) : ℚ) ≤ (Nat.totient n : ℚ) / n := by
    rw [div_le_iff₀ hrad0, div_mul_eq_mul_div, le_div_iff₀ hn0]
    simpa [mul_comm] using hboundq
  exact hgoal

/-- The abc conjecture in radical form, as a named proposition (not proved). -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((radical (a * b * c) : ℕ)) : ℝ) ^ (1 + ε)

/-- The radical of a prime is the prime. -/
theorem radical_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  rw [Nat.radical_eq_prod_primeFactors, hp.primeFactors, Finset.prod_singleton]

/-- The radical is multiplicative on coprime factors. -/
theorem radical_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    radical (m * n) = radical m * radical n := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]

/-- Pairwise coprime primes have radical equal to their product: prime triples
    are squarefree. -/
theorem radical_eq_self_of_prime_triple {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a.Coprime b) (hbc : b.Coprime c) (hac : a.Coprime c) :
    radical (a * b * c) = a * b * c := by
  rw [radical_mul_of_coprime (hac.mul_left hbc), radical_mul_of_coprime hab,
    radical_prime ha, radical_prime hb, radical_prime hc]

/-- On a prime triple the abc inequality is trivial: `rad(abc) = abc ≥ c`. -/
theorem abc_trivial_of_prime_triple {a b c : ℕ} {ε : ℝ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a.Coprime b) (hbc : b.Coprime c) (hac : a.Coprime c)
    (hε : 0 ≤ ε) :
    (c : ℝ) ≤ 1 * (((radical (a * b * c) : ℕ)) : ℝ) ^ (1 + ε) := by
  rw [radical_eq_self_of_prime_triple ha hb hc hab hbc hac, one_mul]
  push_cast
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha.two_le
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb.two_le
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc.two_le
  have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by nlinarith
  have hc0 : (0 : ℝ) < c := by linarith
  have hbase : (1 : ℝ) ≤ (a : ℝ) * b * c := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (a : ℝ) * b * c := mul_le_mul hab1 (by linarith) zero_le_one (by linarith)
  have hcle : (c : ℝ) ≤ (a : ℝ) * b * c := by
    calc (c : ℝ) = 1 * c := by ring
      _ ≤ (a : ℝ) * b * c := mul_le_mul_of_nonneg_right hab1 hc0.le
  calc (c : ℝ) ≤ (a : ℝ) * b * c := hcle
    _ = ((a : ℝ) * b * c) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ ((a : ℝ) * b * c) ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

/-- Negation form: on a prime triple the radical is at least `c`, so the
    interesting abc case `rad(abc) < c` is impossible. -/
theorem not_radical_lt_of_prime_triple {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a.Coprime b) (hbc : b.Coprime c) (hac : a.Coprime c) :
    ¬ (radical (a * b * c) < c) := by
  rw [radical_eq_self_of_prime_triple ha hb hc hab hbc hac]
  have hab1 : 0 < a * b := Nat.mul_pos ha.pos hb.pos
  exact Nat.not_lt_of_le (Nat.le_mul_of_pos_left c hab1)

/-- Raising the constant cannot hurt: a bound with `K` holds with any `K' ≥ K`. -/
theorem le_mul_rpow_mono {x K K' R : ℝ} (hR : 0 ≤ R) (hK : K ≤ K')
    (h : x ≤ K * R) : x ≤ K' * R := by
  rcases le_or_gt 0 R with hR0 | hR0
  · nlinarith
  · exact absurd hR (not_le.mpr hR0)

/-- The `+1` branch: `K = 2` still holds on prime triples. -/
theorem abc_trivial_of_prime_triple_two {a b c : ℕ} {ε : ℝ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a.Coprime b) (hbc : b.Coprime c) (hac : a.Coprime c)
    (hε : 0 ≤ ε) :
    (c : ℝ) ≤ 2 * (((radical (a * b * c) : ℕ)) : ℝ) ^ (1 + ε) :=
  le_mul_rpow_mono (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    (abc_trivial_of_prime_triple ha hb hc hab hbc hac hε)

/-- The `-1` branch is the null branch: `K = 0` fails for any positive `c`. -/
theorem abc_null_branch_fails {c R : ℝ} (hc : 0 < c) : ¬ (c ≤ 0 * R) := by
  intro h
  nlinarith

/-! ## Why `a = 1` cannot be excluded -/

theorem radical_72 : radical 72 = 6 := by
  rw [show 72 = 8 * 9 by norm_num,
    radical_mul_of_coprime (by norm_num : Nat.Coprime 8 9)]
  have h8 : radical 8 = 2 := by
    rw [Nat.radical_eq_prod_primeFactors, show 8 = 2 ^ 3 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 2)]
    simp
  have h9 : radical 9 = 3 := by
    rw [Nat.radical_eq_prod_primeFactors, show 9 = 3 ^ 2 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 3)]
    simp
  rw [h8, h9]

/-- The witness `1 + 8 = 9`: the radical `6` is below `9`, so the exponent `1`
    alone is false and `1 + ε` is necessary. Excluding `a = 1` would lose it. -/
theorem not_le_radical_one_eight_nine : ¬ ((9 : ℕ) ≤ radical (1 * 8 * 9)) := by
  rw [show 1 * 8 * 9 = 72 by norm_num, radical_72]
  norm_num

/-- The restricted variant with `1 < a` and `1 < b`. It is *weaker* than
    `ABCConjecture`: the unrestricted statement implies it, never conversely. -/
def ABCConjectureNoOne : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 1 < a → 1 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((radical (a * b * c) : ℕ)) : ℝ) ^ (1 + ε)

theorem ABCConjecture_implies_noOne (h : ABCConjecture) : ABCConjectureNoOne := by
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := h ε hε
  refine ⟨K, hK, fun a b c ha hb hc hsum hcop => ?_⟩
  exact hbound a b c (by omega) (by omega) hc hsum hcop

/-- The radical of a triple of powers is at most the triple itself:
    `rad (a^x · b^y · c^z) ≤ a · b · c` for nonzero `a, b, c`. -/
theorem rad_pow_dvd {a b c x y z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    radical (a ^ x * b ^ y * c ^ z) ≤ a * b * c := by
  have h1 : radical (a ^ x * b ^ y * c ^ z) ∣
      radical (a ^ x) * radical (b ^ y) * radical (c ^ z) := by
    have h12 : radical ((a ^ x * b ^ y) * c ^ z) ∣
        radical (a ^ x * b ^ y) * radical (c ^ z) := radical_mul_dvd
    have h3 : radical (a ^ x * b ^ y) ∣ radical (a ^ x) * radical (b ^ y) := radical_mul_dvd
    exact h12.trans (mul_dvd_mul_right h3 _)
  have h2 : radical (a ^ x) * radical (b ^ y) * radical (c ^ z) ∣
      radical a * radical b * radical c := by
    have hx : radical (a ^ x) ∣ radical a := radical_pow_dvd
    have hy : radical (b ^ y) ∣ radical b := radical_pow_dvd
    have hz : radical (c ^ z) ∣ radical c := radical_pow_dvd
    exact mul_dvd_mul (mul_dvd_mul hx hy) hz
  have hpos : 0 < radical a * radical b * radical c :=
    Nat.mul_pos (Nat.mul_pos (Nat.radical_pos a) (Nat.radical_pos b)) (Nat.radical_pos c)
  have hle : radical (a ^ x * b ^ y * c ^ z) ≤ radical a * radical b * radical c :=
    Nat.le_of_dvd hpos (h1.trans h2)
  have ha' : radical a ≤ a := Nat.radical_le_self_iff.mpr ha
  have hb' : radical b ≤ b := Nat.radical_le_self_iff.mpr hb
  have hc' : radical c ≤ c := Nat.radical_le_self_iff.mpr hc
  calc radical (a ^ x * b ^ y * c ^ z) ≤ radical a * radical b * radical c := hle
    _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc'

set_option maxHeartbeats 1000000 in
/-- Effective abc bounds the exponent: if `c^n ≤ K · (abc)^(1+ε)` and
    `abc ≤ c³`, then `c^(n - 3 - 3ε) ≤ K`. -/
theorem exponent_bound_of_abc {a b c n : ℕ} {K ε : ℝ}
    (hK : 0 < K) (hc : 0 < (c : ℝ)) (hε0 : 0 ≤ ε)
    (habc : ((a * b * c : ℕ) : ℝ) ≤ (c : ℝ) ^ 3)
    (h : (c : ℝ) ^ n ≤ K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε)) :
    (c : ℝ) ^ ((n : ℝ) - 3 - 3 * ε) ≤ K := by
  have hε : (0 : ℝ) ≤ 1 + ε := by linarith
  have hstep : ((a * b * c : ℕ) : ℝ) ^ (1 + ε) ≤ (c : ℝ) ^ (3 + 3 * ε) := by
    calc ((a * b * c : ℕ) : ℝ) ^ (1 + ε) ≤ ((c : ℝ) ^ 3) ^ (1 + ε) := by
          exact Real.rpow_le_rpow (by positivity) habc hε
      _ = (c : ℝ) ^ (3 + 3 * ε) := by
          rw [show (c : ℝ) ^ 3 = (c : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast _ _).symm,
            ← Real.rpow_mul hc.le]
          congr 1
          ring
  have hn' : (c : ℝ) ^ (n : ℝ) ≤ K * (c : ℝ) ^ (3 + 3 * ε) := by
    calc (c : ℝ) ^ (n : ℝ) = (c : ℝ) ^ n := Real.rpow_natCast _ _
      _ ≤ K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε) := h
      _ ≤ K * (c : ℝ) ^ (3 + 3 * ε) := by
          exact mul_le_mul_of_nonneg_left hstep hK.le
  have hd : (0 : ℝ) < (c : ℝ) ^ (3 + 3 * ε) := Real.rpow_pos_of_pos hc _
  have harith : (n : ℝ) - 3 - 3 * ε = (n : ℝ) - (3 + 3 * ε) := by ring
  rw [harith, Real.rpow_sub hc, div_le_iff₀ hd]
  exact hn'

set_option maxHeartbeats 1000000 in
/-- The conditional bridge on a Fermat triple: with `a, b ≤ c`, an effective abc
    bound of exponent `1 + ε` bounds the exponent of `c`. -/
theorem fermat_exponent_bound_of_abc {a b c n : ℕ} {K ε : ℝ}
    (hK : 0 < K) (hc : 0 < (c : ℝ)) (hε0 : 0 ≤ ε) (hac : a ≤ c) (hbc : b ≤ c)
    (h : (c : ℝ) ^ n ≤ K * ((a * b * c : ℕ) : ℝ) ^ (1 + ε)) :
    (c : ℝ) ^ ((n : ℝ) - 3 - 3 * ε) ≤ K := by
  apply exponent_bound_of_abc hK hc hε0 _ h
  have habc : ((a * b * c : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * (c : ℝ) := by push_cast; ring
  rw [habc]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := hc.le
  have hac' : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
  have hbc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
  calc (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ ((c : ℝ) * (c : ℝ)) * (c : ℝ) := by
        apply mul_le_mul _ le_rfl hc0 (by positivity)
        exact mul_le_mul hac' hbc' hb0 hc0
    _ = (c : ℝ) ^ 3 := by ring

/-! ## Primality at the edges: `1` and the complex plane -/

/-- `1` passes the "divisible only by itself" test: every divisor of `1` is `1`.
    That is why the modern definition carries the separate clause `1 < p`. -/
theorem one_only_dvd_self : ∀ m : ℕ, m ∣ 1 → m = 1 :=
  fun m h => Nat.dvd_one.mp h

/-- The test alone does not define primality. -/
theorem not_prime_one : ¬ Nat.Prime 1 :=
  Nat.not_prime_one

/-- In `ℂ` the indivisibility intuition collapses completely: every nonzero
    complex number is a unit, so `2` factors into non-obstructions. -/
theorem complex_two_factorization : (2 : ℂ) = (1 + Complex.I) * (1 - Complex.I) := by
  have hI : Complex.I ^ 2 = -1 := by
    rw [sq, Complex.I_mul_I]
  calc (2 : ℂ) = 1 - Complex.I ^ 2 := by rw [hI]; norm_num
    _ = (1 + Complex.I) * (1 - Complex.I) := by ring

theorem complex_two_not_prime : ¬ Prime (2 : ℂ) := by
  intro h
  exact h.not_isUnit (isUnit_iff_ne_zero.mpr (by norm_num))

/-- In the Gaussian integers `ℤ[i]` the prime `2` ramifies (`2 = -i·(1+i)²`) and
    is not prime: a prime natural number is prime in `ℤ[i]` iff it is `3` mod `4`. -/
theorem gaussian_two_not_prime : ¬ Prime (2 : GaussianInt) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro h
  have h2 : 2 % 4 = 3 := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 2).mp h
  norm_num at h2

/-- `5` is prime as a natural number... -/
theorem five_prime_nat : Nat.Prime 5 := by norm_num

/-- ...but not in `ℤ[i]`: the ring enlargement un-primes it. -/
theorem five_not_prime_gaussian : ¬ Prime (5 : GaussianInt) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have h2 : 5 % 4 = 3 := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 5).mp h
  norm_num at h2

/-- The concrete split `5 = (2 + i)(2 - i)`. -/
theorem five_gaussian_factorization :
    (5 : GaussianInt) = ⟨2, 1⟩ * ⟨2, -1⟩ := by
  ext <;> norm_num

/-- `3` survives the enlargement: `3 ≡ 3 mod 4`, so it stays prime. -/
theorem three_prime_gaussian : Prime (3 : GaussianInt) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr (by norm_num)

/-- `ℤ` has two units, `±1`: two rotations to tumble with. -/
theorem int_isUnit_iff (n : ℤ) : IsUnit n ↔ n = 1 ∨ n = -1 :=
  Int.isUnit_iff

/-- `ℤ[i]` adds the two imaginary units, so there are four. -/
theorem gaussian_units_include_i :
    IsUnit (⟨0, 1⟩ : GaussianInt) ∧ IsUnit (⟨0, -1⟩ : GaussianInt) := by
  constructor
  · exact isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> norm_num⟩
  · exact isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> norm_num⟩

/-- In `ℂ` every nonzero value is a unit: the tumble group is the full circle. -/
theorem complex_isUnit_iff (z : ℂ) : IsUnit z ↔ z ≠ 0 :=
  isUnit_iff_ne_zero

/-- `π` is a unit of `ℂ`: "splitting by π" is dividing by a unit, so it cannot
    change a factorization - and it never enters `ℤ`, where Beal lives. -/
theorem isUnit_pi : IsUnit (Real.pi : ℂ) :=
  isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Beal's equation with pairwise coprime prime bases: parity already forces one
    of them to be `2`. This is a fragment, not a solution - the conjecture is
    claimed upstream and not verified here. -/
theorem beal_prime_parity {A B C x y z : ℕ} (hA : A.Prime) (hB : B.Prime)
    (hC : C.Prime) (h : A ^ x + B ^ y = C ^ z) : A = 2 ∨ B = 2 ∨ C = 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨hA2, hB2, hC2⟩ := hc
  have hAm : A % 2 = 1 := (hA.eq_two_or_odd).resolve_left hA2
  have hBm : B % 2 = 1 := (hB.eq_two_or_odd).resolve_left hB2
  have hCm : C % 2 = 1 := (hC.eq_two_or_odd).resolve_left hC2
  have hAo : Odd (A ^ x) := (Nat.odd_iff.mpr hAm).pow
  have hBo : Odd (B ^ y) := (Nat.odd_iff.mpr hBm).pow
  have hCo : Odd (C ^ z) := (Nat.odd_iff.mpr hCm).pow
  have hEven : Even (A ^ x + B ^ y) := hAo.add_odd hBo
  rw [h] at hEven
  rw [Nat.even_iff] at hEven
  rw [Nat.odd_iff] at hCo
  omega

/-! ## Why the exponent `2` is the circle

`n = 2` is the only exponent with solutions, and it is the circle: a
Pythagorean triple normalizes to a point of the unit circle, and every angle
gives one. That is where `π` enters.
-/

theorem pythagorean_example : (3 : ℕ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  norm_num

/-- A Pythagorean triple is a rational point of the unit circle. -/
theorem pythagorean_on_circle {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2)
    (hc : (c : ℝ) ≠ 0) :
    ((a : ℝ) / c) ^ 2 + ((b : ℝ) / c) ^ 2 = 1 := by
  have h' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast h
  field_simp
  nlinarith

/-- Every angle gives a point of the circle: `π` is the angle of the `n = 2` case. -/
theorem circle_from_angle (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

/-! ### How many answers Fermat has

For positive integers it is not "a few": `n = 2` has infinitely many, and
`n ≥ 3` has none. The scaled triples witness the first; the second is FLT. -/

/-- `n = 2` has infinitely many: every scaling of `3, 4, 5`. -/
theorem pythagorean_family (k : ℕ) : (3 * k) ^ 2 + (4 * k) ^ 2 = (5 * k) ^ 2 := by
  ring

/-- Over the reals, Fermat is false for every positive exponent - including
    `π * e`. The integer condition is the whole content of FLT. -/
theorem real_fermat_has_solution (n : ℝ) (hn : 0 < n) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ n + b ^ n = c ^ n := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hn0 : n ≠ 0 := hn.ne'
  have hpow : (2 ^ (-1 / n)) ^ n = (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul h2.le]
    have h : -1 / n * n = -1 := by field_simp
    rw [h, Real.rpow_neg h2.le]
    norm_num
  refine ⟨2 ^ (-1 / n), 2 ^ (-1 / n), 1, Real.rpow_pos_of_pos h2 _, Real.rpow_pos_of_pos h2 _,
    by norm_num, ?_⟩
  rw [hpow, Real.one_rpow]
  norm_num

/-- `n = 4` has none (Mathlib, by infinite descent). -/
theorem no_solution_four : FermatLastTheoremFor 4 :=
  fermatLastTheoremFour

/-- FLT for `m` gives FLT for every multiple of `m`: a solution at `n = m * k`
    is one at `m` on the `k`-th powers. So it suffices to solve `n = 4` and the
    odd primes. -/
theorem flt_of_dvd {m n : ℕ} (hm : FermatLastTheoremFor m) (hdvd : m ∣ n) :
    FermatLastTheoremFor n := by
  obtain ⟨k, rfl⟩ := hdvd
  intro a b c ha hb hc heq
  exact hm (a ^ k) (b ^ k) (c ^ k) (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    (pow_ne_zero _ hc) (by simpa only [mul_comm m k, pow_mul] using heq)

/-- Hence every exponent divisible by `4` is already settled. -/
theorem flt_of_four_dvd {n : ℕ} (h : 4 ∣ n) : FermatLastTheoremFor n :=
  flt_of_dvd fermatLastTheoremFour h

/-- The `√2` kernel of the `n = 4` descent: no nonzero integer has `x² = 2y²`.
    Equivalently, `√2` is irrational - which is what rules out the even leg of
    a Pythagorean triangle being a square. -/
theorem two_mul_sq_not_sq : ∀ x y : ℕ, y ≠ 0 → x ^ 2 ≠ 2 * y ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hy h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
      omega
    have h2x : 2 ∣ x ^ 2 := ⟨y ^ 2, by omega⟩
    have hx2 : 2 ∣ x := Nat.Prime.dvd_of_dvd_pow (by norm_num) h2x
    obtain ⟨x', rfl⟩ := hx2
    have hy2 : y ^ 2 = 2 * x' ^ 2 := by
      ring_nf at h ⊢
      omega
    have hy2' : 2 ∣ y ^ 2 := ⟨x' ^ 2, by omega⟩
    have hydvd : 2 ∣ y := Nat.Prime.dvd_of_dvd_pow (by norm_num) hy2'
    obtain ⟨y', rfl⟩ := hydvd
    have hx' : x' ≠ 0 := by
      rintro rfl
      simp at hy2
      omega
    have hy' : y' ≠ 0 := by
      rintro rfl
      omega
    exact ih x' (by omega) y' hy' (by ring_nf at hy2 ⊢; omega)

/-- The cube mechanic: `x³ + y³` factors over `ℤ[ω]`. -/
theorem sum_cubes_factor (x y : ℤ) :
    x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by
  ring

/-- Cubic residues modulo `9` are `0`, `1` or `8 = -1`: the mod-`9` lock. -/
theorem cube_mod_nine (x : ZMod 9) : x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 8 := by
  fin_cases x <;> decide

/-- The `n = 3` Fermat kernel: if none of `a`, `b`, `c` is divisible by `3`,
    their cubes sit at `±1` mod `9`, and no sum of two of those is again `±1`.
    So a solution of `a³ + b³ = c³` has one of the three divisible by `3`. -/
theorem fermat_three_three_dvd {a b c : ℕ} (h : a ^ 3 + b ^ 3 = c ^ 3) :
    3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb, hc⟩ := hcon
  have hsum : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 3 = (c : ZMod 9) ^ 3 := by
    have hcast : ((a ^ 3 + b ^ 3 : ℕ) : ZMod 9) = ((c ^ 3 : ℕ) : ZMod 9) := by rw [h]
    push_cast at hcast
    exact hcast
  have hne : ∀ n : ℕ, ¬ 3 ∣ n → (n : ZMod 9) ^ 3 ≠ 0 := by
    intro n hn h0
    apply hn
    have h9 : 9 ∣ n ^ 3 := by
      rw [← ZMod.natCast_eq_zero_iff (n ^ 3) 9]
      push_cast
      exact h0
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Dvd.dvd.trans (by norm_num : (3 : ℕ) ∣ 9) h9)
  have ha' : (a : ZMod 9) ^ 3 = 1 ∨ (a : ZMod 9) ^ 3 = 8 := by
    rcases cube_mod_nine (a : ZMod 9) with h0 | h0 | h0
    · exact absurd h0 (hne a ha)
    · exact Or.inl h0
    · exact Or.inr h0
  have hb' : (b : ZMod 9) ^ 3 = 1 ∨ (b : ZMod 9) ^ 3 = 8 := by
    rcases cube_mod_nine (b : ZMod 9) with h0 | h0 | h0
    · exact absurd h0 (hne b hb)
    · exact Or.inl h0
    · exact Or.inr h0
  have hc' : (c : ZMod 9) ^ 3 = 1 ∨ (c : ZMod 9) ^ 3 = 8 := by
    rcases cube_mod_nine (c : ZMod 9) with h0 | h0 | h0
    · exact absurd h0 (hne c hc)
    · exact Or.inl h0
    · exact Or.inr h0
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc' <;>
    rw [ha', hb', hc'] at hsum <;> exact absurd hsum (by decide)

/-- For odd `n`, `a + b` divides `a^n + b^n` (the alternating factor). -/
theorem add_dvd_of_odd_pow {a b n : ℕ} (hn : Odd n) : a + b ∣ a ^ n + b ^ n := by
  have h : ((a : ℤ) - (-(b : ℤ))) ∣ (a : ℤ) ^ n - (-(b : ℤ)) ^ n :=
    sub_dvd_pow_sub_pow _ _ _
  rw [show (a : ℤ) - -(b : ℤ) = ((a + b : ℕ) : ℤ) by push_cast; ring] at h
  rw [hn.neg_pow, sub_neg_eq_add, ← Int.natCast_pow, ← Int.natCast_pow,
    ← Int.natCast_add] at h
  exact Int.natCast_dvd_natCast.mp h

/-- A nonzero criterion: any odd-exponent Fermat solution forces `a + b ∣ c^n`. -/
theorem add_dvd_of_fermat {a b c n : ℕ} (hn : Odd n) (h : a ^ n + b ^ n = c ^ n) :
    a + b ∣ c ^ n := by
  rw [← h]
  exact add_dvd_of_odd_pow hn

/-- It suffices to fight the primes: FLT for every prime exponent (and `4`)
    gives FLT for every `n ≥ 3`, since each such `n` has a prime divisor or
    is divisible by `4`. -/
theorem flt_of_prime_cases (hprime : ∀ p : ℕ, p.Prime → FermatLastTheoremFor p) :
    ∀ n : ℕ, 3 ≤ n → FermatLastTheoremFor n := by
  intro n hn
  by_cases h4 : 4 ∣ n
  · exact flt_of_four_dvd h4
  · by_cases h2 : 2 ∣ n
    · have hn2 : n / 2 ≠ 1 := by
        rintro h
        rcases h2 with ⟨k, rfl⟩
        omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn2
      have hp2 : p ≠ 2 := by
        rintro rfl
        apply h4
        obtain ⟨k, hk⟩ := h2
        obtain ⟨j, hj⟩ := hpd
        have hk2 : n / 2 = k := by omega
        exact ⟨j, by omega⟩
      exact flt_of_dvd (hprime p hp) (hpd.trans (Nat.div_dvd_of_dvd h2))
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact h2 hpd
      exact flt_of_dvd (hprime p hp) hpd

/-- In any Fermat solution for `n ≥ 3`, one of the three values is zero. -/
theorem solution_has_zero (hprime : ∀ p : ℕ, p.Prime → FermatLastTheoremFor p)
    {n : ℕ} (hn : 3 ≤ n) {a b c : ℕ} (heq : a ^ n + b ^ n = c ^ n) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra h
  push_neg at h
  have hflt : ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n :=
    flt_of_prime_cases hprime n hn
  exact hflt a b c h.1 h.2.1 h.2.2 heq

/-! ### Beal implies Fermat

Beal's conjecture is the equal-exponent-included generalization: if
`a ^ x + b ^ y = c ^ z` with all exponents at least three always has a common
prime divisor, then `a ^ n + b ^ n = c ^ n` has no positive solution. -/

/-- Beal's conjecture as a proposition. -/
def BealStatement : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

/-- The common-prime form is the `gcd > 1` form: a solution has a common prime
    divisor exactly when the triple's nested gcd exceeds one. -/
theorem beal_iff_gcd_gt_one :
    BealStatement ↔
      ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ x → 3 ≤ y → 3 ≤ z →
        a ^ x + b ^ y = c ^ z → 1 < Nat.gcd (Nat.gcd a b) c := by
  constructor
  · rintro h a b c x y z ha hb hc hx hy hz heq
    obtain ⟨p, hp, hpa, hpb, hpc⟩ := h a b c x y z ha hb hc hx hy hz heq
    have hpg : p ∣ Nat.gcd (Nat.gcd a b) c :=
      Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpc
    have hg0 : 0 < Nat.gcd (Nat.gcd a b) c :=
      Nat.gcd_pos_of_pos_left c (Nat.gcd_pos_of_pos_left b ha)
    have h2 : 2 ≤ p := hp.two_le
    have := Nat.le_of_dvd hg0 hpg
    omega
  · rintro h a b c x y z ha hb hc hx hy hz heq
    have hg : 1 < Nat.gcd (Nat.gcd a b) c := h a b c x y z ha hb hc hx hy hz heq
    obtain ⟨p, hp, hpd⟩ :=
      Nat.exists_prime_and_dvd (by omega : Nat.gcd (Nat.gcd a b) c ≠ 1)
    have hpab : p ∣ Nat.gcd a b := hpd.trans (Nat.gcd_dvd_left _ _)
    exact ⟨p, hp, hpab.trans (Nat.gcd_dvd_left a b),
      hpab.trans (Nat.gcd_dvd_right a b), hpd.trans (Nat.gcd_dvd_right _ _)⟩

/-- Beal implies Fermat: the equal-exponent case, after factoring out the
    common divisor so the primitive triple is reached. -/
theorem flt_of_beal (h : BealStatement) {n : ℕ} (hn : 3 ≤ n) :
    FermatLastTheoremFor n := by
  intro a b c ha hb hc heq
  set g : ℕ := Nat.gcd (Nat.gcd a b) c with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    intro h0
    rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at h0
    exact ha h0.1.1
  have hga : g ∣ a :=
    (Nat.gcd_dvd_left (Nat.gcd a b) c).trans (Nat.gcd_dvd_left a b)
  have hgb : g ∣ b :=
    (Nat.gcd_dvd_left (Nat.gcd a b) c).trans (Nat.gcd_dvd_right a b)
  have hgc : g ∣ c := Nat.gcd_dvd_right (Nat.gcd a b) c
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
  have heq' : (a / g) ^ n + (b / g) ^ n = (c / g) ^ n := by
    have ha' : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
    have hb' : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
    have hc' : c = g * (c / g) := (Nat.mul_div_cancel' hgc).symm
    have h2 := heq
    rw [ha', hb', hc', mul_pow, mul_pow, mul_pow, ← mul_add] at h2
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hgpos n) h2
  have hpa : a / g ≠ 0 := fun h0 => ha (by
    rw [show a = g * (a / g) from (Nat.mul_div_cancel' hga).symm, h0, mul_zero])
  have hpb : b / g ≠ 0 := fun h0 => hb (by
    rw [show b = g * (b / g) from (Nat.mul_div_cancel' hgb).symm, h0, mul_zero])
  have hpc : c / g ≠ 0 := fun h0 => hc (by
    rw [show c = g * (c / g) from (Nat.mul_div_cancel' hgc).symm, h0, mul_zero])
  obtain ⟨p, hp, h1, h2, h3⟩ :=
    h (a / g) (b / g) (c / g) n n n (Nat.pos_of_ne_zero hpa)
      (Nat.pos_of_ne_zero hpb) (Nat.pos_of_ne_zero hpc) hn hn hn heq'
  have hcop : Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) = 1 := by
    rw [Nat.gcd_div hga hgb, Nat.gcd_div (Nat.gcd_dvd_left (Nat.gcd a b) c) hgc, ← hg,
      Nat.div_self hgpos]
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3)

/-- The relative slope of the parity shadow: exactly half of the range is even. -/
theorem card_even_range (n : ℕ) :
    ((Finset.range n).filter Even).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem
        (fun hmem => Nat.lt_irrefl n (Finset.mem_range.mp (Finset.mem_of_mem_filter _ hmem))),
        ih]
      rcases h with ⟨k, hk⟩
      omega
    · rw [ih]
      rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
      omega

/-- At infinity the parity shadow collapses: `⊤` is both even and odd. -/
theorem top_even_and_odd : Even (⊤ : WithTop ℕ) ∧ Odd (⊤ : WithTop ℕ) := by
  constructor
  · exact ⟨⊤, by simp⟩
  · exact ⟨⊤, by simp⟩

/-- At infinity `±1` changes nothing: `⊤ ± 1 = ⊤`, never `0`. The infinity is
    absorbing. -/
theorem top_pm_one :
    ((⊤ : WithTop ℕ) + 1 = ⊤) ∧ ((⊤ : WithTop ℕ) - 1 = ⊤) ∧ (⊤ : WithTop ℕ) ≠ 0 := by
  refine ⟨by simp, by simp, WithTop.top_ne_coe⟩

/-- Infinity has no strict predecessor: the only `m` with `m + 1 = ⊤` is `⊤`
    itself. So `⊤ - 1` cannot grab an item - it returns the same point. -/
theorem no_strict_pred_top : ¬∃ m : WithTop ℕ, m < ⊤ ∧ m + 1 = ⊤ := by
  rintro ⟨m, hlt, hm⟩
  cases m with
  | coe n => exact WithTop.coe_ne_top hm
  | top => exact lt_irrefl ⊤ hlt

/-- The only route back to zero from infinity is inversion: `⊤⁻¹ = 0`. -/
theorem top_inv_eq_zero : (⊤ : ENNReal)⁻¹ = 0 :=
  ENNReal.inv_top

/-- Inversion swaps the two ends of the circle: `0` and `∞` are antipodal,
    paired by the involution. -/
theorem inv_swaps_zero_top : (0 : ENNReal)⁻¹ = ⊤ ∧ (⊤ : ENNReal)⁻¹ = 0 :=
  ⟨ENNReal.inv_zero, ENNReal.inv_top⟩

/-- And the full circle acts transitively on the nonzero plane: with that much
    tumble there is nothing left to observe. -/
theorem complex_units_transitive {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ u : ℂ, IsUnit u ∧ u * z = w :=
  ⟨w / z, isUnit_iff_ne_zero.mpr (div_ne_zero hw hz), by field_simp⟩

def primorial (ps : List ℕ) : ℕ := ps.prod

def abundanceProduct (ps : List ℕ) : ℚ :=
  (ps.map (fun p => 1 + 1 / (p : ℚ))).prod

theorem abundanceProduct_cons (p : ℕ) (ps : List ℕ) :
    abundanceProduct (p :: ps) = (1 + 1 / (p : ℚ)) * abundanceProduct ps := by
  simp [abundanceProduct]

def survivorProduct (ps : List ℕ) : ℚ :=
  (ps.map (fun p => 1 - 1 / (p : ℚ))).prod

theorem survivorProduct_cons (p : ℕ) (ps : List ℕ) :
    survivorProduct (p :: ps) = (1 - 1 / (p : ℚ)) * survivorProduct ps := by
  simp [survivorProduct]

/-- Partial Euler product for 1 / ζ(2) = 6 / π²: ∏_{p ∈ ps} (1 - 1/p²). -/
def invZeta2Product (ps : List ℕ) : ℚ :=
  (ps.map (fun p => 1 - 1 / ((p : ℚ) ^ 2))).prod

theorem invZeta2Product_cons (p : ℕ) (ps : List ℕ) :
    invZeta2Product (p :: ps) = (1 - 1 / (p : ℚ) ^ 2) * invZeta2Product ps := by
  simp [invZeta2Product]

lemma coprime_primorial_of_not_mem {ps : List ℕ} {p : ℕ}
    (hprime : ∀ q ∈ ps, q.Prime) (hp : p.Prime) (hnot : p ∉ ps) :
    Nat.Coprime (primorial ps) p := by
  induction ps with
  | nil => simp [primorial]
  | cons q qs ih =>
    rw [primorial, List.prod_cons]
    have hq : q.Prime := hprime q (by simp)
    have hpq : q ≠ p := by
      rintro rfl
      exact hnot (by simp)
    have hcq : q.Coprime p := (Nat.coprime_primes hq hp).mpr hpq
    have hih : Nat.Coprime (primorial qs) p :=
      ih (fun r hr => hprime r (by simp [hr])) (fun h => hnot (by simp [h]))
    exact Nat.Coprime.mul_left hcq hih

theorem abundance_primorial :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → ps.Nodup →
      abundance (primorial ps) = abundanceProduct ps
  | [], _, _ => by
      simp [primorial, abundanceProduct, abundance, sigma]
  | p :: ps, hprime, hnodup => by
      rw [List.nodup_cons] at hnodup
      have hp : p.Prime := hprime p (by simp)
      have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      have hcop := coprime_primorial_of_not_mem hps_prime hp hnodup.1
      have hne_zero : primorial ps ≠ 0 :=
        List.prod_ne_zero fun h => (hps_prime 0 h).ne_zero rfl
      show abundance (p * primorial ps) = abundanceProduct (p :: ps)
      rw [mul_comm p (primorial ps),
          abundance_mul_fresh_prime (n := primorial ps) hne_zero hp hcop,
          abundance_primorial hps_prime hnodup.2,
          abundanceProduct_cons, mul_comm]

theorem survivor_primorial :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → ps.Nodup →
      survivor (primorial ps) = survivorProduct ps
  | [], _, _ => by
      simp [primorial, survivorProduct, survivor]
  | p :: ps, hprime, hnodup => by
      rw [List.nodup_cons] at hnodup
      have hp : p.Prime := hprime p (by simp)
      have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      have hcop := coprime_primorial_of_not_mem hps_prime hp hnodup.1
      have hne_zero : primorial ps ≠ 0 :=
        List.prod_ne_zero fun h => (hps_prime 0 h).ne_zero rfl
      show survivor (p * primorial ps) = survivorProduct (p :: ps)
      rw [mul_comm p (primorial ps),
          survivor_mul_fresh_prime (n := primorial ps) hne_zero hp hcop,
          survivor_primorial hps_prime hnodup.2,
          survivorProduct_cons, mul_comm]

theorem abundance_mul_survivor_eq_invZeta2 :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → ps.Nodup →
      abundance (primorial ps) * survivor (primorial ps) = invZeta2Product ps
  | [], _, _ => by
      simp [primorial, abundance, sigma, survivor, invZeta2Product]
  | p :: ps, hprime, hnodup => by
      rw [List.nodup_cons] at hnodup
      have hp : p.Prime := hprime p (by simp)
      have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
      have hcop := coprime_primorial_of_not_mem hps_prime hp hnodup.1
      have hne_zero : primorial ps ≠ 0 :=
        List.prod_ne_zero fun h => (hps_prime 0 h).ne_zero rfl
      show abundance (p * primorial ps) * survivor (p * primorial ps) =
        invZeta2Product (p :: ps)
      rw [mul_comm p (primorial ps),
          abundance_mul_fresh_prime (n := primorial ps) hne_zero hp hcop,
          survivor_mul_fresh_prime (n := primorial ps) hne_zero hp hcop]
      have ih := abundance_mul_survivor_eq_invZeta2 hps_prime hnodup.2
      calc
        (abundance (primorial ps) * (1 + 1 / (p : ℚ))) *
            (survivor (primorial ps) * (1 - 1 / (p : ℚ)))
          = (1 - 1 / ((p : ℚ) ^ 2)) *
              (abundance (primorial ps) * survivor (primorial ps)) := by ring
        _ = (1 - 1 / ((p : ℚ) ^ 2)) * invZeta2Product ps := by rw [ih]
        _ = invZeta2Product (p :: ps) := by rw [invZeta2Product_cons]

/-- First 100 primes (p₁ = 2 through p₁₀₀ = 541). -/
def first100Primes : List ℕ :=
  [   2,   3,   5,   7,  11,  13,  17,  19,  23,  29,
     31,  37,  41,  43,  47,  53,  59,  61,  67,  71,
     73,  79,  83,  89,  97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
    233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
    353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541 ]

/-- Descending alternative ordering (541 down to 2). -/
def first100PrimesRev : List ℕ := first100Primes.reverse

theorem first100Primes_length : first100Primes.length = 100 := by decide

theorem first100Primes_all_prime : ∀ p ∈ first100Primes, p.Prime := by
  have h : first100Primes.all (fun p => decide p.Prime) = true := by decide
  simpa using h

theorem first100Primes_nodup : first100Primes.Nodup := by decide

theorem first100PrimesRev_all_prime : ∀ p ∈ first100PrimesRev, p.Prime :=
  fun p hp => first100Primes_all_prime p (List.mem_reverse.mp hp)

theorem first100PrimesRev_nodup : first100PrimesRev.Nodup :=
  List.nodup_reverse.mpr first100Primes_nodup

/-- Exact rational values across the initial 2 → 3 → 5 → 7 → 11 chain. -/
theorem primorial_initial_chain_values :
    abundance 2 = 3 / 2 ∧
    abundance 6 = 2 ∧
    abundance 30 = 12 / 5 ∧
    abundance 210 = 96 / 35 ∧
    abundance 2310 = 1152 / 385 := by
  have h2 : sigma 2 = 3 := by decide
  have h6 : sigma 6 = 12 := by decide
  have h30 : sigma 30 = 72 := by decide
  have h210 : sigma 210 = 576 := by decide
  have h2310 : sigma 2310 = 6912 := by decide
  unfold abundance
  rw [h2, h6, h30, h210, h2310]
  norm_num

theorem invZeta2Product_append (ps : List ℕ) (p : ℕ) :
    invZeta2Product (ps ++ [p]) =
      invZeta2Product ps * (1 - 1 / (p : ℚ) ^ 2) := by
  simp [invZeta2Product, List.prod_append]

/-- Forward/Reverse directional cancellation for invZeta2Product. -/
theorem invZeta2Product_reverse : ∀ ps : List ℕ,
    invZeta2Product ps.reverse = invZeta2Product ps
  | [] => rfl
  | p :: ps => by
      rw [List.reverse_cons, invZeta2Product_append, invZeta2Product_reverse ps,
        invZeta2Product_cons, mul_comm]

theorem directional_wave_cancellation (ps : List ℕ) :
    invZeta2Product ps - invZeta2Product ps.reverse = 0 := by
  rw [invZeta2Product_reverse, sub_self]

/-- Exact residual gap between the finite prime product and 6 / π². -/
noncomputable def residualGap (ps : List ℕ) : ℝ :=
  (invZeta2Product ps : ℝ) - 6 / Real.pi ^ 2

/-- PNT-predicted asymptotic tail scale 6 / (π² * p_k * log p_k) for cutoff prime p_k. -/
noncomputable def pntTailScale (pk : ℕ) : ℝ :=
  6 / (Real.pi ^ 2 * (pk : ℝ) * Real.log (pk : ℝ))

/-- The error-of-margin recursion: appending a prime multiplies the gap by
    `1 - 1/p²` and subtracts `6/(π² p²)`. Each new prime narrows the margin. -/
theorem residualGap_append {ps : List ℕ} {p : ℕ} :
    residualGap (ps ++ [p]) =
      (1 - 1 / (p : ℝ) ^ 2) * residualGap ps -
        6 / Real.pi ^ 2 / (p : ℝ) ^ 2 := by
  unfold residualGap
  rw [invZeta2Product_append]
  push_cast
  ring

/-- A nonnegative gap strictly shrinks at every new prime. -/
theorem residualGap_append_lt {ps : List ℕ} {p : ℕ} (hp : p.Prime)
    (h : 0 ≤ residualGap ps) : residualGap (ps ++ [p]) < residualGap ps := by
  rw [residualGap_append]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hfrac : 0 < 1 / (p : ℝ) ^ 2 := div_pos one_pos (pow_pos hp0 2)
  have hf : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by linarith
  have hmul : (1 - 1 / (p : ℝ) ^ 2) * residualGap ps ≤ 1 * residualGap ps :=
    mul_le_mul_of_nonneg_right hf h
  rw [one_mul] at hmul
  have hT : 0 < 6 / Real.pi ^ 2 / (p : ℝ) ^ 2 := by positivity
  linarith

/-- Quantitatively: each new prime narrows the margin by at least `6/(π² p²)`. -/
theorem residualGap_append_le {ps : List ℕ} {p : ℕ} (hp : p.Prime)
    (h : 0 ≤ residualGap ps) :
    residualGap (ps ++ [p]) ≤
      residualGap ps - 6 / Real.pi ^ 2 / (p : ℝ) ^ 2 := by
  rw [residualGap_append]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hfrac : 0 < 1 / (p : ℝ) ^ 2 := div_pos one_pos (pow_pos hp0 2)
  have hf : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by linarith
  have hmul : (1 - 1 / (p : ℝ) ^ 2) * residualGap ps ≤ 1 * residualGap ps :=
    mul_le_mul_of_nonneg_right hf h
  rw [one_mul] at hmul
  linarith

/-- Asymptotic tail comparison: for sufficiently large cutoff prime p_k,
    the residual gap stays within a constant multiple C of 6 / (π² * p_k * log p_k). -/
def ResidualBoundedByPNT (first100Primes : List ℕ) : Prop :=
  ∃ C > 0, ∀ k : ℕ, (hk : k < first100Primes.length) → k ≥ 5 →
    let pk := first100Primes[k]'hk
    0 < residualGap (first100Primes.take (k + 1)) ∧
      residualGap (first100Primes.take (k + 1)) ≤ C * pntTailScale pk

theorem residualGap_reverse (ps : List ℕ) :
    residualGap ps.reverse = residualGap ps := by
  unfold residualGap
  rw [invZeta2Product_reverse]

/-- Milestone prefix pairs (k ∈ [5, 10, 25, 50, 100]) as (forward, reversed). -/
def prefixPair (primes : List ℕ) (k : ℕ) : List ℕ × List ℕ :=
  let fwd := primes.take k
  (fwd, fwd.reverse)

def milestoneLengths : List ℕ := [5, 10, 25, 50, 100]

def primeMilestonePairs (primes : List ℕ) : List (ℕ × (List ℕ × List ℕ)) :=
  milestoneLengths.map (fun k => (k, prefixPair primes k))

/-- Every (forward, reverse) pair in `primeMilestonePairs` has identical
    `invZeta2Product` and identical residual gap to 6 / π². -/
theorem milestonePairs_invariant (primes : List ℕ) :
    ∀ entry ∈ primeMilestonePairs primes,
      invZeta2Product entry.2.1 = invZeta2Product entry.2.2 ∧
      residualGap entry.2.1 = residualGap entry.2.2 := by
  intro entry hentry
  rcases List.mem_map.mp hentry with ⟨k, _, rfl⟩
  exact ⟨(invZeta2Product_reverse _).symm, (residualGap_reverse _).symm⟩

/-- `e^7 > 541` from `e > 2.7182818283`. -/
theorem exp_seven_gt_541 : (541 : ℝ) < Real.exp 7 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have he : (Real.exp 1) ^ 7 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h541 : (541 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
  calc (541 : ℝ) < (2.7182818283 : ℝ) ^ 7 := h541
    _ < (Real.exp 1) ^ 7 := hpow
    _ = Real.exp 7 := he

/-- `log 541 < 7`, the log bound used by the milestone ratio audit. -/
theorem log_541_lt_seven : Real.log 541 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact exp_seven_gt_541

/-- Rational core of the milestone positivity audit: at every milestone the
    finite Euler product stays above `6 / 3.1415²`. -/
theorem milestone_pos_core (k : ℕ) (hk : k ∈ milestoneLengths) :
    (6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 < invZeta2Product (first100Primes.take k) := by
  simp only [milestoneLengths, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [invZeta2Product, first100Primes]

/-- Rational core of the milestone ratio audit: with `π² ≤ 3.1416²` and
    `log p ≤ 7`, the residual gap is at most `3` tail scales at every milestone. -/
theorem milestone_ratio_core (k : ℕ) (hk : k ∈ milestoneLengths) :
    (invZeta2Product (first100Primes.take k) * ((31416 : ℚ) / 10000) ^ 2 - 6) *
      ((first100Primes.getD (k - 1) 0 : ℚ)) * 7 ≤ 18 := by
  simp only [milestoneLengths, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [invZeta2Product, first100Primes]

/-- The cutoff prime at each milestone lies in `[2, 541]`. -/
theorem milestone_prime_bounds (k : ℕ) (hk : k ∈ milestoneLengths) :
    2 ≤ first100Primes.getD (k - 1) 0 ∧ first100Primes.getD (k - 1) 0 ≤ 541 := by
  simp only [milestoneLengths, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [first100Primes]

/-- Milestone audit of `ResidualBoundedByPNT`, core step: a rational lower
    bracket on the Euler product and a rational upper bound on the gap over the
    tail scale at a cutoff prime `p ∈ [2, 541]` yield positivity and a `3`-fold
    tail bound for the residual gap. -/
theorem residualGap_milestone_of_core {ps : List ℕ} {p : ℕ} (hp2 : 2 ≤ p) (hp541 : p ≤ 541)
    (hpos : (6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 < invZeta2Product ps)
    (hratio : (invZeta2Product ps * ((31416 : ℚ) / 10000) ^ 2 - 6) * (p : ℚ) * 7 ≤ 18) :
    0 < residualGap ps ∧ residualGap ps ≤ 3 * pntTailScale p := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  have hlog0 : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog7 : Real.log (p : ℝ) ≤ 7 := by
    have hle : Real.log (p : ℝ) ≤ Real.log 541 :=
      Real.log_le_log (by positivity) (by exact_mod_cast hp541)
    linarith [log_541_lt_seven]
  have hpi_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hpi_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hposR : 6 / (3.1415 : ℝ) ^ 2 < (invZeta2Product ps : ℝ) := by
    have hcast : ((6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 : ℝ) < (invZeta2Product ps : ℝ) := by
      exact_mod_cast hpos
    push_cast at hcast
    nlinarith [hcast]
  have hratioR : ((invZeta2Product ps : ℝ) * (3.1416 : ℝ) ^ 2 - 6) * (p : ℝ) * 7 ≤ 18 := by
    have hcast : ((invZeta2Product ps * ((31416 : ℚ) / 10000) ^ 2 - 6) * (p : ℚ) * 7 : ℝ) ≤ 18 := by
      exact_mod_cast hratio
    push_cast at hcast
    nlinarith [hcast]
  constructor
  · have hsix : 6 / Real.pi ^ 2 < 6 / (3.1415 : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      exact hpi_gt
    unfold residualGap
    linarith
  · have hsix : 6 / (3.1416 : ℝ) ^ 2 < 6 / Real.pi ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      exact hpi_lt
    have hgap : residualGap ps < (invZeta2Product ps : ℝ) - 6 / (3.1416 : ℝ) ^ 2 := by
      unfold residualGap
      linarith
    have hstep1 :
        (invZeta2Product ps : ℝ) - 6 / (3.1416 : ℝ) ^ 2 ≤
          18 / ((3.1416 : ℝ) ^ 2 * p * 7) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3.1416 : ℝ) ^ 2 * p * 7)]
      have h : ((invZeta2Product ps : ℝ) - 6 / (3.1416 : ℝ) ^ 2) *
          ((3.1416 : ℝ) ^ 2 * p * 7) =
          ((invZeta2Product ps : ℝ) * (3.1416 : ℝ) ^ 2 - 6) * p * 7 := by
        field_simp
      rw [h]
      exact hratioR
    have hstep2 : 18 / ((3.1416 : ℝ) ^ 2 * p * 7) ≤ 3 * pntTailScale p := by
      unfold pntTailScale
      have hden1 : (0 : ℝ) < Real.pi ^ 2 * (p : ℝ) * Real.log (p : ℝ) := by positivity
      have hle : Real.pi ^ 2 * (p : ℝ) * Real.log (p : ℝ) ≤ (3.1416 : ℝ) ^ 2 * (p : ℝ) * 7 := by
        have h1 : Real.pi ^ 2 * (p : ℝ) ≤ (3.1416 : ℝ) ^ 2 * (p : ℝ) :=
          mul_le_mul hpi_lt.le le_rfl (by positivity) (by positivity)
        exact mul_le_mul h1 hlog7 hlog0.le (by positivity)
      have hinv : 1 / ((3.1416 : ℝ) ^ 2 * (p : ℝ) * 7) ≤
          1 / (Real.pi ^ 2 * (p : ℝ) * Real.log (p : ℝ)) :=
        one_div_le_one_div_of_le hden1 hle
      have h6 : 6 / ((3.1416 : ℝ) ^ 2 * (p : ℝ) * 7) ≤
          6 / (Real.pi ^ 2 * (p : ℝ) * Real.log (p : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 6)
        simpa [div_eq_mul_inv] using hm
      calc 18 / ((3.1416 : ℝ) ^ 2 * (p : ℝ) * 7)
          = 3 * (6 / ((3.1416 : ℝ) ^ 2 * (p : ℝ) * 7)) := by ring
        _ ≤ 3 * (6 / (Real.pi ^ 2 * (p : ℝ) * Real.log (p : ℝ))) := by linarith
    linarith

/-- Milestone audit: at each of the five prefix milestones
    `k ∈ [5, 10, 25, 50, 100]` the residual gap is positive and is at most `3`
    tail scales `6/(π² p_k log p_k)` at the cutoff prime `p_k`. -/
theorem residualGap_milestone_audit (k : ℕ) (hk : k ∈ milestoneLengths) :
    0 < residualGap (first100Primes.take k) ∧
      residualGap (first100Primes.take k) ≤
        3 * pntTailScale (first100Primes.getD (k - 1) 0) := by
  obtain ⟨hp2, hp541⟩ := milestone_prime_bounds k hk
  exact residualGap_milestone_of_core hp2 hp541 (milestone_pos_core k hk) (milestone_ratio_core k hk)

/-- Monotone descent toward 6 / π² and Basel link. -/
lemma euler_factor_mem_Ioo {p : ℕ} (hp : p.Prime) :
    (0 : ℝ) < 1 - 1 / ((p : ℝ) ^ 2) ∧ 1 - 1 / ((p : ℝ) ^ 2) < 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
  have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  constructor
  · have : 1 / ((p : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp_sq
    linarith
  · have : 0 < 1 / ((p : ℝ) ^ 2) := one_div_pos.mpr (by linarith)
    linarith

lemma euler_factor_pos_rat {p : ℕ} (hp : p.Prime) :
    (0 : ℚ) < 1 - 1 / ((p : ℚ) ^ 2) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℚ) < p := by linarith
  have hlt : 1 / ((p : ℚ) ^ 2) < 1 := by
    rw [div_lt_one (pow_pos hp0 2)]
    nlinarith
  linarith

lemma invZeta2Product_pos {ps : List ℕ} (hprime : ∀ q ∈ ps, q.Prime) :
    0 < invZeta2Product ps := by
  induction ps with
  | nil => simp [invZeta2Product]
  | cons q qs ih =>
    rw [invZeta2Product_cons]
    exact mul_pos (euler_factor_pos_rat (hprime q (by simp)))
      (ih fun r hr => hprime r (by simp [hr]))

theorem invZeta2Product_append_prime_lt {ps : List ℕ} {p : ℕ}
    (hprime : ∀ q ∈ ps, q.Prime) (hp : p.Prime) :
    (invZeta2Product (ps ++ [p]) : ℝ) < (invZeta2Product ps : ℝ) := by
  have hpos : 0 < invZeta2Product ps := invZeta2Product_pos hprime
  have hlt1 : 1 - 1 / ((p : ℚ) ^ 2) < 1 := by
    have h0 : 0 < 1 / ((p : ℚ) ^ 2) := by
      have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
      exact div_pos one_pos (pow_pos hp0 2)
    linarith
  have hmain : invZeta2Product (ps ++ [p]) < invZeta2Product ps := by
    rw [invZeta2Product_append]
    nlinarith
  exact_mod_cast hmain

theorem inv_riemannZeta_two : (riemannZeta 2)⁻¹ = (6 / Real.pi ^ 2 : ℂ) := by
  rw [riemannZeta_two]
  field_simp

/-- The Euler product at `s = 2`: the prime factors `1 - 1/p²` have product
    `6/π²`. This is the limit the finite products approach. -/
theorem hasProd_primes_inv_sq_complex :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ))))
      (6 / Real.pi ^ 2 : ℂ) := by
  have hζ2 : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by norm_num)
  have h := (riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)).inv₀ hζ2
  have hfun : (fun p : Nat.Primes => ((1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹)
      = fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ))) := by
    funext p
    simp
  rw [hfun, inv_riemannZeta_two] at h
  exact h

/-- The same limit as a `tprod`: `∏' p, (1 - 1/p²) = 6/π²`. -/
theorem tprod_primes_inv_sq :
    ∏' (p : Nat.Primes), (1 - (p : ℂ) ^ (-(2 : ℂ))) = (6 / Real.pi ^ 2 : ℂ) :=
  hasProd_primes_inv_sq_complex.tprod_eq

/-- `x^(-2) = 1/x²`. -/
theorem rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-(2 : ℝ)) = 1 / x ^ 2 := by
  rw [Real.rpow_neg hx, Real.rpow_two, one_div]

/-- The cast of one real factor, with both sides fully explicit. -/
theorem ofReal_factor (p : Nat.Primes) :
    Complex.ofReal (1 - ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) =
      1 - ((p : ℕ) : ℂ) ^ ((-(2 : ℝ)) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg p.val) (-(2 : ℝ))]
  norm_num

/-- Casting reflects convergence: a real net converges iff its image does. -/
theorem tendsto_ofReal_iff {ι : Type*} {l : Filter ι} {f : ι → ℝ} {b : ℝ} :
    Filter.Tendsto f l (nhds b) ↔ Filter.Tendsto (fun i => (f i : ℂ)) l (nhds (b : ℂ)) := by
  constructor
  · exact Filter.Tendsto.ofReal
  · intro h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    apply (h ε hε).mono
    intro i hi
    have hd : dist ((f i : ℂ)) (b : ℂ) = dist (f i) b := by
      rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    rwa [hd] at hi

/-- Hence a complex product of real factors has a real limit. -/
theorem hasProd_ofReal {ι : Type*} {g : ι → ℝ} {b : ℝ}
    (h : HasProd (fun i => (g i : ℂ)) (b : ℂ)) : HasProd g b := by
  have hprod : (fun s : Finset ι => ((∏ i ∈ s, g i : ℝ) : ℂ)) =
      (fun s : Finset ι => ∏ i ∈ s, (g i : ℂ)) := by
    funext s
    push_cast
    ring
  have h' : Filter.Tendsto (fun s : Finset ι => ((∏ i ∈ s, g i : ℝ) : ℂ)) Filter.atTop
      (nhds ((b : ℝ) : ℂ)) := by
    rw [hprod]
    exact h
  exact (tendsto_ofReal_iff (ι := Finset ι) (l := Filter.atTop)
    (f := fun s : Finset ι => ∏ i ∈ s, g i) (b := b)).mpr h'

/-- The real Euler product: `∏ p, (1 - 1/p²) = 6/π²`. -/
theorem hasProd_primes_inv_sq_real :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-(2 : ℝ))))
      (6 / Real.pi ^ 2) := by
  have h := hasProd_primes_inv_sq_complex
  have hval : (6 / Real.pi ^ 2 : ℂ) = (((6 / Real.pi ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hval] at h
  apply hasProd_ofReal
  convert h using 1
  ext p
  rw [ofReal_factor p]
  push_cast
  ring

/-- The same in the reciprocal-square form. -/
theorem hasProd_primes_inv_sq_real' :
    HasProd (fun p : Nat.Primes => (1 - 1 / (((p : ℕ) : ℝ) ^ 2)))
      (6 / Real.pi ^ 2) := by
  have hfun : (fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-(2 : ℝ)))) =
      fun p : Nat.Primes => (1 - 1 / (((p : ℕ) : ℝ) ^ 2)) := by
    funext p
    rw [rpow_neg_two (Nat.cast_nonneg p.val)]
  rw [← hfun]
  exact hasProd_primes_inv_sq_real

/-- And as a real `tprod`. -/
theorem tprod_primes_inv_sq_real :
    ∏' (p : Nat.Primes), (1 - 1 / (((p : ℕ) : ℝ) ^ 2)) = 6 / Real.pi ^ 2 :=
  hasProd_primes_inv_sq_real'.tprod_eq

/-- The finite list product, cast to `ℝ`, is the product over its prime set. -/
theorem invZeta2Product_cast_eq (ps : List ℕ) :
    ((invZeta2Product ps : ℚ) : ℝ) =
      (ps.map fun p => (1 - 1 / (((p : ℕ) : ℝ) ^ 2))).prod := by
  induction ps with
  | nil => norm_num [invZeta2Product]
  | cons p ps ih =>
    rw [invZeta2Product_cons, List.map_cons, List.prod_cons]
    push_cast
    rw [ih]

theorem invZeta2Product_eq_prod_finset {ps : List ℕ} (hnd : ps.Nodup) :
    (invZeta2Product ps : ℝ) =
      ∏ p ∈ ps.toFinset, (1 - 1 / (((p : ℕ) : ℝ) ^ 2)) := by
  rw [invZeta2Product_cast_eq,
    ← List.prod_toFinset (fun p : ℕ => (1 - 1 / (((p : ℕ) : ℝ) ^ 2))) hnd]

/-- The "toward `6/π²`" step at the finite-set level: for every `ε` there is a
    finite prime set beyond which every finite prime set is within `ε`. -/
theorem primes_prod_tendsto :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset Nat.Primes, ∀ T : Finset Nat.Primes, S ⊆ T →
      |(∏ p ∈ T, (1 - 1 / (((p : ℕ) : ℝ) ^ 2))) - 6 / Real.pi ^ 2| < ε := by
  intro ε hε
  have h := hasProd_primes_inv_sq_real'
  rw [HasProd] at h
  rw [Metric.tendsto_nhds] at h
  have hev := h ε hε
  change ∀ᶠ (x : Finset Nat.Primes) in Filter.atTop,
    dist (∏ b ∈ x, (1 - 1 / (((b : ℕ) : ℝ) ^ 2))) (6 / Real.pi ^ 2) < ε at hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  exact ⟨S, fun T hT => by
    have := hS T hT
    rwa [dist_eq_norm, Real.norm_eq_abs] at this⟩

/-- The prime finset underlying a duplicate-free list of primes: the subtype
    `Finset Nat.Primes` lift of `ps : List ℕ`. -/
def toPrimesFinset (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : Finset Nat.Primes :=
  ps.toFinset.attach.map
    ⟨fun p => ⟨p.1, hp p.1 (List.mem_toFinset.mp p.2)⟩, fun a b h => by
      have h' : a.1 = b.1 := congrArg (fun q : Nat.Primes => (q : ℕ)) h
      exact Subtype.ext h'⟩

/-- Membership in the lifted prime finset is membership of the underlying
    natural number in the list. -/
theorem mem_toPrimesFinset {ps : List ℕ} {hp : ∀ p ∈ ps, p.Prime} {q : Nat.Primes} :
    q ∈ toPrimesFinset ps hp ↔ (q : ℕ) ∈ ps := by
  rw [toPrimesFinset, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    have hval : (a.1 : ℕ) = (q : ℕ) := congrArg Subtype.val ha
    rw [← hval]
    exact List.mem_toFinset.mp a.2
  · intro hq
    refine ⟨⟨(q : ℕ), List.mem_toFinset.mpr hq⟩, ?_, Subtype.ext rfl⟩
    simp

/-- The Euler product over the lifted prime finset is the Euler product over
    the list's underlying finset. -/
theorem prod_toPrimesFinset (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    (∏ q ∈ toPrimesFinset ps hp, (1 - 1 / (((q : ℕ) : ℝ) ^ 2))) =
      ∏ p ∈ ps.toFinset, (1 - 1 / (((p : ℕ) : ℝ) ^ 2)) := by
  rw [toPrimesFinset, Finset.prod_map]
  exact Finset.prod_attach ps.toFinset (fun p => (1 - 1 / (((p : ℕ) : ℝ) ^ 2)))

/-- The `List ℕ → Finset Nat.Primes` Euler link: the list Euler product tends
    to `1 / ζ(2) = 6 / π²` along every duplicate-free list of primes that
    eventually contains a fixed finite prime set. -/
theorem invZeta2Product_tendsto :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset Nat.Primes,
      ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p.Prime) → (∀ q ∈ S, (q : ℕ) ∈ ps) →
        |(invZeta2Product ps : ℝ) - 6 / Real.pi ^ 2| < ε := by
  intro ε hε
  obtain ⟨S, hS⟩ := primes_prod_tendsto ε hε
  refine ⟨S, fun ps hnd hprime hsub => ?_⟩
  have hT : S ⊆ toPrimesFinset ps hprime := fun q hq =>
    mem_toPrimesFinset.mpr (hsub q hq)
  have h := hS (toPrimesFinset ps hprime) hT
  rw [prod_toPrimesFinset] at h
  rwa [invZeta2Product_eq_prod_finset hnd]

theorem first100Primes_prime : ∀ q ∈ first100Primes, q.Prime := by
  set_option maxRecDepth 100000 in
  decide

set_option maxRecDepth 100000 in
theorem first100Primes_get_bounds : ∀ i : Fin first100Primes.length,
    2 ≤ first100Primes[i.1]'i.2 ∧ first100Primes[i.1]'i.2 ≤ 541 := by decide

theorem invZeta2Product_append_le {ps qs : List ℕ} (hps : ∀ q ∈ ps, q.Prime)
    (hqs : ∀ q ∈ qs, q.Prime) :
    invZeta2Product (ps ++ qs) ≤ invZeta2Product ps := by
  induction qs generalizing ps with
  | nil => simp
  | cons q qs ih =>
      have hq : q.Prime := hqs q (by simp)
      have hqs' : ∀ r ∈ qs, r.Prime := fun r hr => hqs r (by simp [hr])
      have hps' : ∀ r ∈ ps ++ [q], r.Prime := by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hps r h
        · rw [List.mem_singleton.mp h]
          exact hq
      have h1 : invZeta2Product ((ps ++ [q]) ++ qs) ≤ invZeta2Product (ps ++ [q]) :=
        ih hps' hqs'
      have h2 : invZeta2Product (ps ++ [q]) ≤ invZeta2Product ps := by
        exact_mod_cast (invZeta2Product_append_prime_lt hps hq).le
      simpa [List.append_assoc] using le_trans h1 h2

theorem invZeta2Product_take_anti {m n : ℕ} (hmn : m ≤ n) :
    invZeta2Product (first100Primes.take n) ≤ invZeta2Product (first100Primes.take m) := by
  have h : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
  nth_rewrite 1 [h]
  rw [List.take_add]
  apply invZeta2Product_append_le
  · exact fun q hq => first100Primes_prime q (List.mem_of_mem_take hq)
  · intro q hq
    exact first100Primes_prime q (List.mem_of_mem_drop (List.mem_of_mem_take hq))

theorem residualBoundedByPNT_first100Primes : ResidualBoundedByPNT first100Primes := by
  refine ⟨64, by norm_num, ?_⟩
  intro k hk hk5
  have hk100 : k < 100 := by simpa [first100Primes_length] using hk
  have hk1 : k + 1 ≤ 100 := by omega
  obtain ⟨hpk2, hpk541⟩ := first100Primes_get_bounds ⟨k, hk⟩
  have hp0 : (0 : ℝ) < (first100Primes[k]'hk : ℝ) := by
    have : 0 < first100Primes[k]'hk := by linarith
    exact_mod_cast this
  have hp541 : (first100Primes[k]'hk : ℝ) ≤ 541 := by exact_mod_cast hpk541
  have hp1 : (1 : ℝ) < (first100Primes[k]'hk : ℝ) := by
    have : 1 < first100Primes[k]'hk := by linarith
    exact_mod_cast this
  have hlog0 : 0 < Real.log (first100Primes[k]'hk : ℝ) := Real.log_pos hp1
  have hlog7 : Real.log (first100Primes[k]'hk : ℝ) ≤ 7 := by
    have hle : Real.log (first100Primes[k]'hk : ℝ) ≤ Real.log 541 :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpk541)
    linarith [log_541_lt_seven]
  have hK : (0 : ℝ) < (3.1416 : ℝ) ^ 2 := by norm_num
  have hpi_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hpi_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hsixU : 6 / Real.pi ^ 2 < 6 / (3.1415 : ℝ) ^ 2 := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    exact hpi_gt
  have hsixL : 6 / (3.1416 : ℝ) ^ 2 < 6 / Real.pi ^ 2 := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    exact hpi_lt
  have h100 : (6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 <
      invZeta2Product (first100Primes.take 100) := by
    norm_num [invZeta2Product, first100Primes]
  have hL : (6 : ℝ) / (3.1415 : ℝ) ^ 2 <
      (invZeta2Product (first100Primes.take 100) : ℝ) := by
    have hcast : ((6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 : ℝ) <
        (invZeta2Product (first100Primes.take 100) : ℝ) := by exact_mod_cast h100
    have hc : ((6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 : ℝ) = 6 / (3.1415 : ℝ) ^ 2 := by
      norm_num
    rwa [hc] at hcast
  constructor
  · have hanti := invZeta2Product_take_anti (m := k + 1) (n := 100) (by omega)
    have h2 : (invZeta2Product (first100Primes.take 100) : ℝ) ≤
        (invZeta2Product (first100Primes.take (k + 1)) : ℝ) := by exact_mod_cast hanti
    unfold residualGap
    linarith
  · have hanti := invZeta2Product_take_anti (m := 6) (n := k + 1) (by omega)
    have h6_le : (invZeta2Product (first100Primes.take (k + 1)) : ℝ) ≤
        (invZeta2Product (first100Primes.take 6) : ℝ) := by exact_mod_cast hanti
    have hP6 : (6 : ℝ) / (3.1416 : ℝ) ^ 2 < (invZeta2Product (first100Primes.take 6) : ℝ) := by
      have hanti6 := invZeta2Product_take_anti (m := 6) (n := 100) (by norm_num)
      have h2 : (invZeta2Product (first100Primes.take 100) : ℝ) ≤
          (invZeta2Product (first100Primes.take 6) : ℝ) := by exact_mod_cast hanti6
      have hsix : 6 / (3.1416 : ℝ) ^ 2 < 6 / (3.1415 : ℝ) ^ 2 := by
        apply div_lt_div_of_pos_left (by norm_num) (by positivity)
        nlinarith [Real.pi_gt_d4, Real.pi_pos, Real.pi_lt_d4]
      linarith
    have hG : 0 ≤ (invZeta2Product (first100Primes.take 6) : ℝ) * (3.1416 : ℝ) ^ 2 - 6 := by
      have h6 : (6 : ℝ) < (invZeta2Product (first100Primes.take 6) : ℝ) * (3.1416 : ℝ) ^ 2 :=
        (div_lt_iff₀ hK).mp hP6
      linarith
    have hcore : ((invZeta2Product (first100Primes.take 6) : ℚ) *
        ((31416 : ℚ) / 10000) ^ 2 - 6) * 541 * 7 ≤ 384 := by
      norm_num [invZeta2Product, first100Primes]
    have hcoreR : ((invZeta2Product (first100Primes.take 6) : ℝ) *
        (3.1416 : ℝ) ^ 2 - 6) * 541 * 7 ≤ 384 := by
      have h : (((invZeta2Product (first100Primes.take 6) * ((31416 : ℚ) / 10000) ^ 2 -
        6) * 541 * 7 : ℚ) : ℝ) ≤ 384 := by exact_mod_cast hcore
      push_cast at h
      nlinarith [h]
    have hgap : residualGap (first100Primes.take (k + 1)) <
        (invZeta2Product (first100Primes.take (k + 1)) : ℝ) - 6 / (3.1416 : ℝ) ^ 2 := by
      unfold residualGap
      linarith
    have hstep1 : (invZeta2Product (first100Primes.take (k + 1)) : ℝ) -
        6 / (3.1416 : ℝ) ^ 2 ≤
        384 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) := by
      have hden : (0 : ℝ) < (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7 :=
        mul_pos (mul_pos hK hp0) (by norm_num)
      rw [le_div_iff₀ hden]
      have hpk7 : (first100Primes[k]'hk : ℝ) * 7 ≤ 541 * 7 := by nlinarith
      have hbound : ((invZeta2Product (first100Primes.take 6) : ℝ) *
          (3.1416 : ℝ) ^ 2 - 6) * (first100Primes[k]'hk : ℝ) * 7 ≤ 384 := by
        calc ((invZeta2Product (first100Primes.take 6) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              (first100Primes[k]'hk : ℝ) * 7
            = ((invZeta2Product (first100Primes.take 6) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              ((first100Primes[k]'hk : ℝ) * 7) := by ring
          _ ≤ ((invZeta2Product (first100Primes.take 6) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              (541 * 7) := mul_le_mul_of_nonneg_left hpk7 hG
          _ ≤ 384 := by linarith
      calc ((invZeta2Product (first100Primes.take (k + 1)) : ℝ) -
            6 / (3.1416 : ℝ) ^ 2) * ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7)
          ≤ ((invZeta2Product (first100Primes.take 6) : ℝ) -
            6 / (3.1416 : ℝ) ^ 2) * ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) := by
              apply mul_le_mul_of_nonneg_right _ hden.le
              linarith
        _ = ((invZeta2Product (first100Primes.take 6) : ℝ) *
              (3.1416 : ℝ) ^ 2 - 6) * (first100Primes[k]'hk : ℝ) * 7 := by
              field_simp
        _ ≤ 384 := hbound
    have hstep2 : 384 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) ≤
        64 * pntTailScale (first100Primes[k]'hk) := by
      unfold pntTailScale
      have hden1 : (0 : ℝ) < Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
          Real.log (first100Primes[k]'hk : ℝ) :=
        mul_pos (mul_pos (by positivity) hp0) hlog0
      have hle : Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) * Real.log (first100Primes[k]'hk : ℝ) ≤
          (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7 := by
        have h1 : Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) ≤
            (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) :=
          mul_le_mul hpi_lt.le le_rfl hp0.le (by positivity)
        exact mul_le_mul h1 hlog7 hlog0.le (by positivity)
      have hinv : 1 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) ≤
          1 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
            Real.log (first100Primes[k]'hk : ℝ)) :=
        one_div_le_one_div_of_le hden1 hle
      calc 384 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7)
          = 64 * (6 * (1 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7))) := by ring
        _ ≤ 64 * (6 * (1 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
              Real.log (first100Primes[k]'hk : ℝ)))) := by
            have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 6)
            linarith
        _ = 64 * (6 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
              Real.log (first100Primes[k]'hk : ℝ))) := by ring
    linarith

set_option maxHeartbeats 4000000 in
/-- The four-wide bucket audit: for each bucket start `b = 5 + 4i`, the prefix
    Euler product at the bucket's lower edge and the largest prime at its upper
    edge satisfy the rational core `(G·3.1416² - 6)·p·7 ≤ 24`. -/
theorem bucket_core (i : ℕ) (hi : i < 24) :
    ((invZeta2Product (first100Primes.take (5 + 4 * i)) : ℚ) *
        ((31416 : ℚ) / 10000) ^ 2 - 6) *
      (first100Primes.getD (min (5 + 4 * i + 3) 99) 0 : ℚ) * 7 ≤ 24 := by
  have hi' : i ∈ Finset.range 24 := Finset.mem_range.mpr hi
  fin_cases hi' <;> norm_num [invZeta2Product, first100Primes]

/-- The prime list is monotone: index order is value order. -/
theorem first100Primes_mono :
    ∀ i j : Fin 100, i ≤ j → first100Primes[i.1]'i.2 ≤ first100Primes[j.1]'j.2 := by
  decide

/-- P1: the residual gap is bounded by `4` tail scales for every cutoff `k ≥ 5`,
    tightening the `64` of `residualBoundedByPNT_first100Primes`. The five-wide
    buckets use the prefix product at the bucket's lower edge (the largest in
    the bucket) and the largest prime at its upper edge. -/
theorem residualBoundedByPNT_four : ResidualBoundedByPNT first100Primes := by
  refine ⟨4, by norm_num, ?_⟩
  intro k hk hk5
  have hk100 : k < 100 := by simpa [first100Primes_length] using hk
  have hk1 : k + 1 ≤ 100 := by omega
  obtain ⟨hpk2, hpk541⟩ := first100Primes_get_bounds ⟨k, hk⟩
  have hp0 : (0 : ℝ) < (first100Primes[k]'hk : ℝ) := by
    have : 0 < first100Primes[k]'hk := by linarith
    exact_mod_cast this
  have hp1 : (1 : ℝ) < (first100Primes[k]'hk : ℝ) := by
    have : 1 < first100Primes[k]'hk := by linarith
    exact_mod_cast this
  have hlog0 : 0 < Real.log (first100Primes[k]'hk : ℝ) := Real.log_pos hp1
  have hlog7 : Real.log (first100Primes[k]'hk : ℝ) ≤ 7 := by
    have hle : Real.log (first100Primes[k]'hk : ℝ) ≤ Real.log 541 :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpk541)
    linarith [log_541_lt_seven]
  have hK : (0 : ℝ) < (3.1416 : ℝ) ^ 2 := by norm_num
  have hpi_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hpi_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  -- the four-wide bucket containing `k`
  set b : ℕ := 5 + 4 * ((k - 5) / 4) with hb
  have hdm := Nat.div_add_mod (k - 5) 4
  have hmod := Nat.mod_lt (k - 5) (by norm_num : 0 < 4)
  have hb_le : b ≤ k := by
    rw [hb]
    omega
  have hb_lt : k < b + 4 := by
    rw [hb]
    omega
  have hb5 : 5 ≤ b := by
    rw [hb]
    omega
  have hb97 : b ≤ 97 := by
    have : (k - 5) / 4 ≤ 23 := by omega
    rw [hb]
    omega
  set hi : ℕ := min (b + 3) 99 with hhi
  have hhi_lt : hi < 100 := by
    rw [hhi]
    omega
  have hk_hi : k ≤ hi := by
    rw [hhi]
    omega
  have hanti : invZeta2Product (first100Primes.take (k + 1)) ≤
      invZeta2Product (first100Primes.take b) :=
    invZeta2Product_take_anti (by omega)
  have hpk_le : first100Primes[k]'hk ≤ first100Primes[hi]'hhi_lt :=
    first100Primes_mono ⟨k, hk⟩ ⟨hi, hhi_lt⟩ (by rw [Fin.le_def]; exact hk_hi)
  -- rational core for the bucket
  have hi24 : (k - 5) / 4 < 24 := by omega
  have hcore := bucket_core ((k - 5) / 4) hi24
  rw [← hb] at hcore
  rw [← hhi] at hcore
  rw [List.getD_eq_getElem (l := first100Primes) (d := 0) hhi_lt] at hcore
  -- positivity of the bucket prefix above 6/3.1415²
  have h100 : (6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 <
      invZeta2Product (first100Primes.take 100) := by
    norm_num [invZeta2Product, first100Primes]
  have hL : (6 : ℝ) / (3.1415 : ℝ) ^ 2 <
      (invZeta2Product (first100Primes.take 100) : ℝ) := by
    have hcast : ((6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 : ℝ) <
        (invZeta2Product (first100Primes.take 100) : ℝ) := by exact_mod_cast h100
    have hc : ((6 : ℚ) / ((31415 : ℚ) / 10000) ^ 2 : ℝ) = 6 / (3.1415 : ℝ) ^ 2 := by
      norm_num
    rwa [hc] at hcast
  have hB : (6 : ℝ) / (3.1416 : ℝ) ^ 2 <
      (invZeta2Product (first100Primes.take b) : ℝ) := by
    have hanti100 : (invZeta2Product (first100Primes.take 100) : ℝ) ≤
        (invZeta2Product (first100Primes.take b) : ℝ) := by
      exact_mod_cast (invZeta2Product_take_anti (m := b) (n := 100) (by omega))
    have hsix : 6 / (3.1416 : ℝ) ^ 2 < 6 / (3.1415 : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      nlinarith [Real.pi_gt_d4, Real.pi_pos, Real.pi_lt_d4]
    linarith
  have hG : 0 ≤ (invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6 := by
    have := (div_lt_iff₀ hK).mp hB
    linarith
  -- the core, cast to ℝ
  have hcoreR : ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
      (first100Primes[hi]'hhi_lt : ℝ) * 7 ≤ 24 := by
    have h : (((invZeta2Product (first100Primes.take b) * ((31416 : ℚ) / 10000) ^ 2 - 6) *
        (first100Primes[hi]'hhi_lt : ℚ) * 7 : ℚ) : ℝ) ≤ 24 := by exact_mod_cast hcore
    push_cast at h
    nlinarith [h]
  have hgap : residualGap (first100Primes.take (k + 1)) <
      (invZeta2Product (first100Primes.take (k + 1)) : ℝ) - 6 / (3.1416 : ℝ) ^ 2 := by
    unfold residualGap
    have hsix : 6 / (3.1416 : ℝ) ^ 2 < 6 / Real.pi ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      exact hpi_lt
    linarith
  constructor
  · have hsix : 6 / Real.pi ^ 2 < 6 / (3.1415 : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      exact hpi_gt
    have : 6 / (3.1415 : ℝ) ^ 2 < (invZeta2Product (first100Primes.take (k + 1)) : ℝ) := by
      have hanti100 : (invZeta2Product (first100Primes.take 100) : ℝ) ≤
          (invZeta2Product (first100Primes.take (k + 1)) : ℝ) := by
        exact_mod_cast (invZeta2Product_take_anti (m := k + 1) (n := 100) (by omega))
      linarith
    unfold residualGap
    linarith
  · have hstep1 : (invZeta2Product (first100Primes.take (k + 1)) : ℝ) -
        6 / (3.1416 : ℝ) ^ 2 ≤
        24 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) := by
      have hden : (0 : ℝ) < (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7 :=
        mul_pos (mul_pos hK hp0) (by norm_num)
      rw [le_div_iff₀ hden]
      have hpk7 : (first100Primes[k]'hk : ℝ) * 7 ≤ (first100Primes[hi]'hhi_lt : ℝ) * 7 := by
        have hc : (first100Primes[k]'hk : ℝ) ≤ (first100Primes[hi]'hhi_lt : ℝ) := by
          exact_mod_cast hpk_le
        nlinarith
      have hbound : ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
          (first100Primes[k]'hk : ℝ) * 7 ≤ 24 := by
        calc ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              (first100Primes[k]'hk : ℝ) * 7
            = ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              ((first100Primes[k]'hk : ℝ) * 7) := by ring
          _ ≤ ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
              ((first100Primes[hi]'hhi_lt : ℝ) * 7) := mul_le_mul_of_nonneg_left hpk7 hG
          _ ≤ 24 := by
              have h' : ((invZeta2Product (first100Primes.take b) : ℝ) * (3.1416 : ℝ) ^ 2 - 6) *
                  (first100Primes[hi]'hhi_lt : ℝ) * 7 ≤ 24 := hcoreR
              nlinarith
      calc ((invZeta2Product (first100Primes.take (k + 1)) : ℝ) -
            6 / (3.1416 : ℝ) ^ 2) * ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7)
          ≤ ((invZeta2Product (first100Primes.take b) : ℝ) -
            6 / (3.1416 : ℝ) ^ 2) * ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) := by
              apply mul_le_mul_of_nonneg_right _ hden.le
              have hc : (invZeta2Product (first100Primes.take (k + 1)) : ℝ) ≤
                  (invZeta2Product (first100Primes.take b) : ℝ) := by exact_mod_cast hanti
              linarith
        _ = ((invZeta2Product (first100Primes.take b) : ℝ) *
              (3.1416 : ℝ) ^ 2 - 6) * (first100Primes[k]'hk : ℝ) * 7 := by
              field_simp
        _ ≤ 24 := hbound
    have hstep2 : 24 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) ≤
        4 * pntTailScale (first100Primes[k]'hk) := by
      unfold pntTailScale
      have hden1 : (0 : ℝ) < Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
          Real.log (first100Primes[k]'hk : ℝ) :=
        mul_pos (mul_pos (by positivity) hp0) hlog0
      have hle : Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) * Real.log (first100Primes[k]'hk : ℝ) ≤
          (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7 := by
        have h1 : Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) ≤
            (3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) :=
          mul_le_mul hpi_lt.le le_rfl hp0.le (by positivity)
        exact mul_le_mul h1 hlog7 hlog0.le (by positivity)
      have hinv : 1 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7) ≤
          1 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
            Real.log (first100Primes[k]'hk : ℝ)) :=
        one_div_le_one_div_of_le hden1 hle
      calc 24 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7)
          = 4 * (6 * (1 / ((3.1416 : ℝ) ^ 2 * (first100Primes[k]'hk : ℝ) * 7))) := by ring
        _ ≤ 4 * (6 * (1 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
              Real.log (first100Primes[k]'hk : ℝ)))) := by
            have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 6)
            linarith
        _ = 4 * (6 / (Real.pi ^ 2 * (first100Primes[k]'hk : ℝ) *
              Real.log (first100Primes[k]'hk : ℝ))) := by ring
    linarith

/-- Trivial-zero archimedean smoothing margin ∑_{m=1}^M x^(-2m) / (2m). -/
noncomputable def trivialZeroMargin (x : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, x ^ (-(2 * (m : ℝ))) / (2 * (m : ℝ))

theorem trivialZeroMargin_pos {x : ℝ} (hx : 1 < x) {M : ℕ} (hM : 1 ≤ M) :
    0 < trivialZeroMargin x M := by
  unfold trivialZeroMargin
  refine Finset.sum_pos (fun m hm => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    linarith
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) hm_pos

end PrimorialRecurrence

/-! ### 3. Robin's 7! = 5040 Split Criterion -/

namespace RobinBridge

noncomputable def robinCeiling (eulerGamma : ℝ) (n : ℕ) : ℝ :=
  Real.exp eulerGamma * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Above the 7! = 5040 decidable window, holding the e^γ ceiling is equivalent to RH. -/
def RobinSplitCriterion (eulerGamma : ℝ) : Prop :=
  ∀ n : ℕ, n > Nat.factorial 7 →
    (PrimorialRecurrence.sigma n : ℝ) < robinCeiling eulerGamma n

end RobinBridge

/-! ### 4. Wobble Wave Model & [2, π, 7²e] Margin -/

namespace ConjugateWaveClosure

/-- Distance off the critical line Re(s) = 1/2 (namespace-local copy used by
    the wave closure). -/
noncomputable def Wobble (s : ℂ) : ℝ := |s.re - 1 / 2|

/-- The 3-parameter wobble margin vector [2, π, 7²e]. -/
structure WobbleMarginVector where
  parityBase : ℝ      -- 2
  phaseTurn  : ℝ      -- π
  sieveScale : ℝ      -- 7^2 * exp 1

noncomputable def defaultMarginVector : WobbleMarginVector where
  parityBase := 2
  phaseTurn  := Real.pi
  sieveScale := (7 : ℝ) ^ 2 * Real.exp 1

noncomputable def wobbleMargin (v : WobbleMarginVector) : ℝ :=
  v.parityBase * v.phaseTurn * v.sieveScale

lemma defaultMargin_pos : 0 < wobbleMargin defaultMarginVector := by
  unfold wobbleMargin defaultMarginVector
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have h7e : 0 < (7 : ℝ) ^ 2 * Real.exp 1 := by positivity
  exact mul_pos (mul_pos h2 hpi) h7e

lemma one_lt_defaultMargin : (1 : ℝ) < wobbleMargin defaultMarginVector := by
  unfold wobbleMargin defaultMarginVector
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith [Real.exp_pos 1]

noncomputable def normalizedWobble (v : WobbleMarginVector) (s : ℂ) : ℝ :=
  Wobble s / wobbleMargin v

/-- Every zero inside the critical strip (0 < Re(s) < 1) sits strictly within
    the [2, π, 7²e] wobble margin (normalizedWobble < 1). -/
theorem strip_zero_within_margin (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    normalizedWobble defaultMarginVector s < 1 := by
  unfold normalizedWobble Wobble
  have hw : |s.re - 1 / 2| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  rw [div_lt_one defaultMargin_pos]
  linarith [one_lt_defaultMargin]

/-- Baseline carrier wave locked to the reference line Re(s) = 1/2. -/
noncomputable def referenceWave (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) + s.im * Complex.I) * (u : ℂ))

/-- Transverse wobble wave: exp(Wobble(s) * u) riding on top of referenceWave. -/
noncomputable def wobbleWave (s : ℂ) (u : ℝ) : ℝ :=
  Real.exp (Wobble s * u)

/-- Symmetric mirror-pair wobble envelope cosh(Wobble(s) * u). -/
noncomputable def mirrorWobbleEnvelope (s : ℂ) (u : ℝ) : ℝ :=
  Real.cosh (Wobble s * u)

theorem projected_wave_decomposition_ge {s : ℂ} (hs : 1 / 2 ≤ s.re) (u : ℝ) :
    Complex.exp (s * (u : ℂ)) = referenceWave s u * (wobbleWave s u : ℂ) := by
  unfold referenceWave wobbleWave Wobble
  rw [abs_of_nonneg (sub_nonneg.mpr hs), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp
    ring
  · simp

/-- `exp x = 1` exactly at `x = 0`.

    DUPLICATE of Mathlib's `Real.exp_eq_one_iff` - kept for version
    compatibility, not part of the core loop. -/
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
    exact Real.exp_eq_one_iff x |>.mp he
  · intro h
    rw [h]
    norm_num [Real.exp_zero]

theorem wobbleWave_eq_one_iff (s : ℂ) {u : ℝ} (hu : 0 < u) :
    wobbleWave s u = 1 ↔ normalizedWobble defaultMarginVector s = 0 := by
  unfold wobbleWave normalizedWobble
  rw [Real.exp_eq_one_iff, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact absurd h hu.ne'
  · rintro (h | h)
    · exact Or.inl h
    · exact absurd h defaultMargin_pos.ne'

theorem mirrorEnvelope_eq_one_iff (s : ℂ) {u : ℝ} (hu : u ≠ 0) :
    mirrorWobbleEnvelope s u = 1 ↔ Wobble s = 0 := by
  unfold mirrorWobbleEnvelope
  rw [cosh_eq_one_iff, mul_eq_zero]
  exact or_iff_left hu

/-- The normalized wobble vanishes exactly when the wobble does. -/
theorem zero_normalized_wobble_iff (s : ℂ) :
    normalizedWobble defaultMarginVector s = 0 ↔ Wobble s = 0 := by
  unfold normalizedWobble
  rw [div_eq_zero_iff]
  exact or_iff_left defaultMargin_pos.ne'

/-- Target invariant: all nontrivial zeros flatten onto the reference line Re(s) = 1/2. -/
def riemann_invariance_42i (isNontrivialZero : ℂ → Prop) : Prop :=
  ∀ s : ℂ, isNontrivialZero s → ∀ u : ℝ, 0 < u → wobbleWave s u = 1

theorem riemann_invariance_42i_of_zero_normalized_wobble
    (isNontrivialZero : ℂ → Prop)
    (h_norm : ∀ s : ℂ, isNontrivialZero s → normalizedWobble defaultMarginVector s = 0) :
    riemann_invariance_42i isNontrivialZero := by
  intro s hs u hu
  exact (wobbleWave_eq_one_iff s hu).mpr (h_norm s hs)

end ConjugateWaveClosure

/-! ### 5. Reverse-RH Prime Resonance Envelopes & Contrapositive Trigger -/

namespace Analytic

structure PrimeResonanceModel where
  psiError : ℝ → ℝ
  isNontrivialZero : ℂ → Prop

/-- von Koch upper envelope when Wobble s = 0 (RH). -/
def BoundedCoherentResonance (M : PrimeResonanceModel) : Prop :=
  (∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) →
  ∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- Off-line resonance spike when Wobble s > 0. The exponent is explicitly
    real: `x ^ (1/2 + δ)` is a real power, not a natural one. -/
def OffLineResonanceSpike (M : PrimeResonanceModel) : Prop :=
  (∃ s : ℂ, M.isNontrivialZero s ∧ Wobble s > 0) →
  ∃ δ : ℝ, δ > 0 ∧ ∃ c : ℝ, c > 0 ∧
    ∀ X : ℝ, ∃ x ≥ X, |M.psiError x| ≥ c * x ^ (1 / 2 + δ)

/-- Helper: For any C > 0, c > 0, and δ > 0, c * x^(1/2 + δ) strictly exceeds
    C * √x * (log x)^2 for sufficiently large x ≥ 2. -/
lemma offLine_spike_eventually_exceeds_vonKoch
    {C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ X ≥ (2 : ℝ), ∀ x ≥ X, C * Real.sqrt x * (Real.log x) ^ 2 < c * x ^ (1 / 2 + δ) := by
  have hε : 0 < c / (2 * C) := by positivity
  have hbound := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound hε
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨X0, hX0⟩ := hbound
  refine ⟨max 2 X0, le_max_left _ _, fun x hx => ?_⟩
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

/-- Contrapositive resonance theorem:
    Given the prime-side von Koch envelope (∃ C > 0, ∀ x ≥ 2, |psiError x| ≤ C * √x * log² x)
    and the reverse-RH spike principle (`OffLineResonanceSpike M`),
    every nontrivial zero is forced to have `Wobble s = 0` (`Re(s) = 1/2`). -/
theorem zero_wobble_of_resonance_bounds (M : PrimeResonanceModel)
    (h_spike : OffLineResonanceSpike M)
    (h_prime_bound : ∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2) :
    ∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0 := by
  intro s hs
  by_contra h_ne
  have h_pos : Wobble s > 0 := lt_of_le_of_ne (wobble_nonneg s) (Ne.symm h_ne)
  rcases h_spike ⟨s, hs, h_pos⟩ with ⟨δ, hδ, c, hc, h_unbounded⟩
  rcases h_prime_bound with ⟨C, hC, h_upper⟩
  rcases offLine_spike_eventually_exceeds_vonKoch (C := C) (c := c) (δ := δ) hC hc hδ with
    ⟨X₀, hX₀, h_dom⟩
  rcases h_unbounded X₀ with ⟨x, hxX₀, h_ge⟩
  have hx2 : 2 ≤ x := le_trans hX₀ hxX₀
  have h1 := h_upper x hx2
  have h2 := h_dom x hxX₀
  linarith

/-- The two resonance principles bundled as one hypothesis: the von Koch
    envelope under zero wobble, and the off-line spike under positive wobble. -/
def CoherentResonanceAxioms (M : PrimeResonanceModel) : Prop :=
  BoundedCoherentResonance M ∧ OffLineResonanceSpike M

/-- Two-way von Koch resonance equivalence: under the coherent resonance
    axioms, zero wobble at every zero is equivalent to the prime-side von Koch
    envelope. -/
theorem zero_wobble_iff_vonKoch_of_coherent_resonance (M : PrimeResonanceModel)
    (h : CoherentResonanceAxioms M) :
    (∀ s : ℂ, M.isNontrivialZero s → Wobble s = 0) ↔
      ∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  constructor
  · intro hz
    exact h.1 hz
  · intro hk
    exact zero_wobble_of_resonance_bounds M h.2 hk

/-- Direct bridge from prime-side von Koch bound + OffLineResonanceSpike to
    `riemann_invariance_42i`. -/
theorem riemann_invariance_42i_of_resonance_bounds (M : PrimeResonanceModel)
    (h_spike : OffLineResonanceSpike M)
    (h_prime_bound : ∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2) :
    FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i M.isNontrivialZero := by
  intro s hs u hu
  have hw := zero_wobble_of_resonance_bounds M h_spike h_prime_bound s hs
  have hw' : FortyTwoI.ConjugateWaveClosure.Wobble s = 0 := hw
  unfold FortyTwoI.ConjugateWaveClosure.wobbleWave
  rw [hw', zero_mul, Real.exp_zero]

end Analytic

/-! ### Perron representation of `-ζ'/ζ`

The Mellin/Perron integral representation in the half-plane of convergence.
Mathlib already has Mellin inversion and the von Mangoldt L-series; what it
lacks is the contour shift (residue theorem on rectangles) that turns this into
the explicit formula with truncation error. -/

namespace Perron

theorem sum_Icc_eq_psi (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi (n:ℝ) := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  rw [show Finset.Ioc 0 n = Finset.Icc 1 n by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega]

theorem psi_nonneg (x : ℝ) : 0 ≤ Chebyshev.psi x := by
  unfold Chebyshev.psi
  exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Perron's representation of `-ζ'/ζ` in the half-plane of convergence:
    the integral of `ψ(t) t^{-(s+1)}` against `s` is `-ζ'/ζ`. This is the
    inversion half of X2; the contour shift that gives the explicit formula
    with truncation error is not formalized. -/
theorem perron_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have h := LSeries_eq_mul_integral_of_nonneg (fun n => ArithmeticFunction.vonMangoldt n)
    zero_le_one hs ?_ (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  · rw [h]
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) =
      ((∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (t : ℂ) ^ (-(s + 1))
    have hI : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI]
    push_cast
    rfl
  · refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards [Filter.eventually_ge_atTop (0:ℕ)] with n hn
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)),
      sum_Icc_eq_psi]
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

/-- `s ↦ ∑ ρ ∈ Z, 1 / (s - ρ)` is continuous on any set disjoint from `Z`. -/
theorem continuousOn_multiset_sum_inv_sub (Z : Multiset ℂ) {S : Set ℂ} (hZ : ∀ ρ ∈ Z, ρ ∉ S) :
    ContinuousOn (fun s : ℂ ↦ (Z.map fun ρ ↦ (s - ρ)⁻¹).sum) S := by
  induction Z using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons ρ Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ContinuousOn.add ?_ (ih fun x hx ↦ hZ x (Multiset.mem_cons_of_mem hx))
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.2 ?_
    rintro rfl
    exact hZ _ (Multiset.mem_cons_self _ Z) hs

/-- A point of a rectangle which is not on its border is an interior point. -/
theorem rectangle_mem_nhds_of_notMem_border {z w ρ : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hρ : ρ ∈ Complex.Rectangle z w) (hρb : ρ ∉ RectangleBorder z w) :
    Complex.Rectangle z w ∈ nhds ρ := by
  rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him]
  rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre, Set.uIcc_of_le him] at hρ
  have hre' : ρ.re ∈ Set.uIcc z.re w.re := by rw [Set.uIcc_of_le hre]; exact hρ.1
  have him' : ρ.im ∈ Set.uIcc z.im w.im := by rw [Set.uIcc_of_le him]; exact hρ.2
  refine ⟨⟨lt_of_le_of_ne hρ.1.1 fun h ↦ hρb ?_, lt_of_le_of_ne hρ.1.2 fun h ↦ hρb ?_⟩,
    ⟨lt_of_le_of_ne hρ.2.1 fun h ↦ hρb ?_, lt_of_le_of_ne hρ.2.2 fun h ↦ hρb ?_⟩⟩
  · exact Or.inl (Or.inl (Or.inr ⟨h.symm, him'⟩))
  · exact Or.inr ⟨h, him'⟩
  · exact Or.inl (Or.inl (Or.inl ⟨hre', h.symm⟩))
  · exact Or.inl (Or.inr ⟨hre', h⟩)

open Classical in
/-- The integral of `h s / (s - ρ)` over the boundary of a rectangle, for `h` holomorphic on
the rectangle and `ρ` not on its border. -/
theorem rectangleIntegral_inv_sub_mul {z w ρ : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {h : ℂ → ℂ} (hh : HolomorphicOn h (Complex.Rectangle z w)) (hρ : ρ ∉ RectangleBorder z w) :
    RectangleIntegral (fun s ↦ (s - ρ)⁻¹ * h s) z w =
      if ρ ∈ Complex.Rectangle z w then 2 * Real.pi * Complex.I * h ρ else 0 := by
  split_ifs with hmem
  · have hnhds := rectangle_mem_nhds_of_notMem_border hre him hmem hρ
    have key := ResidueTheoremOnRectangleWithSimplePole (f := fun s ↦ (s - ρ)⁻¹ * h s)
      (g := dslope h ρ) (A := h ρ) hre him hnhds ((Complex.differentiableOn_dslope hnhds).2 hh) (by
        intro s hs
        have hsρ : s ≠ ρ := hs.2
        have h0 : s - ρ ≠ 0 := sub_ne_zero.2 hsρ
        simp only [Pi.sub_apply]
        rw [dslope_of_ne _ hsρ, slope_def_field]
        field_simp)
    rw [RectangleIntegral', smul_eq_mul] at key
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← key]
    field_simp
  · refine HolomorphicOn.vanishesOnRectangle (U := Complex.Rectangle z w) ?_ subset_rfl
    refine DifferentiableOn.mul ?_ hh
    refine (differentiableOn_id.sub (differentiableOn_const _)).inv fun s hs ↦ sub_ne_zero.2 ?_
    rintro rfl
    exact hmem hs

open Classical in
/-- **Residue theorem on a rectangle** for a function `(∑ ρ ∈ Z, 1 / (s - ρ) + φ s) * h s`,
where `φ` and `h` are holomorphic on the rectangle and no point of `Z` lies on its border. -/
theorem rectangleIntegral_multiset_sum_inv_sub_add_mul {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) {φ h : ℂ → ℂ} (hφ : HolomorphicOn φ (Complex.Rectangle z w))
    (hh : HolomorphicOn h (Complex.Rectangle z w)) (Z : Multiset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∉ RectangleBorder z w) :
    RectangleIntegral (fun s ↦ ((Z.map fun ρ ↦ (s - ρ)⁻¹).sum + φ s) * h s) z w =
      2 * Real.pi * Complex.I * ((Z.filter (· ∈ Complex.Rectangle z w)).map h).sum := by
  have hsub := rectangleBorder_subset_rectangle z w
  induction Z using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, zero_add, Multiset.filter_zero, mul_zero]
    exact HolomorphicOn.vanishesOnRectangle (U := Complex.Rectangle z w) (hφ.mul hh) subset_rfl
  | cons ρ Z ih =>
    have hZ' : ∀ x ∈ Z, x ∉ RectangleBorder z w := fun x hx ↦ hZ x (Multiset.mem_cons_of_mem hx)
    have hρ : ρ ∉ RectangleBorder z w := hZ ρ (Multiset.mem_cons_self ρ Z)
    have hfun : (fun s ↦ (((ρ ::ₘ Z).map fun ρ ↦ (s - ρ)⁻¹).sum + φ s) * h s) =
        (fun s ↦ (s - ρ)⁻¹ * h s) + fun s ↦ ((Z.map fun ρ ↦ (s - ρ)⁻¹).sum + φ s) * h s := by
      funext s
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
      ring
    have hint₁ : RectangleBorderIntegrable (fun s ↦ (s - ρ)⁻¹ * h s) z w := by
      refine ContinuousOn.rectangleBorder_integrable
        (ContinuousOn.mul ?_ (hh.continuousOn.mono hsub))
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.2 ?_
      rintro rfl
      exact hρ hs
    have hint₂ : RectangleBorderIntegrable
        (fun s ↦ ((Z.map fun ρ ↦ (s - ρ)⁻¹).sum + φ s) * h s) z w :=
      ContinuousOn.rectangleBorder_integrable
        (((continuousOn_multiset_sum_inv_sub Z hZ').add (hφ.continuousOn.mono hsub)).mul
          (hh.continuousOn.mono hsub))
    rw [hfun, RectangleBorderIntegrable.add hint₁ hint₂, ih hZ',
      rectangleIntegral_inv_sub_mul hre him hh hρ]
    split_ifs with hmem
    · rw [Multiset.filter_cons_of_pos _ hmem, Multiset.map_cons, Multiset.sum_cons]
      ring
    · rw [Multiset.filter_cons_of_neg _ hmem, zero_add]


/-- The residue at the pole `s = 1` of the Perron integrand `-ζ'/ζ · xˢ / s` is `x`. -/
theorem residue_perron_pole {x : ℝ} (hx : 0 < x) :
    residue ((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) *
      fun s => (x:ℂ)^s / s) 1 = x := by
  apply residue_eq_of_tendsto
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hUmem : ({0}ᶜ : Set ℂ) ∈ nhds (1:ℂ) := hU.mem_nhds (by simp : (1:ℂ) ≠ 0)
  have hcp : Differentiable ℂ (fun s : ℂ => (x:ℂ)^s) := by
    have h : (fun s : ℂ => (x:ℂ)^s) = fun s => Complex.exp (s * Complex.log x) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne')]
      ring_nf
    rw [h]
    fun_prop
  have hg : HolomorphicOn (fun s : ℂ => (x:ℂ)^s / s) ({0}ᶜ : Set ℂ) := by
    refine DifferentiableOn.div hcp.differentiableOn differentiableOn_id ?_
    intro z hz
    simpa using hz
  have hA : ((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) -
      fun s => (1:ℂ) * (s - 1)⁻¹) =O[nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ] (1 : ℂ → ℂ) := by
    have hfun : (fun s : ℂ => -deriv riemannZeta s / riemannZeta s) =
        -deriv riemannZeta / riemannZeta := by
      funext s
      rfl
    have hfun2 : (fun s : ℂ => (1:ℂ) * (s - 1)⁻¹) = fun z => (z - 1)⁻¹ := by
      funext s
      rw [one_mul]
    rw [hfun, hfun2]
    exact riemannZetaLogDerivResidueBigO
  have hRes := ResidueMult (p := 1) (A := 1)
    (f := fun s : ℂ => -deriv riemannZeta s / riemannZeta s)
    (g := fun s : ℂ => (x:ℂ)^s / s) (U := {0}ᶜ) hg hUmem hA
  have hsplit : (fun s : ℂ => (s - 1) *
      (((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) *
        fun s => (x:ℂ)^s / s) s)) =ᶠ[nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ]
      (fun s => (s - 1) * ((1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹)) +
        fun s => (s - 1) *
          ((((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) *
            fun s => (x:ℂ)^s / s) s) - (1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹) := by
    filter_upwards with s
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  have hmain : Filter.Tendsto (fun s : ℂ =>
      (s - 1) * ((1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹)) (nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ)
      (nhds (1 * ((fun s : ℂ => (x:ℂ)^s / s) 1))) := by
    have heq : (fun s : ℂ =>
        (s - 1) * ((1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹))
        =ᶠ[nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ] fun _ => 1 * ((fun s : ℂ => (x:ℂ)^s / s) 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h : (s - 1) ≠ 0 := sub_ne_zero.mpr hs
      field_simp
    exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  have hzero : Filter.Tendsto (fun s : ℂ => (s - 1) *
      ((((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) *
        fun s => (x:ℂ)^s / s) s) - (1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹))
      (nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ) (nhds 0) := by
    have hmul : (fun s : ℂ => (s - 1) *
        ((((fun s : ℂ => -deriv riemannZeta s / riemannZeta s) *
          fun s => (x:ℂ)^s / s) s) - (1 * ((fun s : ℂ => (x:ℂ)^s / s) 1)) * (s - 1)⁻¹))
        =O[nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ] (fun s : ℂ => (s - 1)) := by
      have h := hRes.mul (Asymptotics.isBigO_refl (fun s : ℂ => s - 1) _)
      simpa [mul_comm, mul_sub, sub_mul] using h
    refine hmul.trans_tendsto ?_
    have h : Filter.Tendsto (fun s : ℂ => s - 1) (nhds (1:ℂ)) (nhds ((1:ℂ) - 1)) :=
      (Filter.tendsto_id.sub tendsto_const_nhds)
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hfin := (hmain.add hzero).congr' hsplit.symm
  have hgx : 1 * ((fun s : ℂ => (x:ℂ)^s / s) 1) = x := by
    simp
  simpa [hgx] using hfin


end Perron

end FortyTwoI
