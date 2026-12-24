/-
# Toward Li's converse: the single-pair dominance lemma

Li's criterion is `(∀ n, λₙ.re ≥ 0) ↔ RH`. The forward direction is in
`FortyTwoI/WobbleBridge.lean` (`liSum_re_nonneg`, finite zero sets); the
converse remains open. This module proves the single-pair blocker named in
`docs/plans/analytic-core-prep.md` (L3), in its correct modal form:

  for `z ≠ 0` with `‖z‖ ≠ 1`, `(2 - z^n - z⁻¹^n).re < 0` **frequently**
  in `n` (not eventually — the sign oscillates, e.g. `z = -2`).

The full converse still needs a dominance argument over the infinite zero set
and simultaneous approximation for finitely many dominant angles; nothing here
claims RH or discharges `H_bridge`.
-/

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds

open Filter Real Complex

noncomputable section

namespace FortyTwoI.Analytic.LiConverse

/-- The paired Li contribution of a single `z = 1 - 1/ρ`: `2 - z^n - z⁻ⁿ`.
    Irreducible so that unification at huge indices (e.g. `2^63`) never unfolds
    `z ^ n` and goes into `npowRec` recursion. -/
irreducible_def liPair (z : ℂ) (n : ℕ) : ℂ := 2 - z ^ n - z⁻¹ ^ n

/-- Real part of `2 - w - w⁻¹` in terms of `w.re` and `‖w‖`. -/
theorem liPair_re_eq (w : ℂ) :
    (2 - w - w⁻¹).re = 2 - w.re * (1 + (‖w‖ ^ 2)⁻¹) := by
  simp only [Complex.sub_re]
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  norm_num
  ring

/-- On the unit circle, every paired Li contribution is nonnegative. -/
theorem liPair_re_nonneg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    0 ≤ (liPair z n).re := by
  rw [liPair_def]
  have hnorm : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hle : (z ^ n).re ≤ 1 := by
    calc (z ^ n).re ≤ ‖z ^ n‖ := Complex.re_le_norm _
      _ = 1 := hnorm
  rw [inv_pow, liPair_re_eq, hnorm]
  norm_num
  linarith

/-- `liPair` is invariant under inversion. -/
theorem liPair_inv (z : ℂ) (n : ℕ) : liPair z⁻¹ n = liPair z n := by
  rw [liPair_def, liPair_def]
  rw [inv_inv]
  ring

/-- For every real angle, `cos (n * θ) ≥ 1/2` for arbitrarily large `n`.
    Dirichlet's approximation theorem handles the irrational case; rational
    angles use multiples of the denominator. -/
theorem cos_nat_mul_frequently_ge_half (θ : ℝ) :
    ∃ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ Real.cos (n * θ) := by
  rw [frequently_atTop]
  intro N
  set ξ : ℝ := θ / (2 * π) with hξ
  by_cases hrat : ∃ q : ℚ, ξ = q
  · rcases hrat with ⟨q, hq⟩
    refine ⟨q.den * (N + 1), ?_, ?_⟩
    · have hd : 1 ≤ q.den := q.pos
      calc N ≤ N + 1 := Nat.le_succ N
        _ = 1 * (N + 1) := by simp
        _ ≤ q.den * (N + 1) := Nat.mul_le_mul_right (N + 1) hd
    · have hθ : θ = (q : ℝ) * (2 * π) := by
        have hξq : θ / (2 * π) = (q : ℝ) := hξ.symm.trans hq
        have h2π : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp [h2π] at hξq
        linarith
      have hnθ : (q.den * (N + 1) : ℕ) * θ =
          (((N + 1 : ℕ) : ℤ) * q.num : ℤ) * (2 * π) := by
        rw [hθ, Rat.cast_def]
        push_cast
        field_simp [show (q.den : ℝ) ≠ 0 by positivity]
      rw [hnθ, Real.cos_int_mul_two_pi]
      norm_num
  · have hirr : Irrational ξ := by
      simpa [Irrational, eq_comm] using hrat
    -- Positive separation of the finitely many `j ≤ N` from integers.
    let d : ℕ → ℝ := fun j => |(j : ℝ) * ξ - round ((j : ℝ) * ξ)|
    have hd_pos : ∀ j, 1 ≤ j → j ≤ N → 0 < d j := by
      intro j hj1 hjN
      have hne : (j : ℝ) * ξ ≠ round ((j : ℝ) * ξ) := by
        intro heq
        have hξrat : ξ = (round ((j : ℝ) * ξ) : ℝ) / (j : ℝ) := by
          have hj0 : (j : ℝ) ≠ 0 := by positivity
          rw [eq_div_iff hj0]
          linarith
        exact hrat ⟨(round ((j : ℝ) * ξ) : ℚ) / (j : ℚ), by
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
          exact hξrat⟩
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    let S : Finset ℕ := Finset.Icc 1 N
    have hS_pos : ∀ h : S.Nonempty, 0 < S.inf' h d := by
      intro h
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hj' : j ∈ Finset.Icc 1 N := by simpa [S] using hj
      exact hd_pos j (Finset.mem_Icc.mp hj').1 (Finset.mem_Icc.mp hj').2
    let δ : ℝ := if h : S.Nonempty then S.inf' h d else 1
    have hδ_pos : 0 < δ := by
      by_cases h : S.Nonempty
      · simp [δ, h, hS_pos h]
      · simp [δ, h]
    obtain ⟨M, hM⟩ := exists_nat_gt (max (6 * π / δ) (6 * π))
    have hMpos : 0 < M := by
      have h6π : (0 : ℝ) < 6 * π := by positivity
      have hMreal : (0 : ℝ) < (M : ℝ) := h6π.trans ((le_max_right _ _).trans_lt hM)
      exact_mod_cast hMreal
    obtain ⟨k, hk1, hkM, hkapprox⟩ := exists_nat_abs_mul_sub_round_le ξ (Nat.pos_of_ne_zero hMpos.ne')
    have hk_gt : N < k := by
      by_contra hle
      have hkS : k ∈ S := by
        simp [S, Nat.succ_le_of_lt hk1, Nat.le_of_not_gt hle]
      have hSne : S.Nonempty := ⟨k, hkS⟩
      have hkd : δ ≤ d k := by
        change (if h : S.Nonempty then S.inf' h d else 1) ≤ d k
        rw [dite_eq_left]
        exact Finset.inf'_le d hkS
      have hsmall : d k < δ := by
        have hMδ : 6 * π / δ < (M : ℝ) := (le_max_left _ _).trans_lt hM
        have hδM : 1 / ((M : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h6πδ : 6 * π < δ * (M : ℝ) := by
            simpa [mul_comm] using (div_lt_iff₀ hδ_pos).mp hMδ
          nlinarith [h6πδ, hδ_pos, Real.pi_gt_three]
        exact lt_of_le_of_lt hkapprox hδM
      exact not_lt_of_ge hkd hsmall
    refine ⟨k, hk_gt.le, ?_⟩
    set m : ℤ := round ((k : ℝ) * ξ)
    have hangle : |(k : ℝ) * θ - (m : ℝ) * (2 * π)| ≤ π / 3 := by
      have hscale : (k : ℝ) * θ - (m : ℝ) * (2 * π) = (2 * π) * (((k : ℝ) * ξ - (m : ℝ))) := by
        rw [hξ]
        field_simp [show (2 * π : ℝ) ≠ 0 by positivity]
      rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hmk : (m : ℝ) = round ((k : ℝ) * ξ) := rfl
      have hsmall : |(k : ℝ) * ξ - (m : ℝ)| ≤ 1 / ((M : ℝ) + 1) := by
        rw [hmk]
        exact hkapprox
      calc 2 * π * |(k : ℝ) * ξ - (m : ℝ)|
          ≤ 2 * π * (1 / ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (2 * π) / ((M : ℝ) + 1) := by ring
        _ ≤ π / 3 := by
          have hMpi : 6 * π < (M : ℝ) := (le_max_right _ _).trans_lt hM
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hMpi, Real.pi_gt_three]
    have hcos_eq : Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * θ - (m : ℝ) * (2 * π)) := by
      have h := (Real.cos_add_int_mul_two_pi ((k : ℝ) * θ) (-m)).symm
      convert h using 2
      · push_cast
        ring
    rw [hcos_eq]
    have habs : |(k : ℝ) * θ - (m : ℝ) * (2 * π)| ≤ π / 3 := hangle
    have hnonneg : 0 ≤ |(k : ℝ) * θ - (m : ℝ) * (2 * π)| := abs_nonneg _
    have hpi3 : (π / 3 : ℝ) ≤ π := by nlinarith [Real.pi_pos]
    have hcos_ge : Real.cos (π / 3) ≤ Real.cos |(k : ℝ) * θ - (m : ℝ) * (2 * π)| :=
      Real.cos_le_cos_of_nonneg_of_le_pi hnonneg hpi3 habs
    rw [Real.cos_abs] at hcos_ge
    have hcos_pi3 : Real.cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
    linarith

/- Real part of `z^n` via its norm and argument. -/
set_option linter.unusedSimpArgs false in
theorem re_pow_eq_norm_pow_mul_cos (z : ℂ) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
  have hbase : z = (‖z‖ : ℂ) * (Real.cos (Complex.arg z) + Real.sin (Complex.arg z) * I) := by
    calc
      z = ‖z‖ * Complex.exp (Complex.arg z * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = (‖z‖ : ℂ) * (Real.cos (Complex.arg z) + Real.sin (Complex.arg z) * I) := by
        rw [Complex.exp_ofReal_mul_I]
  have hunit :
      ((Real.cos (Complex.arg z) + Real.sin (Complex.arg z) * I : ℂ) ^ n) =
        (Real.cos ((n : ℝ) * Complex.arg z) + Real.sin ((n : ℝ) * Complex.arg z) * I : ℂ) := by
    have h := Complex.cos_add_sin_mul_I_pow n (Complex.arg z : ℂ)
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using h
  conv_lhs =>
    rw [hbase, mul_pow, hunit]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re]

/-- **Single-pair negativity, off the unit circle.** For `z ≠ 0` with `‖z‖ ≠ 1`,
    `(2 - z^n - z⁻ⁿ).re < 0` for arbitrarily large `n`. This is the correct
    modal form of the L3 requirement in `docs/plans/analytic-core-prep.md`:
    "eventually" is false (the sign oscillates), while "frequently" holds. -/
theorem liPair_re_frequently_neg_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    ∃ᶠ n : ℕ in atTop, (liPair z n).re < 0 := by
  have hlim : Tendsto (fun n : ℕ => ‖z‖ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hz
  have hev : ∀ᶠ n : ℕ in atTop, 4 < ‖z‖ ^ n :=
    hlim.eventually (eventually_gt_atTop 4)
  have hfreq := (cos_nat_mul_frequently_ge_half (Complex.arg z)).and_eventually hev
  refine hfreq.mono ?_
  intro n ⟨hcos, hpow⟩
  rw [liPair_def]
  rw [inv_pow, liPair_re_eq, re_pow_eq_norm_pow_mul_cos]
  have hnormpow : ‖z ^ n‖ = ‖z‖ ^ n := norm_pow z n
  rw [hnormpow]
  have hbig : 2 < (‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z)) *
      (1 + ((‖z‖ ^ n) ^ 2)⁻¹) := by
    have hpow_nonneg : 0 ≤ ‖z‖ ^ n := by positivity
    have hmain : (1 / 2 : ℝ) * ‖z‖ ^ n ≤
        (‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z)) * (1 + ((‖z‖ ^ n) ^ 2)⁻¹) := by
      calc (1 / 2 : ℝ) * ‖z‖ ^ n
          ≤ (‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z)) * 1 := by
            nlinarith
        _ ≤ (‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z)) * (1 + ((‖z‖ ^ n) ^ 2)⁻¹) := by
            have hmul_nonneg : 0 ≤ ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by nlinarith
            have hterm : 1 ≤ 1 + ((‖z‖ ^ n) ^ 2)⁻¹ := by
              have : 0 ≤ ((‖z‖ ^ n) ^ 2)⁻¹ := by positivity
              linarith
            exact mul_le_mul_of_nonneg_left hterm hmul_nonneg
    nlinarith
  linarith

/-- `x + x⁻¹ > 2` for positive `x ≠ 1`. -/
theorem two_lt_add_inv_of_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    2 < x + x⁻¹ := by
  rw [← sub_pos]
  have hdiff : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
    field_simp [ne_of_gt hx]
    ring
  rw [hdiff]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)) hx

/-- Pointwise negativity for a positive real base `a > 1` and any `n ≥ 1`:
    `aⁿ + a⁻ⁿ > 2`. This covers prescribed huge indices such as `2^63`,
    `2^64`, `2^65` without evaluating the enormous power. -/
theorem liPair_re_neg_of_one_lt_real {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) :
    (liPair (a : ℂ) n).re < 0 := by
  rw [liPair_def]
  rw [inv_pow, liPair_re_eq]
  set x : ℝ := a ^ n with hxdef
  have hx : 1 < x := by
    rw [hxdef]
    exact one_lt_pow₀ ha (by omega)
  have hapos : 0 < a := by linarith
  have hxpos : 0 < x := by linarith
  have hre : ((a : ℂ) ^ n).re = x := by
    rw [← Complex.ofReal_pow a n, hxdef]
    exact Complex.ofReal_re (a ^ n)
  have hnorm : ‖(a : ℂ) ^ n‖ = x := by
    rw [hxdef, norm_pow]
    simp [abs_of_pos hapos]
  have hsimp : (((a : ℂ) ^ n).re) * (1 + (‖(a : ℂ) ^ n‖ ^ 2)⁻¹) = x + x⁻¹ := by
    rw [hre, hnorm]
    field_simp [ne_of_gt hxpos]
  rw [hsimp]
  have htwo : 2 < x + x⁻¹ := by
    rw [← sub_pos]
    have hdiff : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
      field_simp [ne_of_gt hxpos]
      ring
    rw [hdiff]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))) hxpos
  linarith

/- Square classes in ℚ*/(ℚ*)²: a prime is never a rational square, so
   `p^(2k)` is the trivial class and every `p^(2k+1)` is `[p]`. -/

/-- `2^64 = (2^32)²` is a rational square — the trivial square class. -/
theorem two_pow_64_is_rat_sq : IsSquare ((2 : ℚ) ^ 64) := by
  refine ⟨(2 : ℚ) ^ 32, ?_⟩
  rw [← pow_add]

/-- Every odd power of 2 lies in the square class `[2]`: `2^(2k+1) = 2·(2^k)²`. -/
theorem two_pow_odd_class (k : ℕ) : (2 : ℚ) ^ (2 * k + 1) = 2 * ((2 : ℚ) ^ k) ^ 2 := by
  rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add, pow_add]
  ring

/-- A prime cannot be a squared product of rational numbers. -/
theorem prime_not_rat_sq {p : ℕ} (hp : Nat.Prime p) : ¬ IsSquare (p : ℚ) := by
  rintro ⟨q, hq⟩
  have hsqRat : IsSquare (p : ℚ) := ⟨q, hq⟩
  exact hp.not_isSquare ((Rat.isSquare_natCast_iff).mp hsqRat)

/-- The square-class representatives `2^63` and `2^65` (both `[2]`; `2^64` is
    the trivial class and is ignored) for a positive real base `a > 1`. -/
theorem liPair_re_neg_at_two_pow_63_65 {a : ℝ} (ha : 1 < a) :
    (liPair (a : ℂ) (2 ^ 63)).re < 0 ∧
    (liPair (a : ℂ) (2 ^ 65)).re < 0 := by
  refine ⟨liPair_re_neg_of_one_lt_real (a := a) ha (n := 2 ^ 63) ?_,
    liPair_re_neg_of_one_lt_real (a := a) ha (n := 2 ^ 65) ?_⟩
  · exact Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) 63)
  · exact Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) 65)

/-- When `arg z ≡ 0 (mod π)` (a rotation of Θ on the real axis) and `n` is
    positive even, `cos (n · arg z) = 1`, so `zⁿ = ‖z‖ⁿ > 0` and the paired
    contribution is negative for every `‖z‖ ≠ 1`. No density argument needed. -/
theorem liPair_re_neg_of_arg_mod_pi_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    (harg : ∃ k : ℤ, Complex.arg z = (k : ℝ) * π)
    {n : ℕ} (hnpos : 0 < n) (hneven : Even n) :
    (liPair z n).re < 0 := by
  rcases harg with ⟨k, hk⟩
  rcases hneven with ⟨m, hm⟩
  subst n
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set x : ℝ := ‖z‖ ^ (2 * m) with hxdef
  have hxpos : 0 < x := by positivity
  have hx1 : x ≠ 1 := by
    intro hx
    apply hz1
    rcases lt_or_gt_of_ne hz1 with hlt | hgt
    · have hxlt : x < 1 := by
        rw [hxdef]
        exact pow_lt_one₀ hnorm.le hlt (by omega)
      linarith
    · have hxgt : 1 < x := by
        rw [hxdef]
        exact one_lt_pow₀ hgt (by omega)
      linarith
  rw [liPair_def, inv_pow, liPair_re_eq, re_pow_eq_norm_pow_mul_cos]
  have hnormpow : ‖z ^ (m + m)‖ = ‖z‖ ^ (m + m) := norm_pow z _
  rw [hnormpow]
  have hcos : Real.cos (((m + m : ℕ) : ℝ) * Complex.arg z) = 1 := by
    rw [hk]
    have hangle : ((m + m : ℕ) : ℝ) * ((k : ℝ) * π) = ((m : ℤ) * k : ℤ) * (2 * π) := by
      push_cast
      ring
    rw [hangle, Real.cos_int_mul_two_pi]
  have hxdef' : x = ‖z‖ ^ (m + m) := by
    rw [hxdef]
    congr 1
    omega
  rw [hcos, ← hxdef']
  have hsimp : x * (1 + (x ^ 2)⁻¹) = x + x⁻¹ := by
    field_simp [ne_of_gt hxpos]
  rw [mul_one, hsimp]
  linarith [two_lt_add_inv_of_pos_of_ne_one hxpos hx1]

/-- The square-class representatives `2^63` and `2^65` for `arg z ≡ 0 (mod π)`,
    with no large-power evaluation. `2^64 = (2^32)²` is the trivial square class
    (`two_pow_64_is_rat_sq`) and is ignored; `liPair_re_neg_of_arg_mod_pi_zero`
    still covers it for evenness-based checks. -/
theorem liPair_re_neg_at_two_pow_63_65_of_arg_mod_pi_zero {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1) (harg : ∃ k : ℤ, Complex.arg z = (k : ℝ) * π) :
    (liPair z (2 ^ 63)).re < 0 ∧
    (liPair z (2 ^ 65)).re < 0 := by
  have heven : ∀ k : ℕ, 0 < k → Even (2 ^ k) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    refine ⟨2 ^ j, ?_⟩
    rw [pow_succ']
    ring
  have hpos : ∀ k : ℕ, 0 < 2 ^ k := fun k => pow_pos (by decide : (0 : ℕ) < 2) k
  exact ⟨liPair_re_neg_of_arg_mod_pi_zero hz0 hz1 harg (hpos 63) (heven 63 (by omega)),
    liPair_re_neg_of_arg_mod_pi_zero hz0 hz1 harg (hpos 65) (heven 65 (by omega))⟩

/-- **Single-pair negativity, off the unit circle** (either side). -/
theorem liPair_re_frequently_neg {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1) :
    ∃ᶠ n : ℕ in atTop, (liPair z n).re < 0 := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rcases lt_or_gt_of_ne hz1 with hlt | hgt
  · have hgtinv : 1 < ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hnorm_pos).mpr hlt
    have hfreq := liPair_re_frequently_neg_of_one_lt_norm (z := z⁻¹) hgtinv
    simpa [liPair_inv] using hfreq
  · exact liPair_re_frequently_neg_of_one_lt_norm hgt

end FortyTwoI.Analytic.LiConverse
