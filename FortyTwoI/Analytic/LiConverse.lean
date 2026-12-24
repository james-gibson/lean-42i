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
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Filter Real Complex
open scoped Topology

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

/- How many primes land at a variation of `π^e`? Three readings, three counts.
   (1) Square-class variations `π^e·q²` (`q ∈ ℚ*`): at most one prime.
       Two distinct ones would force `p₁/p₂` to be a rational square, impossible
       for distinct primes by `p₁`-adic valuation (= 1, odd). Zero if `π^e` is
       irrational, which is open.
   (2) Phase shifts `π^e + nπ` (`n ∈ ℤ`): at most one prime, and none at `n = 0`
       since `22 < π^e < 23`. A hit at `n ≠ 0` forces `π^e = p − nπ`
       transcendental — expected, not proved.
   (3) Asymptotic constant class: infinitely many (every prime), by
       `FortyTwoI.WobbleBridge.pi_rpow_exp_absorbed` and `polyScale_eq_prime`. -/

/-- `22 < π^e < 23`, from mathlib's 20-digit π and 9-digit e/log bounds. -/
theorem pi_rpow_exp_bounds : (22 : ℝ) < Real.pi ^ Real.exp 1 ∧ Real.pi ^ Real.exp 1 < 23 := by
  have hlog_mul : Real.log Real.pi = Real.log 3 + Real.log (Real.pi / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hlog_le : Real.log Real.pi < 1.1458099 := by
    rw [hlog_mul]
    have h3 : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
    have hxle : Real.log (Real.pi / 3) ≤ Real.pi / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
    nlinarith
  have hlog_ge : 1.14359 < Real.log Real.pi := by
    rw [hlog_mul]
    have h3 : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
    have hxle : 1 - (Real.pi / 3)⁻¹ ≤ Real.log (Real.pi / 3) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    have hpi : 3.14159265358979323846 < Real.pi := Real.pi_gt_d20
    have hinv : (Real.pi / 3)⁻¹ < 0.95493 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hE_le : Real.exp 1 * Real.log Real.pi < 3.1149 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hlogpos : 0 < Real.log Real.pi := by positivity
    nlinarith
  have hE_ge : 3.1085 < Real.exp 1 * Real.log Real.pi := by
    have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hlogpos : 0 < Real.log Real.pi := by positivity
    nlinarith
  rw [Real.rpow_def_of_pos Real.pi_pos]
  have hE_comm : Real.log Real.pi * Real.exp 1 = Real.exp 1 * Real.log Real.pi := mul_comm _ _
  rw [hE_comm]
  constructor
  · have hexp3 : 20.085536 < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [sq_pos_of_pos hepos]
    have hdelta_low : (Real.exp 1 * Real.log Real.pi - 3) + 1 ≤
        Real.exp (Real.exp 1 * Real.log Real.pi - 3) := Real.add_one_le_exp _
    rw [show Real.exp 1 * Real.log Real.pi = 3 + (Real.exp 1 * Real.log Real.pi - 3) by ring, Real.exp_add]
    nlinarith
  · have hexp3 : Real.exp 3 < 20.085538 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [sq_pos_of_pos hepos]
    have hexpδ : Real.exp (Real.exp 1 * Real.log Real.pi - 3) <
        1 / (1 - (Real.exp 1 * Real.log Real.pi - 3)) :=
      exp_bound_div_one_sub_of_interval' (by linarith) (by linarith)
    rw [show Real.exp 1 * Real.log Real.pi = 3 + (Real.exp 1 * Real.log Real.pi - 3) by ring, Real.exp_add]
    have hfrac : 1 / (1 - (Real.exp 1 * Real.log Real.pi - 3)) < 1.13 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hδfrac : Real.exp (Real.exp 1 * Real.log Real.pi - 3) < 1.13 := hexpδ.trans hfrac
    have hprod : Real.exp 3 * Real.exp (Real.exp 1 * Real.log Real.pi - 3) < 20.085538 * 1.13 := by
      calc Real.exp 3 * Real.exp (Real.exp 1 * Real.log Real.pi - 3)
          < 20.085538 * Real.exp (Real.exp 1 * Real.log Real.pi - 3) :=
            mul_lt_mul_of_pos_right hexp3 (Real.exp_pos _)
        _ < 20.085538 * 1.13 := mul_lt_mul_of_pos_left hδfrac (by norm_num)
    nlinarith

/-- `π^e` is not a natural number: no prime lands at the unshifted phase `π^e`. -/
theorem pi_rpow_exp_not_nat (n : ℕ) : Real.pi ^ Real.exp 1 ≠ (n : ℝ) := by
  rcases pi_rpow_exp_bounds with ⟨hlo, hhi⟩
  intro h
  by_cases hn : n ≤ 22
  · have : (n : ℝ) ≤ 22 := by exact_mod_cast hn
    linarith
  · have : (23 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn))
    linarith

/- At most one prime lands at a rational-square variation `c · q²`, for any
   nonzero real constant `c` (in particular `π^e` and `e^π`). -/
set_option linter.style.haveILetI false in
theorem at_most_one_prime_square_class {c : ℝ} (hc : c ≠ 0) :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ q₁ : ℚ, (p₁ : ℝ) = c * (q₁ : ℝ) ^ 2) →
      (∃ q₂ : ℚ, (p₂ : ℝ) = c * (q₂ : ℝ) ^ 2) →
      p₁ = p₂ := by
  intro p₁ p₂ hp₁ hp₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
  by_contra hne
  have hq₁ : (q₁ : ℝ) ≠ 0 := by
    intro h
    rw [h] at h₁
    norm_num at h₁
    exact hp₁.ne_zero (by exact_mod_cast h₁)
  have hq₂ : (q₂ : ℝ) ≠ 0 := by
    intro h
    rw [h] at h₂
    norm_num at h₂
    exact hp₂.ne_zero (by exact_mod_cast h₂)
  have hratio_real : (p₁ : ℝ) / (p₂ : ℝ) = ((q₁ : ℝ) / (q₂ : ℝ)) ^ 2 := by
    rw [h₁, h₂]
    field_simp [hc, hq₁, hq₂]
  have hratio_rat : (p₁ : ℚ) / (p₂ : ℚ) = (q₁ / q₂) ^ 2 := by
    apply Rat.cast_injective (α := ℝ)
    simpa [Rat.cast_div, Rat.cast_pow] using hratio_real
  have hsq : IsSquare ((p₁ : ℚ) / (p₂ : ℚ)) := ⟨q₁ / q₂, by rw [hratio_rat, sq]⟩
  letI : Fact (Nat.Prime p₁) := ⟨hp₁⟩
  have heven := (Rat.isSquare_iff_even_factorization.mp hsq).2 p₁ hp₁
  have hp2_ne : padicValRat p₁ (p₂ : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    have hndvd : ¬ p₁ ∣ p₂ := by
      rw [Nat.dvd_prime hp₂]
      rintro (h | h)
      · exact hp₁.ne_one h
      · exact hne h
    rw [multiplicity_eq_zero_of_not_dvd hndvd]
    norm_num
  have hval : padicValRat p₁ ((p₁ : ℚ) / (p₂ : ℚ)) = 1 := by
    rw [padicValRat.div (by exact_mod_cast hp₁.ne_zero) (by exact_mod_cast hp₂.ne_zero),
      padicValRat.self hp₁.one_lt, hp2_ne, sub_zero]
  rw [hval] at heven
  norm_num at heven

/-- At most one prime lands anywhere on the phase lattice `c + nπ` (`n ∈ ℤ`),
    for any real constant `c` — in particular `π^e` and `e^π`. -/
theorem at_most_one_prime_phase_shift (c : ℝ) :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ n₁ : ℤ, (p₁ : ℝ) = c + (n₁ : ℝ) * Real.pi) →
      (∃ n₂ : ℤ, (p₂ : ℝ) = c + (n₂ : ℝ) * Real.pi) →
      p₁ = p₂ := by
  intro p₁ p₂ hp₁ hp₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
  have hsub : (p₁ : ℝ) - (p₂ : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) * Real.pi := by
    push_cast
    linarith
  by_contra hne
  have hn : n₁ - n₂ ≠ 0 := by
    intro h
    rw [h] at hsub
    norm_num at hsub
    have hp : (p₁ : ℝ) = (p₂ : ℝ) := by linarith
    exact hne (by exact_mod_cast hp)
  have hpi : Real.pi = (((p₁ : ℚ) - (p₂ : ℚ)) / ((n₁ - n₂ : ℤ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff (by exact_mod_cast hn)]
    linarith
  exact irrational_pi ⟨((p₁ : ℚ) - (p₂ : ℚ)) / ((n₁ - n₂ : ℤ) : ℚ),
    by simpa [Rat.cast_div, Rat.cast_sub] using hpi.symm⟩

/-- No prime lands at the unshifted phase `π^e` (the `n = 0` case). -/
theorem no_prime_pi_pow_e_phase_shift_zero (p : ℕ) :
    (p : ℝ) ≠ Real.pi ^ Real.exp 1 := by
  exact Ne.symm (pi_rpow_exp_not_nat p)

/-- Specializations to `π^e`, keeping the ledger's theorem addresses stable. -/
theorem at_most_one_prime_pi_pow_e_square_class :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ q₁ : ℚ, (p₁ : ℝ) = Real.pi ^ Real.exp 1 * (q₁ : ℝ) ^ 2) →
      (∃ q₂ : ℚ, (p₂ : ℝ) = Real.pi ^ Real.exp 1 * (q₂ : ℝ) ^ 2) →
      p₁ = p₂ :=
  at_most_one_prime_square_class (Real.rpow_pos_of_pos Real.pi_pos (Real.exp 1)).ne'

theorem at_most_one_prime_pi_pow_e_phase_shift :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ n₁ : ℤ, (p₁ : ℝ) = Real.pi ^ Real.exp 1 + (n₁ : ℝ) * Real.pi) →
      (∃ n₂ : ℤ, (p₂ : ℝ) = Real.pi ^ Real.exp 1 + (n₂ : ℝ) * Real.pi) →
      p₁ = p₂ :=
  at_most_one_prime_phase_shift (Real.pi ^ Real.exp 1)

/-- If `c` is irrational, **no** prime lands at `c·q²` with rational `q`.
    Gelfond's theorem gives `Irrational (exp π)` classically (not in mathlib),
    so for `c = e^π` the square-class count is unconditionally zero. -/
theorem zero_primes_square_class_of_irrational {c : ℝ} (hc : Irrational c)
    (p : ℕ) (q : ℚ) (hp : Nat.Prime p) : (p : ℝ) ≠ c * (q : ℝ) ^ 2 := by
  intro h
  by_cases hq : q = 0
  · subst q
    norm_num at h
    exact hp.ne_zero (by exact_mod_cast h)
  · have hcq : c = (p : ℝ) / (q : ℝ) ^ 2 := by
      field_simp [hq] at h ⊢
      linarith
    exact hc ⟨p / q ^ 2, by
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
      exact hcq.symm⟩

/-- `23 < e^π < 24`, from mathlib's 20-digit π and 9-digit e bounds. -/
theorem exp_pi_bounds : (23 : ℝ) < Real.exp Real.pi ∧ Real.exp Real.pi < 24 := by
  have hpi_lo : 3.14159265358979323846 < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  constructor
  · have hexp3 : 20.085536 < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [sq_pos_of_pos hepos]
    have hhalf : 1 + (Real.pi - 3) / 2 ≤ Real.exp ((Real.pi - 3) / 2) := by
      have h := Real.add_one_le_exp ((Real.pi - 3) / 2)
      linarith
    have hδbound : (1 + (Real.pi - 3) / 2) ^ 2 ≤ Real.exp (Real.pi - 3) := by
      rw [show Real.exp (Real.pi - 3) =
          Real.exp ((Real.pi - 3) / 2) * Real.exp ((Real.pi - 3) / 2) by
        rw [← Real.exp_add]; congr 1; ring]
      nlinarith [Real.exp_pos ((Real.pi - 3) / 2)]
    rw [show Real.pi = 3 + (Real.pi - 3) by ring, Real.exp_add]
    have hmul := mul_le_mul_of_nonneg_left hδbound (le_of_lt (Real.exp_pos 3))
    nlinarith
  · have hexp3 : Real.exp 3 < 20.085538 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [sq_pos_of_pos hepos]
    have hδ : 0 < Real.pi - 3 := by linarith
    have hbound : Real.exp (Real.pi - 3) < 1 / (1 - (Real.pi - 3)) :=
      exp_bound_div_one_sub_of_interval' hδ (by linarith)
    rw [show Real.pi = 3 + (Real.pi - 3) by ring, Real.exp_add]
    have hfrac : 1 / (1 - (Real.pi - 3)) < 1.165 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h := mul_lt_mul_of_pos_left (hbound.trans hfrac) (Real.exp_pos 3)
    nlinarith

/-- `e^π` is not a natural number: no prime lands at the unshifted phase `e^π`. -/
theorem exp_pi_not_nat (n : ℕ) : Real.exp Real.pi ≠ (n : ℝ) := by
  rcases exp_pi_bounds with ⟨hlo, hhi⟩
  intro h
  by_cases hn : n ≤ 23
  · have : (n : ℝ) ≤ 23 := by exact_mod_cast hn
    linarith
  · have : (24 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn))
    linarith

/-- The `e^π` prime-count results: at most one prime at a rational-square
    variation or on the phase lattice, and none at the unshifted phase. -/
theorem at_most_one_prime_exp_pi_square_class :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ q₁ : ℚ, (p₁ : ℝ) = Real.exp Real.pi * (q₁ : ℝ) ^ 2) →
      (∃ q₂ : ℚ, (p₂ : ℝ) = Real.exp Real.pi * (q₂ : ℝ) ^ 2) →
      p₁ = p₂ :=
  at_most_one_prime_square_class (Real.exp_pos Real.pi).ne'

theorem at_most_one_prime_exp_pi_phase_shift :
    ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      (∃ n₁ : ℤ, (p₁ : ℝ) = Real.exp Real.pi + (n₁ : ℝ) * Real.pi) →
      (∃ n₂ : ℤ, (p₂ : ℝ) = Real.exp Real.pi + (n₂ : ℝ) * Real.pi) →
      p₁ = p₂ :=
  at_most_one_prime_phase_shift (Real.exp Real.pi)

theorem no_prime_exp_pi_phase_shift_zero (p : ℕ) :
    (p : ℝ) ≠ Real.exp Real.pi :=
  Ne.symm (exp_pi_not_nat p)

/- Collapse: every nonzero rational-square variation of `c` lies in one class
   of `ℝ*/(ℚ*)²`, and every shift `c + nπ` lies in one coset of `πℤ`. -/

/-- Any two nonzero rational-square variations of the same `c` differ by a
    nonzero rational square: the whole family is one square class. -/
theorem square_class_collapse {c : ℝ} {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ c * (q₁ : ℝ) ^ 2 = (c * (q₂ : ℝ) ^ 2) * (r : ℝ) ^ 2 := by
  refine ⟨q₁ / q₂, div_ne_zero hq₁ hq₂, ?_⟩
  push_cast
  field_simp [hq₂]

/-- Any two phase shifts of `c` differ by an integer multiple of `π`:
    the whole lattice is one coset of `πℤ`. -/
theorem phase_class_collapse (c : ℝ) (n₁ n₂ : ℤ) :
    ∃ m : ℤ, c + (n₁ : ℝ) * Real.pi = (c + (n₂ : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by
  refine ⟨n₁ - n₂, ?_⟩
  push_cast
  ring

/-- At most one prime per square class `c·ℚ*²` (`c ≠ 0`). -/
theorem square_class_primes_subsingleton {c : ℝ} (hc : c ≠ 0) :
    {p : ℕ | Nat.Prime p ∧ ∃ q : ℚ, (p : ℝ) = c * (q : ℝ) ^ 2}.Subsingleton := by
  rintro p₁ ⟨hp₁, q₁, h₁⟩ p₂ ⟨hp₂, q₂, h₂⟩
  exact at_most_one_prime_square_class hc p₁ p₂ hp₁ hp₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩

/-- At most one prime per phase coset `c + πℤ`. -/
theorem phase_class_primes_subsingleton (c : ℝ) :
    {p : ℕ | Nat.Prime p ∧ ∃ n : ℤ, (p : ℝ) = c + (n : ℝ) * Real.pi}.Subsingleton := by
  rintro p₁ ⟨hp₁, n₁, h₁⟩ p₂ ⟨hp₂, n₂, h₂⟩
  exact at_most_one_prime_phase_shift c p₁ p₂ hp₁ hp₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩

/-- For `c = e^π`, Gelfond's irrationality collapses the square class to
    *zero* primes: `Irrational (exp π) →` the square-class prime set is empty. -/
theorem exp_pi_square_class_primes_empty_of_irrational (hc : Irrational (Real.exp Real.pi)) :
    {p : ℕ | Nat.Prime p ∧ ∃ q : ℚ, (p : ℝ) = Real.exp Real.pi * (q : ℝ) ^ 2} = ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, q, h⟩
  exact zero_primes_square_class_of_irrational hc p q hp h


/-- Upper bound on the real part of one Li pair when `1 ≤ ‖z‖`. -/
theorem liPair_re_le_of_one_le_norm {z : ℂ} (hz1 : 1 ≤ ‖z‖) (n : ℕ) :
    (liPair z n).re ≤ 2 + 2 * ‖z‖ ^ n := by
  rw [liPair_def, inv_pow, liPair_re_eq, norm_pow]
  have hpow1 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz1
  have hsq : 1 ≤ (‖z‖ ^ n) ^ 2 := by nlinarith [sq_nonneg (‖z‖ ^ n - 1)]
  have hinv : ((‖z‖ ^ n) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  have hc : 1 + ((‖z‖ ^ n) ^ 2)⁻¹ ≤ 2 := by linarith
  have hc0 : 0 ≤ 1 + ((‖z‖ ^ n) ^ 2)⁻¹ := by positivity
  have hre_ge : -‖z‖ ^ n ≤ (z ^ n).re := by
    have habs : |(z ^ n).re| ≤ ‖z ^ n‖ := Complex.abs_re_le_norm _
    rw [norm_pow] at habs
    exact (abs_le.mp habs).1
  have hmul : -‖z‖ ^ n * (1 + ((‖z‖ ^ n) ^ 2)⁻¹) ≤
      (z ^ n).re * (1 + ((‖z‖ ^ n) ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_right hre_ge hc0
  have hbound : -‖z‖ ^ n * (1 + ((‖z‖ ^ n) ^ 2)⁻¹) ≥ -2 * ‖z‖ ^ n := by
    have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ‖z‖ ^ n)
    linarith
  linarith

/-- Dominant Li pair: `‖z‖ = R > 1` and `cos (n arg z) ≥ 1/2`. -/
theorem liPair_re_le_of_dominant {z : ℂ} {R : ℝ} (hR : 1 < R) (hz : ‖z‖ = R)
    {n : ℕ} (hcos : (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * Complex.arg z)) :
    (liPair z n).re ≤ 2 - (1 / 2 : ℝ) * R ^ n := by
  rw [liPair_def, inv_pow, liPair_re_eq, norm_pow, hz]
  rw [re_pow_eq_norm_pow_mul_cos, hz]
  have hRpos : 0 < R := by linarith
  have hre : (1 / 2 : ℝ) * R ^ n ≤ R ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
    nlinarith [pow_pos hRpos n]
  have hc1 : 1 ≤ 1 + ((R ^ n) ^ 2)⁻¹ := by
    have : 0 ≤ ((R ^ n) ^ 2)⁻¹ := by positivity
    linarith
  have hre_nonneg : 0 ≤ R ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
    nlinarith [pow_pos hRpos n]
  have hmul : (1 / 2 : ℝ) * R ^ n ≤
      (R ^ n * Real.cos ((n : ℝ) * Complex.arg z)) * (1 + ((R ^ n) ^ 2)⁻¹) := by
    calc (1 / 2 : ℝ) * R ^ n ≤ R ^ n * Real.cos ((n : ℝ) * Complex.arg z) := hre
      _ ≤ (R ^ n * Real.cos ((n : ℝ) * Complex.arg z)) * (1 + ((R ^ n) ^ 2)⁻¹) := by
        have := mul_le_mul_of_nonneg_left hc1 hre_nonneg
        simpa using this
  linarith

/-- Finite dominance lemma (conditional on simultaneous positive-angle approximation):
    with a dominant subset `S` of common modulus `R > 1`, all other `‖z i‖ ≤ r < R`,
    and all `1 ≤ ‖z i‖`, the finite Li sum is frequently negative. -/
theorem liPair_sum_re_frequently_neg_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (S : Finset ι) (R r : ℝ)
    (hR : 1 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hSne : S.Nonempty)
    (hS : ∀ i ∈ S, ‖z i‖ = R)
    (hnotS : ∀ i ∉ S, ‖z i‖ ≤ r)
    (hone : ∀ i, 1 ≤ ‖z i‖)
    (hangles : ∃ᶠ n : ℕ in atTop,
      ∀ i ∈ S, (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * Complex.arg (z i))) :
    ∃ᶠ n : ℕ in atTop, (∑ i : ι, liPair (z i) n).re < 0 := by
  let s : ℝ := (S.card : ℝ)
  let m : ℝ := ((Finset.univ \ S).card : ℝ)
  have hs_pos : 0 < s := by
    dsimp [s]
    exact_mod_cast hSne.card_pos
  have hm_nonneg : 0 ≤ m := by positivity
  have hpow_inf : Tendsto (fun n : ℕ => (s / 4) * R ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hR).const_mul_atTop (by linarith : 0 < s / 4)
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * s + 2 * m + 2 < (s / 4) * R ^ n :=
    hpow_inf.eventually (eventually_gt_atTop (2 * s + 2 * m + 2))
  have hratio : Tendsto (fun n : ℕ => (r / R) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 (by linarith : 0 ≤ R)) ((div_lt_one (by linarith : 0 < R)).mpr (by linarith))
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * m * (r / R) ^ n ≤ s / 4 := by
    have hlim0 : Tendsto (fun n : ℕ => 2 * m * (r / R) ^ n) atTop (𝓝 (2 * m * 0)) :=
      hratio.const_mul (2 * m)
    have h := hlim0.eventually (Iio_mem_nhds (by
      simpa using (by positivity : (0 : ℝ) < s / 4) : (2 * m * 0 : ℝ) < s / 4))
    filter_upwards [h] with n hn
    exact hn.le
  refine (hangles.and_eventually (hlarge.and hsmall)).mono ?_
  intro n ⟨hcos, hbig, htail⟩
  have hdom : ∑ i ∈ S, (liPair (z i) n).re ≤ s * (2 - (1 / 2 : ℝ) * R ^ n) := by
    calc ∑ i ∈ S, (liPair (z i) n).re
        ≤ ∑ i ∈ S, (2 - (1 / 2 : ℝ) * R ^ n) := by
          exact Finset.sum_le_sum (fun i hi => liPair_re_le_of_dominant hR (hS i hi) (hcos i hi))
      _ = s * (2 - (1 / 2 : ℝ) * R ^ n) := by simp [s]; ring
  have hrest : ∑ i ∈ Finset.univ \ S, (liPair (z i) n).re ≤ m * (2 + 2 * r ^ n) := by
    calc ∑ i ∈ Finset.univ \ S, (liPair (z i) n).re
        ≤ ∑ i ∈ Finset.univ \ S, (2 + 2 * (‖z i‖) ^ n) := by
          exact Finset.sum_le_sum (fun i hi =>
            liPair_re_le_of_one_le_norm (hone i) n)
      _ ≤ ∑ i ∈ Finset.univ \ S, (2 + 2 * r ^ n) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hir : ‖z i‖ ≤ r := hnotS i (by
            intro his
            exact (Finset.mem_sdiff.mp hi).2 his)
          have hpow : (‖z i‖) ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hir n
          linarith
      _ = m * (2 + 2 * r ^ n) := by simp [m]; ring
  have hsplit : (∑ i : ι, liPair (z i) n).re =
      (∑ i ∈ S, (liPair (z i) n).re) + (∑ i ∈ Finset.univ \ S, (liPair (z i) n).re) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    simp
  rw [hsplit]
  have hrpow : r ^ n ≤ R ^ n := pow_le_pow_left₀ hr0 hrR.le n
  have htail' : 2 * m * r ^ n ≤ (s / 4) * R ^ n := by
    have hRpos : 0 < R := by linarith
    have heq : r ^ n = (r / R) ^ n * R ^ n := by
      rw [div_pow]
      field_simp [hRpos.ne']
    rw [heq]
    nlinarith [pow_pos hRpos n]
  have htotal : (∑ i : ι, liPair (z i) n).re ≤
      2 * s + 2 * m + (s / 4) * R ^ n - (s / 2) * R ^ n := by
    rw [hsplit]
    calc (∑ i ∈ S, (liPair (z i) n).re) + (∑ i ∈ Finset.univ \ S, (liPair (z i) n).re)
        ≤ s * (2 - (1 / 2 : ℝ) * R ^ n) + m * (2 + 2 * r ^ n) := add_le_add hdom hrest
      _ = 2 * s + 2 * m + 2 * m * r ^ n - (s / 2) * R ^ n := by ring
      _ ≤ 2 * s + 2 * m + (s / 4) * R ^ n - (s / 2) * R ^ n := by linarith
  have hneg : 2 * s + 2 * m + (s / 4) * R ^ n - (s / 2) * R ^ n < 0 := by
    have heq : (s / 4) * R ^ n - (s / 2) * R ^ n = -(s / 4) * R ^ n := by ring
    nlinarith [heq]
  linarith

/-- Unconditional unique-dominant case: one maximal modulus `R > 1`, all other
    `‖z i‖ ≤ r < R`, and all `1 ≤ ‖z i‖`. The angle hypothesis of the general
    dominance lemma is supplied by 1D Dirichlet (`cos_nat_mul_frequently_ge_half`). -/
theorem liPair_sum_re_frequently_neg_of_unique_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (i₀ : ι) (R r : ℝ)
    (hR : 1 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hi₀ : ‖z i₀‖ = R)
    (hnot : ∀ i ≠ i₀, ‖z i‖ ≤ r)
    (hone : ∀ i, 1 ≤ ‖z i‖) :
    ∃ᶠ n : ℕ in atTop, (∑ i : ι, liPair (z i) n).re < 0 := by
  refine liPair_sum_re_frequently_neg_of_dominant z {i₀} R r hR hr0 hrR ⟨i₀, by simp⟩ ?_ ?_ hone ?_
  · intro i hi
    have : i = i₀ := by simpa using hi
    subst i
    exact hi₀
  · intro i hi
    exact hnot i (by simpa using hi)
  · exact (cos_nat_mul_frequently_ge_half (Complex.arg (z i₀))).mono (fun n hn i hi => by
      have : i = i₀ := by simpa using hi
      subst i
      exact hn)

/-- Closed instance of the dominance machinery: `z = 2` on `Fin 1`. -/
theorem liPair_sum_re_frequently_neg_fin_one_two :
    ∃ᶠ n : ℕ in atTop, (liPair (2 : ℂ) n).re < 0 := by
  simpa using (liPair_sum_re_frequently_neg_of_unique_dominant
    (fun _ : Fin 1 => (2 : ℂ)) 0 2 1
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by intro i hi; exact False.elim (hi (Subsingleton.elim i 0))) (by intro i; simp))



/-- Total ℤ-distance of `k • ξ` to the integer lattice in the `ι`-torus. -/
def angleErr {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i : ι, |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)|

lemma angleErr_nonneg {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (k : ℕ) : 0 ≤ angleErr ξ k :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma angleErr_term_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → ℝ) (k : ℕ) (i : ι) :
    |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| ≤ angleErr ξ k := by
  unfold angleErr
  exact Finset.single_le_sum
    (fun j _ => abs_nonneg ((k : ℝ) * ξ j - round ((k : ℝ) * ξ j))) (Finset.mem_univ i)

lemma angleErr_eq_zero_iff {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (k : ℕ) :
    angleErr ξ k = 0 ↔ ∀ i : ι, (k : ℝ) * ξ i = round ((k : ℝ) * ξ i) := by
  constructor
  · intro h i
    have hi : |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| = 0 := by
      have ht : 0 ≤ |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| := abs_nonneg _
      have hs : |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| ≤ angleErr ξ k := by
        unfold angleErr
        exact Finset.single_le_sum
          (fun j _ => abs_nonneg ((k : ℝ) * ξ j - round ((k : ℝ) * ξ j))) (Finset.mem_univ i)
      linarith [angleErr_nonneg ξ k]
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · intro h
    unfold angleErr
    apply Finset.sum_eq_zero
    intro i _
    rw [h i]
    simp only [round_intCast, sub_self, abs_zero]

lemma angleErr_mul_of_zero {ι : Type*} [Fintype ι] (ξ : ι → ℝ) {q : ℕ}
    (hq : angleErr ξ q = 0) (t : ℕ) : angleErr ξ (q * t) = 0 := by
  rw [angleErr_eq_zero_iff] at hq ⊢
  intro i
  rw [Nat.cast_mul, mul_assoc]
  have hreord : (q : ℝ) * ((t : ℝ) * ξ i) = (t : ℝ) * ((q : ℝ) * ξ i) := by ring
  rw [hreord, hq i]
  have hcast : (t : ℝ) * (round ((q : ℝ) * ξ i) : ℝ) =
      (((t : ℤ) * round ((q : ℝ) * ξ i) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, round_intCast]

/-- Dirichlet bound on `angleErr` for a nonempty finite index type. -/
lemma angleErr_dirichlet {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (ξ : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ k : ℕ, 0 < k ∧ angleErr ξ k < (Fintype.card ι : ℝ) / (N : ℝ) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ξ' : Fin (Fintype.card ι) → ℝ := fun t => ξ (e.symm t)
  obtain ⟨j, k, hkpos, hk_le, hk_err⟩ := exists_pi_nat_abs_mul_sub_lt ξ' hN
  refine ⟨k, hkpos, ?_⟩
  have hle : angleErr ξ k ≤ ∑ i : ι, |(k : ℝ) * ξ i - (j (e i) : ℝ)| := by
    unfold angleErr
    apply Finset.sum_le_sum
    intro i _
    exact round_le ((k : ℝ) * ξ i) (j (e i))
  have hlt : (∑ i : ι, |(k : ℝ) * ξ i - (j (e i) : ℝ)|) <
      ∑ i : ι, (1 / (N : ℝ)) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ?_
    · simpa [ξ'] using (hk_err (e i)).le
    · let i₀ : ι := Classical.choice hne
      exact ⟨i₀, Finset.mem_univ i₀, by simpa [ξ'] using hk_err (e i₀)⟩
  have hconst : (∑ i : ι, (1 / (N : ℝ))) = (Fintype.card ι : ℝ) / (N : ℝ) := by
    simp [Finset.sum_const, div_eq_mul_inv]
  linarith

/-- Simultaneous frequent approximation of the origin in the `ι`-torus:
    for any `M`, some `k ≥ M` has `angleErr ξ k < 1/12`. -/
theorem angleErr_frequently_lt {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    ∃ᶠ k : ℕ in atTop, angleErr ξ k < 1 / 12 := by
  classical
  by_cases hne : Nonempty ι
  · rw [frequently_atTop]
    intro M
    by_cases hzero : ∃ q : ℕ, 0 < q ∧ angleErr ξ q = 0
    · rcases hzero with ⟨q, hqpos, hq0⟩
      refine ⟨q * (M / q + 1), ?_, ?_⟩
      · have hM : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
        have hmod : M % q < q := Nat.mod_lt M hqpos
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [angleErr_mul_of_zero ξ hq0]
        norm_num
    · let M' := max M 1
      have hM'ne : (Finset.Icc 1 M').Nonempty := ⟨1, by simp [M']⟩
      let δ : ℝ := (Finset.Icc 1 M').inf' hM'ne (angleErr ξ)
      have hδ_pos : 0 < δ := by
        change 0 < (Finset.Icc 1 M').inf' hM'ne (angleErr ξ)
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj0 : angleErr ξ j ≠ 0 := by
          intro h
          exact hzero ⟨j, by omega, h⟩
        exact lt_of_le_of_ne (angleErr_nonneg ξ j) (Ne.symm hj0)
      obtain ⟨N, hN⟩ := exists_nat_gt (max ((Fintype.card ι : ℝ) / δ) (12 * (Fintype.card ι : ℝ)))
      have hNpos : 0 < N := by
        have hmax_nonneg : 0 ≤ max ((Fintype.card ι : ℝ) / δ) (12 * (Fintype.card ι : ℝ)) :=
          le_max_of_le_left (by positivity)
        have hNreal : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt hmax_nonneg hN
        exact_mod_cast hNreal
      obtain ⟨k, hkpos, hk_err⟩ := angleErr_dirichlet hne ξ hNpos
      refine ⟨k, ?_, ?_⟩
      · by_contra hnotge
        have hkle : k ≤ M := Nat.le_of_lt (Nat.lt_of_not_ge hnotge)
        have hkIcc : k ∈ Finset.Icc 1 M' :=
          Finset.mem_Icc.mpr ⟨hkpos, hkle.trans (le_max_left M 1)⟩
        have hδle : δ ≤ angleErr ξ k := Finset.inf'_le (angleErr ξ) hkIcc
        have hsmall : (Fintype.card ι : ℝ) / (N : ℝ) < δ := by
          have hmax : (Fintype.card ι : ℝ) / δ < (N : ℝ) := (le_max_left _ _).trans_lt hN
          rw [div_lt_iff₀ hδ_pos] at hmax
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
          nlinarith
        linarith
      · have hsmall : (Fintype.card ι : ℝ) / (N : ℝ) < 1 / 12 := by
          have hmax : 12 * (Fintype.card ι : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
          nlinarith
        linarith
  · rw [frequently_atTop]
    intro M
    refine ⟨M, le_rfl, ?_⟩
    have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    simp [angleErr]

/-- Multidimensional Dirichlet: for any finite family of real angles `θ`,
    `cos (n θ_i) ≥ 1/2` for all `i` simultaneously, frequently in `n`. -/
theorem cos_nat_mul_frequently_ge_half_fin {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    ∃ᶠ n : ℕ in atTop, ∀ i : ι, (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * θ i) := by
  let ξ : ι → ℝ := fun i => θ i / (2 * π)
  refine (angleErr_frequently_lt ξ).mono ?_
  intro k hk i
  have hterm : |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| < 1 / 12 := by
    have ht : |(k : ℝ) * ξ i - round ((k : ℝ) * ξ i)| ≤ angleErr ξ k := by
      unfold angleErr
      exact Finset.single_le_sum
        (fun j _ => abs_nonneg ((k : ℝ) * ξ j - round ((k : ℝ) * ξ j))) (Finset.mem_univ i)
    exact lt_of_le_of_lt ht hk
  set m : ℤ := round ((k : ℝ) * ξ i)
  have hangle : |(k : ℝ) * θ i - (m : ℝ) * (2 * π)| ≤ π / 3 := by
    have hscale : (k : ℝ) * θ i - (m : ℝ) * (2 * π) =
        (2 * π) * (((k : ℝ) * ξ i - (m : ℝ))) := by
      dsimp [ξ]
      field_simp [show (2 * π : ℝ) ≠ 0 by positivity]
    rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc 2 * π * |(k : ℝ) * ξ i - (m : ℝ)|
        ≤ 2 * π * (1 / 12) := mul_le_mul_of_nonneg_left hterm.le (by positivity)
      _ = π / 6 := by ring
      _ ≤ π / 3 := by nlinarith [Real.pi_pos]
  have hcos_eq : Real.cos ((k : ℝ) * θ i) =
      Real.cos ((k : ℝ) * θ i - (m : ℝ) * (2 * π)) := by
    have h := (Real.cos_add_int_mul_two_pi ((k : ℝ) * θ i) (-m)).symm
    convert h using 2
    push_cast
    ring
  rw [hcos_eq]
  have habs : |(k : ℝ) * θ i - (m : ℝ) * (2 * π)| ≤ π / 3 := hangle
  have hnonneg : 0 ≤ |(k : ℝ) * θ i - (m : ℝ) * (2 * π)| := abs_nonneg _
  have hpi3 : (π / 3 : ℝ) ≤ π := by nlinarith [Real.pi_pos]
  have hcos_ge : Real.cos (π / 3) ≤ Real.cos |(k : ℝ) * θ i - (m : ℝ) * (2 * π)| :=
    Real.cos_le_cos_of_nonneg_of_le_pi hnonneg hpi3 habs
  rw [Real.cos_abs] at hcos_ge
  linarith [Real.cos_pi_div_three]

/-- Unconditional finite dominance for any dominant subset size: multidimensional
    Dirichlet supplies the simultaneous positive-angle approximation, closing
    the Diophantine gap for finite Li sums. -/
theorem liPair_sum_re_frequently_neg_of_dominant_unconditional {ι : Type*} [Fintype ι]
    [DecidableEq ι] (z : ι → ℂ) (S : Finset ι) (R r : ℝ)
    (hR : 1 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hSne : S.Nonempty)
    (hS : ∀ i ∈ S, ‖z i‖ = R)
    (hnotS : ∀ i ∉ S, ‖z i‖ ≤ r)
    (hone : ∀ i, 1 ≤ ‖z i‖) :
    ∃ᶠ n : ℕ in atTop, (∑ i : ι, liPair (z i) n).re < 0 := by
  let θ : {i // i ∈ S} → ℝ := fun i => Complex.arg (z i.1)
  refine liPair_sum_re_frequently_neg_of_dominant z S R r hR hr0 hrR hSne hS hnotS hone ?_
  refine (cos_nat_mul_frequently_ge_half_fin θ).mono ?_
  intro n hn i hi
  simpa [θ] using hn (⟨i, hi⟩ : {i // i ∈ S})

/-- Closed instance of the unconditional dominance machinery with |S| = 2. -/
theorem liPair_sum_re_frequently_neg_fin_two_two :
    ∃ᶠ n : ℕ in atTop, (∑ i : Fin 2, liPair (2 : ℂ) n).re < 0 := by
  simpa using (liPair_sum_re_frequently_neg_of_dominant_unconditional
    (fun _ : Fin 2 => (2 : ℂ)) (Finset.univ : Finset (Fin 2)) 2 0
    (by norm_num) (by norm_num) (by norm_num) Finset.univ_nonempty
    (by intro _ _; simp) (by intro i hi; exact False.elim (hi (Finset.mem_univ i)))
    (by intro i; simp))

end FortyTwoI.Analytic.LiConverse
