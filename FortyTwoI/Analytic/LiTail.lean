import FortyTwoI.Analytic.LiConverseAssembly
import FortyTwoI.Partition

open Filter Real FortyTwoI.WobbleBridge FortyTwoI.Analytic.LiConverse
  FortyTwoI.Analytic.LiModulusSubset FortyTwoI.Analytic.LiConverseAssembly
open Complex.Hadamard
open scoped Topology

noncomputable section

namespace FortyTwoI.Analytic.LiTail

/-- Every zero index of `riemannXi` is a nontrivial zero of `ζ` in the strip. -/
theorem nontrivialZero_of_zeroIndex (p : zeroIdx) :
    FortyTwoI.Analytic.NontrivialZero (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  classical
  set ρ := Complex.Hadamard.divisorZeroIndex₀_val p
  have hξ : riemannXi ρ = 0 := divisorZeroIndex₀_riemannXi_val_eq_zero p
  have hρ0 : ρ ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hρ1 : ρ ≠ 1 := divisorZeroIndex₀_riemannXi_val_ne_one p
  have hlt : ρ.re < 1 := by
    by_contra hge
    exact riemannXi_ne_zero_of_one_le_re (not_lt.mp hge) hξ
  have hpos : 0 < ρ.re := by
    by_contra hle
    have hge1 : 1 ≤ (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hξ1m : riemannXi (1 - ρ) = 0 := by
      rw [riemannXi_eq_Complex_riemannXi, Complex.riemannXi_one_sub]
      rw [← riemannXi_eq_Complex_riemannXi]
      exact hξ
    exact (riemannXi_ne_zero_of_one_le_re hge1) hξ1m
  have hΛ : completedRiemannZeta ρ = 0 := by
    have heq := riemannXi_eq hρ0 hρ1
    rw [hξ] at heq
    have hmul : (1 / 2 : ℂ) * ρ * (ρ - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hρ0) (sub_ne_zero.mpr hρ1)
    exact (mul_eq_zero.mp heq.symm).resolve_left hmul
  have hζ : riemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0, hΛ]
    simp
  exact ⟨hζ, hρ1, hpos, hlt⟩

/-- The imaginary part of every indexed zero is nonzero. -/
theorem zeroIndex_im_ne_zero (p : zeroIdx) :
    (Complex.Hadamard.divisorZeroIndex₀_val p).im ≠ 0 :=
  FortyTwoI.WobbleBridge.NontrivialZero.im_ne_zero (nontrivialZero_of_zeroIndex p)

/-- `max ‖z_ρ‖ ‖z_ρ‖⁻¹ ≤ 1 + 2/‖ρ‖²` whenever `‖ρ‖² ≥ 2`. -/
theorem w_norm_le (p : zeroIdx) (ht : (2 : ℝ) ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) :
    max ‖zval p‖ ‖zval p‖⁻¹ ≤ 1 + 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) := by
  set ρ := Complex.Hadamard.divisorZeroIndex₀_val p
  have hntr := nontrivialZero_of_zeroIndex p
  have h0 : 0 < ρ.re := hntr.2.2.1
  have h1 : ρ.re < 1 := hntr.2.2.2
  have him : ρ.im ≠ 0 := zeroIndex_im_ne_zero p
  have hρ0 : ρ ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hρ1 : ρ - 1 ≠ 0 := by
    intro h
    have : ρ.re - 1 = 0 := by have := congrArg Complex.re h; simpa using this
    linarith
  set A : ℝ := ‖ρ‖ ^ 2 with hAdef
  set B : ℝ := ‖ρ - 1‖ ^ 2 with hBdef
  have hApos : 0 < A := by rw [hAdef]; positivity
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hAeq : A = ρ.re ^ 2 + ρ.im ^ 2 := by
    rw [hAdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hBeq : B = (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by
    rw [hBdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have him_pos : 0 < ρ.im ^ 2 := sq_pos_of_ne_zero him
  have hmin : ρ.im ^ 2 ≤ min A B := by
    rw [le_min_iff]
    constructor <;> nlinarith [sq_nonneg ρ.re, sq_nonneg (ρ.re - 1)]
  have hAB : |A - B| ≤ 1 := by
    rw [hAeq, hBeq]
    have h : ρ.re ^ 2 + ρ.im ^ 2 - ((ρ.re - 1) ^ 2 + ρ.im ^ 2) = 2 * ρ.re - 1 := by ring
    rw [h, abs_le]
    constructor <;> linarith
  have hmin_ge : A / 2 ≤ min A B := by
    have himsq : A - 1 ≤ ρ.im ^ 2 := by rw [hAeq]; nlinarith [sq_nonneg ρ.re]
    have hAhalf : A / 2 ≤ A - 1 := by linarith
    exact le_trans hAhalf (le_trans himsq hmin)
  have hratio : max (B / A) (A / B) ≤ 1 + 2 / A := by
    have hmaxeq : max (B / A) (A / B) = max A B / min A B := by
      rcases le_total A B with hAB' | hBA'
      · have hmin' : min A B = A := min_eq_left hAB'
        have hmax' : max A B = B := max_eq_right hAB'
        have hmaxdiv : max (B / A) (A / B) = B / A := max_eq_left (by
          rw [div_le_div_iff₀ hBpos hApos]
          nlinarith [sq_nonneg (B - A)])
        rw [hmin', hmax', hmaxdiv]
      · have hmin' : min A B = B := min_eq_right hBA'
        have hmax' : max A B = A := max_eq_left hBA'
        have hmaxdiv : max (B / A) (A / B) = A / B := max_eq_right (by
          rw [div_le_div_iff₀ hApos hBpos]
          nlinarith [sq_nonneg (B - A)])
        rw [hmin', hmax', hmaxdiv]
    rw [hmaxeq]
    have hdiff : max A B / min A B = 1 + |A - B| / min A B := by
      rcases le_total A B with hAB' | hBA'
      · rw [max_eq_right hAB', min_eq_left hAB']
        have : |A - B| = B - A := by rw [abs_of_nonpos (sub_nonpos.mpr hAB')]; ring
        rw [this]
        field_simp [ne_of_gt hApos]
        ring
      · rw [max_eq_left hBA', min_eq_right hBA']
        have : |A - B| = A - B := abs_of_nonneg (sub_nonneg.mpr hBA')
        rw [this]
        field_simp [ne_of_gt hBpos]
        ring
    rw [hdiff]
    have hfrac : |A - B| / min A B ≤ 2 / A := by
      calc |A - B| / min A B ≤ 1 / min A B :=
            div_le_div_of_nonneg_right hAB (le_of_lt (lt_of_lt_of_le (by positivity : (0:ℝ) < A / 2) hmin_ge))
        _ ≤ 1 / (A / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmin_ge
        _ = 2 / A := by field_simp [ne_of_gt hApos]
    linarith
  have hzsq : ‖zval p‖ ^ 2 = B / A := by
    have hz : zval p = (ρ - 1) / ρ := by
      dsimp [zval, ρ]
      field_simp [hρ0]
    rw [hz, norm_div, div_pow, hAdef, hBdef]
  have hzinv : ‖zval p‖⁻¹ ^ 2 = A / B := by
    rw [inv_pow, hzsq]
    field_simp [ne_of_gt hApos, ne_of_gt hBpos]
  have hsq : (max ‖zval p‖ ‖zval p‖⁻¹) ^ 2 ≤ 1 + 2 / A := by
    set x : ℝ := ‖zval p‖
    have hmaxsq : (max x x⁻¹) ^ 2 = max (x ^ 2) (x⁻¹ ^ 2) := by
      rcases le_total x x⁻¹ with h | h
      · have hx2 : x ^ 2 ≤ x⁻¹ ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr h
        rw [max_eq_right h, max_eq_right hx2]
      · have hx2 : x⁻¹ ^ 2 ≤ x ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr h
        rw [max_eq_left h, max_eq_left hx2]
    change (max x x⁻¹) ^ 2 ≤ 1 + 2 / A
    rw [hmaxsq, hzsq, hzinv]
    exact hratio
  have hpos : 0 ≤ 1 + 2 / A := by positivity
  have hsq' : (1 + 2 / A) ≤ (1 + 2 / A) ^ 2 := by
    have : 0 ≤ 2 / A := by positivity
    nlinarith
  have hle_sq : (max ‖zval p‖ ‖zval p‖⁻¹) ^ 2 ≤ (1 + 2 / A) ^ 2 := le_trans hsq hsq'
  nlinarith [sq_nonneg (max ‖zval p‖ ‖zval p‖⁻¹ - (1 + 2 / A)),
    norm_nonneg (zval p), inv_nonneg.mpr (norm_nonneg (zval p)), hpos]


/-- Pointwise geometric decay of a Li pair at a zero with `‖ρ‖² ≥ 2`. -/
theorem pairOf_norm_le (p : zeroIdx) (n : ℕ)
    (ht : (2 : ℝ) ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) :
    ‖pairOf p n‖ ≤ (n : ℝ) ^ 2 *
      (1 + 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2)) ^ (3 * n) *
      (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2)⁻¹ := by
  classical
  set ρ := Complex.Hadamard.divisorZeroIndex₀_val p
  set z := zval p with hzdef
  set w : ℝ := max ‖z‖ ‖z‖⁻¹ with hwdef
  set u : ℝ := 1 + 2 / (‖ρ‖ ^ 2) with hudef
  have hρ0 : ρ ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hρ1 : ρ ≠ 1 := divisorZeroIndex₀_riemannXi_val_ne_one p
  have hz : z = (ρ - 1) / ρ := by
    dsimp [z, hzdef, zval, ρ]
    field_simp [hρ0]
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact div_ne_zero (sub_ne_zero.mpr hρ1) hρ0
  have hw_ge : 1 ≤ w := by
    rw [hwdef]
    by_cases h : ‖z‖ ≤ 1
    · exact le_max_of_le_right ((one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr h)
    · exact le_max_of_le_left (le_of_lt (lt_of_not_ge h))
  have hw_le : w ≤ u := by
    rw [hwdef, hudef]
    exact w_norm_le p ht
  have hu_ge : 1 ≤ u := by
    rw [hudef]
    have : 0 ≤ 2 / (‖ρ‖ ^ 2) := by positivity
    linarith
  have hzm1 : ‖z - 1‖ = ‖ρ‖⁻¹ := by
    rw [hz]
    have h : (ρ - 1) / ρ - 1 = -1 / ρ := by field_simp [hρ0]; ring
    rw [h, neg_div, norm_neg, norm_div, norm_one, one_div]
  have hgeom : ‖z ^ n - 1‖ ≤ (n : ℝ) * w ^ (n - 1) * ‖ρ‖⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hfac : z ^ n - 1 = (z - 1) * ∑ k ∈ Finset.range n, z ^ k := by
        have h := geom_sum_mul z n
        calc z ^ n - 1 = (∑ k ∈ Finset.range n, z ^ k) * (z - 1) := h.symm
          _ = (z - 1) * ∑ k ∈ Finset.range n, z ^ k := by ring
      have hsum : ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ (n : ℝ) * w ^ (n - 1) := by
        calc ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ∑ k ∈ Finset.range n, ‖z ^ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, w ^ (n - 1) := by
              apply Finset.sum_le_sum
              intro k hk
              have hkn : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
              calc ‖z ^ k‖ = ‖z‖ ^ k := norm_pow z k
                _ ≤ w ^ k := pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) k
                _ ≤ w ^ (n - 1) := pow_le_pow_right₀ hw_ge hkn
          _ = (n : ℝ) * w ^ (n - 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      rw [hfac, norm_mul, hzm1]
      calc ‖ρ‖⁻¹ * ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ‖ρ‖⁻¹ * ((n : ℝ) * w ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n : ℝ) * w ^ (n - 1) * ‖ρ‖⁻¹ := by ring
  have hpair_id : pairOf p n = -((z ^ n - 1) ^ 2) / z ^ n := by
    rw [pairOf_eq_liPair, liPair_def]
    have hpow : z ^ n ≠ 0 := pow_ne_zero n hz0
    rw [eq_div_iff hpow]
    have hmul : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    calc (2 - z ^ n - z⁻¹ ^ n) * z ^ n
        = 2 * z ^ n - z ^ n * z ^ n - z ^ n * z⁻¹ ^ n := by ring
      _ = 2 * z ^ n - z ^ n * z ^ n - 1 := by rw [hmul]
      _ = -((z ^ n - 1) ^ 2) := by ring
  have hnorm_pair : ‖pairOf p n‖ = ‖z‖⁻¹ ^ n * ‖z ^ n - 1‖ ^ 2 := by
    rw [hpair_id, norm_div, norm_neg, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
    ring
  rw [hnorm_pair]
  have hzinv_le : ‖z‖⁻¹ ≤ w := le_max_right _ _
  calc ‖z‖⁻¹ ^ n * ‖z ^ n - 1‖ ^ 2
      ≤ w ^ n * ((n : ℝ) * w ^ (n - 1) * ‖ρ‖⁻¹) ^ 2 := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hzinv_le n)
          (pow_le_pow_left₀ (norm_nonneg _) hgeom 2) (by positivity) (by positivity)
    _ = (n : ℝ) ^ 2 * w ^ (3 * n - 2) * (‖ρ‖ ^ 2)⁻¹ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hexp : n + 2 * (n - 1) = 3 * n - 2 := by omega
          calc w ^ n * ((n : ℝ) * w ^ (n - 1) * ‖ρ‖⁻¹) ^ 2
              = (n : ℝ) ^ 2 * w ^ (n + 2 * (n - 1)) * (‖ρ‖ ^ 2)⁻¹ := by
                rw [mul_pow, mul_pow, ← pow_mul, inv_pow]
                have hmul : w ^ n * ((n : ℝ) ^ 2 * w ^ ((n - 1) * 2) * (‖ρ‖ ^ 2)⁻¹) =
                    (n : ℝ) ^ 2 * (w ^ n * w ^ ((n - 1) * 2)) * (‖ρ‖ ^ 2)⁻¹ := by ring
                rw [hmul, mul_comm (n - 1) 2, ← pow_add]
            _ = (n : ℝ) ^ 2 * w ^ (3 * n - 2) * (‖ρ‖ ^ 2)⁻¹ := by
              rw [hexp]
    _ ≤ (n : ℝ) ^ 2 * u ^ (3 * n) * (‖ρ‖ ^ 2)⁻¹ := by
        have hwu : w ^ (3 * n - 2) ≤ u ^ (3 * n) := by
          have h1 : w ^ (3 * n - 2) ≤ u ^ (3 * n - 2) :=
            pow_le_pow_left₀ (by linarith : 0 ≤ w) hw_le _
          have h2 : u ^ (3 * n - 2) ≤ u ^ (3 * n) :=
            pow_le_pow_right₀ hu_ge (by omega)
          exact le_trans h1 h2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwu (by positivity)) (by positivity)


/-- Square-tail summability of the indexed zeros, transferred from the
    Hadamard order-one product. -/
theorem hsq_summable :
    Summable (fun p : zeroIdx =>
      (‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹) ^ (2 : ℕ)) := by
  have h := summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
  rw [← riemannXi_eq_Complex_riemannXi] at h
  exact h

/-- The constant `C = Σ_ρ ‖ρ‖⁻²`, finite by the Hadamard product. -/
def C2 : ℝ := ∑' p : zeroIdx, (‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹) ^ (2 : ℕ)

theorem C2_nonneg : 0 ≤ C2 := tsum_nonneg (fun _ => sq_nonneg _)

/-- Squares of norms below `T ≥ 1` involve only finitely many zeros. -/
theorem finite_norm_sq_lt {T : ℝ} (hT : 1 ≤ T) :
    {p : zeroIdx | ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 < T}.Finite := by
  set_option linter.style.haveILetI false in
  haveI : Finite {p : zeroIdx // ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ≤ T} :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := riemannXi) (U := Set.univ) T (by simp)
  refine (Set.finite_range (fun q : {p : zeroIdx // ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ≤ T} => q.1)).subset ?_
  intro p hp
  have hle : ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ≤ T := by
    by_contra hgt
    have hTpos : 0 ≤ T := by linarith
    have hT2 : T ≤ T ^ 2 := by nlinarith
    have hsq_gt : T ^ 2 < ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) hTpos (by norm_num : (2 : ℕ) ≠ 0)
    have hp' : ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 < T := hp
    linarith
  exact ⟨⟨p, hle⟩, rfl⟩

/-- For `T ≥ 2` and `‖ρ‖² ≥ T`, `u_p = 1 + 2/‖ρ‖²` satisfies `u_p^(3n) ≤ 2 + q^n`
    where `q = (1 + 2/T)^3`. -/
theorem u_pow_le (T : ℝ) (hT : 2 ≤ T) (p : zeroIdx)
    (hp : T ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) (n : ℕ) :
    (1 + 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2)) ^ (3 * n) ≤
      2 + ((1 + 2 / T) ^ 3) ^ n := by
  set A : ℝ := ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2
  have hApos : 0 < A := by
    have : Complex.Hadamard.divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    rw [show A = ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 by rfl]
    positivity
  have hTA : T ≤ A := hp
  have huT : 1 + 2 / A ≤ 1 + 2 / T := by
    have hdiv : 2 / A ≤ 2 / T :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < T) (by linarith : T ≤ A)
    linarith
  by_cases hsmall : A ≤ 18 * (n : ℝ)
  · have hpow : (1 + 2 / A) ^ (3 * n) ≤ ((1 + 2 / T) ^ 3) ^ n := by
      calc (1 + 2 / A) ^ (3 * n) ≤ (1 + 2 / T) ^ (3 * n) :=
            pow_le_pow_left₀ (by positivity) huT _
        _ = ((1 + 2 / T) ^ 3) ^ n := by rw [← pow_mul]
    exact le_trans hpow (by linarith [pow_nonneg (by positivity : 0 ≤ (1 + 2 / T) ^ 3) n])
  · have hgt : 18 * (n : ℝ) < A := lt_of_not_ge hsmall
    have hx_nonneg : 0 ≤ 2 / A := by positivity
    have hmx : (3 * (n : ℝ)) * (2 / A) ≤ 1 / 3 := by
      have : (3 * (n : ℝ)) * (2 / A) = 6 * (n : ℝ) / A := by ring
      rw [this, div_le_iff₀ hApos]
      nlinarith
    have hstep : (1 + 2 / A) ^ (3 * n) ≤ Real.exp (1 / 3) := by
      calc (1 + 2 / A) ^ (3 * n) ≤ (Real.exp (2 / A)) ^ (3 * n) :=
            pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 / A)
              (by linarith [Real.add_one_le_exp (2 / A)]) _
        _ = Real.exp ((3 * (n : ℝ)) * (2 / A)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (1 / 3) := Real.exp_le_exp.mpr hmx
    have hexp : Real.exp (1 / 3) < 2 := by
      have h := exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
      have : (1 / (1 - (1 / 3 : ℝ)) : ℝ) = 3 / 2 := by norm_num
      rw [this] at h
      linarith
    linarith [pow_nonneg (by positivity : 0 ≤ (1 + 2 / T) ^ 3) n]


/-- `z_ρ = 1 - 1/ρ` is nonzero for every indexed zero. -/
theorem zval_ne_zero (p : zeroIdx) : zval p ≠ 0 := by
  unfold zval
  have hρ0 := divisorZeroIndex₀_val_ne_zero p
  have hρ1 := divisorZeroIndex₀_riemannXi_val_ne_one p
  exact sub_ne_zero.mpr (by
    intro h1
    rw [one_div] at h1
    exact hρ1 (inv_eq_one.mp h1.symm))

/-- Outer modulus `max ‖z_ρ‖ ‖z_ρ‖⁻¹ ≥ 1`. -/
def wval (p : zeroIdx) : ℝ := max ‖zval p‖ ‖zval p‖⁻¹

theorem one_le_wval (p : zeroIdx) : 1 ≤ wval p := by
  rw [wval]
  by_cases h : ‖zval p‖ ≤ 1
  · exact le_max_of_le_right ((one_le_inv₀ (by
      have h0 : zval p ≠ 0 := by
        unfold zval
        have hρ0 := divisorZeroIndex₀_val_ne_zero p
        have hρ1 := divisorZeroIndex₀_riemannXi_val_ne_one p
        exact sub_ne_zero.mpr (by
          intro h1
          exact hρ1 (by rw [one_div] at h1; exact inv_eq_one.mp h1.symm))
      exact norm_pos_iff.mpr h0)).mpr h)
  · exact le_max_of_le_left (le_of_lt (lt_of_not_ge h))

/-- A constant times `n^k aⁿ` is eventually at most `(1/12) Rⁿ` when `0 ≤ a < R`. -/
theorem eventually_mul_pow_le {a R C : ℝ} (k : ℕ) (hR : 1 < R) (ha0 : 0 ≤ a) (haR : a < R) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k * a ^ n ≤ (1 / 12 : ℝ) * R ^ n := by
  have hRpos : 0 < R := by linarith
  let t : ℝ := a / R
  have ht0 : 0 ≤ t := div_nonneg ha0 hRpos.le
  have ht1 : t < 1 := (div_lt_one hRpos).mpr haR
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ k * t ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one k ht0 ht1).const_mul C
  have hev : ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ k * t ^ n) < 1 / 12 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))
  filter_upwards [hev] with n hn
  have hpow : a ^ n = t ^ n * R ^ n := by
    dsimp [t]
    rw [div_pow]
    field_simp [hRpos.ne']
  rw [hpow]
  have hRpow : 0 ≤ R ^ n := by positivity
  nlinarith

/-- The complement tail of `liCoeffPair n` is eventually `≤ (1/4)·Rⁿ`, proved
    from `Σ ‖ρ‖⁻² < ∞`, the strip non-real-zero theorem, and the geometric
    decay `‖pairOf p n‖ ≤ n² (1 + 2/‖ρ‖²)^{3n} ‖ρ‖⁻²`. -/
theorem tail_eventually_le {S : Finset zeroIdx} {R r : ℝ}
    (hspec : S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, wval p = R) ∧ (∀ p ∉ S, wval p ≤ r)) :
    ∀ᶠ n : ℕ in atTop,
      |(∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re| ≤ (1 / 4 : ℝ) * R ^ n := by
  classical
  have hSne : S.Nonempty := hspec.1
  have hR : 1 < R := hspec.2.1
  have hrR : r < R := hspec.2.2.1
  have hnotS : ∀ p ∉ S, wval p ≤ r := hspec.2.2.2.2
  let ρm : ℝ := max 1 r
  have hρm0 : 0 ≤ ρm := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hρm1 : 1 ≤ ρm := le_max_left _ _
  have hρmR : ρm < R := max_lt (by linarith) hrR
  let T : ℝ := 24 / (R - 1) + 2
  have hR1pos : 0 < R - 1 := by linarith
  have hT2 : 2 ≤ T := by
    have : 0 ≤ 24 / (R - 1) := by positivity
    dsimp [T]
    linarith
  have hT1 : 1 ≤ T := by linarith
  let q : ℝ := (1 + 2 / T) ^ 3
  have hq_lt_R : q < R := by
    have hTge : 24 / (R - 1) ≤ T := by dsimp [T]; linarith
    have hx : 2 / T ≤ (R - 1) / 12 := by
      rw [div_le_iff₀ (by linarith : 0 < T)]
      have : 24 / (R - 1) * (R - 1) = 24 := by field_simp [hR1pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hTge hR1pos.le
      rw [this] at hmul
      nlinarith
    have hx0 : 0 ≤ 2 / T := by positivity
    have hx1 : 2 / T ≤ 1 := (div_le_one (by linarith : 0 < T)).mpr hT2
    have hcube : (1 + 2 / T) ^ 3 ≤ 1 + 7 * (2 / T) := by
      nlinarith [sq_nonneg (2 / T), mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    dsimp [q]
    nlinarith
  have hq0 : 0 ≤ q := by positivity
  let F0 : Finset zeroIdx := (finite_norm_sq_lt hT1).toFinset
  have hmemF0 : ∀ p : zeroIdx, p ∈ F0 ↔ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 < T := by
    intro p
    simp [F0]
  have hF0_card : 0 ≤ (F0.card : ℝ) := by positivity
  have hC2sum : Summable (fun p : zeroIdx => (‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹) ^ (2 : ℕ)) :=
    hsq_summable
  have hC2nonneg : 0 ≤ C2 := C2_nonneg
  have hgeom0 := eventually_mul_pow_le (a := ρm) (R := R) (C := 4 * (F0.card : ℝ)) 0 hR hρm0 hρmR
  have hgeom1 := eventually_mul_pow_le (a := 1) (R := R) (C := 2 * C2) 2 hR (by norm_num) hR
  have hgeom2 := eventually_mul_pow_le (a := q) (R := R) (C := C2) 2 hR hq0 hq_lt_R
  filter_upwards [hgeom0, hgeom1, hgeom2] with n hn0 hn1 hn2
  let ι := {p : zeroIdx // p ∉ S}
  let g : zeroIdx → ℝ := fun p => (‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹) ^ (2 : ℕ)
  let B : ι → ℝ := fun p =>
    (if p.1 ∈ F0 then 4 * ρm ^ n else 0) + (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1
  have hB1sum : Summable (fun p : ι => if p.1 ∈ F0 then 4 * ρm ^ n else 0) := by
      apply summable_of_ne_finset_zero (s := F0.subtype (fun p => p ∉ S))
      intro p hp
      simp only [Finset.mem_subtype] at hp
      have : p.1 ∉ F0 := by
        intro h
        exact hp (by simpa using h)
      simp [this]
  have hB2sum : Summable (fun p : ι => (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1) := by
    change Summable (fun p : {p : zeroIdx // p ∉ S} => (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1)
    exact (hC2sum.subtype (fun p => p ∉ S)).mul_left ((n : ℝ) ^ 2 * (2 + q ^ n))
  have hBsum : Summable B := hB1sum.add hB2sum
  have hpair_le : ∀ p : ι, ‖pairOf p.1 n‖ ≤ B p := by
    intro p
    have hz0 : zval p.1 ≠ 0 := zval_ne_zero p.1
    have hw_le : wval p.1 ≤ ρm := le_trans (hnotS p.1 p.2) (le_max_right _ _)
    by_cases hpF0 : p.1 ∈ F0
    · have hterm : ‖pairOf p.1 n‖ ≤ 2 + 2 * wval p.1 ^ n := by
        rw [pairOf_eq_liPair, liPair_def]
        calc ‖2 - zval p.1 ^ n - (zval p.1)⁻¹ ^ n‖
            ≤ ‖(2 : ℂ)‖ + ‖zval p.1 ^ n‖ + ‖(zval p.1)⁻¹ ^ n‖ := by
              calc ‖2 - zval p.1 ^ n - (zval p.1)⁻¹ ^ n‖
                  ≤ ‖2 - zval p.1 ^ n‖ + ‖(zval p.1)⁻¹ ^ n‖ := norm_sub_le _ _
                _ ≤ ‖(2 : ℂ)‖ + ‖zval p.1 ^ n‖ + ‖(zval p.1)⁻¹ ^ n‖ := by
                  have h := norm_sub_le (2 : ℂ) (zval p.1 ^ n)
                  linarith
          _ = 2 + ‖zval p.1‖ ^ n + ‖zval p.1‖⁻¹ ^ n := by
              simp [norm_pow, inv_pow]
          _ ≤ 2 + 2 * wval p.1 ^ n := by
              have h1 : ‖zval p.1‖ ≤ wval p.1 := le_max_left _ _
              have h2 : ‖zval p.1‖⁻¹ ≤ wval p.1 := le_max_right _ _
              have hpow2 : ‖zval p.1‖⁻¹ ^ n ≤ wval p.1 ^ n := pow_le_pow_left₀ (by positivity) h2 n
              have hpow1 : ‖zval p.1‖ ^ n ≤ wval p.1 ^ n := pow_le_pow_left₀ (by positivity) h1 n
              linarith
      have hconst : 2 + 2 * wval p.1 ^ n ≤ 4 * ρm ^ n := by
        have hw0 : 0 ≤ wval p.1 := le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_wval p.1)
        have hp : wval p.1 ^ n ≤ ρm ^ n := pow_le_pow_left₀ hw0 hw_le n
        have h1 : 1 ≤ ρm ^ n := one_le_pow₀ hρm1
        nlinarith
      dsimp [B]
      simp only [hpF0, ite_true]
      have hnonneg : 0 ≤ (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1 := by positivity
      linarith
    · have hTle : T ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p.1‖ ^ 2 := by
        exact le_of_not_gt (by simpa [hmemF0] using hpF0)
      have hpair := pairOf_norm_le p.1 n (by linarith : (2 : ℝ) ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p.1‖ ^ 2)
      rw [show (‖Complex.Hadamard.divisorZeroIndex₀_val p.1‖ ^ 2)⁻¹ =
        ‖Complex.Hadamard.divisorZeroIndex₀_val p.1‖⁻¹ ^ 2 by rw [inv_pow]] at hpair
      have hu := u_pow_le T hT2 p.1 hTle n
      dsimp [B, g]
      simp only [hpF0, ite_false, zero_add]
      exact le_trans hpair (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
  have hnorm_summable : Summable (fun p : ι => ‖pairOf p.1 n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpair_le hBsum
  have hsumm_pair : Summable (fun p : ι => pairOf p.1 n) := summable_norm_iff.mp hnorm_summable
  have hnorm_tsum : ‖∑' p : ι, pairOf p.1 n‖ ≤ ∑' p : ι, ‖pairOf p.1 n‖ :=
    norm_tsum_le_tsum_norm hsumm_pair.norm
  have htsum_B : (∑' p : ι, B p) ≤ 4 * (F0.card : ℝ) * ρm ^ n +
      (n : ℝ) ^ 2 * (2 + q ^ n) * C2 := by
    have hsplit : (∑' p : ι, B p) =
        (∑' p : ι, if p.1 ∈ F0 then 4 * ρm ^ n else 0) +
          (∑' p : ι, (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1) := by
      rw [← hB1sum.tsum_add hB2sum]
    have hfirst : (∑' p : ι, if p.1 ∈ F0 then 4 * ρm ^ n else 0) ≤
        4 * (F0.card : ℝ) * ρm ^ n := by
      have hsupport : (fun p : ι => if p.1 ∈ F0 then 4 * ρm ^ n else 0) =
          fun p : ι => if p ∈ F0.subtype (fun p => p ∉ S) then 4 * ρm ^ n else 0 := by
        funext p
        by_cases hp : p.1 ∈ F0
        · have hp' : p ∈ F0.subtype (fun p => p ∉ S) := Finset.mem_subtype.mpr hp
          simp [hp, hp']
        · have hp' : p ∉ F0.subtype (fun p => p ∉ S) := fun h => hp (Finset.mem_subtype.mp h)
          simp [hp, hp']
      rw [hsupport]
      rw [tsum_eq_sum (s := F0.subtype (fun p => p ∉ S))]
      · simp [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((F0.subtype (fun p => p ∉ S)).card : ℝ) ≤ (F0.card : ℝ) := by
          rw [Finset.card_subtype]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_subtype] at hcard
        nlinarith [pow_nonneg hρm0 n, hcard]
      · intro p hp
        have hp' : p ∉ F0.subtype (fun p => p ∉ S) := hp
        simp [hp']
    have hsecond : (∑' p : ι, (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1) ≤
        (n : ℝ) ^ 2 * (2 + q ^ n) * C2 := by
      have hC2_sub : (∑' p : ι, g p.1) ≤ C2 := by
        change (∑' p : ((S : Set zeroIdx)ᶜ : Set zeroIdx), g p.1) ≤ C2
        rw [tsum_subtype ((S : Set zeroIdx)ᶜ) g]
        dsimp [C2]
        refine Summable.tsum_le_tsum (fun p => ?_) (hC2sum.indicator {p : zeroIdx | p ∉ S}) hC2sum
        dsimp [g]
        by_cases hpS : p ∈ (S : Set zeroIdx)ᶜ
        · rw [Set.indicator_of_mem hpS, inv_pow]
        · simp [Set.indicator, hpS]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hC2_sub (by positivity)
    calc (∑' p : ι, B p)
        = (∑' p : ι, if p.1 ∈ F0 then 4 * ρm ^ n else 0) +
            (∑' p : ι, (n : ℝ) ^ 2 * (2 + q ^ n) * g p.1) := hsplit
      _ ≤ 4 * (F0.card : ℝ) * ρm ^ n + (n : ℝ) ^ 2 * (2 + q ^ n) * C2 :=
          add_le_add hfirst hsecond
  have htotal : 4 * (F0.card : ℝ) * ρm ^ n + (n : ℝ) ^ 2 * (2 + q ^ n) * C2 ≤
      (1 / 4 : ℝ) * R ^ n := by
    have h2n : (n : ℝ) ^ 2 * (2 + q ^ n) * C2 =
        2 * C2 * (n : ℝ) ^ 2 + C2 * (n : ℝ) ^ 2 * q ^ n := by ring
    rw [h2n]
    have hn0' : 4 * (F0.card : ℝ) * ρm ^ n ≤ (1 / 12 : ℝ) * R ^ n := by simpa using hn0
    have hn1' : 2 * C2 * (n : ℝ) ^ 2 ≤ (1 / 12 : ℝ) * R ^ n := by simpa using hn1
    have hn2' : C2 * (n : ℝ) ^ 2 * q ^ n ≤ (1 / 12 : ℝ) * R ^ n := hn2
    nlinarith
  calc |(∑' p : ι, pairOf p.1 n).re|
      ≤ ‖∑' p : ι, pairOf p.1 n‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' p : ι, ‖pairOf p.1 n‖ := hnorm_tsum
    _ ≤ ∑' p : ι, B p := Summable.tsum_le_tsum hpair_le hnorm_summable hBsum
    _ ≤ (1 / 4 : ℝ) * R ^ n := le_trans htsum_B htotal


/-- Given a zero with outer modulus `wval p₀ > 1`, the maximal outer modulus
    over the entire zero set is attained on a finite nonempty subset `S` with a
    strict gap `r < R` to every other zero. -/
theorem exists_finite_dominant_wval_subset (p₀ : zeroIdx) (hp₀ : 1 < wval p₀) :
    ∃ (S : Finset zeroIdx) (R r : ℝ),
      S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, wval p = R) ∧
      (∀ p ∉ S, wval p ≤ r) := by
  classical
  let R₀ : ℝ := wval p₀
  have hR₀ : 1 < R₀ := hp₀
  let T : ℝ := 6 / (R₀ - 1)
  have hR1 : 0 < R₀ - 1 := by linarith
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTbound : 1 + 2 / T < R₀ := by
    have hdiv : 2 / T = (R₀ - 1) / 3 := by
      dsimp [T]
      field_simp [hR1.ne']
      norm_num
    rw [hdiv]
    linarith
  let T' : ℝ := max T 2
  have hT'2 : 2 ≤ T' := le_max_right _ _
  have hT'1 : 1 ≤ T' := by linarith
  have hT'bound : 1 + 2 / T' < R₀ := by
    have : 2 / T' ≤ 2 / T :=
      div_le_div_of_nonneg_left (by norm_num) hTpos (le_max_left T 2)
    linarith
  let F : Finset zeroIdx := (finite_norm_sq_lt hT'1).toFinset
  have hmemF : ∀ p : zeroIdx, p ∈ F ↔ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 < T' := by
    intro p
    simp [F]
  have hp₀F : p₀ ∈ F := by
    by_contra hnotF
    have hge : T' ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p₀‖ ^ 2 := le_of_not_gt (by simpa [hmemF] using hnotF)
    have hdiv : 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p₀‖ ^ 2) ≤ 2 / T' :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < T') hge
    have hw := w_norm_le p₀ (by linarith : (2 : ℝ) ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p₀‖ ^ 2)
    have hb : 1 + 2 / T' < max ‖zval p₀‖ ‖zval p₀‖⁻¹ := by
      simpa [wval, R₀] using hT'bound
    have hle : 1 + 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p₀‖ ^ 2) ≤ 1 + 2 / T' := by
      linarith
    linarith
  have hFne : F.Nonempty := ⟨p₀, hp₀F⟩
  let R : ℝ := F.sup' hFne (fun p => wval p)
  have hR_ge : R₀ ≤ R := by
    dsimp [R]
    exact Finset.le_sup' (fun p => wval p) hp₀F
  have hR : 1 < R := lt_of_lt_of_le hR₀ hR_ge
  obtain ⟨pstar, hpstarF, hpstarR⟩ := Finset.exists_mem_eq_sup' hFne (fun p => wval p)
  let S : Finset zeroIdx := F.filter (fun p => wval p = R)
  have hpstarS : pstar ∈ S := by
    exact Finset.mem_filter.mpr ⟨hpstarF, (show wval pstar = R by
      change wval pstar = F.sup' hFne (fun p => wval p)
      exact hpstarR.symm)⟩
  have hSne : S.Nonempty := ⟨pstar, hpstarS⟩
  let Trest : Finset zeroIdx := F \ S
  let r : ℝ := max (1 + 2 / T') (if hT : Trest.Nonempty then Trest.sup' hT (fun p => wval p) else 0)
  have hr_lt_R : r < R := by
    dsimp [r]
    apply max_lt
    · exact lt_of_lt_of_le hT'bound hR_ge
    · split_ifs with hT
      · change Trest.sup' hT (fun p => wval p) < R
        dsimp [R]
        rw [Finset.sup'_lt_iff]
        intro p hpT
        have hpF : p ∈ F := (Finset.mem_sdiff.mp hpT).1
        have hpne : wval p ≠ F.sup' hFne (fun q => wval q) := by
          intro heq
          exact (Finset.mem_sdiff.mp hpT).2 (Finset.mem_filter.mpr ⟨hpF, by simpa [R] using heq⟩)
        exact lt_of_le_of_ne (Finset.le_sup' (fun p => wval p) hpF) hpne
      · linarith
  refine ⟨S, R, r, hSne, hR, hr_lt_R, ?_, ?_⟩
  · intro p hpS
    exact (Finset.mem_filter.mp hpS).2
  · intro p hpnotS
    by_cases hpF : p ∈ F
    · have hpT : p ∈ Trest := Finset.mem_sdiff.mpr ⟨hpF, hpnotS⟩
      by_cases hT : Trest.Nonempty
      · simp only [r, hT, dite_true]
        exact le_trans (Finset.le_sup' (fun q => wval q) hpT) (le_max_right _ _)
      · exact False.elim (hT ⟨p, hpT⟩)
    · have hge : T' ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2 :=
        le_of_not_gt (by simpa [hmemF] using hpF)
      have hdiv : 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) ≤ 2 / T' :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < T') hge
      have hw := w_norm_le p (by linarith : (2 : ℝ) ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2)
      have hw' : wval p ≤ 1 + 2 / T' := by
        have hle : 1 + 2 / (‖Complex.Hadamard.divisorZeroIndex₀_val p‖ ^ 2) ≤ 1 + 2 / T' := by
          linarith
        dsimp [wval]
        linarith
      exact le_trans hw' (le_max_left _ _)


/-- Dominant bound using the outer modulus `wval = max ‖z‖ ‖z‖⁻¹`, covering
    both a zero `z` and its mirror `z⁻¹` (cos is even under `arg z ↦ -arg z`). -/
theorem liPair_re_le_of_wval_eq {z : ℂ} {R : ℝ} (hR : 1 < R)
    (hw : max ‖z‖ ‖z‖⁻¹ = R) {n : ℕ}
    (hcos : (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * Complex.arg z)) :
    (liPair z n).re ≤ 2 - (1 / 2 : ℝ) * R ^ n := by
  rcases eq_or_ne (‖z‖⁻¹) R with hinv | hinv
  · have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hinv
      linarith
    have hcos_inv : (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * Complex.arg z⁻¹) := by
      rw [Complex.arg_inv]
      split_ifs with harg
      · simpa [harg] using hcos
      · rw [mul_neg, Real.cos_neg]
        exact hcos
    rw [← liPair_inv z n]
    have hnorm_inv : ‖z⁻¹‖ = R := by simpa using hinv
    exact liPair_re_le_of_dominant hR hnorm_inv hcos_inv
  · have hnorm : ‖z‖ = R := by
      have hmax : max ‖z‖ ‖z‖⁻¹ = ‖z‖ := by
        rcases le_total ‖z‖ ‖z‖⁻¹ with hle' | hge'
        · have : ‖z‖⁻¹ = R := by rwa [max_eq_right hle'] at hw
          exact False.elim (hinv this)
        · rw [max_eq_left hge']
      rw [← hw, hmax]
    exact liPair_re_le_of_dominant hR hnorm hcos

/-- Finite-dominant bound on the maximal outer-modulus subset `S`. -/
theorem pairOf_sum_frequently_le_of_wval (S : Finset zeroIdx) (R : ℝ)
    (hR : 1 < R) (hSne : S.Nonempty) (hS : ∀ p ∈ S, wval p = R) :
    ∃ᶠ n : ℕ in atTop,
      (∑ p ∈ S, pairOf p n).re ≤ 2 * (S.card : ℝ) - ((S.card : ℝ) / 2) * R ^ n := by
  classical
  let θ : {p // p ∈ S} → ℝ := fun p => Complex.arg (zval p.1)
  refine (cos_nat_mul_frequently_ge_half_fin θ).mono ?_
  intro n hn
  have hterm : ∀ p ∈ S, (pairOf p n).re ≤ 2 - (1 / 2 : ℝ) * R ^ n := by
    intro p hp
    rw [pairOf_eq_liPair]
    exact liPair_re_le_of_wval_eq hR (by simpa [wval] using hS p hp) (by simpa [θ] using hn ⟨p, hp⟩)
  calc (∑ p ∈ S, pairOf p n).re = ∑ p ∈ S, (pairOf p n).re := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, Complex.add_re]
    _ ≤ ∑ p ∈ S, (2 - (1 / 2 : ℝ) * R ^ n) := Finset.sum_le_sum hterm
    _ = 2 * (S.card : ℝ) - ((S.card : ℝ) / 2) * R ^ n := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Li's converse assembled with `wval` hypotheses and the unconditional tail bound. -/
theorem li_converse_of_tail_small_wval {S : Finset zeroIdx} {R r : ℝ}
    (hspec : S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, wval p = R) ∧ (∀ p ∉ S, wval p ≤ r))
    (htail : ∀ᶠ n : ℕ in atTop,
      |(∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re| ≤ (1 / 4 : ℝ) * R ^ n) :
    ∃ n : ℕ, (liCoeffPair n).re < 0 := by
  classical
  have hSne : S.Nonempty := hspec.1
  have hR : 1 < R := hspec.2.1
  have hS : ∀ p ∈ S, wval p = R := hspec.2.2.2.1
  have hfreq := pairOf_sum_frequently_le_of_wval S R hR hSne hS
  have hpow_inf : Tendsto (fun n : ℕ => ((S.card : ℝ) / 4) * R ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hR).const_mul_atTop (by
      have : 0 < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
      linarith)
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * (S.card : ℝ) + 2 < ((S.card : ℝ) / 4) * R ^ n :=
    hpow_inf.eventually (eventually_gt_atTop (2 * (S.card : ℝ) + 2))
  refine ((hfreq.and_eventually (hlarge.and htail)).mono ?_).exists
  intro n ⟨hfin, hbig, htail_n⟩
  have hsumm : Summable (fun p : zeroIdx => pairOf p n) := by
    simpa [pairOf] using summable_liTerm_add_one_sub n
  have hsplit : (∑ p ∈ S, pairOf p n) + (∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n) =
      ∑' p : zeroIdx, pairOf p n :=
    Summable.sum_add_tsum_subtype_compl hsumm S
  have htail_le : (∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re ≤ (1 / 4 : ℝ) * R ^ n :=
    le_trans (le_abs_self _) htail_n
  have hcoeff_eq : liCoeffPair n =
      (∑ p ∈ S, pairOf p n) + (∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n) :=
    (liCoeffPair_eq_tsum_pairOf n).trans hsplit.symm
  rw [hcoeff_eq, Complex.add_re]
  have hneg : 2 * (S.card : ℝ) - ((S.card : ℝ) / 2) * R ^ n + (1 / 4 : ℝ) * R ^ n < 0 := by
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hSne)
    nlinarith
  linarith

/-- **Li's converse for the xi zero set.** If every Li coefficient has
    nonnegative real part, no zero has outer modulus `> 1`, i.e. every zero of
    `riemannXi` lies on the critical line `Re = 1/2` (zero Wobble). -/
theorem li_converse_full (hpos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re) (p : zeroIdx) :
    FortyTwoI.Analytic.Wobble (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 := by
  have hw_le : wval p ≤ 1 := by
    by_contra hnot
    have hp₀ : 1 < wval p := lt_of_not_ge hnot
    rcases exists_finite_dominant_wval_subset p hp₀ with ⟨S, R, r, hspec⟩
    have htail := tail_eventually_le hspec
    obtain ⟨n, hn⟩ := li_converse_of_tail_small_wval hspec htail
    exact not_lt_of_ge (hpos n) hn
  have hρ0 : Complex.Hadamard.divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hnorm_eq : ‖1 - 1 / Complex.Hadamard.divisorZeroIndex₀_val p‖ = 1 := by
    have hz0 : ‖zval p‖ ≠ 0 := norm_ne_zero_iff.mpr (zval_ne_zero p)
    have hzle : ‖zval p‖ ≤ 1 := by
      have hzmax : max ‖zval p‖ ‖zval p‖⁻¹ ≤ 1 := by simpa [wval] using hw_le
      exact le_trans (le_max_left _ _) hzmax
    have hzinv_le : ‖zval p‖⁻¹ ≤ 1 :=
      le_trans (le_max_right _ _) (by simpa [wval] using hw_le)
    have hz0 : zval p ≠ 0 := zval_ne_zero p
    have hzpos : 0 < ‖zval p‖ := norm_pos_iff.mpr hz0
    have hzge : 1 ≤ ‖zval p‖ := (inv_le_one₀ hzpos).mp hzinv_le
    exact le_antisymm hzle hzge
  exact (norm_one_sub_inv_eq_one_iff hρ0).mp hnorm_eq


/-- Easy direction of Li's criterion in the infinite paired form: if every
    indexed zero has zero Wobble (‖z_ρ‖ = 1), then every `(liCoeffPair n).re ≥ 0`. -/
theorem liCoeffPair_re_nonneg_of_all_wobble_zero
    (hw : ∀ p : zeroIdx, FortyTwoI.Analytic.Wobble (Complex.Hadamard.divisorZeroIndex₀_val p) = 0)
    (n : ℕ) : 0 ≤ (liCoeffPair n).re := by
  have hsumm : Summable (fun p : zeroIdx => pairOf p n) := by
    simpa [pairOf] using summable_liTerm_add_one_sub n
  have hre : (liCoeffPair n).re = ∑' p : zeroIdx, (pairOf p n).re := by
    rw [liCoeffPair_eq_tsum_pairOf n]
    exact Complex.reCLM.map_tsum hsumm
  rw [hre]
  exact tsum_nonneg (fun p => by
    rw [pairOf_eq_liPair]
    have hnorm : ‖zval p‖ = 1 := by
      dsimp [zval]
      exact (norm_one_sub_inv_eq_one_iff (divisorZeroIndex₀_val_ne_zero p)).mpr (hw p)
    exact liPair_re_nonneg_of_norm_eq_one hnorm n)

/-- **Li's criterion for the `riemannXi` zero set**, both directions:
    `(∀ n, 0 ≤ (liCoeffPair n).re) ↔ (∀ p, Wobble (ρ_p) = 0)`. -/
theorem li_criterion_iff_wobble_zero :
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) ↔
      (∀ p : zeroIdx, FortyTwoI.Analytic.Wobble (Complex.Hadamard.divisorZeroIndex₀_val p) = 0) :=
  ⟨fun hpos p => li_converse_full hpos p,
    fun hw n => liCoeffPair_re_nonneg_of_all_wobble_zero hw n⟩

abbrev zeroIdx := divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)

theorem exists_zeroIndex_eq_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    ∃ p : zeroIdx, Complex.Hadamard.divisorZeroIndex₀_val p = s := by
  classical
  obtain ⟨hζ, hne1, hre0, hre1⟩ := hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre0; simp at hre0
  have hΛ : completedRiemannZeta s = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hs0
    rw [hζ] at hdef
    have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
    exact (div_eq_zero_iff.mp hdef.symm).resolve_right hG
  have hξ : riemannXi s = 0 := by
    rw [riemannXi_eq hs0 hne1, hΛ, mul_zero]
  have hana : AnalyticAt ℂ riemannXi s := differentiable_riemannXi.analyticAt s
  have h0_ne_top : analyticOrderAt riemannXi (0 : ℂ) ≠ ⊤ := by
    have hz : riemannXi (0 : ℂ) ≠ 0 := by rw [riemannXi_zero]; norm_num
    have h := ((differentiable_riemannXi.analyticAt (0 : ℂ)).analyticOrderAt_eq_zero).mpr hz
    exact ne_of_eq_of_ne h (by norm_num)
  have hne_top : analyticOrderAt riemannXi s ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun z _ => differentiable_riemannXi.analyticAt z) isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) (Set.mem_univ s) h0_ne_top
  have hord_ne_zero : analyticOrderAt riemannXi s ≠ 0 := (hana.analyticOrderAt_ne_zero).mpr hξ
  have hnat_pos : 0 < analyticOrderNatAt riemannXi s := by
    unfold analyticOrderNatAt
    exact ENat.toNat_pos hord_ne_zero hne_top
  let p0 : divisorZeroIndex riemannXi (Set.univ : Set ℂ) :=
    ⟨s, ⟨0, by
      have hdiv : MeromorphicOn.divisor riemannXi (Set.univ : Set ℂ) s = (analyticOrderNatAt riemannXi s : ℤ) :=
        Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int differentiable_riemannXi s
      rw [hdiv]
      exact_mod_cast hnat_pos⟩⟩
  exact ⟨⟨p0, hs0⟩, rfl⟩

theorem li_criterion_iff_RhStatement :
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) ↔ FortyTwoI.Partition.RhStatement := by
  constructor
  · intro hpos s hs
    obtain ⟨p, hp⟩ := exists_zeroIndex_eq_of_nontrivialZero hs
    have hw := li_criterion_iff_wobble_zero.mp hpos p
    rw [hp] at hw
    unfold Analytic.Wobble at hw
    have : s.re - 1 / 2 = 0 := abs_eq_zero.mp hw
    linarith
  · intro hRH n
    apply (li_criterion_iff_wobble_zero.mpr)
    intro p
    have hs : NontrivialZero (Complex.Hadamard.divisorZeroIndex₀_val p) :=
      nontrivialZero_of_zeroIndex p
    unfold Analytic.Wobble
    have : (Complex.Hadamard.divisorZeroIndex₀_val p).re = 1 / 2 := hRH _ hs
    rw [this]
    norm_num

end FortyTwoI.Analytic.LiTail





