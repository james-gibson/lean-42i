import FortyTwoI.WobbleBridge
import FortyTwoI.Analytic.LiConverse
import FortyTwoI.Analytic.LiModulusSubset

open Filter Real FortyTwoI.WobbleBridge FortyTwoI.Analytic.LiConverse FortyTwoI.Analytic.LiModulusSubset
open Complex.Hadamard
open scoped Topology

noncomputable section

namespace FortyTwoI.Analytic.LiConverseAssembly

/-- One paired summand of `liCoeffPair n` at indexed zero `p`. -/
def pairOf (p : zeroIdx) (n : ℕ) : ℂ :=
  liTerm (Complex.Hadamard.divisorZeroIndex₀_val p) n + liTerm (1 - Complex.Hadamard.divisorZeroIndex₀_val p) n

theorem liCoeffPair_eq_tsum_pairOf (n : ℕ) : liCoeffPair n = ∑' p : zeroIdx, pairOf p n := by
  rfl

theorem pairOf_eq_liPair (p : zeroIdx) (n : ℕ) : pairOf p n = liPair (zval p) n := by
  unfold pairOf zval liTerm
  rw [liPair_def]
  have hρ0 := Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p
  have hρ1 := divisorZeroIndex₀_riemannXi_val_ne_one p
  have h1 : 1 - 1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) = (1 - 1 / Complex.Hadamard.divisorZeroIndex₀_val p)⁻¹ := by
    field_simp [sub_ne_zero.mpr (Ne.symm hρ1), hρ0]
    ring
  rw [h1]
  ring

/-- Explicit finite-dominant bound on the maximal-modulus subset `S`:
    frequently `∑_{p∈S} pairOf p n ≤ 2|S| − (|S|/2) R^n`. -/
theorem pairOf_sum_frequently_le_of_dominant (S : Finset zeroIdx) (R : ℝ)
    (hR : 1 < R) (hSne : S.Nonempty) (hS : ∀ p ∈ S, ‖zval p‖ = R) :
    ∃ᶠ n : ℕ in atTop,
      (∑ p ∈ S, pairOf p n).re ≤ 2 * (S.card : ℝ) - ((S.card : ℝ) / 2) * R ^ n := by
  classical
  let θ : {p // p ∈ S} → ℝ := fun p => Complex.arg (zval p.1)
  refine (cos_nat_mul_frequently_ge_half_fin θ).mono ?_
  intro n hn
  have hterm : ∀ p ∈ S, (pairOf p n).re ≤ 2 - (1 / 2 : ℝ) * R ^ n := by
    intro p hp
    rw [pairOf_eq_liPair]
    exact liPair_re_le_of_dominant hR (hS p hp) (by simpa [θ] using hn ⟨p, hp⟩)
  calc (∑ p ∈ S, pairOf p n).re = ∑ p ∈ S, (pairOf p n).re := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, Complex.add_re]
    _ ≤ ∑ p ∈ S, (2 - (1 / 2 : ℝ) * R ^ n) := Finset.sum_le_sum hterm
    _ = 2 * (S.card : ℝ) - ((S.card : ℝ) / 2) * R ^ n := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Assembly (conditional on the tail estimate).** Given a finite dominant
    subset `S` of maximal modulus `R > 1` with gap `r < R`, if the complement
    tail of `liCoeffPair n` is frequently at most `(1/4)·Rⁿ` in real part
    absolute value, then some Li coefficient has negative real part. -/
theorem li_converse_of_tail_small {S : Finset zeroIdx} {R r : ℝ}
    (hspec : S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, ‖zval p‖ = R) ∧ (∀ p ∉ S, ‖zval p‖ ≤ r))
    (htail : ∀ᶠ n : ℕ in atTop,
      |(∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re| ≤ (1 / 4 : ℝ) * R ^ n) :
    ∃ n : ℕ, (liCoeffPair n).re < 0 := by
  classical
  classical
  have hSne : S.Nonempty := hspec.1
  have hR : 1 < R := hspec.2.1
  have hS : ∀ p ∈ S, ‖zval p‖ = R := hspec.2.2.2.1
  have hfreq := pairOf_sum_frequently_le_of_dominant S R hR hSne hS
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

/-- Contrapositive: if every Li coefficient is nonnegative, no off-line zero
    exists (given the tail estimate), i.e. all zeros lie on the critical line. -/
theorem li_converse_xi {S : Finset zeroIdx} {R r : ℝ}
    (hspec : S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, ‖zval p‖ = R) ∧ (∀ p ∉ S, ‖zval p‖ ≤ r))
    (htail : ∀ᶠ n : ℕ in atTop,
      |(∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re| ≤ (1 / 4 : ℝ) * R ^ n)
    (hpos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re) : False := by
  obtain ⟨n, hn⟩ := li_converse_of_tail_small hspec htail
  exact not_lt_of_ge (hpos n) hn

/-- Closed form taking the dominant subset `S`, `R`, `r` from an off-line zero. -/
theorem li_converse_of_offline_and_tail
    (h_offline : ∃ p₀ : zeroIdx, 1 < ‖zval p₀‖)
    (htail : ∀ (S : Finset zeroIdx) (R r : ℝ),
      (S.Nonempty ∧ 1 < R ∧ r < R ∧
        (∀ p ∈ S, ‖zval p‖ = R) ∧ (∀ p ∉ S, ‖zval p‖ ≤ r)) →
      ∀ᶠ n : ℕ in atTop,
        |(∑' p : {p : zeroIdx // p ∉ S}, pairOf p.1 n).re| ≤ (1 / 4 : ℝ) * R ^ n) :
    ∃ n : ℕ, (liCoeffPair n).re < 0 := by
  rcases exists_finite_dominant_modulus_subset_of_offline h_offline with ⟨S, R, r, hspec⟩
  exact li_converse_of_tail_small hspec (htail S R r hspec)

end FortyTwoI.Analytic.LiConverseAssembly
