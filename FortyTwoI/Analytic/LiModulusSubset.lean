import FortyTwoI.WobbleBridge
import FortyTwoI.Analytic.LiConverse

open FortyTwoI FortyTwoI.WobbleBridge Complex.Hadamard
noncomputable section

namespace FortyTwoI.Analytic.LiModulusSubset

abbrev zeroIdx := divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)

/-- The Li kernel variable `z = 1 - 1/ρ` at an indexed zero `ρ`. -/
def zval (p : zeroIdx) : ℂ := 1 - 1 / divisorZeroIndex₀_val p

/-- Universal decay: `‖z_ρ‖ ≤ 1 + ‖ρ‖⁻¹`, hence `‖z_ρ‖ → 1` as `‖ρ‖ → ∞`. -/
theorem zval_norm_le_one_add_inv (p : zeroIdx) :
    ‖zval p‖ ≤ 1 + ‖divisorZeroIndex₀_val p‖⁻¹ := by
  unfold zval
  calc ‖(1 : ℂ) - 1 / divisorZeroIndex₀_val p‖
      ≤ ‖(1 : ℂ)‖ + ‖1 / divisorZeroIndex₀_val p‖ := norm_sub_le _ _
    _ = 1 + ‖divisorZeroIndex₀_val p‖⁻¹ := by simp

/- Given one off-line zero (`‖z_{p₀}‖ > 1`), the infinite zero set has a
   **finite nonempty maximal-modulus subset** `S` and a strict gap `r < R`
   separating `S` from every other zero: the largest modulus is attained. -/
set_option linter.style.haveILetI false in
theorem exists_finite_dominant_modulus_subset (p₀ : zeroIdx) (hp₀ : 1 < ‖zval p₀‖) :
    ∃ (S : Finset zeroIdx) (R r : ℝ),
      S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, ‖zval p‖ = R) ∧
      (∀ p ∉ S, ‖zval p‖ ≤ r) := by
  classical
  let R₀ : ℝ := ‖zval p₀‖
  have hR₀ : 1 < R₀ := hp₀
  let B : ℝ := 2 / (R₀ - 1)
  have hBpos : 0 < B := by positivity
  have hB_inv : 1 + B⁻¹ < R₀ := by
    have hR1 : 0 < R₀ - 1 := by linarith
    rw [show B⁻¹ = (R₀ - 1) / 2 by
      dsimp [B]
      field_simp [hR1.ne']]
    linarith
  haveI : Finite {p : zeroIdx // ‖divisorZeroIndex₀_val p‖ ≤ B} :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := riemannXi) (U := Set.univ) B (by simp)
  letI : Fintype {p : zeroIdx // ‖divisorZeroIndex₀_val p‖ ≤ B} := Fintype.ofFinite _
  let F : Finset zeroIdx := Finset.univ.image (fun q : {p : zeroIdx // ‖divisorZeroIndex₀_val p‖ ≤ B} => q.1)
  have memF : ∀ p : zeroIdx, p ∈ F ↔ ‖divisorZeroIndex₀_val p‖ ≤ B := by
    intro p
    dsimp [F]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, _, hq⟩
      rw [← hq]
      exact q.2
    · intro hp
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  have hp₀F : p₀ ∈ F := by
    by_contra hnotF
    have hB_le : B < ‖divisorZeroIndex₀_val p₀‖ := by
      exact lt_of_not_ge ((memF p₀).not.mp hnotF)
    have hnorm : 0 < ‖divisorZeroIndex₀_val p₀‖ := lt_of_lt_of_le hBpos hB_le.le
    have hinv_le : ‖divisorZeroIndex₀_val p₀‖⁻¹ ≤ B⁻¹ :=
      (inv_le_inv₀ hnorm hBpos).mpr hB_le.le
    have hle := zval_norm_le_one_add_inv p₀
    linarith
  have hFne : F.Nonempty := ⟨p₀, hp₀F⟩
  let R : ℝ := F.sup' hFne (fun p => ‖zval p‖)
  have hR_ge : R₀ ≤ R := by
    dsimp [R]
    calc R₀ = ‖zval p₀‖ := rfl
      _ ≤ F.sup' hFne (fun p => ‖zval p‖) := Finset.le_sup' (fun p => ‖zval p‖) hp₀F
  have hR : 1 < R := lt_of_lt_of_le hR₀ hR_ge
  obtain ⟨pstar, hpstarF, hpstarR⟩ := Finset.exists_mem_eq_sup' hFne (fun p => ‖zval p‖)
  let S : Finset zeroIdx := F.filter (fun p => ‖zval p‖ = R)
  have hpstarS : pstar ∈ S := by
    have heq : ‖zval pstar‖ = R := by
      dsimp [R]
      exact hpstarR.symm
    exact Finset.mem_filter.mpr ⟨hpstarF, heq⟩
  have hSne : S.Nonempty := ⟨pstar, hpstarS⟩
  let T : Finset zeroIdx := F \ S
  let r : ℝ := max (1 + B⁻¹) (if hT : T.Nonempty then T.sup' hT (fun p => ‖zval p‖) else 0)
  have hr_lt_R : r < R := by
    dsimp [r]
    apply max_lt
    · exact lt_of_lt_of_le hB_inv hR_ge
    · split_ifs with hT
      · change T.sup' hT (fun p => ‖zval p‖) < R
        dsimp [R]
        rw [Finset.sup'_lt_iff]
        intro p hpT
        have hpF : p ∈ F := (Finset.mem_sdiff.mp hpT).1
        have hpne : ‖zval p‖ ≠ F.sup' hFne (fun q => ‖zval q‖) := by
          intro heq
          exact (Finset.mem_sdiff.mp hpT).2 (Finset.mem_filter.mpr ⟨hpF, by simpa [R] using heq⟩)
        exact lt_of_le_of_ne (Finset.le_sup' (fun p => ‖zval p‖) hpF) hpne
      · linarith
  refine ⟨S, R, r, hSne, hR, hr_lt_R, ?_, ?_⟩
  · intro p hpS
    exact (Finset.mem_filter.mp hpS).2
  · intro p hpnotS
    by_cases hpF : p ∈ F
    · have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpF, hpnotS⟩
      have hle : ‖zval p‖ ≤ r := by
        by_cases hT : T.Nonempty
        · simp only [r, hT, dite_true]
          exact le_trans (Finset.le_sup' (fun q => ‖zval q‖) hpT) (le_max_right _ _)
        · exact False.elim (hT ⟨p, hpT⟩)
      exact hle
    · have hB_le : B < ‖divisorZeroIndex₀_val p‖ :=
        lt_of_not_ge ((memF p).not.mp hpF)
      have hnorm : 0 < ‖divisorZeroIndex₀_val p‖ := lt_of_lt_of_le hBpos hB_le.le
      have hinv_lt : ‖divisorZeroIndex₀_val p‖⁻¹ < B⁻¹ :=
        (inv_lt_inv₀ hnorm hBpos).mpr hB_le
      have hle := zval_norm_le_one_add_inv p
      dsimp [r]
      exact le_trans (le_of_lt (by linarith : ‖zval p‖ < 1 + B⁻¹)) (le_max_left _ _)

/-- Closed form: if any zero has `‖z_ρ‖ > 1` (an off-line zero with β < 1/2),
    the maximal modulus over the whole zero set is attained on a finite
    nonempty subset separated by a strict gap from the rest. -/
theorem exists_finite_dominant_modulus_subset_of_offline
    (h : ∃ p₀ : zeroIdx, 1 < ‖zval p₀‖) :
    ∃ (S : Finset zeroIdx) (R r : ℝ),
      S.Nonempty ∧ 1 < R ∧ r < R ∧
      (∀ p ∈ S, ‖zval p‖ = R) ∧
      (∀ p ∉ S, ‖zval p‖ ≤ r) := by
  rcases h with ⟨p₀, hp₀⟩
  exact exists_finite_dominant_modulus_subset p₀ hp₀

end FortyTwoI.Analytic.LiModulusSubset
