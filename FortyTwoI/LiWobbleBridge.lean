import FortyTwoI.Analytic
import FortyTwoI.Analytic.LiTail
import Mathlib.Tactic.TFAE

/-!
# Ring 0/1 ↔ Ring 3 wobble bridge (vanishing vs. Li-modulus wobble)

Self-contained, zero-`sorry` bridge between the two wobble conventions:

- `Wobble_0 s = |s.re − 1/2|` is the **vanishing** geometric wobble (Ring 0/1):
  `Wobble_0 s = 0 ↔ s.re = 1/2` (`wobble_0_eq_zero_iff`), definitionally the same
  as `FortyTwoI.Analytic.Wobble` (`Wobble_0_eq_analytic_Wobble`).
- `Wobble_Li s = ‖1 − 1/s‖` is the **non-vanishing** Li-modulus wobble (Ring 3):
  `Wobble_Li s = 1 ↔ s.re = 1/2` for `s ≠ 0` (`wobble_Li_eq_one_iff`).
- `wobble_0_eq_zero_iff_wobble_Li_eq_one` connects them exactly.
- Off-line signs: `Wobble_Li s > 1` for `s.re < 1/2` (`one_lt_wobble_Li_of_re_lt_half`)
  and `Wobble_Li s < 1` for `s.re > 1/2` (`wobble_Li_lt_one_of_half_lt_re`), so the
  mirror partner `1 − s` of an off-line pair `s` on the right is the one with Li
  modulus strictly above 1. All statements in this layer are pure complex arithmetic;
  no `H_pos_sign`, no `H_bridge`, no RH.

## Export summary — closure bundle and 6-way equivalence

- `FortyTwoIClosure` bundles the four equivalent closure statements
  (`wobble_0_zero`, `wobble_Li_one`, `rh`, `li_nonneg`); constructed from prime-side data
  by `fortyTwoIClosure_of_vonKoch` and from the bridge by `fortyTwoIClosure_of_h_bridge`.
- `nonempty_fortyTwoIClosure_iff_h_bridge` packages both directions;
  `h_bridge_of_vonKoch` composes the bundle constructor with `h_bridge_of_fortyTwoIClosure`.
- `riemann_invariance_42i_tfae6` states the unconditional 6-way `List.TFAE` of
  `Wobble_0 = 0`, `RhStatement`, `Wobble_Li = 1`, Li positivity,
  `Nonempty FortyTwoIClosure`, and `H_bridge` (asserting none of them).

No `sorry`, no custom axioms; `riemann_invariance_42i` remains `(unproved)`.
-/

namespace FortyTwoI

open FortyTwoI.Analytic (NontrivialZero)

/-- Vanishing geometric wobble: equals 0 iff `s.re = 1/2`. -/
noncomputable def Wobble_0 (s : ℂ) : ℝ := |s.re - 1 / 2|

/-- Non-vanishing Li-modulus wobble: equals 1 iff `s.re = 1/2` (for `s ≠ 0`). -/
noncomputable def Wobble_Li (s : ℂ) : ℝ := ‖(1 : ℂ) - 1 / s‖

/-- `Wobble_0` is definitionally the analytic wobble of `FortyTwoI.Analytic`. -/
theorem Wobble_0_eq_analytic_Wobble (s : ℂ) :
    Wobble_0 s = FortyTwoI.Analytic.Wobble s := rfl

/-- Vanishing wobble is 0 iff `s` lies on the critical line `Re(s) = 1/2`. -/
lemma wobble_0_eq_zero_iff (s : ℂ) :
    Wobble_0 s = 0 ↔ s.re = 1 / 2 := by
  unfold Wobble_0
  simp [sub_eq_zero]

/-- Core complex norm identity: for `s ≠ 0`, `‖1 - 1/s‖ = 1 ↔ Re(s) = 1/2`. -/
lemma wobble_Li_eq_one_iff {s : ℂ} (hs : s ≠ 0) :
    Wobble_Li s = 1 ↔ s.re = 1 / 2 := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by
    field_simp [hs]
  rw [h1, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hs)]
  -- Compare squared norms: ‖s - 1‖² = ‖s‖² ↔ s.re = 1/2
  have hsq : ‖s - 1‖ = ‖s‖ ↔ ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h
      nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  rw [hsq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im]
  constructor <;> intro h <;> linarith

/-- Bridge lemma connecting the vanishing Ring 0/1 wobble to the
    non-vanishing Ring 3 Li-modulus wobble. -/
theorem wobble_0_eq_zero_iff_wobble_Li_eq_one {s : ℂ} (hs : s ≠ 0) :
    Wobble_0 s = 0 ↔ Wobble_Li s = 1 := by
  rw [wobble_0_eq_zero_iff, wobble_Li_eq_one_iff hs]

/-- For `Re(s) < 1/2` (and `s ≠ 0`), the Li modulus strictly exceeds 1. -/
lemma one_lt_wobble_Li_of_re_lt_half {s : ℂ} (hs : s ≠ 0) (hre : s.re < 1 / 2) :
    1 < Wobble_Li s := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by field_simp [hs]
  rw [h1, norm_div, one_lt_div (norm_pos_iff.mpr hs)]
  have hsq : ‖s‖ ^ 2 < ‖s - 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (s - 1), norm_nonneg s]

/-- Sign counterpart: for `Re(s) > 1/2`, `Wobble_Li s < 1`; hence the mirror
    `1 - s` (with `Re(1 - s) < 1/2`) is the partner whose Li modulus exceeds 1. -/
lemma wobble_Li_lt_one_of_half_lt_re {s : ℂ} (hs : s ≠ 0) (hre : 1 / 2 < s.re) :
    Wobble_Li s < 1 := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by field_simp [hs]
  rw [h1, norm_div, div_lt_one (norm_pos_iff.mpr hs)]
  have hsq : ‖s - 1‖ ^ 2 < ‖s‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (s - 1), norm_nonneg s]

/-- Paired symmetry for the non-vanishing Li-modulus wobble: for any off-line point
`s ≠ 0, 1`, at least one of `s` or `1 - s` has Li modulus strictly greater than 1. -/
theorem one_lt_max_wobble_Li_of_re_ne_half
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : s.re ≠ 1 / 2) :
    1 < max (Wobble_Li s) (Wobble_Li (1 - s)) := by
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · exact lt_max_of_lt_left (one_lt_wobble_Li_of_re_lt_half hs0 hlt)
  · have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hre' : (1 - s).re < 1 / 2 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact lt_max_of_lt_right (one_lt_wobble_Li_of_re_lt_half h1s hre')

/-- Reciprocal pairing identity: `Wobble_Li s` and `Wobble_Li (1 - s)` are exact
multiplicative inverses (for `s ≠ 0, 1`); they meet at `1` only when `s.re = 1/2`. -/
lemma wobble_Li_mul_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Wobble_Li s * Wobble_Li (1 - s) = 1 := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by field_simp [hs0]
  have h2 : (1 : ℂ) - 1 / (1 - s) = -s / (1 - s) := by
    field_simp [sub_ne_zero.mpr hs1.symm]
    ring
  rw [h1, h2, norm_div, norm_div, norm_neg, norm_sub_rev (1 : ℂ) s]
  have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hns1 : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
  field_simp [hns, hns1]

/-- Critical-strip corollary: inside `0 < s.re < 1`, off-line `s.re ≠ 1/2` gives
`s ≠ 0`, `s ≠ 1`, and hence `max (Wobble_Li s) (Wobble_Li (1 - s)) > 1`. -/
theorem one_lt_max_wobble_Li_of_strip_ne_half
    {s : ℂ} (hstrip : 0 < s.re ∧ s.re < 1) (hre : s.re ≠ 1 / 2) :
    1 < max (Wobble_Li s) (Wobble_Li (1 - s)) := by
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    norm_num at hstrip
  have hs1 : s ≠ 1 := by
    intro h
    subst h
    norm_num at hstrip
  exact one_lt_max_wobble_Li_of_re_ne_half hs0 hs1 hre

/-- Ring 3 hand-off: any off-line `NontrivialZero` immediately produces a Li modulus
strictly greater than 1 in the paired symmetry `(s, 1 - s)`. -/
theorem one_lt_max_wobble_Li_of_nontrivialZero_offline
    {s : ℂ} (_hz : NontrivialZero s) (hstrip : 0 < s.re ∧ s.re < 1)
    (hoff : Wobble_0 s ≠ 0) :
    1 < max (Wobble_Li s) (Wobble_Li (1 - s)) := by
  have hre : s.re ≠ 1 / 2 := by
    intro h
    exact hoff ((wobble_0_eq_zero_iff s).mpr h)
  exact one_lt_max_wobble_Li_of_strip_ne_half hstrip hre

/-- Contrapositive form matching the Ring 3 Li wall: if the paired Li modulus stays
`≤ 1`, the nontrivial zero lies on `Re(s) = 1/2` (`Wobble_0 s = 0`). -/
theorem wobble_0_eq_zero_of_le_one_max_wobble_Li
    {s : ℂ} (hz : NontrivialZero s) (hstrip : 0 < s.re ∧ s.re < 1)
    (hbound : max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    Wobble_0 s = 0 := by
  by_contra hoff
  have hgt : 1 < max (Wobble_Li s) (Wobble_Li (1 - s)) :=
    one_lt_max_wobble_Li_of_nontrivialZero_offline hz hstrip hoff
  linarith

/-- Strip-free specialization: `NontrivialZero` already carries `0 < s.re ∧ s.re < 1`
as `hz.2.2`, so the explicit `hstrip` argument is redundant. -/
theorem one_lt_max_wobble_Li_of_nontrivialZero_offline_strip
    {s : ℂ} (hz : NontrivialZero s) (hoff : Wobble_0 s ≠ 0) :
    1 < max (Wobble_Li s) (Wobble_Li (1 - s)) :=
  one_lt_max_wobble_Li_of_nontrivialZero_offline hz ⟨hz.2.2.1, hz.2.2.2⟩ hoff

/-- Strip-free contrapositive: `max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1` forces
`Wobble_0 s = 0` for every `NontrivialZero s`. -/
theorem wobble_0_eq_zero_of_le_one_max_wobble_Li_strip
    {s : ℂ} (hz : NontrivialZero s)
    (hbound : max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    Wobble_0 s = 0 :=
  wobble_0_eq_zero_of_le_one_max_wobble_Li hz ⟨hz.2.2.1, hz.2.2.2⟩ hbound

/-- Conditional closure of `riemann_invariance_42i` via the paired Li-modulus bound.
No `sorry`: the open Ring 3/4 analytic wall is isolated cleanly in `hLiBound`. -/
theorem riemann_invariance_42i_of_le_one_max_wobble_Li
    (hLiBound : ∀ s : ℂ, NontrivialZero s →
      max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 := by
  intro s hz
  exact wobble_0_eq_zero_of_le_one_max_wobble_Li_strip hz (hLiBound s hz)

/-- Adapter when the target is stated as `s.re = 1/2` instead of `Wobble_0 s = 0`. -/
theorem riemann_invariance_42i_re_half_of_le_one_max_wobble_Li
    (hLiBound : ∀ s : ℂ, NontrivialZero s →
      max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  intro s hz
  exact (wobble_0_eq_zero_iff s).mp
    (riemann_invariance_42i_of_le_one_max_wobble_Li hLiBound s hz)

/-- Drop-in adapter matching the exact signature of
`FortyTwoI.Analytic.riemann_invariance_42i`, with `hLiBound` in place of `H_bridge`. -/
theorem riemann_invariance_42i_target_of_le_one_max_wobble_Li
    (hLiBound : ∀ s : ℂ, NontrivialZero s →
      max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1)
    (s : ℂ) (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 :=
  riemann_invariance_42i_re_half_of_le_one_max_wobble_Li hLiBound s
    ⟨hζ, hne, hpos, hlt⟩

/-- Ring 3 → Target bridge signature: connects the single unproved Li positivity
premise (`∀ n, 0 ≤ (liCoeffPair n).re`) to `hLiBound`, isolating the analytic
converse in `hLiConverse`. -/
theorem hLiBound_of_liCoeffPair_nonneg
    (liCoeffPair : ℕ → ℂ)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1)
    (hPos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s →
      max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1 :=
  hLiConverse hPos

/-- End-to-end conditional reduction from Ring 3 Li positivity to `Wobble_0 s = 0`
(no `sorry`; `hPos` is the sole unproved analytic premise at this bridge layer). -/
theorem riemann_invariance_42i_of_liCoeffPair_nonneg
    (liCoeffPair : ℕ → ℂ)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1)
    (hPos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  riemann_invariance_42i_of_le_one_max_wobble_Li
    (hLiBound_of_liCoeffPair_nonneg liCoeffPair hLiConverse hPos)

/-- **The analytic converse is already proved**: `li_criterion_iff_RhStatement` gives
`s.re = 1/2` for every `NontrivialZero s` from Li positivity, so both paired Li
moduli equal 1 and `hLiBound` follows without a new hypothesis. -/
theorem hLiConverse_of_li_criterion :
    (∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) →
    ∀ s : ℂ, NontrivialZero s →
      max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1 := by
  intro hPos s hz
  have hre : s.re = 1 / 2 :=
    (FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement).mp hPos s hz
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    unfold NontrivialZero at hz
    norm_num at hz
  have hs1 : s ≠ 1 := hz.2.1
  have hLi_s : Wobble_Li s = 1 := (wobble_Li_eq_one_iff hs0).mpr hre
  have hLi_1s : Wobble_Li (1 - s) = 1 := by
    apply (wobble_Li_eq_one_iff (sub_ne_zero.mpr hs1.symm)).mpr
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [hLi_s, hLi_1s]
  norm_num

/-- Single-premise reduction: with the proved analytic converse supplied, Li positivity
alone gives `Wobble_0 s = 0` for every `NontrivialZero s`. The positivity premise is
open (equivalent to RH), so the target remains `(unproved)`. -/
theorem riemann_invariance_42i_of_liCoeffPair_nonneg_only
    (hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  riemann_invariance_42i_of_le_one_max_wobble_Li
    (hLiConverse_of_li_criterion hPos)

/-- Contrapositive of the Ring 3 Li wall: if there exists an off-line `NontrivialZero`
(`Wobble_0 s ≠ 0`), then at least one Li pair coefficient has strictly negative
real part. -/
theorem exists_liCoeffPair_re_neg_of_nontrivialZero_offline
    (liCoeffPair : ℕ → ℂ)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1)
    {s : ℂ} (hz : NontrivialZero s) (hstrip : 0 < s.re ∧ s.re < 1)
    (hoff : Wobble_0 s ≠ 0) :
    ∃ n : ℕ, (liCoeffPair n).re < 0 := by
  by_contra hnone
  push Not at hnone
  have hle : max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1 :=
    hLiConverse hnone s hz
  have hgt : 1 < max (Wobble_Li s) (Wobble_Li (1 - s)) :=
    one_lt_max_wobble_Li_of_nontrivialZero_offline hz hstrip hoff
  linarith

/-- Strip-free specialization using `hz.2.2` and the proved analytic converse:
any off-line `NontrivialZero` forces some `liCoeffPair` real part to be negative. -/
theorem exists_liCoeffPair_re_neg_of_nontrivialZero_offline_strip
    {s : ℂ} (hz : NontrivialZero s) (hoff : Wobble_0 s ≠ 0) :
    ∃ n : ℕ, (FortyTwoI.WobbleBridge.liCoeffPair n).re < 0 :=
  exists_liCoeffPair_re_neg_of_nontrivialZero_offline
    FortyTwoI.WobbleBridge.liCoeffPair hLiConverse_of_li_criterion
    hz ⟨hz.2.2.1, hz.2.2.2⟩ hoff

/-- Direct contrapositive variant of the Ring 3 Li wall: taking `s.re ≠ 1/2`
directly bypasses `Wobble_0` and calls `one_lt_max_wobble_Li_of_strip_ne_half`. -/
theorem exists_liCoeffPair_re_neg_of_nontrivialZero_re_ne_half
    (liCoeffPair : ℕ → ℂ)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1)
    {s : ℂ} (hz : NontrivialZero s) (hstrip : 0 < s.re ∧ s.re < 1)
    (hre : s.re ≠ 1 / 2) :
    ∃ n : ℕ, (liCoeffPair n).re < 0 := by
  by_contra hnone
  push Not at hnone
  have hle : max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1 :=
    hLiConverse hnone s hz
  have hgt : 1 < max (Wobble_Li s) (Wobble_Li (1 - s)) :=
    one_lt_max_wobble_Li_of_strip_ne_half hstrip hre
  linarith

/-- Strip-free direct variant: `NontrivialZero`'s own strip `hz.2.2` plus the proved
analytic converse discharge everything except `s.re ≠ 1/2`. -/
theorem exists_liCoeffPair_re_neg_of_nontrivialZero_re_ne_half_strip
    {s : ℂ} (hz : NontrivialZero s) (hre : s.re ≠ 1 / 2) :
    ∃ n : ℕ, (FortyTwoI.WobbleBridge.liCoeffPair n).re < 0 :=
  exists_liCoeffPair_re_neg_of_nontrivialZero_re_ne_half
    FortyTwoI.WobbleBridge.liCoeffPair hLiConverse_of_li_criterion
    hz ⟨hz.2.2.1, hz.2.2.2⟩ hre

/-- Full equivalence between the critical-line statement (`s.re = 1/2`) and Li pair
positivity (`∀ n, 0 ≤ (liCoeffPair n).re`). Zero `sorry`: both analytic directions are
passed as explicit hypotheses. -/
theorem riemann_invariance_42i_iff_liCoeffPair_nonneg
    (liCoeffPair : ℕ → ℂ)
    (hLiForward :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, 0 ≤ (liCoeffPair n).re)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) := by
  constructor
  · exact hLiForward
  · intro hPos s hz
    exact (wobble_0_eq_zero_iff s).mp
      (riemann_invariance_42i_of_liCoeffPair_nonneg liCoeffPair hLiConverse hPos s hz)

/-- Optional corollary in `Wobble_0` form, matching the Ring 0/1 target directly. -/
theorem wobble_0_eq_zero_iff_liCoeffPair_nonneg
    (liCoeffPair : ℕ → ℂ)
    (hLiForward :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, 0 ≤ (liCoeffPair n).re)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) := by
  constructor
  · intro hW
    exact hLiForward (fun s hz => (wobble_0_eq_zero_iff s).mp (hW s hz))
  · exact riemann_invariance_42i_of_liCoeffPair_nonneg liCoeffPair hLiConverse

/-- **Both analytic directions are already proved** in `FortyTwoI.Analytic.LiTail`
(`li_criterion_iff_RhStatement`) and in `hLiConverse_of_li_criterion` above, so the
full equivalence holds unconditionally in this bridge form (neither side asserted). -/
theorem riemann_invariance_42i_iff_liCoeffPair_nonneg_proved :
    (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) ↔
    (∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :=
  (FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement).symm

/-- The same equivalence in Ring 0/1 `Wobble_0` form. -/
theorem wobble_0_eq_zero_iff_liCoeffPair_nonneg_proved :
    (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
    (∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) := by
  constructor
  · intro hW
    exact (riemann_invariance_42i_iff_liCoeffPair_nonneg_proved).mp
      (fun s hz => (wobble_0_eq_zero_iff s).mp (hW s hz))
  · intro hPos s hz
    exact (wobble_0_eq_zero_iff s).mpr
      ((riemann_invariance_42i_iff_liCoeffPair_nonneg_proved).mpr hPos s hz)

/-- Single-zero term non-negativity on the critical line: if `s.re = 1/2`, then
`Re(1 - (1 - 1/s)^n) ≥ 0` for every `n : ℕ`. -/
lemma li_term_re_nonneg_of_re_eq_half {s : ℂ} (hre : s.re = 1 / 2) (n : ℕ) :
    0 ≤ (1 - (1 - 1 / s) ^ n).re := by
  have hs : s ≠ 0 := by
    intro h
    subst h
    norm_num at hre
  have hnorm : ‖(1 : ℂ) - 1 / s‖ = 1 :=
    (wobble_Li_eq_one_iff hs).mpr hre
  have hpow : ‖((1 : ℂ) - 1 / s) ^ n‖ = 1 := by
    rw [norm_pow, hnorm, one_pow]
  have hle : (((1 : ℂ) - 1 / s) ^ n).re ≤ ‖((1 : ℂ) - 1 / s) ^ n‖ :=
    Complex.re_le_norm (((1 : ℂ) - 1 / s) ^ n)
  rw [hpow] at hle
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- On the critical line `s.re = 1 / 2`, reflection `1 - s` equals complex
conjugation `star s`. -/
lemma one_sub_eq_star_of_re_eq_half {s : ℂ} (hre : s.re = 1 / 2) :
    1 - s = star s := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.star_def, Complex.conj_im]
    ring

/-- Because `1 - s = star s` on the critical line, the paired Li term sum has real
part equal to twice the single-zero term. -/
lemma li_pair_term_re_eq_two_mul_of_re_eq_half {s : ℂ} (hre : s.re = 1 / 2) (n : ℕ) :
    ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re =
      2 * (1 - (1 - 1 / s) ^ n).re := by
  rw [one_sub_eq_star_of_re_eq_half hre]
  have hconj :
      (1 - (1 - 1 / star s) ^ n) = star (1 - (1 - 1 / s) ^ n) := by
    simp
  rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- Paired-zero Li term non-negativity on the critical line: follows in two lines
from the conjugate-doubling identity (both terms share real part `1 - cos(n θ) ≥ 0`). -/
lemma li_pair_term_re_nonneg_of_re_eq_half {s : ℂ} (hre : s.re = 1 / 2) (n : ℕ) :
    0 ≤ ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re := by
  rw [li_pair_term_re_eq_two_mul_of_re_eq_half hre n]
  linarith [li_term_re_nonneg_of_re_eq_half hre n]

/-- Finite-sum version: for any finite set `S` of points on the critical line
`s.re = 1 / 2`, the sum of their paired Li contributions has non-negative real part
for every `n : ℕ`. -/
lemma li_pair_sum_re_nonneg_of_re_eq_half
    (S : Finset ℂ) (hS : ∀ s ∈ S, s.re = 1 / 2) (n : ℕ) :
    0 ≤ (∑ s ∈ S, ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n))).re := by
  rw [Complex.re_sum]
  exact Finset.sum_nonneg (fun s hs => li_pair_term_re_nonneg_of_re_eq_half (hS s hs) n)

/-- Infinite-sum version: for any index family `f` on the critical line whose paired
Li series is summable, the real part of the `tsum` is non-negative for every `n`. -/
lemma li_pair_tsum_re_nonneg_of_re_eq_half
    {α : Type*} (f : α → ℂ) (hf : ∀ a, (f a).re = 1 / 2) (n : ℕ)
    (hsum : Summable (fun a =>
      ((1 - (1 - 1 / f a) ^ n) + (1 - (1 - 1 / (1 - f a)) ^ n)))) :
    0 ≤ (∑' a, ((1 - (1 - 1 / f a) ^ n) + (1 - (1 - 1 / (1 - f a)) ^ n))).re := by
  rw [Complex.re_tsum hsum]
  exact tsum_nonneg (fun a => li_pair_term_re_nonneg_of_re_eq_half (hf a) n)

/-- Specialization to the subtype `{s : ℂ // NontrivialZero s}`: if every
nontrivial zero lies on `Re(s) = 1 / 2` and the paired Li series is summable, the
infinite sum has non-negative real part for every `n : ℕ`. -/
lemma li_pair_tsum_re_nonneg_of_rh
    (hRH : ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) (n : ℕ)
    (hsum : Summable (fun s : {s : ℂ // NontrivialZero s} =>
      (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n))) :
    0 ≤ (∑' s : {s : ℂ // NontrivialZero s},
      ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n))).re :=
  li_pair_tsum_re_nonneg_of_re_eq_half
    Subtype.val
    (fun s => hRH s.val s.property)
    n
    hsum

/-- Ring 2 → Ring 3 interface stub (`ForcingProfile`). Isolates the open prime-side
forcing condition (`primeBound`) and its implication into Li pair positivity
(`forces_li_nonneg`) with zero `sorry`. Distinct from
`FortyTwoI.RingBoundary.ForcingProfile`, which packages the explicit prime-step list. -/
structure ForcingProfile (liCoeffPair : ℕ → ℂ) where
  /-- Ring 2 prime-side predicate (e.g., `(x, 2x]` oscillation control,
      explicit-formula energy bound, or descending prime-chain inequality). -/
  primeBound : Prop
  /-- The unproved analytic bridge: Ring 2's prime-side bound forces
      non-negativity of every Li pair coefficient. -/
  forces_li_nonneg : primeBound → ∀ n : ℕ, 0 ≤ (liCoeffPair n).re

/-- Extract Ring 3's `hPos` premise once a `ForcingProfile` is instantiated
    and its Ring 2 `primeBound` is supplied. -/
theorem liCoeffPair_nonneg_of_forcingProfile
    {liCoeffPair : ℕ → ℂ} (fp : ForcingProfile liCoeffPair) (hPrime : fp.primeBound) :
    ∀ n : ℕ, 0 ≤ (liCoeffPair n).re :=
  fp.forces_li_nonneg hPrime

/-- End-to-end conditional closure from a Ring 2 `ForcingProfile`
    directly to `Wobble_0 s = 0` for all nontrivial zeros. -/
theorem riemann_invariance_42i_of_forcingProfile
    {liCoeffPair : ℕ → ℂ}
    (fp : ForcingProfile liCoeffPair)
    (hPrime : fp.primeBound)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  riemann_invariance_42i_of_liCoeffPair_nonneg
    liCoeffPair
    hLiConverse
    (liCoeffPair_nonneg_of_forcingProfile fp hPrime)

/-- Optional adapter matching the direct `s.re = 1 / 2` statement. -/
theorem riemann_invariance_42i_re_half_of_forcingProfile
    {liCoeffPair : ℕ → ℂ}
    (fp : ForcingProfile liCoeffPair)
    (hPrime : fp.primeBound)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  intro s hz
  exact (wobble_0_eq_zero_iff s).mp
    (riemann_invariance_42i_of_forcingProfile fp hPrime hLiConverse s hz)

/-- With the proved analytic converse `hLiConverse_of_li_criterion`, only the
`ForcingProfile` instance and its `primeBound` proof remain open. -/
theorem riemann_invariance_42i_of_forcingProfile_only
    (fp : ForcingProfile FortyTwoI.WobbleBridge.liCoeffPair)
    (hPrime : fp.primeBound) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  riemann_invariance_42i_of_liCoeffPair_nonneg_only
    (liCoeffPair_nonneg_of_forcingProfile fp hPrime)

/-- Wires `li_pair_tsum_re_nonneg_of_rh` directly into `hLiForward` inside
`riemann_invariance_42i_iff_liCoeffPair_nonneg`. Remaining requirements: the `tsum`
identification `hDef`, summability under RH `hSum`, and the Ring 3 converse. -/
lemma riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :=
  riemann_invariance_42i_iff_liCoeffPair_nonneg
    liCoeffPair
    (fun hRH n => by
      rw [hDef n]
      exact li_pair_tsum_re_nonneg_of_rh hRH n (hSum hRH n))
    hLiConverse

/-- `Wobble_0` corollary matching `riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum`. -/
lemma wobble_0_eq_zero_iff_liCoeffPair_nonneg_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :=
  wobble_0_eq_zero_iff_liCoeffPair_nonneg
    liCoeffPair
    (fun hRH n => by
      rw [hDef n]
      exact li_pair_tsum_re_nonneg_of_rh hRH n (hSum hRH n))
    hLiConverse

/-- Concrete Ring 2 `(x, 2x]` prime oscillation bound (von Koch envelope): for all
`x ≥ 2`, the dyadic Chebyshev remainder `|(ψ (2x) - ψ x) - x|` is bounded by
`C * √x * (log x)²`. -/
def DyadicPsiOscillation (ψ : ℝ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(ψ (2 * x) - ψ x) - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- Instantiation of `ForcingProfile` with the concrete `(x, 2x]` dyadic oscillation
predicate as `primeBound`. Zero `sorry`: the hard analytic arrow from
`DyadicPsiOscillation ψ C` to Li pair positivity is passed explicitly as `hBridge`. -/
def vonKochForcingProfile
    (liCoeffPair : ℕ → ℂ)
    (ψ : ℝ → ℝ) (C : ℝ)
    (hBridge : DyadicPsiOscillation ψ C → ∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :
    ForcingProfile liCoeffPair where
  primeBound := DyadicPsiOscillation ψ C
  forces_li_nonneg := hBridge

/-- End-to-end conditional closure from the concrete `(x, 2x]` oscillation bound
directly to `Wobble_0 s = 0` for all nontrivial zeros. -/
theorem riemann_invariance_42i_of_dyadic_psi_oscillation
    (liCoeffPair : ℕ → ℂ)
    (ψ : ℝ → ℝ) (C : ℝ)
    (hOsc : DyadicPsiOscillation ψ C)
    (hBridge : DyadicPsiOscillation ψ C → ∀ n : ℕ, 0 ≤ (liCoeffPair n).re)
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  riemann_invariance_42i_of_forcingProfile
    (vonKochForcingProfile liCoeffPair ψ C hBridge)
    hOsc
    hLiConverse

/-- Derives the dyadic `(x, 2x]` oscillation bound `DyadicPsiOscillation ψ C` from a
standard pointwise von Koch bound `|ψ x - x| ≤ K * √x * (log x)²` for all `x ≥ 2`,
with explicit constant `C = (4 * √2 + 1) * K`. -/
lemma dyadicPsiOscillation_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2) :
    DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) := by
  refine ⟨by positivity, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have h2x : 2 ≤ 2 * x := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hlogx_nonneg : 0 ≤ Real.log x :=
    Real.log_nonneg (by linarith)
  have hlog2x_nonneg : 0 ≤ Real.log (2 * x) :=
    Real.log_nonneg (by linarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hlog2x_sq : (Real.log (2 * x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    nlinarith
  have hsqrt_mul : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have htri :
      |(ψ (2 * x) - ψ x) - x| ≤ |ψ (2 * x) - 2 * x| + |ψ x - x| := by
    have heq : (ψ (2 * x) - ψ x) - x = (ψ (2 * x) - 2 * x) - (ψ x - x) := by ring
    rw [heq]
    exact abs_sub _ _
  have h1 : |ψ (2 * x) - 2 * x| ≤ K * (Real.sqrt 2 * Real.sqrt x) * (4 * (Real.log x) ^ 2) := by
    calc |ψ (2 * x) - 2 * x|
        ≤ K * Real.sqrt (2 * x) * (Real.log (2 * x)) ^ 2 := hvk (2 * x) h2x
      _ = K * (Real.sqrt 2 * Real.sqrt x) * (Real.log (2 * x)) ^ 2 := by rw [hsqrt_mul]
      _ ≤ K * (Real.sqrt 2 * Real.sqrt x) * (4 * (Real.log x) ^ 2) := by
          gcongr
  have h2 : |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2 := hvk x hx
  linarith

/-- Unconditional-downstream rewrite of `riemann_invariance_42i_of_vonKoch`: routes
`hvk` → `DyadicPsiOscillation` → `ForcingProfile` → Li positivity, then closes
`Wobble_0 s = 0` directly via `li_criterion_iff_RhStatement` with no `hLiConverse`. -/
lemma riemann_invariance_42i_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 := by
  have hOsc := dyadicPsiOscillation_of_vonKoch ψ K hK hvk
  have hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re :=
    liCoeffPair_nonneg_of_forcingProfile
      (vonKochForcingProfile FortyTwoI.WobbleBridge.liCoeffPair ψ ((4 * Real.sqrt 2 + 1) * K) hBridge)
      hOsc
  have hRH : FortyTwoI.Partition.RhStatement :=
    FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement.mp hPos
  intro s hz
  exact (wobble_0_eq_zero_iff s).mpr (hRH s hz)

/-- Minimal `hvk` → `RhStatement` bridge using `li_criterion_iff_RhStatement` directly. -/
lemma rhStatement_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    FortyTwoI.Partition.RhStatement :=
  FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement.mp
    (hBridge (dyadicPsiOscillation_of_vonKoch ψ K hK hvk))

/-- One-line `Wobble_0` corollary delegating directly to `rhStatement_of_vonKoch`. -/
lemma wobble_0_eq_zero_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0 :=
  fun s hz => (wobble_0_eq_zero_iff s).mpr (rhStatement_of_vonKoch ψ K hK hvk hBridge s hz)

/-- `Wobble_Li = 1` corollary matching `riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum`.
Bridges `Wobble_Li s = 1` to `s.re = 1 / 2` via `wobble_Li_eq_one_iff`, discharging
`s ≠ 0` from `NontrivialZero`'s strip (`hz.2.2.1` in `FortyTwoI.Analytic`). -/
lemma wobble_Li_eq_one_iff_liCoeffPair_nonneg_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) := by
  have hEquiv :
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) ↔
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) := by
    constructor <;> intro h s hz
    · have hs : s ≠ 0 := by
        intro h0
        have hpos := hz.2.2.1
        simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mp (h s hz)
    · have hs : s ≠ 0 := by
        intro h0
        have hpos := hz.2.2.1
        simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mpr (h s hz)
  exact hEquiv.trans
    (riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum
      liCoeffPair hDef hSum hLiConverse)

/-- Compact 3-way equivalence linking Ring 0/1 (`Wobble_0 s = 0`), Ring 3 geometry
(`Wobble_Li s = 1`), and Li positivity (`∀ n, 0 ≤ (liCoeffPair n).re`). -/
theorem riemann_invariance_42i_three_way_iff_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    ((∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1)) ∧
    ((∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) ↔
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re)) ∧
    ((∀ n : ℕ, 0 ≤ (liCoeffPair n).re) ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0)) := by
  have h12 :
      (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) := by
    constructor <;> intro h s hz
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mpr ((wobble_0_eq_zero_iff s).mp (h s hz))
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_0_eq_zero_iff s).mpr ((wobble_Li_eq_one_iff hs).mp (h s hz))
  have h23 :=
    wobble_Li_eq_one_iff_liCoeffPair_nonneg_of_tsum liCoeffPair hDef hSum hLiConverse
  exact ⟨h12, h23, (h12.trans h23).symm⟩

/-- `H_pos_sign` and `H_cal` only served to establish `H_pos` → `H_bridge`. With
`li_criterion_iff_RhStatement` proved, Li positivity is already equivalent to
`RhStatement` directly (no `H_pos_sign` / `H_cal` needed on this route). -/
theorem rhStatement_of_li_pos
    (hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    FortyTwoI.Partition.RhStatement :=
  (FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement).mp hPos

/-- One-line route to `H_bridge` from Li positivity alone. -/
theorem h_bridge_of_li_pos
    (hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    FortyTwoI.Analytic.H_bridge :=
  (FortyTwoI.Partition.h_bridge_iff_rhStatement).mpr (rhStatement_of_li_pos hPos)

/-- The ledger target `riemann_invariance_42i` from a single Li positivity premise. -/
theorem riemann_invariance_42i_of_li_pos
    (hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re)
    (s : ℂ) (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 :=
  FortyTwoI.Analytic.riemann_invariance_42i (h_bridge_of_li_pos hPos) s hζ hne hpos hlt

/-- 3-way equivalence in `List.TFAE` form linking Ring 0/1 (`Wobble_0 s = 0`),
Ring 3 geometry (`Wobble_Li s = 1`), and Li positivity (`∀ n, 0 ≤ (liCoeffPair n).re`). -/
theorem riemann_invariance_42i_tfae_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (liCoeffPair n).re ] := by
  have h12 :
      (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) := by
    constructor <;> intro h s hz
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mpr ((wobble_0_eq_zero_iff s).mp (h s hz))
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_0_eq_zero_iff s).mpr ((wobble_Li_eq_one_iff hs).mp (h s hz))
  have h23 :=
    wobble_Li_eq_one_iff_liCoeffPair_nonneg_of_tsum liCoeffPair hDef hSum hLiConverse
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- 4-way equivalence in `List.TFAE` form linking:
    1. Ring 0/1: `Wobble_0 s = 0`
    2. Critical line: `s.re = 1 / 2`
    3. Ring 3 geometry: `Wobble_Li s = 1`
    4. Ring 3 analytic: `∀ n, 0 ≤ (liCoeffPair n).re` -/
theorem riemann_invariance_42i_tfae4_of_tsum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hSum :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) →
      ∀ n : ℕ, Summable (fun s : {s : ℂ // NontrivialZero s} =>
        (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (liCoeffPair n).re ] := by
  have h12 :
      (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) := by
    constructor <;> intro h s hz
    · exact (wobble_0_eq_zero_iff s).mp (h s hz)
    · exact (wobble_0_eq_zero_iff s).mpr (h s hz)
  have h23 :
      (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) := by
    constructor <;> intro h s hz
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mpr (h s hz)
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mp (h s hz)
  have h24 :=
    riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum liCoeffPair hDef hSum hLiConverse
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Choose one divisor-fiber index for each nontrivial zero. -/
noncomputable def zeroIndexOfNontrivialZero (s : {s : ℂ // NontrivialZero s}) :
    FortyTwoI.Analytic.LiTail.zeroIdx :=
  Classical.choose (FortyTwoI.Analytic.LiTail.exists_zeroIndex_eq_of_nontrivialZero s.property)

lemma zeroIndexOfNontrivialZero_val (s : {s : ℂ // NontrivialZero s}) :
    Complex.Hadamard.divisorZeroIndex₀_val (zeroIndexOfNontrivialZero s) = s.val :=
  Classical.choose_spec (FortyTwoI.Analytic.LiTail.exists_zeroIndex_eq_of_nontrivialZero s.property)

lemma zeroIndexOfNontrivialZero_injective : Function.Injective zeroIndexOfNontrivialZero := by
  intro a b h
  apply Subtype.ext
  rw [← zeroIndexOfNontrivialZero_val a, ← zeroIndexOfNontrivialZero_val b, h]

/-- **The `hSum` summability premise is proved unconditionally.** The paired Li series
over distinct nontrivial zeros is a subseries (via `zeroIndexOfNontrivialZero`) of the
already-proved `FortyTwoI.WobbleBridge.summable_liTerm_add_one_sub`; no RH needed. -/
lemma li_pair_tsum_summable (n : ℕ) :
    Summable (fun s : {s : ℂ // NontrivialZero s} =>
      (1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)) := by
  have hsum := FortyTwoI.WobbleBridge.summable_liTerm_add_one_sub n
  have hcomp : Summable (fun s : {s : ℂ // NontrivialZero s} =>
      FortyTwoI.WobbleBridge.liTerm
        (Complex.Hadamard.divisorZeroIndex₀_val (zeroIndexOfNontrivialZero s)) n +
      FortyTwoI.WobbleBridge.liTerm
        (1 - Complex.Hadamard.divisorZeroIndex₀_val (zeroIndexOfNontrivialZero s)) n) :=
    hsum.comp_injective zeroIndexOfNontrivialZero_injective
  simpa [FortyTwoI.WobbleBridge.liTerm, zeroIndexOfNontrivialZero_val] using hcomp

/-- `hSum`-free version of the `tsum`-wired critical-line ↔ Li positivity equivalence. -/
lemma riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum_no_sum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) ↔
    (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) :=
  riemann_invariance_42i_iff_liCoeffPair_nonneg_of_tsum
    liCoeffPair hDef (fun _ n => li_pair_tsum_summable n) hLiConverse

/-- `hSum`-free 4-way `List.TFAE`, using the proved `li_pair_tsum_summable`. -/
theorem riemann_invariance_42i_tfae4_of_tsum_no_sum
    (liCoeffPair : ℕ → ℂ)
    (hDef : ∀ n : ℕ,
      liCoeffPair n =
        ∑' s : {s : ℂ // NontrivialZero s},
          ((1 - (1 - 1 / s.val) ^ n) + (1 - (1 - 1 / (1 - s.val)) ^ n)))
    (hLiConverse :
      (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) →
      ∀ s : ℂ, NontrivialZero s →
        max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1) :
    List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (liCoeffPair n).re ] :=
  riemann_invariance_42i_tfae4_of_tsum
    liCoeffPair hDef (fun _ n => li_pair_tsum_summable n) hLiConverse

/-- Unconditional 4-way equivalence in `List.TFAE` form linking:
    1. Ring 0/1: `Wobble_0 s = 0`
    2. Critical line (`RhStatement`): `∀ s, NontrivialZero s → s.re = 1 / 2`
    3. Ring 3 geometry: `Wobble_Li s = 1`
    4. Ring 3 analytic: `∀ n, 0 ≤ (liCoeffPair n).re`
    No open hypotheses (no `hDef`, `hSum`, `hLiConverse`): relies directly on
    `li_criterion_iff_RhStatement`. Asserting neither side, so RH stays open. -/
theorem riemann_invariance_42i_tfae4 :
    List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] := by
  have h12 :
      (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔
      FortyTwoI.Partition.RhStatement := by
    constructor <;> intro h s hz
    · exact (wobble_0_eq_zero_iff s).mp (h s hz)
    · exact (wobble_0_eq_zero_iff s).mpr (h s hz)
  have h23 :
      FortyTwoI.Partition.RhStatement ↔
      (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) := by
    constructor <;> intro h s hz
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mpr (h s hz)
    · have hs : s ≠ 0 := by intro h0; have hpos := hz.2.2.1; simp [h0] at hpos
      exact (wobble_Li_eq_one_iff hs).mp (h s hz)
  have h24 :
      FortyTwoI.Partition.RhStatement ↔
      (∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :=
    FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement.symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- One-line `Wobble_Li s = 1` corollary composing the `RhStatement ↔ Wobble_Li = 1`
link of `riemann_invariance_42i_tfae4` directly with `rhStatement_of_vonKoch`.
(`List.TFAE.out` is 1-based, so `out 2 3` selects the 0-based entries 1 and 2.) -/
lemma wobble_Li_eq_one_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1 := by
  have htfae := riemann_invariance_42i_tfae4
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] at htfae
  exact (htfae.out 2 3).mp (rhStatement_of_vonKoch ψ K hK hvk hBridge)

/-- Direct `hvk` → `Wobble_Li s = 1` corollary bypassing `rhStatement_of_vonKoch`
via `riemann_invariance_42i_tfae4`'s `Wobble_Li = 1 ↔ Li positivity` link (1-based
`out 3 4`, `.mpr`; ascending `out i j` avoids the autoParam `rfl` limit for `i > j`). -/
lemma wobble_Li_eq_one_of_vonKoch_direct
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1 := by
  have htfae := riemann_invariance_42i_tfae4
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] at htfae
  exact (htfae.out 3 4).mpr
    (hBridge (dyadicPsiOscillation_of_vonKoch ψ K hK hvk))

/-- Bundled 42i closure record holding all four equivalent statements from
`riemann_invariance_42i_tfae4`: Ring 0/1 (`Wobble_0 s = 0`), Ring 3 geometry
(`Wobble_Li s = 1`), `RhStatement`, and Li positivity
(`∀ n, 0 ≤ (liCoeffPair n).re`). -/
structure FortyTwoIClosure where
  wobble_0_zero  : ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
  wobble_Li_one  : ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
  rh             : FortyTwoI.Partition.RhStatement
  li_nonneg      : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re

/-- Constructs `FortyTwoIClosure` from `hvk` and `hBridge` by feeding the single `hPos`
proof into the ascending `List.TFAE` links (`out 1 2`, `out 2 4`, `out 3 4`, `.mpr`);
`List.TFAE.out` rejects index 0 and its autoParam `rfl` only reduces ascending indices. -/
theorem fortyTwoIClosure_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    FortyTwoIClosure := by
  have htfae := riemann_invariance_42i_tfae4
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] at htfae
  let hPos : ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re :=
    hBridge (dyadicPsiOscillation_of_vonKoch ψ K hK hvk)
  exact
    { wobble_0_zero := (htfae.out 1 2).mpr ((htfae.out 2 4).mpr hPos)
    , wobble_Li_one := (htfae.out 3 4).mpr hPos
    , rh            := (htfae.out 2 4).mpr hPos
    , li_nonneg     := hPos }

/-- Maps any `FortyTwoIClosure` directly to `FortyTwoI.Analytic.H_bridge` via
`FortyTwoI.Partition.h_bridge_iff_zeros_on_line` (with `RhStatement` converted to
`RiemannZetaZerosOnLine` via the two mathlib equivalences). -/
theorem h_bridge_of_fortyTwoIClosure (c : FortyTwoIClosure) :
    FortyTwoI.Analytic.H_bridge :=
  FortyTwoI.Partition.h_bridge_iff_zeros_on_line.mpr
    ((FortyTwoI.Partition.rhStatement_iff_mathlib.trans
      FortyTwoI.Partition.zerosOnLine_iff_mathlib.symm).mp c.rh)

/-- Constructs `FortyTwoIClosure` directly from `FortyTwoI.Analytic.H_bridge` via
`h_bridge_iff_zeros_on_line.mp` (converted to `RhStatement`) and the ascending links
of `riemann_invariance_42i_tfae4`. -/
theorem fortyTwoIClosure_of_h_bridge (hB : FortyTwoI.Analytic.H_bridge) :
    FortyTwoIClosure := by
  have htfae := riemann_invariance_42i_tfae4
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] at htfae
  let hRH : FortyTwoI.Partition.RhStatement :=
    ((FortyTwoI.Partition.rhStatement_iff_mathlib.trans
      FortyTwoI.Partition.zerosOnLine_iff_mathlib.symm).symm).mp
      (FortyTwoI.Partition.h_bridge_iff_zeros_on_line.mp hB)
  exact
    { wobble_0_zero := (htfae.out 1 2).mpr hRH
    , wobble_Li_one := (htfae.out 2 3).mp hRH
    , rh            := hRH
    , li_nonneg     := (htfae.out 2 4).mp hRH }

/-- `Nonempty FortyTwoIClosure` is equivalent to `FortyTwoI.Analytic.H_bridge`,
packaging `h_bridge_of_fortyTwoIClosure` and `fortyTwoIClosure_of_h_bridge`. -/
theorem nonempty_fortyTwoIClosure_iff_h_bridge :
    Nonempty FortyTwoIClosure ↔ FortyTwoI.Analytic.H_bridge :=
  ⟨fun ⟨c⟩ => h_bridge_of_fortyTwoIClosure c,
   fun hB => ⟨fortyTwoIClosure_of_h_bridge hB⟩⟩

/-- One-line helper discharging `FortyTwoI.Analytic.H_bridge` from `hvk` and
`hBridge` by composing `h_bridge_of_fortyTwoIClosure` with
`fortyTwoIClosure_of_vonKoch`. -/
theorem h_bridge_of_vonKoch
    (ψ : ℝ → ℝ) (K : ℝ) (hK : 0 < K)
    (hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * Real.sqrt x * (Real.log x) ^ 2)
    (hBridge :
      DyadicPsiOscillation ψ ((4 * Real.sqrt 2 + 1) * K) →
      ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) :
    FortyTwoI.Analytic.H_bridge :=
  h_bridge_of_fortyTwoIClosure (fortyTwoIClosure_of_vonKoch ψ K hK hvk hBridge)

/-- Unconditional 6-way equivalence in `List.TFAE` form linking:
    1. Ring 0/1: `∀ s, NontrivialZero s → Wobble_0 s = 0`
    2. Critical line: `FortyTwoI.Partition.RhStatement`
    3. Ring 3 geometry: `∀ s, NontrivialZero s → Wobble_Li s = 1`
    4. Ring 3 analytic: `∀ n, 0 ≤ (liCoeffPair n).re`
    5. Closure record: `Nonempty FortyTwoIClosure`
    6. Ledger bridge: `FortyTwoI.Analytic.H_bridge`
    Indexing note: in this Mathlib both `tfae_have` and `List.TFAE.out` are 1-based. -/
theorem riemann_invariance_42i_tfae6 :
    List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] := by
  have htfae4 := riemann_invariance_42i_tfae4
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re ] at htfae4
  tfae_have 1 ↔ 2 := htfae4.out 1 2
  tfae_have 2 ↔ 3 := htfae4.out 2 3
  tfae_have 2 ↔ 4 := htfae4.out 2 4
  tfae_have 2 ↔ 6 := FortyTwoI.Partition.h_bridge_iff_rhStatement.symm
  tfae_have 5 ↔ 6 := nonempty_fortyTwoIClosure_iff_h_bridge
  tfae_finish

/-- `Wobble_0 s = 0` ↔ `Nonempty FortyTwoIClosure`. -/
theorem wobble_0_zero_iff_nonempty_fortyTwoIClosure :
    (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔ Nonempty FortyTwoIClosure := by
  have htfae6 := riemann_invariance_42i_tfae6
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] at htfae6
  exact htfae6.out 1 5

/-- `Wobble_0 s = 0` ↔ `H_bridge`. -/
theorem wobble_0_zero_iff_h_bridge :
    (∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0) ↔ FortyTwoI.Analytic.H_bridge := by
  have htfae6 := riemann_invariance_42i_tfae6
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] at htfae6
  exact htfae6.out 1 6

/-- `Wobble_Li s = 1` ↔ `H_bridge`. -/
theorem wobble_Li_one_iff_h_bridge :
    (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) ↔ FortyTwoI.Analytic.H_bridge := by
  have htfae6 := riemann_invariance_42i_tfae6
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] at htfae6
  exact htfae6.out 3 6

/-- Li positivity ↔ `Nonempty FortyTwoIClosure`. -/
theorem li_nonneg_iff_nonempty_fortyTwoIClosure :
    (∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re) ↔
      Nonempty FortyTwoIClosure := by
  have htfae6 := riemann_invariance_42i_tfae6
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] at htfae6
  exact htfae6.out 4 5

/-- Direct implication: `H_bridge` → `Wobble_Li s = 1` (ascending `out 3 6`, `.mpr`). -/
theorem wobble_Li_one_of_h_bridge :
    FortyTwoI.Analytic.H_bridge → (∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1) := by
  have htfae6 := riemann_invariance_42i_tfae6
  change List.TFAE
      [ ∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0
      , FortyTwoI.Partition.RhStatement
      , ∀ s : ℂ, NontrivialZero s → Wobble_Li s = 1
      , ∀ n : ℕ, 0 ≤ (FortyTwoI.WobbleBridge.liCoeffPair n).re
      , Nonempty FortyTwoIClosure
      , FortyTwoI.Analytic.H_bridge ] at htfae6
  exact (htfae6.out 3 6).mpr

end FortyTwoI
