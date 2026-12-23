import FortyTwoI.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Complex.PhragmenLindelof.Polynomial
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import FortyTwoI.WobbleChain
import FortyTwoI.WobbleWavePipeline

/-!
# Wobble bridge: tumble, Klein tumble and the amplitude signature

The inversion `tumble s = 1 - s` and the Klein tumble
`kleinTumble s = 1 - conj s` track a point's movement across the critical
strip. This file records:

- the tumble and Klein tumble are involutions that preserve the wobble;
- a point is Klein-tumble-fixed exactly when its wobble is zero, and the
  transverse wave is flat exactly then;
- the inversion flips the phase signature (`referenceWave` conjugates) and
  leaves the amplitude signature (`wobbleWave`) alone;
- the amplitude of a zero term is `x^Re(s)`, which over-amplifies past `√x`
  exactly when the wobble is positive;
- `H_bridge` and `H_pos` are the same statement: the bridge exists exactly
  with zero wobble.

No `sorry`, no custom `axiom`.
-/

namespace FortyTwoI.ConjugateWaveClosure

/-! ## Tumble and Klein tumble -/

/-- The seam involution `s ↦ 1 - s` ("tumble"). -/
def tumble (s : ℂ) : ℂ := 1 - s

/-- The Klein tumble: tumble after conjugation, `s ↦ 1 - conj s`. This is the
    second coordinate of the horizontal mirror pair. -/
def kleinTumble (s : ℂ) : ℂ := tumble (starRingEnd ℂ s)

theorem kleinTumble_eq (s : ℂ) : kleinTumble s = 1 - starRingEnd ℂ s := by
  simp [kleinTumble, tumble]

theorem tumble_involutive (s : ℂ) : tumble (tumble s) = s := by
  unfold tumble
  ring

/-- The quarter turn about the seam `1/2`: a 90° rotation. The tumble is a half
    turn about the same point, so this is its square root. -/
noncomputable def quarterTumble (s : ℂ) : ℂ := 1 / 2 + Complex.I * (s - 1 / 2)

/-- Rotating a tumble by 90° twice is tumbling: the quarter turn squares to the
    half turn. -/
theorem quarterTumble_sq (s : ℂ) : quarterTumble (quarterTumble s) = tumble s := by
  unfold quarterTumble
  calc 1 / 2 + Complex.I * (1 / 2 + Complex.I * (s - 1 / 2) - 1 / 2)
      = 1 / 2 + Complex.I * (Complex.I * (s - 1 / 2)) := by ring
    _ = 1 / 2 + (Complex.I * Complex.I) * (s - 1 / 2) := by ring
    _ = 1 - s := by rw [Complex.I_mul_I]; ring

/-- Four quarter turns are the identity. -/
theorem quarterTumble_pow_four (s : ℂ) :
    quarterTumble (quarterTumble (quarterTumble (quarterTumble s))) = s := by
  rw [quarterTumble_sq, quarterTumble_sq, tumble_involutive]

/-- The quarter turn fixes exactly the seam. -/
theorem quarterTumble_fixed (s : ℂ) : quarterTumble s = s ↔ s = 1 / 2 := by
  constructor
  · intro h
    have h' : (s - 1 / 2) * Complex.I = s - 1 / 2 := by
      unfold quarterTumble at h
      linear_combination h
    have hd : s - 1 / 2 = 0 := by
      by_contra hd
      have h2 : Complex.I = 1 := by
        have h3 : (s - 1/2) * Complex.I = (s - 1/2) * 1 := by rw [mul_one]; exact h'
        exact (mul_right_inj' hd).mp h3
      have him := congrArg Complex.im h2
      simp at him
    linear_combination hd
  · rintro rfl
    unfold quarterTumble
    ring

/-- The rotated tumble does not preserve the wobble: it reads the height, not
    the departure. -/
theorem quarterTumble_wobble (s : ℂ) : Wobble (quarterTumble s) = |s.im| := by
  unfold quarterTumble Wobble
  simp

/-- So a 90°-rotated tumble is not a mirror of the reference line: a point can
    move off it. -/
theorem quarterTumble_not_wobble_preserving :
    ∃ s : ℂ, Wobble (quarterTumble s) ≠ Wobble s := by
  refine ⟨3 / 4, ?_⟩
  rw [quarterTumble_wobble]
  norm_num [Wobble]

theorem kleinTumble_involutive (s : ℂ) : kleinTumble (kleinTumble s) = s := by
  unfold kleinTumble tumble
  simp

/-- The tumble preserves the wobble (`s ↦ 1 - s`). -/
theorem wobble_tumble (s : ℂ) : Wobble (tumble s) = Wobble s := by
  unfold tumble Wobble
  rw [show (1 - s).re = 1 - s.re by simp]
  rw [show 1 - s.re - 1 / 2 = -(s.re - 1 / 2) by ring, abs_neg]

/-- The Klein tumble preserves the wobble. -/
theorem wobble_kleinTumble (s : ℂ) : Wobble (kleinTumble s) = Wobble s := by
  unfold kleinTumble
  rw [wobble_tumble]
  unfold Wobble
  simp

/-- A point is fixed by the Klein tumble exactly when its wobble is zero:
    the mirror pair collapses only on the reference line. -/
theorem kleinTumble_fixes_iff (s : ℂ) : kleinTumble s = s ↔ Wobble s = 0 := by
  rw [kleinTumble_eq]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    unfold Wobble
    rw [abs_eq_zero]
    linarith
  · intro h
    unfold Wobble at h
    have hre : s.re = 1 / 2 := by
      have := abs_eq_zero.mp h
      linarith
    apply Complex.ext
    · simp [hre]
      norm_num
    · simp

/-- The tumble is not the identity at zero: it sends `0` to `1`. So a
    calculation that leaves `0` is detected, not fixed. -/
theorem tumble_zero : tumble 0 = 1 := by
  simp [tumble]

/-- On the integers the tumble is `n ↔ 1 - n`. -/
theorem tumble_int (n : ℤ) : tumble (n : ℂ) = ((1 - n : ℤ) : ℂ) := by
  unfold tumble
  push_cast
  ring

/-- So `2` lands on `-1`... -/
theorem tumble_two : tumble (2 : ℂ) = -1 := by
  have h := tumble_int 2
  norm_num at h
  exact h

/-- ...`-1` lands back on `2`... -/
theorem tumble_neg_one : tumble (-1 : ℂ) = 2 := by
  have h := tumble_int (-1)
  norm_num at h
  exact h

/-- ...and `1` lands on `0`, the partner of `tumble_zero`. -/
theorem tumble_one : tumble (1 : ℂ) = 0 := by
  have h := tumble_int 1
  norm_num at h
  exact h

/-- The mirror after Euler's half-turn `z ↦ -z` is a translation: the two
    half-turns do not commute. -/
theorem tumble_of_neg (s : ℂ) : tumble (-s) = s + 1 := by
  unfold tumble
  ring

/-- The Euler half-turn after the mirror is the opposite translation. -/
theorem neg_tumble (s : ℂ) : -tumble s = s - 1 := by
  unfold tumble
  ring

/-- The two orders differ by exactly the period `2`: the pair `{s-1, s+1}` is
    one orbit of the group the two half-turns generate. -/
theorem tumble_of_neg_sub_neg_tumble (s : ℂ) : tumble (-s) - (-tumble s) = 2 := by
  rw [tumble_of_neg, neg_tumble]
  ring

/-- Positive integers have distinct addresses: the mirror pairs `n` with
    `1 - n`, and those two cannot both be positive. -/
theorem wobble_nat_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Wobble (m : ℂ) = Wobble (n : ℂ)) : m = n := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Wobble at h
  simp only [Complex.natCast_re] at h
  rw [abs_eq_abs] at h
  rcases h with h | h
  · have h' : (m : ℝ) = n := by linarith
    exact_mod_cast h'
  · exfalso
    linarith

/-- But the address is not arithmetic: it does not preserve multiplication.
    So it injects the bases without deciding their equations. -/
theorem wobble_not_multiplicative :
    Wobble (4 : ℂ) ≠ Wobble (2 : ℂ) * Wobble (2 : ℂ) := by
  norm_num [Wobble]

/-- The quarter turn about `1/2` commutes with the tumble (it is its square root
    in the rotation group about `1/2`), so `Q H Q⁻¹ = H`: the combination adds
    nothing. -/
theorem quarterTumble_tumble (s : ℂ) :
    quarterTumble (tumble s) = tumble (quarterTumble s) := by
  unfold quarterTumble tumble
  ring

/-- The tumble fixes exactly the reference point `1/2` (the seam). -/
theorem tumble_fixes_iff (s : ℂ) : tumble s = s ↔ s = 1 / 2 := by
  constructor
  · intro h
    have hre : s.re = 1 / 2 := by
      have := congrArg Complex.re h
      simp [tumble] at this
      linarith
    have him : s.im = 0 := by
      have := congrArg Complex.im h
      simp [tumble] at this
      linarith
    apply Complex.ext <;> simp [hre, him]
  · rintro rfl
    norm_num [tumble]

/-- The reference point is the midpoint of every tumble pair, so `1/2` falls
    out of the involution rather than being chosen: `1/2 = (s + tumble s) / 2`. -/
theorem tumble_midpoint (s : ℂ) : (s + tumble s) / 2 = 1 / 2 := by
  unfold tumble
  ring

/-- The reference line is the perpendicular bisector of the null point `0` and
    its tumble partner `1`: `1/2` is derived from the frame, not chosen. -/
theorem dist_zero_eq_dist_one (s : ℂ) : dist s 0 = dist s 1 ↔ s.re = 1/2 := by
  rw [dist_eq_norm, dist_eq_norm, sub_zero]
  constructor
  · intro h
    have h2 : ‖s‖ ^ 2 = ‖s - 1‖ ^ 2 := by rw [h]
    rw [Complex.sq_norm, Complex.sq_norm] at h2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at h2
    nlinarith
  · intro h
    have h2 : ‖s‖ ^ 2 = ‖s - 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero]
      nlinarith
    have h0 : (0:ℝ) ≤ ‖s‖ := norm_nonneg _
    have h1 : (0:ℝ) ≤ ‖s - 1‖ := norm_nonneg _
    nlinarith

/-- The tumble fixes a unique point, while the Klein tumble fixes a whole line:
    the two mirrors are not the same kind of object. -/
theorem tumble_fixed_unique : {s : ℂ | tumble s = s} = {(1 / 2 : ℂ)} := by
  ext s
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact tumble_fixes_iff s

/-- Tumbling twice is nothing: no error accumulates, however many times you do it. -/
theorem tumble_comp_self : tumble ∘ tumble = id := by
  funext s
  exact tumble_involutive s

/-- The reference line is invariant under the tumble: it stays behind you.
    Unlike a rotation, which drifts. -/
theorem tumble_image_null_set :
    tumble '' {s : ℂ | Wobble s = 0} = {s : ℂ | Wobble s = 0} := by
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [wobble_tumble]
    exact hs
  · intro ht
    exact ⟨tumble t, by rw [wobble_tumble]; exact ht, tumble_involutive t⟩

/-- The backward pass is exact: tumbling an image twice returns the set. No
    stabilization is needed for the round trip. -/
theorem tumble_image_image (S : Set ℂ) : tumble '' (tumble '' S) = S := by
  ext t
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    rwa [tumble_involutive]
  · intro ht
    exact ⟨tumble t, ⟨t, ht, rfl⟩, tumble_involutive t⟩

/-- The zero set is a fixed point of both passes: cross-referencing it with its
    tumble gives itself back. -/
theorem nontrivialZero_image :
    tumble '' {s : ℂ | FortyTwoI.Analytic.NontrivialZero s} =
      {s : ℂ | FortyTwoI.Analytic.NontrivialZero s} := by
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact FortyTwoI.Analytic.h_zero_symmetry s hs
  · intro ht
    exact ⟨tumble t, FortyTwoI.Analytic.h_zero_symmetry t ht, tumble_involutive t⟩

/-! ## Inversion wave signatures -/

/-- The inversion conjugates the reference carrier: the phase signature flips. -/
theorem referenceWave_tumble (s : ℂ) (u : ℝ) :
    referenceWave (tumble s) u = starRingEnd ℂ (referenceWave s u) := by
  unfold referenceWave tumble
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext
  · simp
  · simp

/-- The inversion leaves the wobble wave unchanged: the amplitude signature is blind to it. -/
theorem wobbleWave_tumble (s : ℂ) (u : ℝ) :
    wobbleWave (tumble s) u = wobbleWave s u := by
  unfold wobbleWave
  rw [wobble_tumble]

theorem wobbleWave_kleinTumble (s : ℂ) (u : ℝ) :
    wobbleWave (kleinTumble s) u = wobbleWave s u := by
  unfold wobbleWave
  rw [wobble_kleinTumble]

theorem mirrorWobbleEnvelope_kleinTumble (s : ℂ) (u : ℝ) :
    mirrorWobbleEnvelope (kleinTumble s) u = mirrorWobbleEnvelope s u := by
  unfold mirrorWobbleEnvelope
  rw [wobble_kleinTumble]

/-- The transverse wave is flat exactly when the Klein tumble fixes the point. -/
theorem wobbleWave_eq_one_iff_kleinTumble_fixes (s : ℂ) {u : ℝ} (hu : 0 < u) :
    wobbleWave s u = 1 ↔ kleinTumble s = s := by
  rw [wobbleWave_eq_one_iff s hu, zero_normalized_wobble_iff, ← kleinTumble_fixes_iff]

/-- Unscaling the wobble by the margin changes nothing about the fold: the
    normalized address has exactly the same fibers as the raw one. -/
theorem normalizedWobble_eq_iff (s t : ℂ) :
    normalizedWobble defaultMarginVector s = normalizedWobble defaultMarginVector t ↔
      Wobble s = Wobble t := by
  unfold normalizedWobble
  rw [div_eq_div_iff defaultMargin_pos.ne' defaultMargin_pos.ne']
  exact mul_left_inj' defaultMargin_pos.ne'

/-- The normalized wobble is also tumble-invariant. -/
theorem normalizedWobble_tumble (s : ℂ) :
    normalizedWobble defaultMarginVector (tumble s) =
      normalizedWobble defaultMarginVector s := by
  rw [normalizedWobble_eq_iff, wobble_tumble]

/-! ## Frame-independent values

The tumble and conjugation commute and are involutions: together they generate
the Klein four-group acting on the plane. Its orbit of a point has at most four
members, indexed by two bits (tumble or not, conjugate or not), and the orbit is
exactly characterized by two invariant values: the wobble and the magnitude of
the imaginary part. -/

/-- The orbit of a point under the Klein four-group generated by the tumble and
    conjugation. -/
def kleinOrbit (s : ℂ) : Set ℂ :=
  {t | t = s ∨ t = tumble s ∨ t = starRingEnd ℂ s ∨ t = tumble (starRingEnd ℂ s)}

theorem mem_kleinOrbit_self (s : ℂ) : s ∈ kleinOrbit s := Or.inl rfl

theorem wobble_mem_kleinOrbit {s t : ℂ} (h : t ∈ kleinOrbit s) :
    Wobble t = Wobble s := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact wobble_tumble s
  · unfold Wobble
    simp
  · rw [wobble_tumble]
    unfold Wobble
    simp

/-- The scan preserves the wobble, so a point forced off the reference line stays
    off it through the whole Klein orbit: rotation cannot reach `re = 1/2`. -/
theorem re_ne_half_of_mem_kleinOrbit {s t : ℂ} (hs : s.re ≠ 1/2)
    (h : t ∈ kleinOrbit s) : t.re ≠ 1/2 := by
  intro ht
  apply hs
  have h1 : Wobble t = Wobble s := wobble_mem_kleinOrbit h
  have ht0 : Wobble t = 0 := by
    unfold Wobble
    rw [ht, sub_self, abs_zero]
  rw [ht0] at h1
  unfold Wobble at h1
  have := abs_eq_zero.mp h1.symm
  linarith

/-- The tumble is the half-turn about `1/2`: multiplication by `e^{iπ} = -1`. -/
theorem tumble_eq_half_turn (s : ℂ) :
    tumble s = 1/2 + (s - 1/2) * Complex.exp (Real.pi * Complex.I) := by
  rw [Complex.exp_pi_mul_I]
  unfold tumble
  ring

/-- `1` is a full turn. -/
theorem one_eq_exp_two_pi_mul_I : (1:ℂ) = Complex.exp (2 * Real.pi * Complex.I) :=
  Complex.exp_two_pi_mul_I.symm

theorem abs_im_mem_kleinOrbit {s t : ℂ} (h : t ∈ kleinOrbit s) :
    |t.im| = |s.im| := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · simp [tumble]
  · simp
  · simp [tumble]

/-- The orbit is exactly the two-bit square: two invariant values, no more.
    The frame-independent data of a point is `(Wobble, |im|)`. -/
theorem mem_kleinOrbit_iff (s t : ℂ) :
    t ∈ kleinOrbit s ↔ Wobble t = Wobble s ∧ |t.im| = |s.im| := by
  constructor
  · intro h
    exact ⟨wobble_mem_kleinOrbit h, abs_im_mem_kleinOrbit h⟩
  · rintro ⟨hw, hi⟩
    have hre : t.re = s.re ∨ t.re = 1 - s.re := by
      have h := hw
      unfold Wobble at h
      rw [abs_eq_abs] at h
      rcases h with h | h
      · left
        linarith
      · right
        linarith
    have him : t.im = s.im ∨ t.im = -s.im := by
      have h := hi
      rw [abs_eq_abs] at h
      exact h
    rcases hre with hre | hre <;> rcases him with him | him
    · exact Or.inl (Complex.ext hre him)
    · exact Or.inr (Or.inr (Or.inl (Complex.ext hre (by simpa using him))))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simpa [tumble] using hre) (by simpa [tumble] using him))))
    · exact Or.inr (Or.inl (Complex.ext (by simpa [tumble] using hre) (by simpa [tumble] using him)))

theorem norm_tumble_sub_half (s : ℂ) : ‖tumble s - 1/2‖ = ‖s - 1/2‖ := by
  rw [show tumble s - 1/2 = -(s - 1/2) by unfold tumble; ring, norm_neg]

theorem norm_conj_sub_half (s : ℂ) : ‖(starRingEnd ℂ) s - 1/2‖ = ‖s - 1/2‖ := by
  have hhalf : (starRingEnd ℂ) (1/2 : ℂ) = 1/2 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hc : (starRingEnd ℂ) s - 1/2 = (starRingEnd ℂ) (s - 1/2) := by
    rw [map_sub, hhalf]
  rw [hc]
  simpa only [starRingEnd_apply] using norm_star (s - 1/2)

/-- The Klein orbit is a ring around the null point: every orbit point has the
    same distance to `1/2`. So the orbit is a subset of the circle, and the address
    `(Wobble, |im|)` charts it. -/
theorem norm_sub_half_mem_kleinOrbit {s t : ℂ} (h : t ∈ kleinOrbit s) :
    ‖t - 1/2‖ = ‖s - 1/2‖ := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact norm_tumble_sub_half s
  · exact norm_conj_sub_half s
  · rw [show tumble ((starRingEnd ℂ) s) = (starRingEnd ℂ) (tumble s) by
      unfold tumble
      rw [map_sub]
      simp]
    rw [norm_conj_sub_half, norm_tumble_sub_half]

/-- The centroid of the Klein orbit is the null point: the ring is centered at
    `1/2`. This is what the symmetry forces; it does not force any single orbit
    point onto the line. -/
theorem kleinOrbit_centroid (s : ℂ) :
    (s + tumble s + (starRingEnd ℂ) s + tumble ((starRingEnd ℂ) s)) / 4 = 1/2 := by
  unfold tumble
  ring

/-- **Limit of the mirror.** No predicate invariant under the tumble can agree with
    one-signedness `1/2 < re s` on the strip: invariance makes the two sides share a
    value, while the sign flips. So the 42i-invariant data cannot decide the side of
    a zero. -/
theorem no_invariant_separates_half :
    ¬ ∃ P : ℂ → Prop, (∀ s, P s ↔ P (tumble s)) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → (P s ↔ 1/2 < s.re)) := by
  rintro ⟨P, hP, h⟩
  have h1 : P (3/4) := (h (3/4) (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : ¬ P (1/4) := by
    intro hp
    have := (h (1/4) (by norm_num) (by norm_num)).mp hp
    norm_num at this
  have ht : tumble (3/4) = 1/4 := by unfold tumble; norm_num
  have h3 : P (3/4) ↔ P (tumble (3/4)) := hP _
  rw [ht] at h3
  exact h2 (h3.mp h1)

/-- The invariant map is exactly the orbit: two points share `(Wobble, |im|)` iff
    they are in the same Klein orbit. -/
theorem orbit_eq_fiber (s : ℂ) :
    kleinOrbit s = {t : ℂ | (Wobble t, |t.im|) = (Wobble s, |s.im|)} := by
  ext t
  rw [mem_kleinOrbit_iff, Set.mem_ofPred_eq, Prod.ext_iff]

/-- The invariant map reaches every point of the quadrant: the orbit space of the
    Klein action is all of `[0,∞) × [0,∞)`. -/
theorem exists_wobble_abs_im {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∃ s : ℂ, Wobble s = w ∧ |s.im| = h := by
  refine ⟨(1/2 + w : ℝ) + h * Complex.I, ?_, ?_⟩
  · unfold Wobble
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, sub_zero]
    rw [show 1/2 + w + h * 0 - 1/2 = w by ring, abs_of_nonneg hw]
  · simp [abs_of_nonneg hh]


/-- The Klein orbit is exactly the four sign choices: left/right on the
    departure, up/down on the height. -/
theorem mem_kleinOrbit_signs (s t : ℂ) :
    t ∈ kleinOrbit s ↔
      (t.re - 1 / 2 = s.re - 1 / 2 ∨ t.re - 1 / 2 = -(s.re - 1 / 2)) ∧
      (t.im = s.im ∨ t.im = -s.im) := by
  rw [mem_kleinOrbit_iff]
  simp only [Wobble, abs_eq_abs]

/-- The critical strip is an orbit property: an address is entirely in it or
    entirely out, so ruling one representative rules the whole orbit. -/
theorem strip_mem_kleinOrbit {s t : ℂ} (h : t ∈ kleinOrbit s) :
    (0 < t.re ∧ t.re < 1) ↔ (0 < s.re ∧ s.re < 1) := by
  have hsigns := (mem_kleinOrbit_signs s t).mp h
  have hre : t.re = s.re ∨ t.re = 1 - s.re := by
    rcases hsigns.1 with h1 | h1
    · left
      linarith
    · right
      linarith
  rcases hre with hre | hre <;> rw [hre] <;> constructor <;> intro ⟨h1, h2⟩ <;>
    constructor <;> linarith

/-- All four sign choices meet at one point exactly at the reference point:
    zero wobble *and* zero height. -/
theorem kleinOrbit_singleton_iff (s : ℂ) : kleinOrbit s = {s} ↔ s = 1 / 2 := by
  constructor
  · intro h
    have ht : tumble s ∈ kleinOrbit s := Or.inr (Or.inl rfl)
    rw [h, Set.mem_singleton_iff] at ht
    exact (tumble_fixes_iff s).mp ht
  · intro hs
    ext t
    rw [Set.mem_singleton_iff]
    constructor
    · intro ht
      rw [mem_kleinOrbit_iff] at ht
      rcases ht with ⟨hw, hi⟩
      have hw2 : Wobble ((1 / 2 : ℂ)) = 0 := by
        unfold Wobble
        norm_num
      have hw0 : Wobble t = 0 := by
        rw [hs, hw2] at hw
        exact hw
      have hre : t.re = 1 / 2 := by
        have h := hw0
        unfold Wobble at h
        have := abs_eq_zero.mp h
        linarith
      have him : t.im = 0 := by
        have h : |t.im| = 0 := by
          simpa [hs] using hi
        exact abs_eq_zero.mp h
      subst hs
      apply Complex.ext <;> simp [hre, him]
    · rintro rfl
      exact mem_kleinOrbit_self _

/-! ### The twin-pair view

`(s, 1 - s)` is a point of `ℂ × ℂ ≅ ℝ⁴`, constrained by `z + w = 1`: four real
coordinates, two constraints, two gauge dimensions (the tumble redundancy). -/

/-- The twin pair of a point, as a point of `ℂ × ℂ ≅ ℝ⁴`. -/
def twinPair (s : ℂ) : ℂ × ℂ := (s, tumble s)

theorem twinPair_injective : Function.Injective twinPair := by
  intro a b h
  have := congrArg Prod.fst h
  simpa [twinPair] using this

theorem twinPair_sum (s : ℂ) : (twinPair s).1 + (twinPair s).2 = 1 := by
  simp [twinPair, tumble]

/-- The twin-pair space is exactly the affine hyperplane `z + w = 1` of `ℂ²`:
    4 real coordinates, 2 constraints, 2 gauge dimensions. -/
theorem twinPair_range :
    Set.range twinPair = {p : ℂ × ℂ | p.1 + p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    exact twinPair_sum s
  · intro hp
    have h : p.1 + p.2 = 1 := hp
    have h2 : p.2 = 1 - p.1 := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h
    refine ⟨p.1, ?_⟩
    dsimp only [twinPair]
    rw [show tumble p.1 = p.2 by
      unfold tumble
      rw [← h2]]

/-- The priority order (which side wins) is not an orbit invariant: the signed
    departure flips sign along the mirror orbit. -/
theorem departure_not_orbit_invariant :
    ∃ s t : ℂ, t ∈ kleinOrbit s ∧
      FortyTwoI.Analytic.Departure t ≠ FortyTwoI.Analytic.Departure s := by
  refine ⟨(3 / 4 : ℂ), (1 / 4 : ℂ), Or.inr (Or.inl ?_), ?_⟩
  · norm_num [tumble]
  · unfold FortyTwoI.Analytic.Departure
    norm_num

/-- The ordered twin pair keeps the priority the orbit forgets: swapping the
    pair changes it everywhere except at the reference point. -/
theorem twinPair_swap_ne {s : ℂ} (hs : s ≠ 1 / 2) :
    twinPair s ≠ twinPair (tumble s) := by
  intro h
  have h1 : s = tumble s := by
    have := congrArg Prod.fst h
    simpa [twinPair] using this
  exact hs ((tumble_fixes_iff s).mp h1.symm)

/-- The four coordinates of the paired view: the real parts complement to one,
    the imaginary parts cancel. The retrieved address is a pair with those two
    constraints, not a single "real, imaginary, null". -/
theorem twinPair_parts (s : ℂ) :
    (twinPair s).1.re + (twinPair s).2.re = 1 ∧
      (twinPair s).1.im + (twinPair s).2.im = 0 := by
  constructor <;> simp [twinPair, tumble]

/-- Whether the first coordinate is real is the same question for the second:
    the pair shares its imaginary coordinate up to sign. -/
theorem twinPair_real_iff (s : ℂ) :
    (twinPair s).1.im = 0 ↔ (twinPair s).2.im = 0 := by
  simp [twinPair, tumble]

/-- The paired address is never doubly null: the two coordinates cannot both
    vanish, since they sum to one. -/
theorem twinPair_not_double_null (s : ℂ) :
    ¬ ((twinPair s).1 = 0 ∧ (twinPair s).2 = 0) := by
  rintro ⟨h1, h2⟩
  have h := (twinPair_parts s).1
  rw [h1, h2] at h
  norm_num at h

/-! ### Adding the negation

The negation `s ↦ -s` does not commute with the tumble (`1 + s` versus `1 - s`),
so the group becomes the affine maps `s ↦ ±s + k`, which is infinite. The
invariant set shrinks: the wobble is no longer invariant, the height magnitude
is. -/

/-- The negation costs the wobble: it is not invariant. -/
theorem wobble_neg_not_invariant : ∃ s : ℂ, Wobble (-s) ≠ Wobble s := by
  refine ⟨1 / 4, ?_⟩
  norm_num [Wobble]

/-- But the height magnitude survives negation. -/
theorem abs_im_neg (s : ℂ) : |(-s).im| = |s.im| := by
  simp

/-- The orbit under negation and the tumble: the affine maps `s ↦ ±s + k`. -/
def affineOrbit (s : ℂ) : Set ℂ :=
  {t | ∃ k : ℤ, t = s + k ∨ t = -s + k}

/-- That orbit is infinite - unlike the Klein orbit, which has at most four points. -/
theorem infinite_affineOrbit (s : ℂ) : (affineOrbit s).Infinite := by
  have h : (Set.range (fun k : ℤ => s + k)).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine h.mono ?_
  rintro t ⟨k, rfl⟩
  exact ⟨k, Or.inl rfl⟩

/-! ### The fold and the string

Folding the plane across the mirrors and asking whether the string broke is
whether the invariant map is constant on the orbits. For the Klein fold the
answer is exact; for the enlarged fold with the old invariant it breaks. -/

/-- The Klein fold is exact: the fibers of the invariant map are exactly the
    orbits, so the string does not break. -/
theorem kleinFold_exact (s t : ℂ) :
    t ∈ kleinOrbit s ↔ (Wobble t, |t.im|) = (Wobble s, |s.im|) := by
  rw [mem_kleinOrbit_iff, Prod.mk.injEq]

/-- A shadow with a positive modulus is never injective: it repeats, so it
    cannot be a valid address. -/
theorem periodic_not_injective {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (hf : ∀ n, f (n + m) = f n) : ¬ Function.Injective f := by
  intro hinj
  have h := hinj (hf 0)
  omega

/-- The same on the plane: a vertical period collapses distinct points, so a
    periodic shadow cannot be a valid RH address. -/
theorem periodic_plane_not_injective {f : ℂ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : ∀ z, f (z + m * Complex.I) = f z) : ¬ Function.Injective f := by
  intro hinj
  have h : m * Complex.I = 0 := by
    have := hinj (hf 0)
    simpa using this
  have him : (m * Complex.I).im = m := by simp
  rw [h] at him
  simp at him
  linarith

/-- The address gives the radius: the squared distance from the reference point
    is `Wobble² + Im²`. The two invariants are the two legs. -/
theorem norm_sub_half_sq (s : ℂ) :
    ‖s - (1 / 2 : ℂ)‖ ^ 2 = Wobble s ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (s - (1 / 2 : ℂ)).re = s.re - 1 / 2 := by simp
  have him : (s - (1 / 2 : ℂ)).im = s.im := by simp
  rw [hre, him]
  unfold Wobble
  rw [sq_abs]
  ring

/-- The radius is an orbit invariant: every point of the address lies on the
    same circle about `1/2`. -/
theorem orbit_radius_invariant {s t : ℂ} (h : t ∈ kleinOrbit s) :
    ‖t - (1 / 2 : ℂ)‖ = ‖s - (1 / 2 : ℂ)‖ := by
  have hw : Wobble t = Wobble s := wobble_mem_kleinOrbit h
  have hi : |t.im| = |s.im| := abs_im_mem_kleinOrbit h
  have hsq : ‖t - (1 / 2 : ℂ)‖ ^ 2 = ‖s - (1 / 2 : ℂ)‖ ^ 2 := by
    rw [norm_sub_half_sq, norm_sub_half_sq, hw]
    have him : t.im ^ 2 = s.im ^ 2 := by
      have h1 : t.im ^ 2 = |t.im| ^ 2 := (sq_abs t.im).symm
      have h2 : s.im ^ 2 = |s.im| ^ 2 := (sq_abs s.im).symm
      rw [h1, h2, hi]
    rw [him]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- A unit integer step moves the radius by at most one: the circle cannot see
    the `±1` translation, it only bounds it. -/
theorem radius_translate_nat (s : ℂ) (n : ℕ) :
    |‖(s + n) - (1 / 2 : ℂ)‖ - ‖s - (1 / 2 : ℂ)‖| ≤ n := by
  have h := abs_norm_sub_norm_le ((s + n) - (1 / 2 : ℂ)) (s - (1 / 2 : ℂ))
  rwa [show (s + (n : ℂ)) - (1 / 2 : ℂ) - (s - (1 / 2 : ℂ)) = (n : ℂ) by ring,
    Complex.norm_natCast] at h

/-- Connected: within one mirror orbit, after an integer slide, the radius is
    pinned to within `n` of the orbit's radius. -/
theorem radius_of_orbit_translate {s t : ℂ} (h : t ∈ kleinOrbit s) (n : ℕ) :
    |‖(t + n) - (1 / 2 : ℂ)‖ - ‖s - (1 / 2 : ℂ)‖| ≤ n := by
  have h1 := radius_translate_nat t n
  rwa [orbit_radius_invariant h] at h1

/-! ## The tunnel and its angle of attack

The tunnel around the reference line is the set of points at bounded wobble: a
vertical strip. The angle of attack of a point is the argument of its offset
from the reference point; its cosine is the signed departure over the radius,
its sine the height over the radius. -/

/-- The tunnel: points within wobble `ε` of the reference line. -/
def tunnel (ε : ℝ) : Set ℂ := {s : ℂ | Wobble s ≤ ε}

/-- It is exactly a vertical strip around `Re = 1/2`. -/
theorem tunnel_eq_strip (ε : ℝ) :
    tunnel ε = {s : ℂ | 1 / 2 - ε ≤ s.re ∧ s.re ≤ 1 / 2 + ε} := by
  ext s
  simp only [tunnel, Set.mem_ofPred_eq, Wobble, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The angle of attack: the argument of the offset from the reference point. -/
noncomputable def angleOfAttack (s : ℂ) : ℝ :=
  Complex.arg (s - (1 / 2 : ℂ))

/-- Its cosine is the signed departure over the radius. -/
theorem cos_angleOfAttack {s : ℂ} (hs : s ≠ (1 / 2 : ℂ)) :
    Real.cos (angleOfAttack s) = (s.re - 1 / 2) / ‖s - (1 / 2 : ℂ)‖ := by
  unfold angleOfAttack
  rw [Complex.cos_arg]
  · simp
  · exact sub_ne_zero.mpr hs

/-- Its sine is the height over the radius. -/
theorem sin_angleOfAttack (s : ℂ) :
    Real.sin (angleOfAttack s) = s.im / ‖s - (1 / 2 : ℂ)‖ := by
  unfold angleOfAttack
  rw [Complex.sin_arg]
  simp

/-- On the reference line (away from the reference point) the angle of attack is
    a right angle: cosine zero. -/
theorem cos_angleOfAttack_on_line {t : ℝ} (ht : t ≠ 0) :
    Real.cos (angleOfAttack ((1 / 2 : ℂ) + t * Complex.I)) = 0 := by
  have hne : ((1 / 2 : ℂ) + t * Complex.I) ≠ 1 / 2 := by
    intro h
    apply ht
    have := congrArg Complex.im h
    simpa using this
  rw [cos_angleOfAttack hne]
  simp

/-- Above the reference point the angle of attack on the line is exactly `+π/2`. -/
theorem angleOfAttack_on_line_pos {t : ℝ} (ht : 0 < t) :
    angleOfAttack ((1 / 2 : ℂ) + t * Complex.I) = Real.pi / 2 := by
  unfold angleOfAttack
  have h : (1 / 2 : ℂ) + t * Complex.I - 1 / 2 = Complex.I * t := by ring
  rw [h, Complex.arg_mul_real ht, Complex.arg_I]

/-- Below it, exactly `-π/2`. -/
theorem angleOfAttack_on_line_neg {t : ℝ} (ht : t < 0) :
    angleOfAttack ((1 / 2 : ℂ) + t * Complex.I) = -(Real.pi / 2) := by
  unfold angleOfAttack
  have h : (1 / 2 : ℂ) + t * Complex.I - 1 / 2 = (-Complex.I) * ((-t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.arg_mul_real (by linarith : (0 : ℝ) < -t), Complex.arg_neg_I]

/-- The slope is flat on the line: the derivative of the angle is zero above the
    reference point. -/
theorem deriv_angle_on_line_pos {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ => angleOfAttack ((1 / 2 : ℂ) + u * Complex.I)) t = 0 := by
  have hev : (fun u : ℝ => angleOfAttack ((1 / 2 : ℂ) + u * Complex.I))
      =ᶠ[nhds t] (fun _ => Real.pi / 2) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact angleOfAttack_on_line_pos hu
  rw [hev.deriv_eq]
  exact deriv_const _ _

/-- And below it. -/
theorem deriv_angle_on_line_neg {t : ℝ} (ht : t < 0) :
    deriv (fun u : ℝ => angleOfAttack ((1 / 2 : ℂ) + u * Complex.I)) t = 0 := by
  have hev : (fun u : ℝ => angleOfAttack ((1 / 2 : ℂ) + u * Complex.I))
      =ᶠ[nhds t] (fun _ => -(Real.pi / 2)) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact angleOfAttack_on_line_neg hu
  rw [hev.deriv_eq]
  exact deriv_const _ _

/-- `tan` returns to zero at the half-turn lattice (the odd entries being the
    convention where the angle is undefined). -/
theorem tan_zero_iff {θ : ℝ} : Real.tan θ = 0 ↔ ∃ k : ℤ, k * Real.pi / 2 = θ :=
  Real.tan_eq_zero_iff

/-- The angle profile is odd in the height: reading the line from zero to `+∞`
    and from zero to `-∞` gives opposite curves, a single `π` phase jump at the
    reference point. -/
theorem angleOfAttack_on_line_odd {t : ℝ} (ht : t ≠ 0) :
    angleOfAttack ((1 / 2 : ℂ) + (-t) * Complex.I) =
      -angleOfAttack ((1 / 2 : ℂ) + t * Complex.I) := by
  have e : ((1 / 2 : ℂ) + (-t) * Complex.I) =
      ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rcases lt_or_gt_of_ne (Ne.symm ht) with h | h
  · rw [e, angleOfAttack_on_line_neg (by linarith), angleOfAttack_on_line_pos h]
  · rw [e, angleOfAttack_on_line_pos (by linarith), angleOfAttack_on_line_neg h]
    ring

/-- The tangent of the angle of attack is height over signed departure. -/
theorem tan_angleOfAttack {s : ℂ} (hs : s ≠ (1 / 2 : ℂ)) (hd : s.re ≠ 1 / 2) :
    Real.tan (angleOfAttack s) = s.im / (s.re - 1 / 2) := by
  rw [Real.tan_eq_sin_div_cos, sin_angleOfAttack, cos_angleOfAttack hs]
  have hR : ‖s - (1 / 2 : ℂ)‖ ≠ 0 := by
    intro h
    apply hs
    exact sub_eq_zero.mp (norm_eq_zero.mp h)
  exact div_div_div_cancel_right₀ hR _ _

/-- The cone of half-angle `φ` around the real direction: points whose angle of
    attack stays within `φ`. In coordinates `|Im| ≤ tan φ · |Departure|`. -/
def attackCone (φ : ℝ) : Set ℂ :=
  {s | |s.im| ≤ Real.tan φ * |s.re - 1 / 2|}

/-- The cone is exactly the angle bound. -/
theorem mem_attackCone_iff {φ : ℝ} {s : ℂ} (hs : s ≠ (1 / 2 : ℂ))
    (hd : s.re ≠ 1 / 2) :
    s ∈ attackCone φ ↔ |Real.tan (angleOfAttack s)| ≤ Real.tan φ := by
  unfold attackCone
  simp only [Set.mem_ofPred_eq]
  rw [tan_angleOfAttack hs hd, abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hd))]

/-- Locking the tangent at one puts the point on the 45° line: departure equals
    height. -/
theorem tan_eq_one_iff {s : ℂ} (hs : s ≠ (1 / 2 : ℂ)) (hd : s.re ≠ 1 / 2) :
    Real.tan (angleOfAttack s) = 1 ↔ s.im = s.re - 1 / 2 := by
  rw [tan_angleOfAttack hs hd, div_eq_one_iff_eq (sub_ne_zero.mpr hd)]

/-- The 45° cone is the light-cone boundary: `|Im| ≤ |Departure|`. -/
theorem attackCone_pi_div_four :
    attackCone (Real.pi / 4) = {s : ℂ | |s.im| ≤ |s.re - 1 / 2|} := by
  rw [attackCone, Real.tan_pi_div_four]
  simp only [one_mul]

/-- On the 45° line the address sits on the quadrant's diagonal: the wobble is
    the height magnitude. -/
theorem wobble_eq_abs_im_of_tan_eq_one {s : ℂ} (h : s.im = s.re - 1 / 2) :
    Wobble s = |s.im| := by
  unfold Wobble
  rw [← h]

/-- The address map is continuous... -/
theorem continuous_wobble : Continuous Wobble := by
  unfold Wobble
  exact (Complex.continuous_re.sub continuous_const).abs

theorem continuous_address : Continuous fun s : ℂ => (Wobble s, |s.im|) :=
  continuous_wobble.prodMk Complex.continuous_im.abs

/-- ...lands in the quadrant... -/
theorem address_mem_quadrant (s : ℂ) :
    (0 : ℝ) ≤ Wobble s ∧ 0 ≤ |s.im| :=
  ⟨abs_nonneg _, abs_nonneg _⟩

/-- ...and is onto it. Together with `mem_kleinOrbit_iff` (fibers are orbits),
    this is the quotient map `ℂ / Klein four-group ≅ quadrant`.

    DUPLICATE of `exists_wobble_abs_im` (same statement, different witness) -
    kept for version compatibility, not part of the core loop. -/
theorem address_surjective {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∃ s : ℂ, Wobble s = w ∧ |s.im| = h := by
  refine ⟨(1 / 2 : ℂ) + (w : ℂ) + (h : ℂ) * Complex.I, ?_, ?_⟩
  · unfold Wobble
    rw [show ((1 / 2 : ℂ) + (w : ℂ) + (h : ℂ) * Complex.I).re = 1 / 2 + w by simp]
    rw [show 1 / 2 + w - 1 / 2 = w by ring, abs_of_nonneg hw]
  · simp [abs_of_nonneg hh]

/-- Circles are coarser than addresses: two points on the same circle can lie
    in different orbits. The radius cannot replace the address. -/
theorem radius_not_injective :
    ∃ s t : ℂ, ‖s - (1 / 2 : ℂ)‖ = ‖t - (1 / 2 : ℂ)‖ ∧ t ∉ kleinOrbit s := by
  refine ⟨(3 / 2 : ℂ), (1 / 2 : ℂ) + Complex.I, ?_, ?_⟩
  · rw [show (3 / 2 : ℂ) - (1 / 2 : ℂ) = 1 by norm_num,
      show ((1 / 2 : ℂ) + Complex.I) - (1 / 2 : ℂ) = Complex.I by ring]
    simp
  · intro h
    have hw := wobble_mem_kleinOrbit h
    unfold Wobble at hw
    norm_num at hw

/-- Fixing the wobble at zero collapses the orbit: on the line the Klein orbit is
    just the conjugate pair `1/2 ± it`. Accounting for `i` directly leaves only
    the sign of the height. -/
theorem kleinOrbit_on_line (t : ℝ) :
    kleinOrbit ((1 / 2 : ℂ) + t * Complex.I) =
      {((1 / 2 : ℂ) + t * Complex.I), ((1 / 2 : ℂ) - t * Complex.I)} := by
  ext z
  rw [mem_kleinOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hi⟩
    have hre : z.re = 1 / 2 := by
      have h : |z.re - 1 / 2| = 0 := by
        have := hw
        unfold Wobble at this
        simpa using this
      have := abs_eq_zero.mp h
      linarith
    have him : z.im = t ∨ z.im = -t := by
      have h := hi
      rw [abs_eq_abs] at h
      rcases h with h | h
      · left
        simpa using h
      · right
        simpa using h
    rcases him with h | h
    · left
      apply Complex.ext <;> simp [hre, h]
    · right
      apply Complex.ext <;> simp [hre, h]
  · rintro (rfl | rfl)
    · exact ⟨by simp [Wobble], by simp⟩
    · exact ⟨by simp [Wobble], by simp⟩

/-- Addressing is exact: the fiber of the address map `s ↦ (Wobble s, |Im s|)` is
    exactly one Klein orbit. "Getting" a point from its address is computing
    that orbit. -/
theorem address_fiber {w h : ℝ} {s : ℂ} (hs : Wobble s = w ∧ |s.im| = h) :
    {t : ℂ | Wobble t = w ∧ |t.im| = h} = kleinOrbit s := by
  ext t
  rw [Set.mem_ofPred_eq, mem_kleinOrbit_iff, hs.1, hs.2]

/-- On the reference line an address computes to two points: `1/2 ± ih`. -/
theorem address_on_line {h : ℝ} (hh : 0 ≤ h) :
    {s : ℂ | Wobble s = 0 ∧ |s.im| = h} =
      kleinOrbit ((1 / 2 : ℂ) + h * Complex.I) := by
  rw [address_fiber (s := (1 / 2 : ℂ) + h * Complex.I)
    ⟨by simp [Wobble], by simp [hh]⟩]

/-- Enlarging the fold while keeping the old invariant breaks the string: the
    wobble is not constant on affine orbits. -/
theorem affineOrbit_wobble_breaks :
    ∃ s t : ℂ, t ∈ affineOrbit s ∧ Wobble t ≠ Wobble s := by
  refine ⟨1 / 4, -1 / 4, ⟨0, ?_⟩, ?_⟩
  · right
    norm_num
  · have h1 : Wobble (-1 / 4 : ℂ) = 3 / 4 := by
      norm_num [Wobble]
    have h2 : Wobble (1 / 4 : ℂ) = 1 / 4 := by
      norm_num [Wobble]
    rw [h1, h2]
    norm_num

/-- At zero wobble every wave signature agrees: `exp 0 = cosh 0 = 1`. The zero
    is the reference all frames can agree on. -/
theorem waves_agree_at_zero_wobble {s : ℂ} (h : Wobble s = 0) (u : ℝ) :
    wobbleWave s u = 1 ∧ mirrorWobbleEnvelope s u = 1 := by
  constructor
  · unfold wobbleWave
    rw [h, zero_mul, Real.exp_zero]
  · unfold mirrorWobbleEnvelope
    rw [h, zero_mul]
    exact Real.cosh_zero

/-- Agreeing on the zero does not make two frames equal. -/
theorem agreement_at_zero_not_eq :
    ∃ S T : Set ℕ, (∃ a, a ∈ S ∧ a ∈ T) ∧ S ≠ T := by
  refine ⟨{0}, {0, 1}, ⟨0, by simp, by simp⟩, ?_⟩
  intro h
  have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := by
    rw [h]
    simp
  simp at h1

/-- The wobble only reads the real part, so any vertical shift - a zero turn or a
    full turn - leaves it unchanged. -/
theorem wobble_add_imaginary (s : ℂ) (t : ℝ) :
    Wobble (s + t * Complex.I) = Wobble s := by
  unfold Wobble
  simp

/-- Zero and full turns keep the sign; the half turn flips it. -/
theorem turn_signs :
    Complex.exp (0 : ℂ) = 1 ∧
      Complex.exp (2 * Real.pi * Complex.I) = 1 ∧
      Complex.exp (Real.pi * Complex.I) = -1 := by
  refine ⟨by simp, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I⟩

/-! ## The wobble window

Inside the critical strip the wobble is `0 ≤ Wobble < 1/2`, not `0 < Wobble < 1`:
the reference line `Re(s) = 1/2` has wobble exactly zero, and strict positivity
is the off-line condition. The normalized wobble against `[2, π, 7²e]` lies in
`[0, 1)`. -/

/-- The reference line has zero wobble. -/
theorem wobble_zero_on_reference (t : ℝ) : Wobble ((1 / 2 : ℝ) + t * Complex.I) = 0 := by
  simp [Wobble]

/-- Wobble vanishes exactly on the reference line. -/
theorem wobble_eq_zero_iff (s : ℂ) : Wobble s = 0 ↔ s.re = 1 / 2 := by
  unfold Wobble
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- The null set of the wobble *is* the reference line: on the plane, the set of
    answers is a line, not a region. -/
theorem null_set_eq_reference_line :
    {s : ℂ | Wobble s = 0} = {s : ℂ | s.re = 1 / 2} := by
  ext s
  exact wobble_eq_zero_iff s

/-- The null set is a line: the range of `t ↦ 1/2 + t i`. -/
theorem null_set_range :
    {s : ℂ | Wobble s = 0} = Set.range (fun t : ℝ => (1 / 2 : ℂ) + t * Complex.I) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    have hre : s.re = 1 / 2 := (wobble_eq_zero_iff s).mp h
    refine ⟨s.im, ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp
  · rintro ⟨t, rfl⟩
    simp [Wobble]

/-- You can follow the zero-wobble line forever: it is unbounded, so it is not a
    closed tube. Closing it needs the point at infinity. -/
theorem null_set_unbounded (R : ℝ) :
    ∃ s : ℂ, Wobble s = 0 ∧ R < ‖s‖ := by
  refine ⟨(1 / 2 : ℂ) + (|R| + 1 : ℝ) * Complex.I, ?_, ?_⟩
  · simp [Wobble]
  · have him : (((1 / 2 : ℂ) + (|R| + 1 : ℝ) * Complex.I)).im = |R| + 1 := by simp
    have hnorm : |R| + 1 ≤ ‖(1 / 2 : ℂ) + (|R| + 1 : ℝ) * Complex.I‖ := by
      calc |R| + 1 = |(((1 / 2 : ℂ) + (|R| + 1 : ℝ) * Complex.I)).im| := by
            rw [him, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)]
        _ ≤ _ := Complex.abs_im_le_norm _
    have hR : R ≤ |R| := le_abs_self R
    linarith

/-- Inverting the line parameter sends `+∞` to the seam `1/2`. -/
theorem tendsto_line_inv_atTop :
    Filter.Tendsto (fun t : ℝ => (1 / 2 : ℂ) + t⁻¹ * Complex.I) Filter.atTop
      (nhds (1 / 2)) := by
  have h0 : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have h0' : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) Filter.atTop
      (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp h0
  have h1 : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * Complex.I) Filter.atTop
      (nhds (((0 : ℝ) : ℂ) * Complex.I)) :=
    h0'.mul_const Complex.I
  have h2 : Filter.Tendsto (fun t : ℝ => (1 / 2 : ℂ) + ((t⁻¹ : ℝ) : ℂ) * Complex.I)
      Filter.atTop (nhds ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    tendsto_const_nhds.add h1
  simpa using h2

/-- And `-∞` lands on the same seam. -/
theorem tendsto_line_inv_atBot :
    Filter.Tendsto (fun t : ℝ => (1 / 2 : ℂ) + t⁻¹ * Complex.I) Filter.atBot
      (nhds (1 / 2)) := by
  have h0 : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atBot (nhds (0 : ℝ)) :=
    tendsto_inv_atBot_zero
  have h0' : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) Filter.atBot
      (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp h0
  have h1 : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * Complex.I) Filter.atBot
      (nhds (((0 : ℝ) : ℂ) * Complex.I)) :=
    h0'.mul_const Complex.I
  have h2 : Filter.Tendsto (fun t : ℝ => (1 / 2 : ℂ) + ((t⁻¹ : ℝ) : ℂ) * Complex.I)
      Filter.atBot (nhds ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    tendsto_const_nhds.add h1
  simpa using h2

/-- The null set is convex (a line). -/
theorem null_set_convex : Convex ℝ {s : ℂ | Wobble s = 0} := by
  rw [null_set_eq_reference_line]
  refine convex_iff_add_mem.mpr ?_
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    simp [Complex.mul_re]
  rw [hre, hx, hy]
  linarith

/-- So it deforms to a point: the line is contractible. -/
theorem null_set_contractible : ContractibleSpace {s : ℂ // Wobble s = 0} :=
  Convex.contractibleSpace null_set_convex ⟨1 / 2, by simp [Wobble]⟩

/-- The only real point of the line is `1/2`. -/
theorem real_mem_null_set_iff (x : ℝ) :
    (x : ℂ) ∈ {s : ℂ | Wobble s = 0} ↔ x = 1 / 2 := by
  rw [null_set_eq_reference_line]
  simp

/-- No purely imaginary point is on the line. -/
theorem imaginary_not_mem_null_set (t : ℝ) :
    (t * Complex.I) ∉ {s : ℂ | Wobble s = 0} := by
  rw [null_set_eq_reference_line]
  simp

/-- No prime is on the line. -/
theorem prime_not_mem_null_set {p : ℕ} (hp : p.Prime) :
    (p : ℂ) ∉ {s : ℂ | Wobble s = 0} := by
  rw [null_set_eq_reference_line]
  simp only [Set.mem_ofPred_eq, Complex.natCast_re]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

/-- The answer set is the fixed set of the mirror: zero wobble is exactly where
    the Klein tumble agrees with itself. -/
theorem null_set_eq_fixed_set :
    {s : ℂ | Wobble s = 0} = {s : ℂ | kleinTumble s = s} := by
  ext s
  exact (kleinTumble_fixes_iff s).symm

/-- The frame exists before any zero does: the null set is nonempty (it is the
    whole reference line). -/
theorem null_set_nonempty : {s : ℂ | Wobble s = 0}.Nonempty :=
  ⟨1 / 2, by norm_num [Wobble]⟩

/-- A zero set occupies the frame when all of its points have zero wobble. -/
def Occupies (Z : ℂ → Prop) : Prop :=
  ∀ s : ℂ, Z s → Wobble s = 0

/-- For the non-trivial zeros, occupancy is exactly the open bridge: the frame
    exists, whether the zeros sit on it is `H_pos`. -/
theorem occupies_nontrivialZero_iff :
    Occupies FortyTwoI.Analytic.NontrivialZero ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · intro h s hs
    exact h s hs
  · intro h s hs
    exact h s hs

/-- The resonance projection `P - {wobble > 0}`: keep the zero-wobble part. -/
def resonanceProjection (P : Set ℂ) : Set ℂ := P \ {s : ℂ | 0 < Wobble s}

theorem resonanceProjection_eq (P : Set ℂ) :
    resonanceProjection P = P ∩ {s : ℂ | Wobble s = 0} := by
  ext s
  simp only [resonanceProjection, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨hp, le_antisymm (not_lt.mp hn) (abs_nonneg _)⟩
  · rintro ⟨hp, hz⟩
    exact ⟨hp, by rw [hz]; norm_num⟩

/-- Testing `P - {wobble > 0} = P` is exactly testing that `P` occupies the
    frame: the same question as the bridge, not a new handle on `P` vs `NP`. -/
theorem resonanceProjection_eq_self_iff (P : Set ℂ) :
    resonanceProjection P = P ↔ Occupies (fun s => s ∈ P) := by
  rw [resonanceProjection_eq]
  constructor
  · intro h s hs
    have h' : s ∈ P ∩ {t : ℂ | Wobble t = 0} := by
      rw [h]
      exact hs
    exact h'.2
  · intro h
    exact Set.inter_eq_left.mpr h

/-! ## Phase balance does not imply occupancy -/

/-- A zero set is phase-balanced when it is closed under the two wave
    symmetries: the inversion `tumble` and complex conjugation. -/
def PhaseBalanced (Z : ℂ → Prop) : Prop :=
  (∀ s : ℂ, Z s → Z (tumble s)) ∧ (∀ s : ℂ, Z s → Z (starRingEnd ℂ s))

/-- The four points of the off-line ring, indexed by `Fin 4`:
    `a ± i t` together with their inversions `(1 - a) ± i t`. -/
def toyRingPoint (a t : ℝ) : Fin 4 → ℂ :=
  ![ (a : ℂ) + t * Complex.I, (a : ℂ) - t * Complex.I,
     ((1 - a : ℝ) : ℂ) + t * Complex.I, ((1 - a : ℝ) : ℂ) - t * Complex.I ]

/-- The toy zero set: the image of the four ring points. -/
def toyZeroRing (a t : ℝ) (s : ℂ) : Prop := ∃ i : Fin 4, toyRingPoint a t i = s

/-- Zero count `N(T)`: ring points with `|Im| ≤ T`, counted by index. -/
noncomputable def zeroCount (a t T : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => |(toyRingPoint a t i).im| ≤ T).card

/-- On-line count `N₀(T)`: ring points with `|Im| ≤ T` and `Re = 1/2`. -/
noncomputable def onLineCount (a t T : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 =>
    |(toyRingPoint a t i).im| ≤ T ∧ (toyRingPoint a t i).re = 1 / 2).card

/-- Conjugation permutes the four ring points. -/
def ringConjIndex : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Inversion (`tumble`) permutes the four ring points. -/
def ringTumbleIndex : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- The off-line ring is phase-balanced: both wave symmetries permute it. -/
theorem toyZeroRing_phaseBalanced (a t : ℝ) : PhaseBalanced (toyZeroRing a t) := by
  constructor
  · rintro s ⟨i, rfl⟩
    exact ⟨ringTumbleIndex i,
      by fin_cases i <;> simp [toyRingPoint, ringTumbleIndex, tumble] <;> ring⟩
  · rintro s ⟨i, rfl⟩
    exact ⟨ringConjIndex i,
      by fin_cases i <;> simp [toyRingPoint, ringConjIndex] <;> ring⟩

/-- Off the line (`a ≠ 1/2`) the ring does not occupy the frame. -/
theorem toyZeroRing_not_occupies {a t : ℝ} (ha : a ≠ 1 / 2) :
    ¬ Occupies (toyZeroRing a t) := by
  intro h
  have h0 := h _ ⟨0, rfl⟩
  simp [toyRingPoint, Wobble] at h0
  exact ha (by linarith)

/-- The count separation on the ring: `N₀(T) < N(T)` for `T ≥ t`. Phase
    balance gives no zero-count balance. -/
theorem toyRing_count_separation {a t : ℝ} (ht : 0 < t) (ha : a ≠ 1 / 2) :
    onLineCount a t t < zeroCount a t t := by
  have hN : zeroCount a t t = 4 := by
    unfold zeroCount
    rw [Finset.filter_true_of_mem]
    · simp
    · intro i _
      fin_cases i <;> simp [toyRingPoint, abs_of_pos ht]
  have hN0 : onLineCount a t t = 0 := by
    unfold onLineCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [toyRingPoint] <;> (intro _ h; exact ha (by linarith))
  omega

/-- The no-go: phase balance does not force zero occupancy. -/
theorem phaseBalanced_not_implies_occupies :
    ∃ a t : ℝ, 0 < t ∧ PhaseBalanced (toyZeroRing a t) ∧ ¬ Occupies (toyZeroRing a t) :=
  ⟨3 / 4, 1, by norm_num, toyZeroRing_phaseBalanced _ _, toyZeroRing_not_occupies (by norm_num)⟩

/-- And the count separation at the same ring: `N₀(T) < N(T)` for `T ≥ t`. -/
theorem toyRing_count_separation_witness :
    onLineCount (3 / 4) 1 1 < zeroCount (3 / 4) 1 1 :=
  toyRing_count_separation (by norm_num) (by norm_num)

/-! ## Place separation: radical support versus strip departure -/

/-- An abstract carrier model: a zero set `Z` on `ℂ` paired with a radical
    bound on the arithmetic side. The two live at different places, so the
    model can realize either independently. -/
structure RadicalWobbleModel where
  /-- The zero set (complex carrier). -/
  Z : ℂ → Prop
  /-- The radical bound (arithmetic support functional). -/
  ABCBound : Prop

/-- Radical bounds and zero occupancy vary independently: neither implies the
    other at the carrier level. -/
theorem radical_wobble_independent :
    ∃ M₁ M₂ : RadicalWobbleModel,
      (Occupies M₁.Z ∧ ¬ M₁.ABCBound) ∧ (¬ Occupies M₂.Z ∧ M₂.ABCBound) := by
  refine ⟨⟨fun s => s = 1 / 2, False⟩, ⟨fun s => s = 0, True⟩, ?_, ?_⟩
  · constructor
    · intro s hs
      rw [hs]
      norm_num [Wobble]
    · simp
  · constructor
    · intro h
      have := h 0 rfl
      norm_num [Wobble] at this
    · trivial

/-- Wobble is strictly positive exactly off the reference line. -/
theorem wobble_pos_iff (s : ℂ) : 0 < Wobble s ↔ s.re ≠ 1 / 2 := by
  constructor
  · intro h hst
    have hz : Wobble s = 0 := (wobble_eq_zero_iff s).mpr hst
    linarith
  · intro h
    have hz : Wobble s ≠ 0 := fun h0 => h ((wobble_eq_zero_iff s).mp h0)
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)

/-- Inside the strip the wobble stays below the half-width. -/
theorem wobble_lt_half_of_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Wobble s < 1 / 2 := by
  unfold Wobble
  rw [abs_lt]
  constructor <;> linarith

/-- Inside the strip the wobble lies in `[0, 1/2)`. -/
theorem wobble_mem_Ico_of_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Wobble s ∈ Set.Ico 0 (1 / 2) :=
  ⟨abs_nonneg _, wobble_lt_half_of_strip h0 h1⟩

/-- The normalized wobble against `[2, π, 7²e]` lies in `[0, 1)` on the strip. -/
theorem normalizedWobble_mem_Ico_of_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    normalizedWobble defaultMarginVector s ∈ Set.Ico 0 1 :=
  ⟨div_nonneg (abs_nonneg _) defaultMargin_pos.le, strip_zero_within_margin s h0 h1⟩

/-! ## Prime-typed reference and integer points

The only zero-wobble locus is the half-line `Re(s) = 1/2`; it contains no
integer. The margin's first component is the reference prime `2`, taken as an
element of `Nat.Primes`. Parity and residue class are properties of an integer
coordinate, while the wobble only sees the distance of the real part to `1/2`,
so neither `isEven` nor `mod 5` can select a zero wobble. -/

/-- The reference prime `2`, as an element of `Nat.Primes`. -/
def twoPrime : Nat.Primes := ⟨2, by norm_num⟩

theorem twoPrime_val : ((twoPrime : Nat.Primes) : ℕ) = 2 := rfl

/-- The margin's parity base is the reference prime. -/
theorem defaultMarginVector_parityBase :
    defaultMarginVector.parityBase = (((twoPrime : Nat.Primes) : ℕ) : ℝ) := by
  norm_num [twoPrime, defaultMarginVector]

/-- No natural number sits on the reference line: every integer point has
    wobble at least `1/2`. -/
theorem half_le_wobble_nat (n : ℕ) : 1 / 2 ≤ Wobble (n : ℂ) := by
  rcases n with _ | n
  · norm_num [Wobble]
  · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      simpa using this
    unfold Wobble
    have hre : ((n + 1 : ℕ) : ℂ).re = (n : ℝ) + 1 := by simp
    rw [hre, abs_of_nonneg (by linarith)]
    linarith

/-- The integer points with the extremal unit-interval wobble `1/2` are `0` and
    `1`; one is even, one is odd, and they are `0` and `1` mod `5`. -/
theorem wobble_zero_and_one :
    Wobble (0 : ℂ) = 1 / 2 ∧ Wobble (1 : ℂ) = 1 / 2 ∧
    Wobble (2 : ℂ) = 3 / 2 ∧ Wobble (5 : ℂ) = 9 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Wobble]

/-! ## Amplitude signature of a zero term -/

/-- The amplitude of a zero term is `x^Re(s)`: the magnitude half of the
    magnitude/phase split. -/
theorem norm_cpow_eq (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx s

/-- Every complex value factors into magnitude and phase. This is the general
    shape behind `referenceWave × wobbleWave`. -/
theorem magnitude_phase_factorization (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
  Complex.norm_mul_exp_arg_mul_I z

/-- The phase factor is a unit-modulus point on the circle. -/
theorem phase_factor_norm (z : ℂ) :
    ‖Complex.exp (Complex.arg z * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Two phasors orbiting in opposite directions multiply to the unit: the
    phase pair is reciprocal, the imaginary analogue of `3/2 · 2/3 = 1`. -/
theorem phasor_conjugate_pair (θ : ℝ) :
    Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  have h : θ * Complex.I + -θ * Complex.I = 0 := by ring
  rw [h, Complex.exp_zero]

/-- π in an exponent is magnitude one: it rotates, it never scales. That is why
    a π-power exponent cannot change a radical. -/
theorem norm_exp_mul_I (θ : ℝ) : ‖Complex.exp (θ * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-! ## The 90° split

A quarter turn is `i` as a phase. Two of them are the half turn `-1`, four are
the full turn `1`: the ring splits into 4 quadrants of 90°. -/

/-- The quarter turn as a phase. -/
noncomputable def quarterTurn : ℂ :=
  Complex.exp (Real.pi / 2 * Complex.I)

theorem quarterTurn_sq : quarterTurn ^ 2 = -1 := by
  unfold quarterTurn
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (↑Real.pi / 2 * Complex.I) = (↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

theorem quarterTurn_pow_four : quarterTurn ^ 4 = 1 := by
  have h : quarterTurn ^ 4 = (quarterTurn ^ 2) ^ 2 := by ring
  rw [h, quarterTurn_sq]
  norm_num

/-- The quarter turn is `i` itself: `exp (π/2 · i) = i`. -/
theorem quarterTurn_eq_I : quarterTurn = Complex.I := by
  apply Complex.ext
  · simp [quarterTurn, Complex.exp_ofReal_mul_I_re]
  · simp [quarterTurn, Complex.exp_ofReal_mul_I_im]

/-- Conjugating the tumble by the quarter turn about `0` gives another half
    turn, `s ↦ i - s`, fixed at `i/2` rather than on the reference line. -/
theorem quarterTurn_conj_tumble (s : ℂ) :
    quarterTurn * (1 - quarterTurn⁻¹ * s) = Complex.I - s := by
  rw [quarterTurn_eq_I]
  have hinv : Complex.I⁻¹ = -Complex.I := by
    rw [inv_eq_of_mul_eq_one_right (b := -Complex.I)]
    linear_combination -Complex.I_mul_I
  rw [hinv]
  calc Complex.I * (1 - -Complex.I * s) = Complex.I + (Complex.I * Complex.I) * s := by ring
    _ = Complex.I - s := by rw [Complex.I_mul_I]; ring

/-- The conjugated tumble is an involution. -/
theorem quarterTurn_conj_tumble_involutive (s : ℂ) :
    quarterTurn * (1 - quarterTurn⁻¹ * (quarterTurn * (1 - quarterTurn⁻¹ * s))) = s := by
  rw [quarterTurn_conj_tumble, quarterTurn_conj_tumble]
  ring

/-- Its fixed point is `i/2`, off the reference line: conjugating the mirror by
    a 90° rotation moves it off the seam. -/
theorem quarterTurn_conj_tumble_fixed (s : ℂ) :
    quarterTurn * (1 - quarterTurn⁻¹ * s) = s ↔ s = Complex.I / 2 := by
  rw [quarterTurn_conj_tumble]
  constructor
  · intro h
    linear_combination -h / 2
  · rintro rfl
    ring

/-- The fixed point of the rotated tumble has wobble `1/2`, not `0`. -/
theorem wobble_quarterTurn_conj_fixed : Wobble (Complex.I / 2) = 1 / 2 := by
  unfold Wobble
  norm_num [Complex.div_re, Complex.I_re, Complex.I_im]

theorem quarterTurn_ne_one : quarterTurn ≠ 1 := by
  intro h
  have h2 : quarterTurn ^ 2 = -1 := quarterTurn_sq
  rw [h] at h2
  norm_num at h2

/-! ### 360 clicks

The 4-click ring is the 90° coarsening of a 360-click ring: one click is one
degree. -/

/-- One degree, as a phase. -/
noncomputable def degreeTurn : ℂ :=
  Complex.exp (Real.pi / 180 * Complex.I)

theorem degreeTurn_pow_360 : degreeTurn ^ 360 = 1 := by
  unfold degreeTurn
  rw [← Complex.exp_nat_mul]
  have h : (360 : ℕ) * (↑Real.pi / 180 * Complex.I) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem degreeTurn_pow_180 : degreeTurn ^ 180 = -1 := by
  unfold degreeTurn
  rw [← Complex.exp_nat_mul]
  have h : (180 : ℕ) * (↑Real.pi / 180 * Complex.I) = ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- Four clicks is the quarter turn: the 4-way split is the 90° coarsening. -/
theorem degreeTurn_pow_90 : degreeTurn ^ 90 = quarterTurn := by
  unfold degreeTurn quarterTurn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The primitive cube root of unity, as a 120° phase. -/
noncomputable def cubeRootUnity : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-- 120° is the third of a turn: the cube root of one. -/
theorem degreeTurn_pow_120 : degreeTurn ^ 120 = cubeRootUnity := by
  unfold degreeTurn cubeRootUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  unfold cubeRootUnity
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem cubeRootUnity_norm : ‖cubeRootUnity‖ = 1 := by
  unfold cubeRootUnity
  rw [Complex.norm_exp]
  simp

/-- `(ω - 1)(ω² + ω + 1) = ω³ - 1 = 0`: with `ω ≠ 1`, `1 + ω + ω² = 0`. The ring
    `ℤ[ω]` is where the `n = 3` descent lives. -/
theorem cubeRootUnity_factor :
    (cubeRootUnity - 1) * (cubeRootUnity ^ 2 + cubeRootUnity + 1) = 0 := by
  linear_combination cubeRootUnity_pow_three

/-- The real part of the cube root of unity is `-1/2`. -/
theorem cubeRootUnity_re : cubeRootUnity.re = -1 / 2 := by
  unfold cubeRootUnity
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- The Eisenstein norm kernel: `‖a + bω‖² = a² - ab + b²`. -/
theorem normSq_add_cubeRootUnity (a b : ℝ) :
    ‖(a : ℂ) + b * cubeRootUnity‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  have hns : cubeRootUnity.re * cubeRootUnity.re +
      cubeRootUnity.im * cubeRootUnity.im = 1 := by
    show Complex.normSq cubeRootUnity = 1
    rw [Complex.normSq_eq_norm_sq, cubeRootUnity_norm]
    norm_num
  rw [cubeRootUnity_re] at hns
  rw [Complex.sq_norm]
  show (↑a + ↑b * cubeRootUnity).re * (↑a + ↑b * cubeRootUnity).re +
      (↑a + ↑b * cubeRootUnity).im * (↑a + ↑b * cubeRootUnity).im = a ^ 2 - a * b + b ^ 2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, cubeRootUnity_re]
  nlinarith [hns]

/-- The 45° lock is an eighth turn: it is a square root of the quarter turn. So
    it lives exactly in the 360-click ring. -/
theorem degreeTurn_pow_45_sq : (degreeTurn ^ 45) ^ 2 = quarterTurn := by
  rw [← pow_mul, degreeTurn_pow_90]

/-- And no power of the quarter turn is a square root of the quarter turn: the
    45° lock is invisible to the 4-click ring. -/
theorem no_four_click_sqrt : ¬∃ n : ℕ, (quarterTurn ^ n) ^ 2 = quarterTurn := by
  rintro ⟨n, hn⟩
  have hq : (quarterTurn ^ n) ^ 2 = (-1 : ℂ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, quarterTurn_sq]
  rw [hq] at hn
  have hsq := congrArg (fun z : ℂ => z ^ 2) hn
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    have : Even (n * 2) := ⟨n, by ring⟩
    rw [Even.neg_one_pow this]
  rw [h1, quarterTurn_sq] at hsq
  norm_num at hsq

/-! ### Prime rotation on the 360-click ring -/

/-- Every prime `p ≥ 7` is coprime to `360 = 2³ · 3² · 5`. -/
theorem coprime_360_of_prime_ge_seven {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    Nat.Coprime p 360 := by
  have hp2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hp3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have hp5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
  have h360 : (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
  rw [h360]
  exact ((hp2.pow_right 3).mul_right (hp3.pow_right 2)).mul_right hp5

/-- A prime `p ≥ 7` rotates the 360-click ring without collapsing any residue
    class: the sum of any weight over the ring is invariant. -/
theorem prime_rotation_permutes {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (W : ZMod 360 → ℝ) :
    ∑ z, W ((p : ZMod 360) * z) = ∑ z, W z := by
  have hcop : Nat.Coprime p 360 := coprime_360_of_prime_ge_seven hp h7
  let u : (ZMod 360)ˣ := ZMod.unitOfCoprime p hcop
  have hu : ((u : ZMod 360)) = (p : ZMod 360) := ZMod.coe_unitOfCoprime p hcop
  rw [← hu]
  let e : ZMod 360 ≃ ZMod 360 :=
    { toFun := fun z => (u : ZMod 360) * z
      invFun := fun z => ((u⁻¹ : (ZMod 360)ˣ) : ZMod 360) * z
      left_inv := by
        intro z
        change ((u⁻¹ : (ZMod 360)ˣ) : ZMod 360) * ((u : ZMod 360) * z) = z
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := by
        intro z
        change (u : ZMod 360) * (((u⁻¹ : (ZMod 360)ˣ) : ZMod 360) * z) = z
        rw [← mul_assoc, Units.mul_inv, one_mul] }
  exact Fintype.sum_equiv e _ _ (fun z => rfl)

/-! ### Twin-pair priority -/

/-- Signed priority of a twin pair: the difference of the real parts. -/
noncomputable def twinPriority (p : ℂ × ℂ) : ℝ := p.1.re - p.2.re

/-- The pair swap flips the priority. -/
theorem twinPriority_swap (p : ℂ × ℂ) :
    twinPriority (Prod.swap p) = -twinPriority p := by
  simp [twinPriority]

/-- On the twin-pair hyperplane `p.1 + p.2 = 1` the priority is twice the
    signed departure of the first member. -/
theorem twinPriority_of_sum_one {p : ℂ × ℂ} (h : p.1 + p.2 = 1) :
    twinPriority p = 2 * FortyTwoI.Analytic.Departure p.1 := by
  have h1 : p.2 = 1 - p.1 := by linear_combination h
  have hre : p.2.re = 1 - p.1.re := by rw [h1]; simp
  unfold twinPriority FortyTwoI.Analytic.Departure
  rw [hre]
  ring

/-- The magnitude of the priority is twice the wobble of the first member. -/
theorem abs_twinPriority_eq_two_wobble {p : ℂ × ℂ} (h : p.1 + p.2 = 1) :
    |twinPriority p| = 2 * Wobble p.1 := by
  rw [twinPriority_of_sum_one h]
  unfold FortyTwoI.Analytic.Departure Wobble
  rw [abs_mul, abs_two]

/-- The priority vanishes exactly on the reference line. -/
theorem twinPriority_eq_zero_iff_on_line {p : ℂ × ℂ} (h : p.1 + p.2 = 1) :
    twinPriority p = 0 ↔ Wobble p.1 = 0 := by
  rw [twinPriority_of_sum_one h]
  unfold FortyTwoI.Analytic.Departure Wobble
  constructor
  · intro h0
    have : p.1.re - 1 / 2 = 0 := by linarith
    rw [this, abs_zero]
  · intro h0
    have := abs_eq_zero.mp h0
    linarith

/-! ## Phase, magnitude, and addresses

The phase lives on a circle: `exp (iθ)` is `2π`-periodic. The magnitude is
generated by `e`: `exp` turns addition into multiplication (already
`Real.exp_add`). An *address* is the orbit of an event under the tumble - and
both the wobble (a magnitude) and the zero event (did it happen) are constant on
an address. -/

/-- The phase is `2π`-periodic: the same point of the circle. -/
theorem phase_two_pi_periodic (θ : ℝ) :
    Complex.exp ((θ + 2 * Real.pi) * Complex.I) =
      Complex.exp (θ * Complex.I) := by
  have h : (↑θ + 2 * ↑Real.pi) * Complex.I =
      θ * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The address of an event under the tumble: its two-point orbit. -/
def address (s : ℂ) : Set ℂ := {t | t = s ∨ t = tumble s}

theorem mem_address_self (s : ℂ) : s ∈ address s := Or.inl rfl

theorem tumble_mem_address (s : ℂ) : tumble s ∈ address s := Or.inr rfl

theorem address_tumble (s : ℂ) : address (tumble s) = address s := by
  ext t
  simp only [address, Set.mem_ofPred_eq]
  rw [tumble_involutive s]
  exact or_comm

/-- Two events share an address exactly when they are on the same orbit. -/
theorem address_eq_of_mem {s t : ℂ} (h : t ∈ address s) : address t = address s := by
  rcases h with h | h
  · rw [h]
  · rw [h, address_tumble]

/-- The wobble is an address invariant: the magnitude is the same at both ends. -/
theorem wobble_eq_on_address {s t : ℂ} (h : t ∈ address s) : Wobble t = Wobble s := by
  rcases h with h | h
  · rw [h]
  · rw [h, wobble_tumble]

/-- The tumble of a non-trivial zero is a non-trivial zero (functional equation). -/
theorem nontrivialZero_tumble {s : ℂ} (hs : FortyTwoI.Analytic.NontrivialZero s) :
    FortyTwoI.Analytic.NontrivialZero (tumble s) :=
  FortyTwoI.Analytic.h_zero_symmetry s hs

/-- Whether the event happened is an address property: if one end of the address
    is a zero, every point of the address is. -/
theorem nontrivialZero_of_mem_address {s t : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s) (h : t ∈ address s) :
    FortyTwoI.Analytic.NontrivialZero t := by
  rcases h with h | h
  · rwa [h]
  · rw [h]
    exact nontrivialZero_tumble hs

/-- On the right half of the strip the amplitude splits as `√x · x^Wobble`. -/
theorem norm_cpow_eq_sqrt_mul (x : ℝ) (hx : 0 < x) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖(x : ℂ) ^ s‖ = Real.sqrt x * x ^ Wobble s := by
  calc ‖(x : ℂ) ^ s‖ = x ^ s.re := norm_cpow_eq x hx s
    _ = x ^ (1 / 2 + (s.re - 1 / 2)) := by
        congr 1
        ring
    _ = x ^ (1 / 2) * x ^ (s.re - 1 / 2) := Real.rpow_add hx _ _
    _ = Real.sqrt x * x ^ Wobble s := by
        have hw : Wobble s = s.re - 1 / 2 := by
          unfold Wobble
          rw [abs_of_nonneg]
          linarith
        rw [← Real.sqrt_eq_rpow, hw]

/-- An off-line zero over-amplifies the wave: strictly beyond `√x` exactly
    when the wobble is strictly positive. -/
theorem sqrt_lt_norm_cpow_iff (x : ℝ) (hx : 1 < x) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    Real.sqrt x < ‖(x : ℂ) ^ s‖ ↔ 0 < Wobble s := by
  rw [norm_cpow_eq_sqrt_mul x (by linarith) s hs]
  rw [lt_mul_iff_one_lt_right (Real.sqrt_pos.mpr (by linarith))]
  rw [Real.rpow_def_of_pos (by linarith : 0 < x), mul_comm, Real.one_lt_exp_iff,
    mul_pos_iff]
  have hlog : 0 < Real.log x := Real.log_pos hx
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd h.2 (not_lt.mpr hlog.le)
  · intro h
    exact Or.inl ⟨h, hlog⟩

/-! ### Cayley compactification of the zero-wobble line -/

/-- The half-shifted Cayley map `z ↦ (z - 1) / (z + 1)` for `z = s - 1/2`:
    the compactification of the zero-wobble line onto the unit circle. -/
noncomputable def cayleyHalf (s : ℂ) : ℂ :=
  (s - 1 / 2 - 1) / (s - 1 / 2 + 1)

/-- The tumble becomes inversion on the compactified circle. -/
theorem cayleyHalf_tumble (s : ℂ) :
    cayleyHalf (tumble s) = (cayleyHalf s)⁻¹ := by
  unfold cayleyHalf tumble
  rw [inv_div]
  by_cases h2 : s - 1 / 2 - 1 = 0
  · have hs : s = 3 / 2 := by linear_combination h2
    subst hs
    norm_num
  · have hb : (1 - s - 1 / 2 + 1 : ℂ) ≠ 0 := by
      intro h
      apply h2
      linear_combination -h
    rw [div_eq_div_iff hb h2]
    ring

/-- The zero-wobble line is exactly the unit circle under the Cayley map. -/
theorem norm_cayleyHalf_eq_one_iff {s : ℂ} (hs : s ≠ 1 / 2 - 1) :
    ‖cayleyHalf s‖ = 1 ↔ Wobble s = 0 := by
  have hden : s - 1 / 2 + 1 ≠ 0 := by
    intro h
    apply hs
    linear_combination h
  unfold cayleyHalf
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  constructor
  · intro h
    have h2 : ‖s - 1 / 2 - 1‖ ^ 2 = ‖s - 1 / 2 + 1‖ ^ 2 := by rw [h]
    rw [Complex.sq_norm, Complex.sq_norm] at h2
    simp [Complex.normSq] at h2
    unfold Wobble
    have hre : s.re = 1 / 2 := by nlinarith
    rw [hre, sub_self, abs_zero]
  · intro h
    unfold Wobble at h
    have hre : s.re = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp h)
    have h2 : ‖s - 1 / 2 - 1‖ ^ 2 = ‖s - 1 / 2 + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq]
      nlinarith
    nlinarith [norm_nonneg (s - 1 / 2 - 1), norm_nonneg (s - 1 / 2 + 1)]

/-- The 90° frame exchanges the two address coordinates: the departure of the
    rotated point is the height of the original, and its height is the original
    departure. Only the mirror `V₄` preserves the address; the quarter turn
    swaps it. -/
theorem quarterTumble_address (s : ℂ) :
    ((quarterTumble s).im = s.re - 1/2) ∧
      (Wobble (quarterTumble s), |(quarterTumble s).im|) = (|s.im|, Wobble s) := by
  have him : (quarterTumble s).im = s.re - 1/2 := by
    unfold quarterTumble
    simp
  refine ⟨him, ?_⟩
  rw [quarterTumble_wobble, him]
  unfold Wobble
  simp

/-- The wobble curve on the real line is `|x - 1/2|`; its derivative is the sign,
    `±1`, and it kinks at the null point. -/
theorem deriv_abs_sub_half (x : ℝ) (hx : x ≠ 1/2) :
    deriv (fun y : ℝ => |y - 1/2|) x = (SignType.sign (x - 1/2) : ℝ) := by
  have h2 : HasDerivAt (fun y : ℝ => |y|) (↑(SignType.sign (x - 1/2))) (x - 1/2) :=
    hasDerivAt_abs (sub_ne_zero.mpr hx)
  have h := h2.comp x ((hasDerivAt_id x).sub_const (1/2))
  have h' := h.deriv
  rw [show ((fun y : ℝ => |y|) ∘ fun x : ℝ => id x - 1/2) = fun y : ℝ => |y - 1/2| by
    funext y
    simp] at h'
  simpa using h'

theorem wobble_ofReal (x : ℝ) : Wobble (x : ℂ) = |x - 1/2| := by
  unfold Wobble
  simp

/-- The wobble does not see the height: the cone is a cylinder in the imaginary
    direction. -/
theorem wobble_im_invariant (σ t t' : ℝ) :
    Wobble (σ + t * Complex.I) = Wobble (σ + t' * Complex.I) := by
  unfold Wobble
  simp

/-- The wobble is constant along vertical lines, so its vertical derivative
    vanishes. -/
theorem deriv_wobble_vertical (σ t : ℝ) :
    deriv (fun t : ℝ => Wobble (σ + t * Complex.I)) t = 0 := by
  have h : (fun t : ℝ => Wobble (σ + t * Complex.I)) = fun _ => Wobble (σ + 0 * Complex.I) := by
    funext t'
    exact wobble_im_invariant σ t' 0
  rw [h]
  simp

/-- The horizontal derivative of the wobble is the sign of the departure: `-1` left
    of the null point, `+1` right of it, undefined at it. -/
theorem deriv_wobble_horizontal (σ : ℝ) (hσ : σ ≠ 1/2) :
    deriv (fun x : ℝ => Wobble (x : ℂ)) σ = (SignType.sign (σ - 1/2) : ℝ) := by
  have h : (fun x : ℝ => Wobble (x : ℂ)) = fun x : ℝ => |x - 1/2| := funext wobble_ofReal
  rw [h]
  exact deriv_abs_sub_half σ hσ

/-- At an intersection of the sine and cosine waves the double angle is a quarter
    turn: `cos θ = sin θ → cos (2θ) = 0`. -/
theorem cos_two_mul_eq_zero_of_cos_eq_sin {θ : ℝ} (h : Real.cos θ = Real.sin θ) :
    Real.cos (2 * θ) = 0 := by
  have h2 : Real.cos θ ^ 2 = Real.sin θ ^ 2 := by rw [h]
  rw [Real.sin_sq] at h2
  rw [Real.cos_two_mul]
  linarith

/-- Conversely, a quarter-turn double angle puts the point on one of the two
    diagonals: `cos (2θ) = 0 → cos θ = ± sin θ`, i.e. the tangent is `±1`. -/
theorem cos_eq_sin_or_eq_neg_sin_of_cos_two_mul_eq_zero {θ : ℝ}
    (h : Real.cos (2 * θ) = 0) : Real.cos θ = Real.sin θ ∨ Real.cos θ = -Real.sin θ := by
  have h2 : Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul] at h
    rw [Real.sin_sq]
    linarith
  have h3 : (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) = 0 := by
    linear_combination -h2
  rcases mul_eq_zero.mp h3 with h' | h'
  · left
    linarith
  · right
    linarith

/-- The address diagonal: a point is at equal distance from the two folds exactly
    when the squared departure equals the squared height. On it the tangent of the
    phase is `±1`. -/
theorem wobble_eq_abs_im_iff (s : ℂ) :
    Wobble s = |s.im| ↔ (s.re - 1/2) ^ 2 = s.im ^ 2 := by
  unfold Wobble
  constructor
  · intro h
    have h' : |s.re - 1/2| ^ 2 = |s.im| ^ 2 := by rw [h]
    rwa [sq_abs, sq_abs] at h'
  · intro h
    have h' : |s.re - 1/2| ^ 2 = |s.im| ^ 2 := by
      rw [sq_abs, sq_abs]
      exact h
    nlinarith [h', abs_nonneg (s.re - 1/2), abs_nonneg s.im]

end FortyTwoI.ConjugateWaveClosure

/-! ## The bridge is zero wobble -/

namespace FortyTwoI.WobbleBridge

/-- `H_bridge` (one-sided) and `H_pos` (two-sided) are the same statement:
    the bridge exists exactly when the wobble vanishes at every zero. -/
theorem h_bridge_iff_h_pos :
    FortyTwoI.Analytic.H_bridge ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · exact FortyTwoI.Analytic.h_pos
  · intro h s hs
    have hw : FortyTwoI.Analytic.Wobble s = 0 := h s hs
    have hd : FortyTwoI.Analytic.Departure s = 0 :=
      (FortyTwoI.Analytic.departure_eq_zero_iff s).mpr hw
    unfold FortyTwoI.Analytic.Departure at hd ⊢
    linarith

/-- The negative charge of the one-sided strip form is exactly a left-charged
    zero: the sign test for `H_bridge`. -/
theorem not_h_bridge_iff_exists_left_charged :
    ¬FortyTwoI.Analytic.H_bridge ↔
      ∃ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ∧
        FortyTwoI.Analytic.Departure s < 0 := by
  unfold FortyTwoI.Analytic.H_bridge
  simp only [not_forall, not_le]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩

/-- The negative charge of the two-sided strip form is exactly an off-line zero. -/
theorem not_h_pos_iff_exists_off_line :
    ¬FortyTwoI.Analytic.H_pos ↔
      ∃ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ∧ s.re ≠ 1 / 2 := by
  constructor
  · intro h
    by_contra hc
    apply h
    intro s hs
    by_contra hw
    apply hc
    refine ⟨s, hs, ?_⟩
    intro hre
    apply hw
    unfold FortyTwoI.Analytic.Wobble
    rw [hre]
    norm_num
  · rintro ⟨s, hs, hre⟩ hpos
    have hw : FortyTwoI.Analytic.Wobble s = 0 := hpos s hs
    unfold FortyTwoI.Analytic.Wobble at hw
    rw [abs_eq_zero] at hw
    exact hre (by linarith)

/-- In tumble language: the bridge holds exactly when the Klein tumble fixes
    every non-trivial zero. -/
theorem h_bridge_iff_kleinTumble_fixes :
    FortyTwoI.Analytic.H_bridge ↔
      ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s →
        FortyTwoI.ConjugateWaveClosure.kleinTumble s = s := by
  rw [h_bridge_iff_h_pos]
  constructor
  · intro h s hs
    exact (FortyTwoI.ConjugateWaveClosure.kleinTumble_fixes_iff s).mpr (h s hs)
  · intro h s hs
    exact (FortyTwoI.ConjugateWaveClosure.kleinTumble_fixes_iff s).mp (h s hs)

/-! ## The three forms of RH, equated

RH in its own words (`Re s = 1/2`), the wobble form (`Wobble s = 0`) and the
42i form (the Klein tumble fixes the zero) are one statement. The point is not
to make RH wrong but to state it accurately in each frame. -/

/-- RH in strip form. -/
def RHStatement : Prop :=
  ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → s.re = 1 / 2

/-- The 42i form: the Klein tumble fixes every non-trivial zero. -/
def I42Statement : Prop :=
  ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s →
    FortyTwoI.ConjugateWaveClosure.kleinTumble s = s

theorem rh_iff_h_pos : RHStatement ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · intro h s hs
    have hre := h s hs
    unfold FortyTwoI.Analytic.Wobble
    rw [hre]
    norm_num
  · intro h s hs
    exact (FortyTwoI.ConjugateWaveClosure.wobble_eq_zero_iff s).mp (h s hs)

theorem i42_iff_h_pos : I42Statement ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · intro h s hs
    exact (FortyTwoI.ConjugateWaveClosure.kleinTumble_fixes_iff s).mp (h s hs)
  · intro h s hs
    exact (FortyTwoI.ConjugateWaveClosure.kleinTumble_fixes_iff s).mpr (h s hs)

/-- RH and the 42i form are the same statement: the switch between them is
    exact, in both directions. -/
theorem rh_iff_i42 : RHStatement ↔ I42Statement :=
  rh_iff_h_pos.trans i42_iff_h_pos.symm

/-! ## `ζ(1)` and the trivial zeros

`ζ(1)` is a pole, not a zero. The trivial zeros are `ζ(-2k) = 0`, `k ≥ 1`;
they are real, far outside the strip, and their wobble is one explicit formula. -/

theorem riemannZeta_one_ne_zero : riemannZeta 1 ≠ 0 :=
  _root_.riemannZeta_one_ne_zero

/-- The trivial zeros: `ζ(-2k) = 0` for `k ≥ 1`. -/
theorem riemannZeta_neg_two_mul_nat {k : ℕ} (hk : k ≠ 0) :
    riemannZeta (-(2 * (k : ℂ))) = 0 := by
  have h := riemannZeta_neg_nat_eq_bernoulli (2 * k)
  rw [show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring] at h
  rw [h]
  have h2 : Even (2 * k) := ⟨k, by ring⟩
  rw [Even.neg_one_pow h2]
  have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
  have h1 : 1 < 2 * k + 1 := by omega
  rw [bernoulli_eq_zero_of_odd hodd h1]
  simp

/-- The wobble of a trivial zero is one explicit real value: no bridge needed. -/
theorem wobble_trivial_zero (k : ℕ) :
    FortyTwoI.Analytic.Wobble (-(2 * (k : ℂ))) = 2 * k + 1 / 2 := by
  unfold FortyTwoI.Analytic.Wobble
  rw [show (-(2 * (k : ℂ))).re = -(2 * k) by simp]
  rw [abs_of_neg]
  · ring
  · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- A trivial zero is not in the strip, so it is not a non-trivial zero. -/
theorem trivial_zero_not_nontrivial {k : ℕ} (hk : k ≠ 0) :
    ¬ FortyTwoI.Analytic.NontrivialZero (-(2 * (k : ℂ))) := by
  rintro ⟨_, _, hpos, _⟩
  rw [show (-(2 * (k : ℂ))).re = -(2 * k) by simp] at hpos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  linarith

/-- Scaled back by `2k`, every trivial zero sits at the same point `-1`: the
    whole sequence collapses to one address. -/
theorem trivial_zero_normalized {k : ℕ} (hk : k ≠ 0) :
    (-(2 * (k : ℂ))) / (((2 * k : ℕ)) : ℂ) = -1 := by
  have h : (((2 * k : ℕ)) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact mul_ne_zero (by norm_num) hk
  rw [div_eq_iff h]
  push_cast
  ring

/-- That shared address carries wobble `3/2`. -/
theorem wobble_normalized_trivial_zero :
    FortyTwoI.Analytic.Wobble (-1) = 3 / 2 := by
  unfold FortyTwoI.Analytic.Wobble
  norm_num

/-- Set form: the image of the whole trivial-zero sequence under scaling by its
    own magnitude is exactly the singleton `{-1}`. One address, not a family. -/
theorem trivial_zero_address_set :
    {s : ℂ | ∃ k : ℕ, k ≠ 0 ∧ s = (-(2 * (k : ℂ))) / (((2 * k : ℕ)) : ℂ)} = {-1} := by
  ext s
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact trivial_zero_normalized hk
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨1, by norm_num, by norm_num⟩

/-- The Li modulus `‖1 - 1/s‖` is the unit-circle facet of the bridge: it equals
    `1` exactly on the critical line (for `s ≠ 0`). -/
theorem norm_one_sub_inv_eq_one_iff {s : ℂ} (hs : s ≠ 0) :
    ‖1 - 1 / s‖ = 1 ↔ Wobble s = 0 := by
  have h1 : 1 - 1 / s = (s - 1) / s := by
    field_simp
  rw [h1, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hs)]
  constructor
  · intro h
    have h2 : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by rw [h]
    rw [Complex.sq_norm, Complex.sq_norm] at h2
    simp [Complex.normSq] at h2
    unfold Wobble
    have hre : s.re = 1 / 2 := by nlinarith
    rw [hre, sub_self, abs_zero]
  · intro h
    unfold Wobble at h
    have hre : s.re = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp h)
    have h2 : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq]
      nlinarith
    nlinarith [norm_nonneg (s - 1), norm_nonneg s]

/-- The Li kernel term at `s` of order `n`: `1 - (1 - 1/s)^n`. -/
noncomputable def liTerm (s : ℂ) (n : ℕ) : ℂ :=
  1 - (1 - 1 / s) ^ n

/-- On the unit circle the Li kernel has nonnegative real part:
    `Re (1 - z^n) = 1 - cos (n θ) ≥ 0` when `‖z‖ = 1`. -/
theorem liTerm_re_nonneg {s : ℂ} {n : ℕ} (hs : ‖1 - 1 / s‖ = 1) :
    0 ≤ (liTerm s n).re := by
  unfold liTerm
  have hpow : ‖(1 - 1 / s) ^ n‖ = 1 := by rw [norm_pow, hs, one_pow]
  have hre : ((1 - 1 / s) ^ n).re ≤ 1 := by
    have := Complex.re_le_norm ((1 - 1 / s) ^ n)
    rwa [hpow] at this
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Under zero wobble, every Li kernel term has nonnegative real part: the easy
    direction of Li's criterion at a single zero. -/
theorem liTerm_re_nonneg_of_wobble_zero {s : ℂ} (hs : s ≠ 0) (hw : Wobble s = 0)
    (n : ℕ) :
    0 ≤ (liTerm s n).re :=
  liTerm_re_nonneg ((norm_one_sub_inv_eq_one_iff hs).mpr hw)

/-- The finite-sum form: a Li sum over any on-line zero multiset is
    nonnegative. The infinite Li sum over ζ's zeros needs a zero-counting
    measure, which is not yet formalized. -/
theorem liSum_re_nonneg (zeros : Finset ℂ) (h0 : ∀ ρ ∈ zeros, ρ ≠ 0)
    (h : ∀ ρ ∈ zeros, Wobble ρ = 0) (n : ℕ) :
    0 ≤ (∑ ρ ∈ zeros, liTerm ρ n).re := by
  have hre : ∀ zeros : Finset ℂ,
      (∑ ρ ∈ zeros, liTerm ρ n).re = ∑ ρ ∈ zeros, (liTerm ρ n).re := by
    intro zeros
    induction zeros using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
  rw [hre zeros]
  exact Finset.sum_nonneg fun ρ hρ => liTerm_re_nonneg_of_wobble_zero (h0 ρ hρ) (h ρ hρ) n

/-- The Li coefficient `λ_n` as the (conditionally convergent) sum of the Li
    kernel over the non-trivial zeros. Convergence is the open analytic
    question; as a `tsum` the coefficient is well-defined regardless. -/
noncomputable def liCoeff (n : ℕ) : ℂ :=
  ∑' ρ : {ρ : ℂ // FortyTwoI.Analytic.NontrivialZero ρ}, liTerm ρ.1 n

/-- Li's easy direction in `tsum` form: under zero wobble and summability, the
    Li coefficient has nonnegative real part. -/
theorem liCoeff_re_nonneg {n : ℕ}
    (h : ∀ ρ : {ρ : ℂ // FortyTwoI.Analytic.NontrivialZero ρ}, Wobble ρ.1 = 0)
    (hs : Summable fun ρ : {ρ : ℂ // FortyTwoI.Analytic.NontrivialZero ρ} =>
      liTerm ρ.1 n) :
    0 ≤ (liCoeff n).re := by
  rw [liCoeff, Complex.re_tsum hs]
  apply tsum_nonneg
  intro ρ
  apply liTerm_re_nonneg_of_wobble_zero
  · intro h0
    have hpos : 0 < ρ.1.re := ρ.2.2.2.1
    rw [h0] at hpos
    simp at hpos
  · exact h ρ

/-- The order-one Li pair telescopes to the weight `1/(ρ(1-ρ))`: this is the
    quantity whose absolute summability (`Σ 1/‖ρ(1-ρ)‖ < ∞`, a consequence of
    `N(T) = O(T log T)`) makes the Li series converge. -/
theorem liPair_one (ρ : ℂ) (hρ : ρ ≠ 0) (h1 : 1 - ρ ≠ 0) :
    liTerm ρ 1 + liTerm (1 - ρ) 1 = 1 / (ρ * (1 - ρ)) := by
  unfold liTerm
  simp only [pow_one]
  field_simp
  ring

/-- Summability transfer: a summable paired weight gives a summable order-one
    Li pair series. -/
theorem summable_liPair_one {ρ : ℕ → ℂ} (hρ : ∀ k, ρ k ≠ 0) (h1 : ∀ k, 1 - ρ k ≠ 0)
    (hsum : Summable fun k => 1 / (ρ k * (1 - ρ k))) :
    Summable fun k => liTerm (ρ k) 1 + liTerm (1 - ρ k) 1 := by
  simpa only [liPair_one _ (hρ _) (h1 _)] using hsum

/-- On the unit circle the paired Li kernel has nonnegative real part:
    `2 - z^n - z⁻ⁿ = 2 - 2·cos(nθ)`. This is the mirror of `liTerm_re_nonneg`
    and the reason a pair can only violate Li positivity off the circle. -/
theorem liPair_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    0 ≤ (2 - z ^ n - z⁻¹ ^ n).re := by
  have hconj : z⁻¹ = starRingEnd ℂ z := Complex.inv_eq_conj hz
  have hpow : z⁻¹ ^ n = starRingEnd ℂ (z ^ n) := by
    rw [hconj, map_pow]
  have hnorm : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hre : (z ^ n).re ≤ 1 := by
    have := Complex.re_le_norm (z ^ n)
    rwa [hnorm] at this
  rw [hpow]
  have h2 : (2 : ℂ).re = 2 := by norm_num
  simp only [Complex.sub_re, h2, Complex.conj_re]
  linarith

/-- The general-`n` Li pair bound: on the unit circle the paired kernel is the
    squared distance to `1`, `(1 - z^n) + (1 - z̄^n) = |1 - z^n|²`, and the
    geometric sum gives `|1 - z^n| ≤ n·|1 - z|`. Squaring yields the quadratic
    bound `‖pair n‖ ≤ n²·‖1 - z‖²`. -/
theorem liPair_norm_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(1 - z ^ n) + (1 - starRingEnd ℂ (z ^ n))‖ ≤ (n : ℝ) ^ 2 * ‖1 - z‖ ^ 2 := by
  have hgeom : 1 - z ^ n = (1 - z) * (∑ k ∈ Finset.range n, z ^ k) := by
    have h := geom_sum_mul z n
    -- h : (∑ k ∈ range n, z^k) * (z - 1) = z^n - 1
    calc 1 - z ^ n = -(z ^ n - 1) := by ring
      _ = -((∑ k ∈ Finset.range n, z ^ k) * (z - 1)) := by rw [h]
      _ = (1 - z) * (∑ k ∈ Finset.range n, z ^ k) := by ring
  have hS : ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ (n : ℝ) := by
    calc ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ∑ k ∈ Finset.range n, ‖z ^ k‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_pow, hz, one_pow]
      _ = (n : ℝ) := by simp
  have hA : ‖1 - z ^ n‖ ≤ (n : ℝ) * ‖1 - z‖ := by
    rw [hgeom, norm_mul]
    calc ‖1 - z‖ * ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ‖1 - z‖ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = (n : ℝ) * ‖1 - z‖ := by ring
  have hnorm : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hpairnorm : ‖(1 - z ^ n) + (1 - starRingEnd ℂ (z ^ n))‖ =
      ‖1 - z ^ n‖ ^ 2 := by
    have h := Complex.mul_conj' (1 - z ^ n)
    have hz' : (z ^ n) * starRingEnd ℂ (z ^ n) = 1 := by
      rw [Complex.mul_conj']
      norm_num [hnorm]
    have h1 : (1 - starRingEnd ℂ (z ^ n)) = starRingEnd ℂ (1 - z ^ n) := by
      simp
    have heq : (1 - z ^ n) + (1 - starRingEnd ℂ (z ^ n)) =
        (1 - z ^ n) * starRingEnd ℂ (1 - z ^ n) := by
      rw [h1]
      have h2 : starRingEnd ℂ (1 - z ^ n) = 1 - starRingEnd ℂ (z ^ n) := by
        simp
      rw [h2]
      linear_combination -hz'
    rw [heq, h, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  rw [hpairnorm]
  calc ‖1 - z ^ n‖ ^ 2 ≤ ((n : ℝ) * ‖1 - z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hA 2
    _ = (n : ℝ) ^ 2 * ‖1 - z‖ ^ 2 := by ring

/-- Pair summability from a zero weight, under the unit-circle hypothesis: if
    `‖1 - 1/ρ k‖ = 1` (the zero is on the line) and `Σ ‖ρ k‖⁻²` converges, the
    paired Li series is summable at every order, by L1 and comparison. The
    unit-circle hypothesis is essential: without it `liTerm` grows linearly in
    `k` for an enumeration such as `ρ k = k`, whose `Σ ‖ρ‖⁻²` still converges. -/
theorem summable_liPair_of_unit {ρ : ℕ → ℂ} (hρ0 : ∀ k, ρ k ≠ 0)
    (hρ1 : ∀ k, ρ k ≠ 1)
    (hunit : ∀ k, ‖1 - 1 / ρ k‖ = 1)
    (hsum : Summable fun k => (‖ρ k‖ ^ 2)⁻¹) (n : ℕ) :
    Summable fun k => liTerm (ρ k) n + liTerm (1 - ρ k) n := by
  have hbound : ∀ k, ‖liTerm (ρ k) n + liTerm (1 - ρ k) n‖ ≤
      (n : ℝ) ^ 2 * (‖ρ k‖ ^ 2)⁻¹ := by
    intro k
    have hz1 : ‖1 - 1 / ρ k‖ = 1 := hunit k
    have hident : 1 - 1 / (1 - ρ k) = starRingEnd ℂ (1 - 1 / ρ k) := by
      rw [← Complex.inv_eq_conj hz1]
      have h1 : ρ k ≠ 0 := hρ0 k
      have h2 : 1 - ρ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ1 k))
      rw [show 1 - 1 / (1 - ρ k) = -ρ k / (1 - ρ k) by field_simp; ring]
      rw [show 1 - 1 / ρ k = (ρ k - 1) / ρ k by field_simp]
      rw [inv_div]
      have h3 : (-1 + ρ k) ≠ 0 := by
        intro h
        exact h2 (by linear_combination -h)
      field_simp
      have h4 : ρ k - 1 ≠ 0 := by
        intro h
        exact h2 (by linear_combination -h)
      field_simp
      ring
    have hpair : liTerm (ρ k) n + liTerm (1 - ρ k) n =
        (1 - (1 - 1 / ρ k) ^ n) +
          (1 - starRingEnd ℂ ((1 - 1 / ρ k) ^ n)) := by
      unfold liTerm
      rw [hident, map_pow]
    rw [hpair]
    have h := liPair_norm_le hz1 n
    have hdist : ‖1 - (1 - 1 / ρ k)‖ = (‖ρ k‖)⁻¹ := by
      have : (1 : ℂ) - (1 - 1 / ρ k) = (ρ k)⁻¹ := by ring
      rw [this, norm_inv]
    rw [hdist] at h
    calc ‖(1 - (1 - 1 / ρ k) ^ n) + (1 - starRingEnd ℂ ((1 - 1 / ρ k) ^ n))‖
        ≤ (n : ℝ) ^ 2 * ((‖ρ k‖)⁻¹) ^ 2 := h
      _ = (n : ℝ) ^ 2 * (‖ρ k‖ ^ 2)⁻¹ := by rw [inv_pow]
  exact Summable.of_norm_bounded (hsum.mul_left ((n : ℝ) ^ 2)) hbound

/-- Z1: a zero-counting function with `N(T) ≤ c·T·log T` makes `Σ ‖ρ‖⁻²`
    summable. Thedyadic shells `2^j ≤ ‖ρ‖ < 2^{j+1}` hold at most `N (2^{j+1})`
    points, each contributing at most `4^{-j}`. -/
theorem summable_inv_sq_of_count {ρ : ℕ → ℂ} {N : ℝ → ℕ} {c : ℝ}
    (hρ : ∀ k, 1 ≤ ‖ρ k‖) (hc : 0 < c)
    (hcount : ∀ T : ℝ, ∃ s : Finset ℕ, (∀ k, ‖ρ k‖ ≤ T → k ∈ s) ∧ s.card ≤ N T)
    (hN : ∀ T : ℝ, 1 ≤ T → (N T : ℝ) ≤ c * T * Real.log T) :
    Summable fun k => ((‖ρ k‖) ^ 2)⁻¹ := by
  let J : ℕ → ℕ := fun k => Nat.log 2 ⌊‖ρ k‖⌋₊
  have hfloor0 : ∀ k, ⌊‖ρ k‖⌋₊ ≠ 0 := by
    intro k
    have h1 : (1 : ℝ) ≤ ‖ρ k‖ := hρ k
    have : 0 < ⌊‖ρ k‖⌋₊ := Nat.floor_pos.mpr h1
    omega
  have hJ_low : ∀ k, (2 : ℝ) ^ (J k) ≤ ‖ρ k‖ := by
    intro k
    have h1 : (2 : ℕ) ^ (J k) ≤ ⌊‖ρ k‖⌋₊ := Nat.pow_log_le_self 2 (hfloor0 k)
    have h2 : (⌊‖ρ k‖⌋₊ : ℝ) ≤ ‖ρ k‖ := Nat.floor_le (norm_nonneg _)
    calc (2:ℝ) ^ (J k) = ((2:ℕ) ^ (J k) : ℝ) := by push_cast; ring
      _ ≤ (⌊‖ρ k‖⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ ‖ρ k‖ := h2
  have hJ_high : ∀ k, ‖ρ k‖ < (2 : ℝ) ^ (J k + 1) := by
    intro k
    have h1 : ⌊‖ρ k‖⌋₊ < 2 ^ (J k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ‖ρ k‖ < (⌊‖ρ k‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊‖ρ k‖⌋₊ : ℝ) + 1 ≤ (2:ℝ) ^ (J k + 1) := by
      have h4 : ((⌊‖ρ k‖⌋₊ : ℕ) + 1 : ℝ) ≤ ((2:ℕ)^(J k + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h1
      push_cast at h4 ⊢
      linarith
    linarith
  have ha_le : ∀ k, ((‖ρ k‖) ^ 2)⁻¹ ≤ (4:ℝ)⁻¹ ^ (J k) := by
    intro k
    have hpow : (4:ℝ) ^ (J k) ≤ ‖ρ k‖ ^ 2 := by
      calc (4:ℝ) ^ (J k) = ((2:ℝ) ^ (J k)) ^ 2 := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ‖ρ k‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hJ_low k) 2
    have hk0 : (0:ℝ) < ‖ρ k‖ := by linarith [hρ k]
    calc ((‖ρ k‖) ^ 2)⁻¹ ≤ ((4:ℝ) ^ (J k))⁻¹ :=
          (inv_le_inv₀ (pow_pos hk0 2) (by positivity)).mpr hpow
      _ = (4:ℝ)⁻¹ ^ (J k) := (inv_pow _ _).symm
  have hfiber : ∀ (j n : ℕ), ((Finset.range n).filter fun k => J k = j).card ≤
      N ((2:ℝ) ^ (j + 1)) := by
    intro j n
    obtain ⟨s, hs, hsc⟩ := hcount ((2:ℝ) ^ (j + 1))
    refine (Finset.card_le_card ?_).trans hsc
    intro k hk
    rw [Finset.mem_filter] at hk
    apply hs
    have h := hJ_high k
    rw [hk.2] at h
    exact h.le
  apply summable_of_sum_range_le (fun k => by positivity)
  intro n
  have hsumm2 : Summable fun j : ℕ => (j:ℝ) * ((1:ℝ)/2) ^ j :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := ((1:ℝ)/2)) (by norm_num)).summable
  have hsumm3 : Summable fun j : ℕ => ((1:ℝ)/2) ^ j :=
    (hasSum_geometric_of_norm_lt_one (ξ := ((1:ℝ)/2)) (by norm_num)).summable
  have hsumm1 : Summable fun j : ℕ => ((j:ℝ) + 1) * ((1:ℝ)/2) ^ j := by
    refine (hsumm2.add hsumm3).congr (fun j => ?_)
    ring
  have htsum : ∑' j : ℕ, ((j:ℝ) + 1) * ((1:ℝ)/2) ^ j = 4 := by
    have h1 : ∑' j : ℕ, (j:ℝ) * ((1:ℝ)/2) ^ j = ((1:ℝ)/2) / (1 - (1:ℝ)/2) ^ 2 :=
      tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)
    have h2 : ∑' j : ℕ, ((1:ℝ)/2) ^ j = (1 - (1:ℝ)/2)⁻¹ :=
      tsum_geometric_of_norm_lt_one (by norm_num)
    have hsplit : (fun j : ℕ => ((j:ℝ) + 1) * ((1:ℝ)/2) ^ j)
        = fun j : ℕ => (j:ℝ) * ((1:ℝ)/2) ^ j + ((1:ℝ)/2) ^ j := by
      funext j
      ring
    rw [hsplit, hsumm2.tsum_add hsumm3]
    rw [h1, h2]
    norm_num
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.range n).image J)
    (g := J) (s := Finset.range n)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    (fun k => ((‖ρ k‖) ^ 2)⁻¹)]
  calc ∑ j ∈ (Finset.range n).image J,
        ∑ k ∈ (Finset.range n).filter (fun k => J k = j), ((‖ρ k‖) ^ 2)⁻¹
      ≤ ∑ j ∈ (Finset.range n).image J,
          (N ((2:ℝ) ^ (j + 1)) : ℝ) * (4:ℝ)⁻¹ ^ j := by
        apply Finset.sum_le_sum
        intro j _
        calc ∑ k ∈ (Finset.range n).filter (fun k => J k = j), ((‖ρ k‖) ^ 2)⁻¹
            ≤ ∑ k ∈ (Finset.range n).filter (fun k => J k = j), (4:ℝ)⁻¹ ^ j := by
              apply Finset.sum_le_sum
              intro k hk
              rw [Finset.mem_filter] at hk
              rw [← hk.2]
              exact ha_le k
          _ = (((Finset.range n).filter (fun k => J k = j)).card : ℝ) * (4:ℝ)⁻¹ ^ j := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N ((2:ℝ) ^ (j + 1)) : ℝ) * (4:ℝ)⁻¹ ^ j := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hfiber j n
    _ ≤ ∑ j ∈ (Finset.range n).image J,
          (c * (2:ℝ) ^ (j + 1) * Real.log ((2:ℝ) ^ (j + 1))) * (4:ℝ)⁻¹ ^ j := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right (hN _ ?_) (by positivity)
        exact one_le_pow₀ (by norm_num)
    _ = c * 2 * Real.log 2 * ∑ j ∈ (Finset.range n).image J,
          (((j:ℝ) + 1) * ((1:ℝ)/2) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.log_pow]
        push_cast
        have h4 : ((4:ℝ)⁻¹) ^ j = (((1:ℝ)/2) ^ j * ((1:ℝ)/2) ^ j) := by
          rw [← mul_pow]
          norm_num
        rw [h4, pow_succ]
        have h5 : (2:ℝ)^j * (((1:ℝ)/2)^j * ((1:ℝ)/2)^j) = ((1:ℝ)/2)^j := by
          have h6 : (2:ℝ)^j * ((1:ℝ)/2)^j = 1 := by
            rw [← mul_pow]
            norm_num
          calc (2:ℝ)^j * (((1:ℝ)/2)^j * ((1:ℝ)/2)^j)
              = ((2:ℝ)^j * ((1:ℝ)/2)^j) * ((1:ℝ)/2)^j := by ring
            _ = ((1:ℝ)/2)^j := by rw [h6, one_mul]
        linear_combination c * 2 * ((j:ℝ) + 1) * Real.log 2 * h5
    _ ≤ c * 2 * Real.log 2 * 4 := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg hc.le (by norm_num)) (Real.log_nonneg (by norm_num)))
        calc ∑ j ∈ (Finset.range n).image J, (((j:ℝ) + 1) * ((1:ℝ)/2) ^ j)
            ≤ ∑' j : ℕ, ((j:ℝ) + 1) * ((1:ℝ)/2) ^ j :=
              hsumm1.sum_le_tsum _ (fun _ _ => by positivity)
          _ = 4 := htsum
    _ = 8 * c * Real.log 2 := by ring

/-- Z1 corollary: the pair weight `Σ ‖ρ(1-ρ)‖⁻¹` is summable. The count bound
    makes the moduli unbounded, so eventually `‖1 - ρ‖ ≥ ‖ρ‖ / 2`. -/
theorem summable_inv_mul_of_count {ρ : ℕ → ℂ} {N : ℝ → ℕ} {c : ℝ}
    (hρ : ∀ k, 1 ≤ ‖ρ k‖) (hc : 0 < c)
    (hcount : ∀ T : ℝ, ∃ s : Finset ℕ, (∀ k, ‖ρ k‖ ≤ T → k ∈ s) ∧ s.card ≤ N T)
    (hN : ∀ T : ℝ, 1 ≤ T → (N T : ℝ) ≤ c * T * Real.log T) :
    Summable fun k => (‖ρ k * (1 - ρ k)‖)⁻¹ := by
  have hsum := summable_inv_sq_of_count hρ hc hcount hN
  have hev : ∀ᶠ k in Filter.atTop, (2:ℝ) ≤ ‖ρ k‖ := by
    have h := hsum.tendsto_atTop_zero.eventually
      (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ) ∈ Set.Iio (1/4)))
    filter_upwards [h] with k hk
    have h1 : (0:ℝ) < ‖ρ k‖ ^ 2 := by
      have := hρ k
      positivity
    have h2 : (4:ℝ) < ‖ρ k‖ ^ 2 := by
      have := (inv_lt_inv₀ h1 (by norm_num : (0:ℝ) < 4)).mp (by simpa using hk)
      simpa using this
    nlinarith [hρ k]
  apply Summable.of_norm_bounded_eventually_nat (g := fun k => 2 * (‖ρ k‖ ^ 2)⁻¹)
  · exact hsum.mul_left 2
  · filter_upwards [hev] with k hk
    have hk0 : (0:ℝ) < ‖ρ k‖ := by linarith
    have h1m : ‖ρ k‖ / 2 ≤ ‖1 - ρ k‖ := by
      have h2 : ‖ρ k‖ ≤ 1 + ‖1 - ρ k‖ := by
        have h3 : ρ k = 1 - (1 - ρ k) := by ring
        nth_rewrite 1 [h3]
        calc ‖1 - (1 - ρ k)‖ ≤ ‖(1:ℂ)‖ + ‖1 - ρ k‖ := norm_sub_le _ _
          _ = 1 + ‖1 - ρ k‖ := by simp
      linarith
    have hprod : ‖ρ k‖ ^ 2 / 2 ≤ ‖ρ k‖ * ‖1 - ρ k‖ := by
      calc ‖ρ k‖ ^ 2 / 2 = ‖ρ k‖ * (‖ρ k‖ / 2) := by ring
        _ ≤ ‖ρ k‖ * ‖1 - ρ k‖ := mul_le_mul_of_nonneg_left h1m hk0.le
    have hgoal : (‖ρ k‖ * ‖1 - ρ k‖)⁻¹ ≤ 2 * (‖ρ k‖ ^ 2)⁻¹ := by
      calc (‖ρ k‖ * ‖1 - ρ k‖)⁻¹ ≤ (‖ρ k‖ ^ 2 / 2)⁻¹ :=
            (inv_le_inv₀ (mul_pos hk0 (by linarith)) (half_pos (pow_pos hk0 2))).mpr hprod
        _ = 2 * (‖ρ k‖ ^ 2)⁻¹ := by
            rw [show ‖ρ k‖ ^ 2 / 2 = 2⁻¹ * ‖ρ k‖ ^ 2 by ring, mul_inv]
            norm_num
    simpa [norm_mul] using hgoal

/-- L3 witness: the plan's required lemma "`‖z‖ ≠ 1` ⇒ eventually
    `Re (2 - zⁿ - z⁻ⁿ) < 0`" is false. At `z = -2` the odd powers give a
    positive real part, so the negative values (the even powers) are frequent,
    not eventual. The general case needs the density of `{nθ}`, which is not
    formalized. -/
theorem liPair_re_odd_neg_two (m : ℕ) :
    0 < (2 - (-2 : ℂ) ^ (2 * m + 1) - (-2 : ℂ)⁻¹ ^ (2 * m + 1)).re := by
  have hodd : Odd (2 * m + 1) := ⟨m, by ring⟩
  have h1 : (-2 : ℂ) ^ (2 * m + 1) = -((2 : ℂ) ^ (2 * m + 1)) := by
    rw [show (-2 : ℂ) = -(2 : ℂ) by norm_num, hodd.neg_pow]
  have h2 : (-2 : ℂ)⁻¹ ^ (2 * m + 1) = -(((2 : ℂ) ^ (2 * m + 1))⁻¹) := by
    rw [show (-2 : ℂ)⁻¹ = -((2 : ℂ)⁻¹) by norm_num, hodd.neg_pow, inv_pow]
  rw [h1, h2, sub_neg_eq_add, sub_neg_eq_add]
  have hcast : ((2:ℂ) ^ (2 * m + 1)) = Complex.ofReal ((2:ℝ) ^ (2 * m + 1)) := by
    rw [Complex.ofReal_pow]
    norm_num
  rw [hcast, ← Complex.ofReal_inv]
  rw [show (2:ℂ) + Complex.ofReal ((2:ℝ) ^ (2 * m + 1)) +
      Complex.ofReal (((2:ℝ) ^ (2 * m + 1))⁻¹) =
      Complex.ofReal (2 + (2:ℝ) ^ (2 * m + 1) + ((2:ℝ) ^ (2 * m + 1))⁻¹) by
    rw [show (2:ℂ) = Complex.ofReal 2 by norm_num]
    push_cast
    ring]
  rw [Complex.ofReal_re]
  have hN : (0:ℝ) < (2:ℝ) ^ (2 * m + 1) := by positivity
  have := add_pos hN (inv_pos.mpr hN)
  linarith

theorem liPair_re_even_neg_two (m : ℕ) :
    (2 - (-2 : ℂ) ^ (2 * m + 2) - (-2 : ℂ)⁻¹ ^ (2 * m + 2)).re < 0 := by
  have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  have h1 : (-2 : ℂ) ^ (2 * m + 2) = (2 : ℂ) ^ (2 * m + 2) := by
    rw [show (-2 : ℂ) = -(2 : ℂ) by norm_num, heven.neg_pow]
  have h2 : (-2 : ℂ)⁻¹ ^ (2 * m + 2) = (((2 : ℂ) ^ (2 * m + 2))⁻¹) := by
    rw [show (-2 : ℂ)⁻¹ = -((2 : ℂ)⁻¹) by norm_num, heven.neg_pow, inv_pow]
  rw [h1, h2]
  have hcast : ((2:ℂ) ^ (2 * m + 2)) = Complex.ofReal ((2:ℝ) ^ (2 * m + 2)) := by
    rw [Complex.ofReal_pow]
    norm_num
  rw [hcast, ← Complex.ofReal_inv]
  rw [show (2:ℂ) - Complex.ofReal ((2:ℝ) ^ (2 * m + 2)) -
      Complex.ofReal (((2:ℝ) ^ (2 * m + 2))⁻¹) =
      Complex.ofReal (2 - (2:ℝ) ^ (2 * m + 2) - ((2:ℝ) ^ (2 * m + 2))⁻¹) by
    rw [show (2:ℂ) = Complex.ofReal 2 by norm_num]
    push_cast
    ring]
  rw [Complex.ofReal_re]
  have h4 : (4:ℝ) ≤ (2:ℝ) ^ (2 * m + 2) := by
    calc (4:ℝ) = (2:ℝ) ^ 2 := by norm_num
      _ ≤ (2:ℝ) ^ (2 * m + 2) := by
          apply pow_le_pow_right₀ (by norm_num) (by omega)
  have hN : (0:ℝ) < (2:ℝ) ^ (2 * m + 2) := by positivity
  have hinv : ((2:ℝ) ^ (2 * m + 2))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hN]
    linarith
  have hinvpos : (0:ℝ) < ((2:ℝ) ^ (2 * m + 2))⁻¹ := inv_pos.mpr hN
  linarith

theorem not_eventually_liPair_re_neg :
    ¬ ∀ᶠ n : ℕ in Filter.atTop,
      (2 - (-2 : ℂ) ^ n - (-2 : ℂ)⁻¹ ^ n).re < 0 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have := hN (2 * N + 1) (by omega)
  exact absurd this (not_lt.mpr (liPair_re_odd_neg_two N).le)

theorem frequently_liPair_re_neg :
    ∃ᶠ n : ℕ in Filter.atTop,
      (2 - (-2 : ℂ) ^ n - (-2 : ℂ)⁻¹ ^ n).re < 0 := by
  rw [Filter.frequently_atTop]
  intro N
  exact ⟨2 * N + 2, by omega, liPair_re_even_neg_two N⟩


/-- Rotation density: for any angle `θ`, `cos (nθ) ≥ 1/2` happens arbitrarily far
    out. If `θ/2π` is rational the multiples return to `0`; otherwise the
    `ℕ`-multiples are dense on the circle (`AddCircle.denseRange_zsmul_iff` plus
    `denseRange_zsmul_iff_nsmul`). -/
theorem frequently_cos_nat_mul_ge (θ : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop, (1/2 : ℝ) ≤ Real.cos ((n : ℝ) * θ) := by
  rw [Filter.frequently_atTop]
  intro N
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  haveI : Fact (0 < 2 * Real.pi) := ⟨hp⟩
  let a : AddCircle (2 * Real.pi) := (θ : AddCircle (2 * Real.pi))
  let V : Set (AddCircle (2 * Real.pi)) :=
    (↑) '' Set.Ioo (-(Real.pi/3) - N*θ) (Real.pi/3 - N*θ)
  have hVopen : IsOpen V :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hVne : V.Nonempty :=
    ⟨_, -N*θ, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
  rcases eq_or_ne (addOrderOf a) 0 with h | h
  · -- irrational rotation: the ℕ-multiples are dense
    have hdZ : DenseRange (fun m : ℤ => m • a) := AddCircle.denseRange_zsmul_iff.mpr h
    have hdN : DenseRange (fun n : ℕ => n • a) := denseRange_zsmul_iff_nsmul.mp hdZ
    obtain ⟨n, hn⟩ := hdN.exists_mem_open hVopen hVne
    obtain ⟨t, ht, hteq⟩ := hn
    have hna : n • a = (((n:ℝ) * θ) : AddCircle (2 * Real.pi)) := by
      rw [show a = ((θ:ℝ) : AddCircle (2*Real.pi)) from rfl, ← AddCircle.coe_nsmul,
        nsmul_eq_mul]
    have hcong : (((n:ℝ) * θ) : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
      rw [← hna, hteq]
    have hzero : ((n:ℝ)*θ - t) = ((n:ℝ)*θ - t) := rfl
    have hsub : (↑((n:ℝ)*θ - t) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, hcong, sub_self]
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hsub
    have hj' : (n:ℝ)*θ = t + (j:ℝ)*(2*Real.pi) := by
      have hjc : (j:ℤ) • (2*Real.pi) = (j:ℝ)*(2*Real.pi) := by
        push_cast
        ring
      rw [hjc] at hj
      linarith
    refine ⟨n + N, by omega, ?_⟩
    have hidx : ((n + N : ℕ) : ℝ) * θ = (t + N*θ) + (j:ℝ)*(2*Real.pi) := by
      rw [Nat.cast_add, add_mul, hj']
      ring
    rw [hidx, Real.cos_add_int_mul_two_pi, ← Real.cos_pi_div_three]
    have hu1 : -(Real.pi/3) < t + N*θ := by linarith [ht.1]
    have hu2 : t + N*θ < Real.pi/3 := by linarith [ht.2]
    rcases le_total 0 (t + N*θ) with h0 | h0
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hu2).le
    · rw [← Real.cos_neg (t + N*θ)]
      exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)).le
  · -- finite order: the multiples come back to zero
    have h1 : 1 ≤ addOrderOf a := Nat.one_le_iff_ne_zero.mpr h
    have hper : (addOrderOf a * N) • a = 0 := by
      rw [mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    refine ⟨addOrderOf a * N, by nlinarith, ?_⟩
    have hna : ((addOrderOf a * N) • a) =
        ((((addOrderOf a * N : ℕ)) : ℝ) * θ : AddCircle (2*Real.pi)) := by
      rw [show a = ((θ:ℝ) : AddCircle (2*Real.pi)) from rfl, ← AddCircle.coe_nsmul,
        nsmul_eq_mul]
    have hzero : ((((addOrderOf a * N : ℕ)) : ℝ) * θ : AddCircle (2*Real.pi)) = 0 := by
      rw [← hna, hper]
    rw [← Real.cos_pi_div_three]
    have hcos1 : Real.cos ((((addOrderOf a * N : ℕ)) : ℝ) * θ) = 1 := by
      obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hzero
      have hjc : (j:ℤ) • (2*Real.pi) = (j:ℝ)*(2*Real.pi) := by
        push_cast
        ring
      rw [hjc] at hj
      have : (((addOrderOf a * N : ℕ)) : ℝ) * θ = (j:ℝ)*(2*Real.pi) := by linarith
      rw [this, Real.cos_int_mul_two_pi]
    rw [hcos1]
    norm_num


/-! ## The trivial zeros as a baseline

The trivial zeros `-2k` and their functional-equation partners `1 + 2k` are
explicit, so their Li contribution is a known real series. It is nonpositive:
it is a baseline an off-line pair has to overcome, not a source of positivity.
-/

theorem liTerm_ofReal (r : ℝ) (n : ℕ) :
    liTerm (Complex.ofReal r) n = Complex.ofReal (1 - (1 - 1 / r) ^ n) := by
  unfold liTerm
  rw [show (1:ℂ) - 1 / Complex.ofReal r = Complex.ofReal (1 - 1 / r) by
    rw [show (1:ℂ) = Complex.ofReal 1 by norm_num]
    rw [← Complex.ofReal_div, ← Complex.ofReal_sub]]
  rw [show (1:ℂ) = Complex.ofReal 1 by norm_num, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub]

theorem cast_two_mul (k : ℕ) : Complex.ofReal (2*(k:ℝ)) = 2*(k:ℂ) := by norm_cast

theorem cast_one_add_two_mul (k : ℕ) :
    Complex.ofReal (1 + 2*(k:ℝ)) = 1 + 2*(k:ℂ) := by norm_cast

theorem liTerm_pair_trivial (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    liTerm (-(2*(k:ℂ))) n + liTerm (1 + 2*(k:ℂ)) n =
      Complex.ofReal (2 - ((2*(k:ℝ)+1)/(2*k))^n - ((2*k)/(2*(k:ℝ)+1))^n) := by
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have h1 : (-(2*(k:ℂ))) = Complex.ofReal (-(2*(k:ℝ))) := by
    rw [show (-(2*(k:ℝ))) = -(2*(k:ℝ)) by ring, Complex.ofReal_neg, cast_two_mul]
  have h2 : (1 + 2*(k:ℂ)) = Complex.ofReal (1 + 2*(k:ℝ)) := by
    rw [cast_one_add_two_mul]
  rw [h1, h2, liTerm_ofReal, liTerm_ofReal, ← Complex.ofReal_add]
  congr 1
  have hA : (1:ℝ) - 1 / (-(2*(k:ℝ))) = (2*(k:ℝ)+1)/(2*k) := by
    field_simp
    ring
  have hB : (1:ℝ) - 1 / (1 + 2*(k:ℝ)) = (2*k)/(2*(k:ℝ)+1) := by
    field_simp
    ring
  rw [hA, hB]
  ring

theorem two_sub_pow_sub_inv_pow_nonpos {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    2 - a ^ n - (a⁻¹) ^ n ≤ 0 := by
  have ht : 0 < a ^ n := pow_pos (by linarith) n
  have h1 : a ^ n * (a ^ n)⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  rw [inv_pow]
  nlinarith [sq_nonneg (a ^ n - 1), ht, h1, inv_pos.mpr ht]

theorem liTerm_pair_trivial_re_nonpos (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    (liTerm (-(2*(k:ℂ))) n + liTerm (1 + 2*(k:ℂ)) n).re ≤ 0 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [liTerm_pair_trivial k hk n, Complex.ofReal_re]
  have ha : (1:ℝ) ≤ (2*(k:ℝ)+1)/(2*k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb : ((2*k)/(2*(k:ℝ)+1)) = ((2*(k:ℝ)+1)/(2*k))⁻¹ := by
    rw [inv_div]
  rw [hb]
  exact two_sub_pow_sub_inv_pow_nonpos ha n

/-- L3 corrected, general form: off the unit circle (and away from `0`), the
    paired Li kernel has negative real part arbitrarily far out. Density gives
    `cos (nθ) ≥ 1/2` frequently, while `‖z‖ⁿ + ‖z‖⁻ⁿ` grows, so
    `Re (2 - zⁿ - z⁻ⁿ) = 2 - cos (nθ)(‖z‖ⁿ + ‖z‖⁻ⁿ)` is eventually negative on
    that subsequence. -/
theorem frequently_liPair_re_neg_of_norm_ne_one {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≠ 1) :
    ∃ᶠ n : ℕ in Filter.atTop, (2 - z ^ n - (z⁻¹) ^ n).re < 0 := by
  have hr0 : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  have hzdecomp : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (z.arg * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hpow : ∀ n : ℕ, z ^ n =
      (((‖z‖ ^ n : ℝ)) : ℂ) * Complex.exp (↑((n:ℝ) * z.arg) * Complex.I) := by
    intro n
    nth_rewrite 1 [hzdecomp]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · exact (Complex.ofReal_pow _ _).symm
    · congr 1
      push_cast
      ring
  have hinvpow : ∀ n : ℕ, ((z⁻¹) ^ n) =
      (((‖z‖⁻¹ ^ n : ℝ)) : ℂ) * Complex.exp (-(↑((n:ℝ) * z.arg)) * Complex.I) := by
    intro n
    have hinv : z⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * Complex.exp (-z.arg * Complex.I) := by
      nth_rewrite 1 [hzdecomp]
      rw [mul_inv]
      rw [show (((‖z‖ : ℝ) : ℂ)⁻¹) = ((‖z‖⁻¹ : ℝ) : ℂ) by
        rw [Complex.ofReal_inv]]
      rw [show (Complex.exp (z.arg * Complex.I))⁻¹ = Complex.exp (-z.arg * Complex.I) by
        rw [← Complex.exp_neg]
        congr 1
        ring]
    nth_rewrite 1 [hinv]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · exact (Complex.ofReal_pow _ _).symm
    · congr 1
      push_cast
      ring
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 4 < ‖z‖ ^ n + (‖z‖⁻¹) ^ n := by
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hr0).mpr h
      have ht := tendsto_pow_atTop_atTop_of_one_lt h1
      filter_upwards [ht.eventually (Filter.eventually_gt_atTop 4)] with n hn
      have h0 : (0:ℝ) ≤ ‖z‖ ^ n := by positivity
      linarith
    · have ht := tendsto_pow_atTop_atTop_of_one_lt h
      filter_upwards [ht.eventually (Filter.eventually_gt_atTop 4)] with n hn
      have h0 : (0:ℝ) ≤ (‖z‖⁻¹) ^ n := by positivity
      linarith
  have hcomb : ∃ᶠ n : ℕ in Filter.atTop,
      (1/2 : ℝ) ≤ Real.cos ((n:ℝ) * z.arg) ∧ 4 < ‖z‖ ^ n + (‖z‖⁻¹) ^ n :=
    (frequently_cos_nat_mul_ge z.arg).and_eventually hev
  apply hcomb.mono
  intro n hn
  obtain ⟨hc, hS⟩ := hn
  have hSpos : (0:ℝ) < ‖z‖ ^ n + (‖z‖⁻¹) ^ n := by positivity
  rw [hpow n, hinvpow n]
  rw [show (Complex.exp (-(↑((n:ℝ) * z.arg)) * Complex.I)) =
      Complex.exp ((↑(-((n:ℝ) * z.arg))) * Complex.I) by
    congr 1]
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hmul : (1/2 : ℝ) * (‖z‖ ^ n + (‖z‖⁻¹) ^ n) ≤
      Real.cos (↑n * z.arg) * (‖z‖ ^ n + (‖z‖⁻¹) ^ n) :=
    mul_le_mul_of_nonneg_right hc hSpos.le
  have h2 : 2 < Real.cos (↑n * z.arg) * (‖z‖ ^ n + (‖z‖⁻¹) ^ n) := by
    have h1 : (2:ℝ) < (1/2) * (‖z‖ ^ n + (‖z‖⁻¹) ^ n) := by linarith
    linarith [hmul]
  have h3 : 2 - ‖z‖ ^ n * Real.cos (↑n * z.arg) -
      ‖z‖⁻¹ ^ n * Real.cos (↑n * z.arg) =
      2 - Real.cos (↑n * z.arg) * (‖z‖ ^ n + (‖z‖⁻¹) ^ n) := by ring
  rw [show Complex.re (2:ℂ) = 2 by norm_num, h3]
  linarith


/-- The mirror (`s ↦ 1 - s`) swaps the trivial zero and its partner. -/
theorem trivialZeroPair_tumble (k : ℕ) :
    (1 - (-(2*(k:ℂ)))) = 1 + 2*(k:ℂ) ∧ (1 - (1 + 2*(k:ℂ))) = -(2*(k:ℂ)) := by
  constructor <;> ring

/-- The pair term is strictly negative at positive order: for `a > 1` the
    mirror sum `aⁿ + a⁻ⁿ` exceeds `2`. -/
theorem two_sub_pow_sub_inv_pow_neg {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 0 < n) :
    2 - a ^ n - (a⁻¹) ^ n < 0 := by
  have ht : 1 < a ^ n := one_lt_pow₀ ha hn.ne'
  have ht0 : 0 < a ^ n := by linarith
  rw [inv_pow]
  have h : 0 < (a ^ n - 1) ^ 2 / a ^ n := div_pos (pow_pos (by linarith) 2) ht0
  have he : 2 - a ^ n - (a ^ n)⁻¹ = -((a ^ n - 1) ^ 2 / a ^ n) := by
    field_simp
    ring
  rw [he]
  linarith

/-- The auxiliary pair Li term at order `n`, indexed from `k = 0` for the pair
    `-2(k+1)`, `1 + 2(k+1)`. The first point is a trivial zero of `ζ`, the second is
    not a zero at all; the pair is closed under `s ↦ 1 - s`. This is not a
    trivial-zero contribution to Li's sum (see `CORRECTIONS (review pass)` in
    `docs/plans/analytic-core-prep.md`). -/
noncomputable def auxPairLiTerm (n : ℕ) (k : ℕ) : ℂ :=
  liTerm (-(2*((k+1):ℂ))) n + liTerm (1 + 2*((k+1):ℂ)) n

/-- The auxiliary pair Li coefficient: the sum of the explicit pair terms. Its
    convergence is the same open analytic question as for `liCoeff`. -/
noncomputable def auxPairLiCoeff (n : ℕ) : ℂ :=
  ∑' k, auxPairLiTerm n k

set_option maxHeartbeats 1000000 in
theorem auxPairLiTerm_re_nonpos (n k : ℕ) : (auxPairLiTerm n k).re ≤ 0 := by
  unfold auxPairLiTerm
  rw [show ((k:ℂ) + 1) = ((k+1 : ℕ) : ℂ) by push_cast; ring]
  exact liTerm_pair_trivial_re_nonpos (k+1) (Nat.succ_ne_zero k) n

theorem geom_pow_sub_one_le {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3/2) :
    ∀ n : ℕ, a ^ n - 1 ≤ (n : ℝ) * (a - 1) * (3/2) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := geom_pow_sub_one_le ha1 ha2 n
      have ha0 : 0 ≤ a - 1 := by linarith
      have hpow : (1:ℝ) ≤ (3/2) ^ (n+1) := one_le_pow₀ (by norm_num)
      have h3 : (3/2:ℝ)^(n+1) = (3/2)^n * (3/2) := pow_succ _ _
      have hfac : (0:ℝ) ≤ (n:ℝ)*(a-1)*(3/2)^n := by positivity
      calc a ^ (n+1) - 1 = (a^n - 1) * a + (a-1) := by ring
        _ ≤ ((n:ℝ)*(a-1)*(3/2)^n) * a + (a-1) := by
            have h := mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ a)
            linarith
        _ ≤ ((n:ℝ)*(a-1)*(3/2)^n) * (3/2) + (a-1) := by
            have h := mul_le_mul_of_nonneg_left ha2 hfac
            linarith
        _ = (a-1) * ((n:ℝ)*(3/2)^(n+1) + 1) := by rw [h3]; ring
        _ ≤ (a-1) * ((n:ℝ)*(3/2)^(n+1) + (3/2)^(n+1)) := by
            have h : (0:ℝ) ≤ (a-1) := ha0
            nlinarith [hpow]
        _ = (((n+1 : ℕ)) : ℝ) * (a-1) * (3/2)^(n+1) := by push_cast; ring

theorem two_sub_pow_sub_inv_pow_abs_le {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3/2) (n : ℕ) :
    |2 - a ^ n - (a⁻¹) ^ n| ≤ (n : ℝ)^2 * (3/2)^(2*n) * (a - 1)^2 := by
  have ha0 : (0:ℝ) < a := by linarith
  have ht0 : 0 < a ^ n := pow_pos ha0 n
  have hle : 2 - a ^ n - (a⁻¹) ^ n ≤ 0 := two_sub_pow_sub_inv_pow_nonpos ha1 n
  have heq : -(2 - a ^ n - (a⁻¹) ^ n) = (a^n - 1)^2 / a^n := by
    rw [inv_pow]
    field_simp
    ring
  rw [abs_of_nonpos hle, heq]
  have hdiv : (a^n - 1)^2 / a^n ≤ (a^n - 1)^2 := by
    rw [div_le_iff₀ ht0]
    have ht1 : 1 ≤ a ^ n := one_le_pow₀ ha1
    nlinarith [sq_nonneg (a^n - 1)]
  have hstep : a ^ n - 1 ≤ (n:ℝ)*(a-1)*(3/2)^n := geom_pow_sub_one_le ha1 ha2 n
  have hsquared : (a^n - 1)^2 ≤ ((n:ℝ)*(a-1))^2 * ((3/2)^n)^2 := by
    have hu : 0 ≤ a^n - 1 := by
      have h1 : (1:ℝ) ≤ a ^ n := one_le_pow₀ ha1
      linarith
    have hv : 0 ≤ (n:ℝ)*(a-1)*(3/2)^n := by
      have h1 : (0:ℝ) ≤ (a-1) := by linarith
      positivity
    calc (a^n - 1)^2 ≤ ((n:ℝ)*(a-1)*(3/2)^n)^2 := pow_le_pow_left₀ hu hstep 2
      _ = ((n:ℝ)*(a-1))^2 * ((3/2)^n)^2 := by ring
  have hpow2 : (((3/2 : ℝ)^n)^2) ≤ (3/2 : ℝ)^(2*n) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  calc (a^n - 1)^2 / a^n ≤ (a^n - 1)^2 := hdiv
    _ ≤ ((n:ℝ)*(a-1))^2 * ((3/2)^n)^2 := hsquared
    _ ≤ ((n:ℝ)*(a-1))^2 * (3/2)^(2*n) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = (n:ℝ)^2 * (3/2)^(2*n) * (a-1)^2 := by ring

/-- The same bound with the parameter written as `x`: for `x ≥ 1`,
    `|2 - aⁿ - a⁻ⁿ| ≤ n² (3/2)^{2n} / (4x²)` at `a = (2x+1)/(2x)`. -/
theorem abs_two_sub_pow_sub_inv_pow_le_one {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    |2 - ((2*x+1)/(2*x)) ^ n - (((2*x+1)/(2*x))⁻¹) ^ n| ≤
      (n:ℝ)^2 * (3/2:ℝ)^(2*n) * (1/(2*x))^2 := by
  have hx0 : (0:ℝ) < x := by linarith
  have ha1 : (1:ℝ) ≤ (2*x+1)/(2*x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ha2 : (2*x+1)/(2*x) ≤ 3/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := two_sub_pow_sub_inv_pow_abs_le ha1 ha2 n
  have hsub : (2*x+1)/(2*x) - 1 = 1/(2*x) := by
    field_simp
    ring
  rwa [hsub] at h

theorem summable_one_div_succ_sq :
    Summable fun k : ℕ => ((((k+1 : ℕ)) : ℝ)^2)⁻¹ :=
  (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num) |>.comp_injective
    (fun a b h => by omega)

theorem summable_auxPairLiTerm (n : ℕ) : Summable fun k => auxPairLiTerm n k := by
  have hbound : ∀ k, ‖auxPairLiTerm n k‖ ≤
      ((n:ℝ)^2 * (3/2:ℝ)^(2*n) / 4) * (((((k+1 : ℕ)) : ℝ)^2)⁻¹) := by
    intro k
    set x : ℝ := ((k+1 : ℕ) : ℝ) with hx
    have hx1 : (1:ℝ) ≤ x := by
      rw [hx]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have heq : auxPairLiTerm n k =
        Complex.ofReal (2 - ((2*x+1)/(2*x))^n - (((2*x+1)/(2*x))⁻¹)^n) := by
      unfold auxPairLiTerm
      rw [show ((k:ℂ)+1) = ((k+1 : ℕ) : ℂ) by push_cast; ring]
      have hp := liTerm_pair_trivial (k+1) (Nat.succ_ne_zero k) n
      rw [← hx] at hp
      rw [hp]
      congr 1
      rw [inv_div]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_two_sub_pow_sub_inv_pow_le_one (n := n) hx1
    calc |2 - ((2*x+1)/(2*x)) ^ n - (((2*x+1)/(2*x))⁻¹) ^ n|
        ≤ (n:ℝ)^2 * (3/2:ℝ)^(2*n) * (1/(2*x))^2 := h
      _ = ((n:ℝ)^2 * (3/2:ℝ)^(2*n) / 4) * (x^2)⁻¹ := by
          field_simp
          ring
  exact Summable.of_norm_bounded (summable_one_div_succ_sq.mul_left _) hbound

theorem auxPairLiCoeff_re_nonpos (n : ℕ) : (auxPairLiCoeff n).re ≤ 0 := by
  rw [auxPairLiCoeff, Complex.re_tsum (summable_auxPairLiTerm n)]
  exact tsum_nonpos (fun k => auxPairLiTerm_re_nonpos n k)


/-- Finite-sum form: any finite set of trivial-zero pairs contributes a
    nonpositive real part. -/
theorem trivialLi_sum_re_nonpos (s : Finset ℕ) (n : ℕ) :
    (∑ k ∈ s, auxPairLiTerm n k).re ≤ 0 := by
  have h : (∑ k ∈ s, auxPairLiTerm n k).re = ∑ k ∈ s, (auxPairLiTerm n k).re := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
  rw [h]
  exact Finset.sum_nonpos (fun k _ => auxPairLiTerm_re_nonpos n k)

/-- The trivial-zero pair term is real: the mirror pairs it with its conjugate. -/
theorem auxPairLiTerm_im (n k : ℕ) : (auxPairLiTerm n k).im = 0 := by
  unfold auxPairLiTerm
  rw [show ((k:ℂ) + 1) = ((k+1 : ℕ) : ℂ) by push_cast; ring]
  rw [liTerm_pair_trivial (k+1) (Nat.succ_ne_zero k) n]
  exact Complex.ofReal_im _

/-- At positive order the trivial-zero contribution is strictly negative (an
    "intentional" strict sign, not just nonpositivity). -/
theorem auxPairLiTerm_re_neg {n k : ℕ} (hn : 0 < n) : (auxPairLiTerm n k).re < 0 := by
  unfold auxPairLiTerm
  rw [show ((k:ℂ) + 1) = ((k+1 : ℕ) : ℂ) by push_cast; ring]
  rw [liTerm_pair_trivial (k+1) (Nat.succ_ne_zero k) n, Complex.ofReal_re]
  have hk : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have ha : (1:ℝ) < (2*((k+1 : ℕ) : ℝ)+1)/(2*((k+1 : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hb : ((2*((k+1 : ℕ) : ℝ))/(2*((k+1 : ℕ) : ℝ)+1)) =
      ((2*((k+1 : ℕ) : ℝ)+1)/(2*((k+1 : ℕ) : ℝ)))⁻¹ := by
    rw [inv_div]
  rw [hb]
  exact two_sub_pow_sub_inv_pow_neg ha hn


/-! ## Zero counting from growth (Jensen)

Mathlib already has Jensen's inequality for the divisor of an analytic function
(`AnalyticOnNhd.sum_divisor_le`). It gives the missing zero-counting step of Z2
directly: a growth bound on the circle yields `N(T) = O(T log T)`. The remaining
gap for Z2 is only the growth bound of `ξ` itself.
-/

theorem sum_divisor_le_of_growth {f : ℂ → ℂ} {M : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f Set.univ) (hf0 : f 0 ≠ 0)
    (hM1 : ∀ R : ℝ, 2 ≤ R → 1 ≤ M R)
    (hMlog : ∀ R : ℝ, 2 ≤ R → Real.log (M R) ≤ A * R * Real.log R + B)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ M ‖z‖) {T : ℝ} (hT : 2 ≤ T) :
    (∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall 0 T) u) ≤
      (A * (2*T) * Real.log (2*T) + B - Real.log ‖f 0‖) / Real.log 2 := by
  have h2T : (0:ℝ) < 2*T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have h := AnalyticOnNhd.sum_divisor_le (c := 0) (r := T) (R := 2*T) (M := M (2*T))
    (by positivity) (by rw [abs_of_pos hT0, abs_of_pos h2T]; linarith)
    (hM1 _ (by linarith)) (hf.mono (by intro x _; exact Set.mem_univ x)) hf0 ?_
  · have hlog : Real.log ((2*T)/T) = Real.log 2 := by
      have h2 : (2*T)/T = 2 := by field_simp
      rw [h2]
    rw [hlog] at h
    rw [abs_of_pos hT0] at h
    have hMne : M (2*T) ≠ 0 := by
      have h1 := hM1 (2*T) (by linarith)
      linarith
    rw [Real.log_div hMne (norm_ne_zero_iff.mpr hf0)] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    linarith [hMlog (2*T) (by linarith)]
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hzR : ‖z‖ = 2*T := by rw [hz, abs_of_pos h2T]
    have := hbound z
    rwa [hzR] at this

/-- In the half-plane of absolute convergence, ζ is dominated by its
    Dirichlet series at the real part: `‖ζ s‖ ≤ Σ n^{-re s}`. -/
theorem norm_riemannZeta_le_tsum {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹ := by
  rw [← LSeries_one_eq_riemannZeta hs]
  unfold LSeries
  have hsumm : Summable fun n : ℕ => ‖LSeries.term (fun _ => (1:ℂ)) s n‖ := by
    have h : Summable fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ :=
      Real.summable_nat_rpow_inv.mpr hs
    refine h.congr (fun n => ?_)
    rw [LSeries.term_def]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [if_pos rfl]
      simp only [norm_zero, Nat.cast_zero]
      rw [Real.zero_rpow (by linarith), inv_zero]
    · rw [if_neg hn, norm_div, norm_one,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
  refine (norm_tsum_le_tsum_norm hsumm).trans (le_of_eq ?_)
  apply tsum_congr
  intro n
  rw [LSeries.term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl]
    simp only [norm_zero, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), inv_zero]
  · rw [if_neg hn, norm_div, norm_one,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp

set_option maxHeartbeats 1000000 in
/-- On `re s ≥ 2`, ζ is bounded by `2` (the `p = 2` series). -/
theorem norm_riemannZeta_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  refine (norm_riemannZeta_le_tsum (by linarith)).trans ?_
  have h2 : Summable fun n : ℕ => ((n : ℝ) ^ (2:ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hσ : Summable fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hle : (∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹) ≤ ∑' n : ℕ, ((n : ℝ) ^ (2:ℝ))⁻¹ := by
    apply hσ.tsum_le_tsum (g := fun n : ℕ => ((n : ℝ) ^ (2:ℝ))⁻¹) ?_ h2
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpos : (0:ℝ) < (n:ℝ) := by linarith
      have hmono : (n:ℝ) ^ (2:ℝ) ≤ (n:ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_pos_of_pos hpos _)).mpr hmono
  refine hle.trans ?_
  have hz := hasSum_zeta_nat (k := 1) (by norm_num)
  have hval : (∑' n : ℕ, ((n : ℝ) ^ (2:ℝ))⁻¹) = Real.pi ^ 2 / 6 := by
    have hfun : (fun n : ℕ => ((n : ℝ) ^ (2:ℝ))⁻¹) = fun n : ℕ => 1 / (n:ℝ)^(2*1) := by
      funext n
      rw [show (2*1 : ℕ) = 2 by norm_num, one_div]
      norm_num
    rw [hfun, hz.tsum_eq]
    norm_num [bernoulli_two]
    ring
  rw [hval]
  nlinarith [Real.pi_lt_d4, Real.pi_pos]


theorem factorial_le_pow_self : ∀ n : ℕ, Nat.factorial n ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.factorial_succ]
      have h1 : Nat.factorial n ≤ (n + 1) ^ n :=
        (factorial_le_pow_self n).trans (Nat.pow_le_pow_left (by omega) n)
      calc (n+1) * Nat.factorial n ≤ (n+1) * (n+1)^n := Nat.mul_le_mul_left _ h1
        _ = (n+1)^(n+1) := by rw [pow_succ, mul_comm]

/-- Real Gamma growth: `Γ x ≤ x^x` for `x ≥ 1`, by convexity between the
    integers and `Γ(n+1) = n!`. -/
theorem Gamma_le_self_pow {x : ℝ} (hx : 1 ≤ x) : Real.Gamma x ≤ x ^ x := by
  set n : ℕ := ⌊x⌋₊ with hn
  have hx0 : (0:ℝ) < x := by linarith
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.le_floor (by exact_mod_cast hx)
  have hxn : (n:ℝ) ≤ x := by
    rw [hn]
    exact Nat.floor_le (by linarith)
  have hxn1 : x < (n:ℝ) + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one x
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have h1 : (n:ℝ) ∈ Set.Ioi (0:ℝ) := by simpa using hnpos
  have h2 : ((n:ℝ) + 1) ∈ Set.Ioi (0:ℝ) := by
    simp only [Set.mem_Ioi]
    linarith
  have ha : (0:ℝ) ≤ (n:ℝ) + 1 - x := by linarith
  have hb : (0:ℝ) ≤ x - (n:ℝ) := by linarith
  have hab : ((n:ℝ) + 1 - x) + (x - (n:ℝ)) = 1 := by ring
  have h := Real.convexOn_Gamma.2 h1 h2 ha hb hab
  have hpt : ((n:ℝ) + 1 - x) • (n:ℝ) + (x - (n:ℝ)) • ((n:ℝ) + 1) = x := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at h
  have hGn : Real.Gamma (n:ℝ) = ((n:ℝ))⁻¹ * Real.Gamma ((n:ℝ) + 1) := by
    have hg := Real.Gamma_add_one (s := (n:ℝ)) hnpos.ne'
    rw [hg, inv_mul_cancel_left₀ hnpos.ne']
  have hGfac : Real.Gamma ((n:ℝ) + 1) = (Nat.factorial n : ℝ) :=
    Real.Gamma_nat_eq_factorial n
  rw [hGn, hGfac] at h
  have hbracket : ((n:ℝ) + 1 - x) * ((n:ℝ)⁻¹ * (Nat.factorial n : ℝ)) +
      (x - (n:ℝ)) * (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) := by
    have hfac0 : (0:ℝ) ≤ (Nat.factorial n : ℝ) := by positivity
    have hkey : ((n:ℝ) + 1 - x) * (n:ℝ)⁻¹ + (x - (n:ℝ)) ≤ 1 := by
      have hn0 : (0:ℝ) < n := hnpos
      rw [show ((n:ℝ) + 1 - x) * (n:ℝ)⁻¹ + (x - (n:ℝ)) =
          (((n:ℝ) + 1 - x) + (x - (n:ℝ)) * n) / n by field_simp]
      rw [div_le_one hn0]
      have hxnn : x - (n:ℝ) - 1 < 0 := by linarith
      have hnm1 : (0:ℝ) ≤ (n:ℝ) - 1 := by
        have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
        linarith
      calc ((n:ℝ) + 1 - x) + (x - (n:ℝ)) * n
          = (n:ℝ) + ((n:ℝ) - 1) * (x - (n:ℝ) - 1) := by ring
        _ ≤ (n:ℝ) := by
            have hneg : ((n:ℝ) - 1) * (x - (n:ℝ) - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hnm1 hxnn.le
            linarith
    calc ((n:ℝ) + 1 - x) * ((n:ℝ)⁻¹ * (Nat.factorial n : ℝ)) +
        (x - (n:ℝ)) * (Nat.factorial n : ℝ)
        = (((n:ℝ) + 1 - x) * (n:ℝ)⁻¹ + (x - (n:ℝ))) * (Nat.factorial n : ℝ) := by ring
      _ ≤ 1 * (Nat.factorial n : ℝ) := mul_le_mul_of_nonneg_right hkey hfac0
      _ = (Nat.factorial n : ℝ) := one_mul _
  refine (h.trans hbracket).trans ?_
  have hfacpow : (Nat.factorial n : ℝ) ≤ (n:ℝ) ^ n := by
    exact_mod_cast factorial_le_pow_self n
  have hnn : (n:ℝ) ^ n ≤ x ^ x := by
    rw [show ((n:ℝ) ^ n : ℝ) = (n:ℝ) ^ (n:ℝ) by rw [Real.rpow_natCast]]
    calc (n:ℝ) ^ ((n:ℕ) : ℝ) ≤ x ^ ((n:ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hxn (by positivity)
      _ ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx hxn
  exact hfacpow.trans hnn




/-- The same bound in the `O(T log T)` envelope. -/
theorem sum_divisor_le_of_growth' {f : ℂ → ℂ} {M : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f Set.univ) (hf0 : f 0 ≠ 0)
    (hM1 : ∀ R : ℝ, 2 ≤ R → 1 ≤ M R)
    (hMlog : ∀ R : ℝ, 2 ≤ R → Real.log (M R) ≤ A * R * Real.log R + B)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ M ‖z‖) {T : ℝ} (hT : 2 ≤ T) :
    (∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall 0 T) u) ≤
      ((2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) / Real.log 2 + 1) *
        T * (Real.log T + 1) := by
  refine (sum_divisor_le_of_growth hA hf hf0 hM1 hMlog hbound hT).trans ?_
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hfac : (1:ℝ) ≤ T * (Real.log T + 1) := by
    have : (0:ℝ) ≤ Real.log T := hlogT
    nlinarith
  have hlog2T : Real.log (2*T) = Real.log 2 + Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
  have hlog2T' : Real.log 2 + Real.log T ≤ (Real.log 2 + 1) * (Real.log T + 1) := by
    nlinarith
  have hnum : A * (2*T) * Real.log (2*T) + B - Real.log ‖f 0‖ ≤
      (2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) * T * (Real.log T + 1) := by
    rw [hlog2T]
    have h1 : A * (2*T) * (Real.log 2 + Real.log T) ≤
        A * (2*T) * ((Real.log 2 + 1) * (Real.log T + 1)) := by
      apply mul_le_mul_of_nonneg_left hlog2T'
      exact mul_nonneg hA (by positivity)
    have h2 : B - Real.log ‖f 0‖ ≤ |B| + |Real.log ‖f 0‖| :=
      (le_abs_self _).trans (abs_sub B (Real.log ‖f 0‖))
    have h3 : (|B| + |Real.log ‖f 0‖|) * 1 ≤
        (|B| + |Real.log ‖f 0‖|) * (T * (Real.log T + 1)) :=
      mul_le_mul_of_nonneg_left hfac (add_nonneg (abs_nonneg _) (abs_nonneg _))
    nlinarith

  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hX : (0:ℝ) ≤ 2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖| := by positivity
  have hF : (0:ℝ) ≤ T * (Real.log T + 1) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : (2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) * (T * (Real.log T + 1))
      ≤ ((2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) / Real.log 2 + 1) *
        (T * (Real.log T + 1)) * Real.log 2 := by
    have he : ((2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) / Real.log 2 + 1) *
        (T * (Real.log T + 1)) * Real.log 2
        = (2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) * (T * (Real.log T + 1)) +
          (T * (Real.log T + 1)) * Real.log 2 := by
      field_simp
    rw [he]
    have := mul_nonneg hF hlog2.le
    linarith
  calc A * (2*T) * Real.log (2*T) + B - Real.log ‖f 0‖
      ≤ (2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) * T * (Real.log T + 1) := hnum
    _ = (2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) * (T * (Real.log T + 1)) := by
        ring
    _ ≤ ((2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖f 0‖|) / Real.log 2 + 1) *
          T * (Real.log T + 1) * Real.log 2 := by
        convert hstep using 1
        ring


set_option maxHeartbeats 1000000 in
theorem completedRiemannZeta₀_zero_ne : completedRiemannZeta₀ 0 ≠ 0 := by
  have hcast : completedRiemannZeta₀ 0 =
      (((Real.eulerMascheroniConstant - Real.log (4 * Real.pi))/2 + 1 : ℝ) : ℂ) := by
    rw [completedRiemannZeta₀_zero]
    have h4 : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h4, ← Complex.ofReal_log (x := 4 * Real.pi) (by positivity)]
    push_cast
    ring
  intro h
  rw [hcast] at h
  have hreal : (Real.eulerMascheroniConstant - Real.log (4 * Real.pi))/2 + 1 = 0 :=
    Complex.ofReal_eq_zero.mp h
  have hγlow : (0.53497069 : ℝ) < Real.eulerMascheroniConstant := by
    have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 11
    have hseq : Real.eulerMascheroniSeq 11 = (harmonic 11 : ℝ) - Real.log 12 := by
      rw [Real.eulerMascheroniSeq]
      norm_num
    rw [hseq] at h1
    have hH : (3.0198773448 : ℝ) < (harmonic 11 : ℝ) := by norm_num [_root_.harmonic]
    have hlog12 : Real.log 12 < 2.4849066504 := by
      have h2 := Real.log_two_lt_d9
      have h3 := Real.log_three_lt_d9
      have h12 : (12:ℝ) = 2^2 * 3 := by norm_num
      rw [h12, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      nlinarith
    linarith
  have hlogπ : Real.log Real.pi ≤ Real.log 3 + (Real.pi/3 - 1) := by
    have h3pos : (0:ℝ) < Real.pi / 3 := by positivity
    have h1 : Real.log (Real.pi/3) ≤ Real.pi/3 - 1 := Real.log_le_sub_one_of_pos h3pos
    have h2 : Real.log (Real.pi/3) = Real.log Real.pi - Real.log 3 := by
      rw [Real.log_div (by positivity) (by norm_num : (3:ℝ) ≠ 0)]
    linarith
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have hlog4pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) (by positivity),
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  nlinarith

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
    Complex.sub_re, Complex.one_re]

/-- On `[1/2, 3/2]` the real Gamma is at most `√π`, by convexity and the two
    endpoint values. -/
theorem Gamma_re_le_sqrt_pi {x : ℝ} (h1 : 1/2 ≤ x) (h2 : x ≤ 3/2) :
    Real.Gamma x ≤ Real.sqrt Real.pi := by
  have hconv := Real.convexOn_Gamma
  have ha : (0:ℝ) ≤ 3/2 - x := by linarith
  have hb : (0:ℝ) ≤ x - 1/2 := by linarith
  have hab : (3/2 - x) + (x - 1/2) = 1 := by ring
  have h := hconv.2 (by norm_num : (1/2:ℝ) ∈ Set.Ioi 0)
    (by norm_num : (3/2:ℝ) ∈ Set.Ioi 0) ha hb hab
  have hx : (3/2 - x) • (1/2:ℝ) + (x - 1/2) • (3/2:ℝ) = x := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [hx] at h
  have hg1 : Real.Gamma (1/2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hg2 : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
    rw [show (3/2:ℝ) = 1/2 + 1 by ring, Real.Gamma_add_one (by norm_num), hg1]
    ring
  rw [hg1, hg2] at h
  have hsp : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  rw [smul_eq_mul, smul_eq_mul] at h
  nlinarith

/-- Combined: on the vertical strip `1/2 ≤ re s ≤ 3/2` the complex Gamma is
    bounded by `√π`. -/
theorem norm_Gamma_le_sqrt_pi {s : ℂ} (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 3/2) :
    ‖Complex.Gamma s‖ ≤ Real.sqrt Real.pi :=
  (norm_Gamma_le_Gamma_re (by linarith)).trans (Gamma_re_le_sqrt_pi h1 h2)

/-- The cosine is bounded by the exponential of the imaginary part:
    `‖cos z‖ ≤ exp |Im z|`. This is what cancels the `exp (-π|t|/2)` of `Γ`. -/
theorem norm_cos_le_exp_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hcos : Complex.cos z = Complex.cos (z.re : ℂ) * (Real.cosh z.im : ℂ) -
      Complex.sin (z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I := by
    rw [Complex.cos_eq]
    push_cast
    ring
  rw [hcos]
  have h1 : ‖Complex.cos (z.re : ℂ) * (Real.cosh z.im : ℂ) -
      Complex.sin (z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I‖ ≤
      Real.cosh z.im + |Real.sinh z.im| := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,
        show ‖Complex.cos (z.re : ℂ)‖ = |Real.cos z.re| by
          rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs],
        show ‖(Real.cosh z.im : ℂ)‖ = Real.cosh z.im by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le]]
      exact mul_le_of_le_one_left (Real.cosh_pos _).le (Real.abs_cos_le_one _)
    · rw [norm_mul, norm_mul,
        show ‖Complex.sin (z.re : ℂ)‖ = |Real.sin z.re| by
          rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs],
        show ‖(Real.sinh z.im : ℂ)‖ = |Real.sinh z.im| by
          rw [Complex.norm_real, Real.norm_eq_abs],
        show ‖Complex.I‖ = 1 by simp]
      calc |Real.sin z.re| * |Real.sinh z.im| * 1 = |Real.sin z.re| * |Real.sinh z.im| := by
            ring
        _ ≤ 1 * |Real.sinh z.im| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |Real.sinh z.im| := one_mul _
  refine h1.trans ?_
  have h2 : Real.cosh z.im + |Real.sinh z.im| = Real.exp |z.im| := by
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h), Real.cosh_add_sinh]
    · rw [abs_of_neg h, abs_of_neg (Real.sinh_neg_iff.mpr h), ← sub_eq_add_neg]
      rw [show Real.cosh z.im - Real.sinh z.im = Real.exp (-z.im) by
        have h1 : Real.cosh z.im = Real.cosh (-z.im) := (Real.cosh_neg _).symm
        have h2 : Real.sinh z.im = -Real.sinh (-z.im) := by rw [Real.sinh_neg]; ring
        rw [h1, h2, sub_neg_eq_add]
        exact Real.cosh_add_sinh (-z.im)]
  rw [h2]


/-- Two-sided Stirling bounds for `Γ` on a vertical strip `a ≤ re s ≤ b`, `a > 0`:
`‖Γ s‖` is comparable to `|im s|^(re s - 1/2) · exp (-π|im s|/2)`. This is the
`exists_vertical_strip_Gamma_bounds` shape, derived from the vertical Stirling
estimate available at this pin. -/
theorem exists_norm_Gamma_bounds (a b : ℝ) (ha : 0 < a) :
    ∃ c₁ c₂ T : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → T ≤ |s.im| →
      c₁ * |s.im| ^ (s.re - 1 / 2) * Real.exp (-(Real.pi * |s.im| / 2)) ≤ ‖Complex.Gamma s‖ ∧
      ‖Complex.Gamma s‖ ≤ c₂ * |s.im| ^ (s.re - 1 / 2) * Real.exp (-(Real.pi * |s.im| / 2)) := by
  obtain ⟨C, T, h⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le a b
  refine ⟨Real.sqrt (2 * Real.pi) * Real.exp (-|C|),
    Real.sqrt (2 * Real.pi) * Real.exp |C|, max T 1, by positivity, by positivity,
    fun s hs ht => ?_⟩
  have ht1 : (1:ℝ) ≤ |s.im| := le_trans (le_max_right _ _) ht
  have hT : T ≤ |s.im| := le_trans (le_max_left _ _) ht
  have ht0 : 0 < |s.im| := lt_of_lt_of_le zero_lt_one ht1
  have hre : 0 < s.re := lt_of_lt_of_le ha hs.1
  have hb := h s hs hT
  have hCle : C / |s.im| ≤ |C| := by
    rw [div_le_iff₀ ht0]
    nlinarith [abs_nonneg C, le_abs_self C, ht1]
  have hCge : -|C| ≤ C / |s.im| := by
    rw [le_div_iff₀ ht0]
    have h2 : -|C| * |s.im| ≤ -|C| * 1 :=
      mul_le_mul_of_nonpos_left ht1 (by linarith [abs_nonneg C])
    linarith [neg_abs_le C]
  set X := (s.re - 1/2) * Real.log |s.im| - Real.pi * |s.im| / 2 + Real.log (2*Real.pi)/2
  have hXexp : Real.exp X = Real.sqrt (2*Real.pi) * |s.im| ^ (s.re - 1/2) *
      Real.exp (-(Real.pi * |s.im| / 2)) := by
    rw [show X = (s.re - 1/2) * Real.log |s.im| + (-(Real.pi * |s.im| / 2)) +
      Real.log (2*Real.pi)/2 by ring]
    rw [Real.exp_add, Real.exp_add]
    rw [show Real.exp ((s.re - 1/2) * Real.log |s.im|) = |s.im| ^ (s.re - 1/2) by
      rw [Real.rpow_def_of_pos ht0]
      congr 1
      ring]
    rw [show Real.exp (Real.log (2*Real.pi)/2) = Real.sqrt (2*Real.pi) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring]
    ring
  have hnorm0 : (0:ℝ) < ‖Complex.Gamma s‖ := by
    rw [norm_pos_iff]
    exact Complex.Gamma_ne_zero (fun m hm => by
      have h := congrArg Complex.re hm
      simp at h
      linarith)
  have hlog : Real.exp (Real.log ‖Complex.Gamma s‖) = ‖Complex.Gamma s‖ :=
    Real.exp_log hnorm0
  constructor
  · have hlow : X - |C| ≤ Real.log ‖Complex.Gamma s‖ := by
      have := abs_le.mp hb
      linarith [this.1, hCge]
    calc Real.sqrt (2*Real.pi) * Real.exp (-|C|) * |s.im| ^ (s.re - 1/2) *
          Real.exp (-(Real.pi * |s.im| / 2))
        = Real.exp (-|C|) * Real.exp X := by rw [hXexp]; ring
      _ = Real.exp (X - |C|) := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖Complex.Gamma s‖ := by rw [← hlog]; exact Real.exp_le_exp.mpr hlow
  · have hup : Real.log ‖Complex.Gamma s‖ ≤ X + |C| := by
      have := abs_le.mp hb
      linarith [this.2, hCle]
    calc ‖Complex.Gamma s‖ = Real.exp (Real.log ‖Complex.Gamma s‖) := hlog.symm
      _ ≤ Real.exp (X + |C|) := Real.exp_le_exp.mpr hup
      _ = Real.sqrt (2*Real.pi) * Real.exp |C| * |s.im| ^ (s.re - 1/2) *
          Real.exp (-(Real.pi * |s.im| / 2)) := by
          rw [Real.exp_add, hXexp]
          ring



/-- Z2 reduction: if the completed zeta grows at most like `exp (A R log R + B)`
    on circles, the number of its zeros in the disk of radius `T` is `O(T log T)`.
    This is the whole counting half of Z2; the only missing input is the growth
    estimate for `ξ` itself. -/
theorem zeroCount_le_of_xi_growth {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z : ℂ, ‖completedRiemannZeta₀ z‖ ≤
      Real.exp (A * ‖z‖ * Real.log ‖z‖ + B)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor completedRiemannZeta₀ (Metric.closedBall 0 T) u) ≤
        C * T * (Real.log T + 1) := by
  have hf : AnalyticOnNhd ℂ completedRiemannZeta₀ Set.univ :=
    differentiable_completedZeta₀.differentiableOn.analyticOnNhd isOpen_univ
  have hM1 : ∀ R : ℝ, 2 ≤ R → 1 ≤ Real.exp (A * R * Real.log R + B) := by
    intro R hR
    apply Real.one_le_exp
    have h0 : (0:ℝ) ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have hMlog : ∀ R : ℝ, 2 ≤ R →
      Real.log (Real.exp (A * R * Real.log R + B)) ≤ A * R * Real.log R + B :=
    fun R _ => (Real.log_exp _).le
  refine ⟨(2 * A * (Real.log 2 + 1) + |B| +
    |Real.log ‖completedRiemannZeta₀ 0‖|) / Real.log 2 + 1, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : 0 ≤ 2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖completedRiemannZeta₀ 0‖| := by
      positivity
    have := div_nonneg hX hlog2.le
    linarith
  · intro T hT
    exact sum_divisor_le_of_growth' hA hf completedRiemannZeta₀_zero_ne hM1 hMlog hbound hT


/-! ## Growth of the completed zeta (Z2)

Ported from `nicholasbulka/li-criterion-rh-equivalence-lean`
(`Lc/LiCriterion/XiGrowth.lean`, Apache-2.0, Copyright (c) 2026 Nicholas Bulka),
with the order-theory tail replaced by the growth hypothesis of
`zeroCount_le_of_xi_growth`. The route avoids any bound on `ζ`: the completed
zeta is a Mellin transform of the modified theta kernel, whose exponential
decay at `∞` is transported to `0` by the kernel functional equation.
-/

namespace XiGrowth

open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

noncomputable def riemannXi (s : ℂ) : ℂ :=
  1 / 2 * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2

/-! ## Part A: an elementary majorant -/

lemma rpow_mul_exp_neg_le {u A p : ℝ} (hu : 0 < u) (hA : 0 ≤ A) (hp : 0 < p) :
    u ^ A * rexp (-(p * u)) ≤ rexp (A * Real.log (A / p)) := by
  rcases eq_or_lt_of_le hA with rfl | hA'
  · have : rexp (-(p * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith : -(p * u) ≤ 0)
    simpa using this
  have hAp : 0 < A / p := div_pos hA' hp
  have hkey : A * Real.log u - p * u ≤ A * Real.log (A / p) := by
    have h := Real.log_le_sub_one_of_pos (x := u * p / A) (by positivity)
    have hlog : Real.log (u * p / A) = Real.log u - Real.log (A / p) := by
      rw [Real.log_div (by positivity) (ne_of_gt hA'), Real.log_div (ne_of_gt hA') (ne_of_gt hp),
        Real.log_mul (ne_of_gt hu) (ne_of_gt hp)]
      ring
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h hA
    have : A * (u * p / A - 1) = p * u - A := by field_simp
    nlinarith [hA'.le]
  calc u ^ A * rexp (-(p * u))
      = rexp (A * Real.log u) * rexp (-(p * u)) := by
        rw [Real.rpow_def_of_pos hu]
        ring_nf
    _ = rexp (A * Real.log u - p * u) := by rw [← Real.exp_add]; ring_nf
    _ ≤ rexp (A * Real.log (A / p)) := Real.exp_le_exp.2 hkey

/-! ## Part B: exponential decay of the theta kernel -/

lemma exists_kernel_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub 0
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨R, hR⟩ := eventually_atTop.1 hc
  set R' : ℝ := max R 1 with hR'
  have hcompact : IsCompact (Icc (1:ℝ) R') := isCompact_Icc
  have hcont : ContinuousOn (fun x : ℝ => evenKernel 0 x - 1) (Icc (1:ℝ) R') := by
    refine ContinuousOn.sub ?_ continuousOn_const
    exact (continuousOn_evenKernel 0).mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨max (max c 0) (max (M * rexp (p * R')) 0) + 1, p, by positivity, hp, ?_⟩
  intro x hx1
  set C := max (max c 0) (max (M * rexp (p * R')) 0) + 1 with hC
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rcases le_or_gt x R' with hle | hgt
  · have h1 : |evenKernel 0 x - 1| ≤ M := by simpa using hM x ⟨hx1, hle⟩
    have h2 : M * rexp (p * R') * rexp (-(p * x)) ≤ C * rexp (-(p * x)) := by
      have : M * rexp (p * R') ≤ C := by
        have h' := le_max_right (max c 0) (max (M * rexp (p * R')) 0)
        have h'' := le_max_left (M * rexp (p * R')) 0
        simp only [hC]; linarith [le_trans h'' h']
      exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
    refine le_trans (le_trans h1 ?_) h2
    have hexp : (1:ℝ) ≤ rexp (p * R') * rexp (-(p * x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    nlinarith [le_trans (abs_nonneg _) h1, Real.exp_pos (p * R'), Real.exp_pos (-(p*x))]
  · have hxR : R ≤ x := le_trans (le_max_left R 1) (le_of_lt hgt)
    have h1 : ‖evenKernel 0 x - 1‖ ≤ c * ‖rexp (-p * x)‖ := by simpa using hR x hxR
    have h2 : c ≤ C := by
      have h' := le_max_left (max c 0) (max (M * rexp (p * R')) 0)
      have h'' := le_max_left c 0
      simp only [hC]; linarith [le_trans h'' h']
    have hnorm : ‖rexp (-p * x)‖ = rexp (-(p * x)) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      ring_nf
    rw [Real.norm_eq_abs, hnorm] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _)))

/-! ## Part C: the modified kernel `f_modif` of the Riemann FE-pair -/

noncomputable abbrev PR : WeakFEPair ℂ := hurwitzEvenFEPair 0

lemma completedRiemannZeta₀_eq_mellin (s : ℂ) :
    completedRiemannZeta₀ s = (mellin PR.f_modif (s / 2)) / 2 := rfl

lemma f_modif_eq_of_one_lt {x : ℝ} (hx : 1 < x) :
    PR.f_modif x = (evenKernel 0 x : ℂ) - 1 := by
  simp [WeakFEPair.f_modif, hurwitzEvenFEPair, hx, not_lt.2 hx.le, Set.mem_Ioi, Set.mem_Ioo]

lemma f_modif_eq_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    PR.f_modif x = (evenKernel 0 x : ℂ) - ((x ^ (-(1/2) : ℝ) : ℝ) : ℂ) := by
  have hnot : ¬ (1 < x) := not_lt.2 hx1.le
  simp [WeakFEPair.f_modif, hurwitzEvenFEPair, hnot, hx0, hx1, Set.mem_Ioi, Set.mem_Ioo]

lemma norm_f_modif_of_one_lt {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx : 1 < x) : ‖PR.f_modif x‖ ≤ C * rexp (-(p * x)) := by
  rw [f_modif_eq_of_one_lt hx]
  have : ‖((evenKernel 0 x : ℂ) - 1)‖ = |evenKernel 0 x - 1| := by
    rw [show ((evenKernel 0 x : ℂ) - 1) = ((evenKernel 0 x - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _
  rw [this]
  exact hker x hx.le

lemma norm_f_modif_of_lt_one {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖PR.f_modif x‖ ≤ x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x))) := by
  have hinv : 1 ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  have hFE : evenKernel 0 x = x ^ (-(1/2) : ℝ) * evenKernel 0 (1 / x) := by
    rw [evenKernel_functional_equation 0 x, evenKernel_eq_cosKernel_of_zero,
      Real.rpow_neg hx0.le]
    ring
  have hval : PR.f_modif x = ((x ^ (-(1/2) : ℝ) * (evenKernel 0 (1 / x) - 1) : ℝ) : ℂ) := by
    rw [f_modif_eq_of_lt_one hx0 hx1, hFE]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hb := hker (1 / x) hinv
  have hpx : p * (1 / x) = p / x := by ring
  rw [hpx] at hb
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)

/-! ## Part D: the Mellin integral estimate -/

lemma integrand_le_of_mem_Ioc {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p)) := by
  obtain ⟨hx0, hx1⟩ := hx
  set A := max (3/2 - w.re) 0 with hAdef
  have hA0 : 0 ≤ A := le_max_right _ _
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · have h1 : PR.f_modif 1 = 0 := by
      simp [WeakFEPair.f_modif, Set.mem_Ioi, Set.mem_Ioo]
    simp only [h1, smul_zero, norm_zero]
    positivity
  · have hnorm : ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ = x ^ (w.re - 1) * ‖PR.f_modif x‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    rw [hnorm]
    have hfb := norm_f_modif_of_lt_one hker hx0 hlt
    have hstep : x ^ (w.re - 1) * ‖PR.f_modif x‖
        ≤ x ^ (w.re - 1) * (x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x)))) :=
      mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hx0.le _)
    refine le_trans hstep ?_
    have hxx : x ^ (w.re - 1) * x ^ (-(1/2) : ℝ) = x ^ (w.re - 3/2) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hcollect : x ^ (w.re - 1) * (x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x))))
        = C * (x ^ (w.re - 3/2) * rexp (-(p / x))) := by
      rw [← hxx]; ring
    rw [hcollect]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hmono : x ^ (w.re - 3/2) ≤ x ^ (-A) := by
      apply Real.rpow_le_rpow_of_exponent_ge hx0 hlt.le
      have : -A ≤ w.re - 3/2 := by
        simp only [hAdef, neg_le, le_max_iff]
        left; linarith
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le) ?_
    have hu : (0:ℝ) < 1 / x := by positivity
    have hkey := rpow_mul_exp_neg_le (u := 1/x) (A := A) (p := p) hu hA0 hp
    have h1 : x ^ (-A) = (1/x) ^ A := by
      rw [one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
    have h2 : -(p / x) = -(p * (1/x)) := by ring
    rw [h1, h2]
    exact hkey

lemma integrand_le_of_mem_Ioi {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioi (1:ℝ)) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * rexp (-(p/2 * x)) := by
  have hx1 : (1:ℝ) < x := hx
  have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx1
  set B := max (w.re - 1) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hnorm : ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ = x ^ (w.re - 1) * ‖PR.f_modif x‖ := by
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hnorm]
  have hfb := norm_f_modif_of_one_lt hker hx1
  have hstep : x ^ (w.re - 1) * ‖PR.f_modif x‖ ≤ x ^ (w.re - 1) * (C * rexp (-(p * x))) :=
    mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hx0.le _)
  refine le_trans hstep ?_
  have hmono : x ^ (w.re - 1) ≤ x ^ B :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_left _ _)
  have hstep2 : x ^ (w.re - 1) * (C * rexp (-(p * x))) ≤ x ^ B * (C * rexp (-(p * x))) := by
    have : (0:ℝ) ≤ C * rexp (-(p * x)) := by positivity
    exact mul_le_mul_of_nonneg_right hmono this
  refine le_trans hstep2 ?_
  have hsplit : rexp (-(p * x)) = rexp (-(p/2 * x)) * rexp (-(p/2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have hkey := rpow_mul_exp_neg_le (u := x) (A := B) (p := p/2) hx0 hB0 (by positivity)
  calc x ^ B * (C * (rexp (-(p/2 * x)) * rexp (-(p/2 * x))))
      = C * (x ^ B * rexp (-(p/2 * x))) * rexp (-(p/2 * x)) := by ring
    _ ≤ C * rexp (B * Real.log (B / (p/2))) * rexp (-(p/2 * x)) := by
        have hxB : x ^ B * rexp (-(p/2 * x)) ≤ rexp (B * Real.log (B / (p/2))) := hkey
        have hnn : (0:ℝ) ≤ rexp (-(p/2 * x)) := (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB hC.le) hnn

lemma norm_mellin_f_modif_le {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (w : ℂ) :
    ‖mellin PR.f_modif w‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p))
      + C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * (2/p) := by
  have hp2 : (0:ℝ) < p/2 := by positivity
  set K₁ := C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p)) with hK1
  set K₂ := C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) with hK2
  have hK2nn : 0 ≤ K₂ := by rw [hK2]; positivity
  have hint : IntegrableOn (fun t : ℝ => (t:ℂ) ^ (w - 1) • PR.f_modif t) (Ioi 0) :=
    (PR.isStrongFEPair_toStrongFEPair.hasMellin w).1
  set F : ℝ → ℝ := fun x => ‖(x:ℂ) ^ (w - 1) • PR.f_modif x‖ with hFdef
  have hFint : IntegrableOn F (Ioi 0) := hint.norm
  have hFint1 : IntegrableOn F (Ioc 0 1) := hFint.mono_set Ioc_subset_Ioi_self
  have hFint2 : IntegrableOn F (Ioi 1) := hFint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hstep1 : ‖mellin PR.f_modif w‖ ≤ ∫ x in Ioi (0:ℝ), F x :=
    norm_integral_le_integral_norm _
  have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact absurd (mem_Ioi.1 ha') (not_lt.2 ha.2)
  have hsplit : ∫ x in Ioi (0:ℝ), F x = (∫ x in Ioc (0:ℝ) 1, F x) + ∫ x in Ioi (1:ℝ), F x := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hFint1 hFint2,
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hb1 : (∫ x in Ioc (0:ℝ) 1, F x) ≤ K₁ := by
    have hconst : IntegrableOn (fun _ : ℝ => K₁) (Ioc (0:ℝ) 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : (∫ x in Ioc (0:ℝ) 1, F x) ≤ ∫ _x in Ioc (0:ℝ) 1, K₁ :=
      setIntegral_mono_on hFint1 hconst measurableSet_Ioc
        (fun x hx => integrand_le_of_mem_Ioc hC hp hker w hx)
    simpa using hmono
  have hb2 : (∫ x in Ioi (1:ℝ), F x) ≤ K₂ * (2/p) := by
    have hexpint : IntegrableOn (fun x : ℝ => rexp (-(p/2 * x))) (Ioi 1) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => rexp (-u)) 1 hp2).2
        (integrableOn_exp_neg_Ioi (p/2 * 1))
      simpa using this
    have hgint : IntegrableOn (fun x : ℝ => K₂ * rexp (-(p/2 * x))) (Ioi 1) :=
      hexpint.const_mul K₂
    have hmono : (∫ x in Ioi (1:ℝ), F x) ≤ ∫ x in Ioi (1:ℝ), K₂ * rexp (-(p/2 * x)) :=
      setIntegral_mono_on hFint2 hgint measurableSet_Ioi
        (fun x hx => integrand_le_of_mem_Ioi hC hp hker w hx)
    have hcomp : (∫ x in Ioi (1:ℝ), K₂ * rexp (-(p/2 * x))) = K₂ * ((p/2)⁻¹ * rexp (-(p/2))) := by
      rw [integral_const_mul]
      congr 1
      have h := integral_comp_mul_left_Ioi (fun u : ℝ => rexp (-u)) 1 hp2
      rw [mul_one, integral_exp_neg_Ioi, smul_eq_mul] at h
      exact h
    rw [hcomp] at hmono
    refine le_trans hmono ?_
    have hfac : (p/2)⁻¹ * rexp (-(p/2)) ≤ 2/p := by
      have h1 : rexp (-(p/2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : (0:ℝ) < (p/2)⁻¹ := by positivity
      have h3 : (p/2)⁻¹ * rexp (-(p/2)) ≤ (p/2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h2.le
      have h4 : (p/2)⁻¹ = 2/p := by field_simp
      linarith [h3, h4 ▸ h3]
    exact mul_le_mul_of_nonneg_left hfac hK2nn
  calc ‖mellin PR.f_modif w‖ ≤ ∫ x in Ioi (0:ℝ), F x := hstep1
    _ = (∫ x in Ioc (0:ℝ) 1, F x) + ∫ x in Ioi (1:ℝ), F x := hsplit
    _ ≤ K₁ + K₂ * (2/p) := add_le_add hb1 hb2

/-! ## Part E: from the Mellin bound to a bound on `Λ₀` and `ξ` -/

lemma term_le {a M q : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hq : 0 < q) :
    a * Real.log (a / q) ≤ M * max (Real.log (M / q)) 0 := by
  have hM : 0 ≤ M := le_trans ha haM
  have hmaxnn : 0 ≤ max (Real.log (M / q)) 0 := le_max_right _ _
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [mul_nonneg hM hmaxnn]
  rcases le_or_gt (Real.log (a / q)) 0 with hlog | hlog
  · have : a * Real.log (a / q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hlog
    exact le_trans this (mul_nonneg hM hmaxnn)
  · have hle : Real.log (a / q) ≤ Real.log (M / q) :=
      Real.log_le_log (by positivity) (by gcongr)
    calc a * Real.log (a / q) ≤ M * Real.log (a / q) :=
          mul_le_mul_of_nonneg_right haM hlog.le
      _ ≤ M * Real.log (M / q) := mul_le_mul_of_nonneg_left hle hM
      _ ≤ M * max (Real.log (M / q)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hM

noncomputable def bnd (C p r : ℝ) : ℝ :=
  C * rexp ((3/2 + r) * max (Real.log ((3/2 + r) / p)) 0)
  + C * rexp (r * max (Real.log (r / (p/2))) 0) * (2/p)

lemma maxlog_mono {q : ℝ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max (Real.log (a / q)) 0 ≤ max (Real.log (b / q)) 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · exact max_le_max_right 0 (Real.log_le_log (by positivity) (by gcongr))

lemma bnd_mono {C p : ℝ} (hC : 0 < C) (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bnd C p a ≤ bnd C p b := by
  have hq : (0:ℝ) < p/2 := by positivity
  have h1 : (3/2 + a) * max (Real.log ((3/2 + a) / p)) 0
      ≤ (3/2 + b) * max (Real.log ((3/2 + b) / p)) 0 := by
    refine mul_le_mul (by linarith) (maxlog_mono hp (by linarith) (by linarith))
      (le_max_right _ _) (by linarith)
  have h2 : a * max (Real.log (a / (p/2))) 0 ≤ b * max (Real.log (b / (p/2))) 0 :=
    mul_le_mul hab (maxlog_mono hq ha hab) (le_max_right _ _) (le_trans ha hab)
  unfold bnd
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hC.le) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC.le) (by positivity)

lemma norm_mellin_le_bnd {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (w : ℂ) :
    ‖mellin PR.f_modif w‖ ≤ bnd C p ‖w‖ := by
  refine le_trans (norm_mellin_f_modif_le hC hp hker w) ?_
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hre1 : w.re ≤ ‖w‖ := le_trans (le_abs_self _) hre
  have hre2 : -‖w‖ ≤ w.re := neg_le_of_abs_le hre
  have hA : max (3/2 - w.re) 0 ≤ 3/2 + ‖w‖ := by
    apply max_le <;> [linarith; positivity]
  have hB : max (w.re - 1) 0 ≤ ‖w‖ := by
    apply max_le <;> [linarith; positivity]
  have h1 := term_le (le_max_right (3/2 - w.re) 0) hA hp
  have h2 := term_le (le_max_right (w.re - 1) 0) hB (by positivity : (0:ℝ) < p/2)
  unfold bnd
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hC.le) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC.le) (by positivity)

lemma norm_completedRiemannZeta₀_le {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (z : ℂ) :
    ‖completedRiemannZeta₀ z‖ ≤ bnd C p ‖z‖ := by
  rw [completedRiemannZeta₀_eq_mellin, norm_div]
  have h := norm_mellin_le_bnd hC hp hker (z / 2)
  have hnorm : ‖z / 2‖ = ‖z‖ / 2 := by simp
  rw [hnorm] at h
  have hmono : bnd C p (‖z‖ / 2) ≤ bnd C p ‖z‖ :=
    bnd_mono hC hp (by positivity) (by linarith [norm_nonneg z])
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]
  have hb : 0 ≤ bnd C p ‖z‖ := by unfold bnd; positivity
  have := div_le_div_of_nonneg_right (le_trans h hmono) (by norm_num : (0:ℝ) ≤ 2)
  linarith

/-- `x log x ≥ -1` for `x > 0`. -/
lemma mul_log_ge_neg_one {x : ℝ} (hx : 0 < x) : -1 ≤ x * Real.log x := by
  rcases le_or_gt 1 x with h | h
  · have : 0 ≤ Real.log x := Real.log_nonneg h
    nlinarith
  · have hlog : Real.log x = -Real.log (1/x) := by
      rw [one_div, Real.log_inv]
      ring
    have h1 : Real.log (1/x) ≤ 1/x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [hlog]
    have h2 : x * (1 - 1/x) ≤ x * -Real.log (1/x) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      linarith
    have h3 : x * (1 - 1/x) = x - 1 := by field_simp
    nlinarith

/-- The `p`-dependence, collected. -/
noncomputable def cst (p : ℝ) : ℝ := |Real.log p| + |Real.log (2/p)| + Real.log 3 + 1

lemma cst_pos (p : ℝ) : 0 < cst p := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold cst
  positivity

set_option maxHeartbeats 1000000 in
lemma bnd_le_exp_one {C p r : ℝ} (hC : 0 < C) (hp : 0 < p) (hr : 1 ≤ r) :
    bnd C p r ≤ rexp ((4 * (1 + cst p)) * r * Real.log r
      + (4 * cst p * Real.exp 1 + max (Real.log (C * (1 + 2/p))) 0)) := by
  set c := cst p with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact (cst_pos p).le
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set L := Real.log r with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hr
  have hr_e : r ≤ r * L + Real.exp 1 := by
    rcases le_or_gt r (Real.exp 1) with h | h
    · nlinarith [Real.exp_pos 1]
    · have h1 : L ≥ 1 := by
        have := Real.log_le_log (Real.exp_pos 1) h.le
        rwa [Real.log_exp] at this
      have h2 : r * 1 ≤ r * L := mul_le_mul_of_nonneg_left h1 hr0.le
      nlinarith [Real.exp_pos 1]
  have hlogX : Real.log ((3/2 + r) / p) ≤ L + c := by
    have h1 : (3/2 + r) / p ≤ 3 * r / p := by
      apply div_le_div_of_nonneg_right _ hp.le
      linarith
    have h2 : Real.log (3 * r / p) = Real.log 3 + L - Real.log p := by
      rw [Real.log_div (by positivity) hp.ne', Real.log_mul (by norm_num) hr0.ne', hL]
    have h3 : -Real.log p ≤ |Real.log p| := neg_le_abs _
    have h4 : 0 ≤ |Real.log (2/p)| := abs_nonneg _
    have h5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have := Real.log_le_log (by positivity) h1
    rw [h2] at this
    simp only [hc, cst]
    linarith
  have hmaxX : max (Real.log ((3/2 + r) / p)) 0 ≤ L + c := by
    apply max_le hlogX
    linarith
  have hX : (3/2 + r) * max (Real.log ((3/2 + r) / p)) 0 ≤
      4 * (1 + c) * r * L + 4 * c * Real.exp 1 := by
    have h1 : (3/2 + r) * max (Real.log ((3/2 + r) / p)) 0 ≤ (3 * r) * (L + c) := by
      apply mul_le_mul (by linarith) hmaxX (le_max_right _ _) (by positivity)
    have h3 : 3 * c * r ≤ 4 * c * r * L + 3 * c * Real.exp 1 := by
      have h4 : c * r ≤ c * (r * L + Real.exp 1) := mul_le_mul_of_nonneg_left hr_e hc0
      have h5 : 0 ≤ c * r * L := by positivity
      nlinarith [h4]
    have h6 : 0 ≤ r * L := mul_nonneg hr0.le hL0
    have h7 : 0 ≤ c * Real.exp 1 := mul_nonneg hc0 (Real.exp_pos 1).le
    nlinarith [h1, h3, h6, h7]
  have hlogY : Real.log (r / (p/2)) ≤ L + c := by
    have h2 : Real.log (r / (p/2)) = L - Real.log (p/2) := by
      rw [Real.log_div hr0.ne' (by positivity), hL]
    have h3 : Real.log (p/2) = -Real.log (2/p) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    have h4 : Real.log (2/p) ≤ |Real.log (2/p)| := le_abs_self _
    have h5 : 0 ≤ |Real.log p| := abs_nonneg _
    have h6 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    simp only [hc, cst]
    linarith [h2.le, h2.ge, h3.le, h3.ge]
  have hmaxY : max (Real.log (r / (p/2))) 0 ≤ L + c := by
    apply max_le hlogY
    linarith
  have hY : r * max (Real.log (r / (p/2))) 0 ≤ 4 * (1 + c) * r * L + 4 * c * Real.exp 1 := by
    have h1 : r * max (Real.log (r / (p/2))) 0 ≤ r * (L + c) :=
      mul_le_mul_of_nonneg_left hmaxY hr0.le
    have h2 : r * (L + c) ≤ 4 * (1 + c) * r * L + 4 * c * Real.exp 1 := by
      have h5 : 0 ≤ c * r * L := by positivity
      have h6 : 0 ≤ r * L := mul_nonneg hr0.le hL0
      have h7 : 0 ≤ c * Real.exp 1 := mul_nonneg hc0 (Real.exp_pos 1).le
      nlinarith [h6, h5, mul_nonneg hc0 hr0.le, h7]
    linarith
  have hD : (0:ℝ) ≤ 2/p := by positivity
  have hexpX : rexp ((3/2 + r) * max (Real.log ((3/2 + r) / p)) 0) ≤
      rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) :=
    Real.exp_le_exp.2 (by linarith [hX])
  have hexpY : rexp (r * max (Real.log (r / (p/2))) 0) ≤
      rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) :=
    Real.exp_le_exp.2 (by linarith [hY])
  have hkey : C * rexp ((3/2 + r) * max (Real.log ((3/2 + r) / p)) 0) +
      C * rexp (r * max (Real.log (r / (p/2))) 0) * (2/p) ≤
      C * (1 + 2/p) * rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) := by
    have h1 : C * rexp ((3/2 + r) * max (Real.log ((3/2 + r) / p)) 0) ≤
        C * rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) :=
      mul_le_mul_of_nonneg_left hexpX hC.le
    have h2 : C * rexp (r * max (Real.log (r / (p/2))) 0) * (2/p) ≤
        C * rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) * (2/p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpY hC.le) hD
    have hE : 0 < rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) := Real.exp_pos _
    nlinarith [h1, h2]
  refine hkey.trans ?_
  rw [show C * (1 + 2/p) * rexp (4 * (1 + c) * r * L + 4 * c * Real.exp 1) =
      rexp (Real.log (C * (1 + 2/p)) +
        (4 * (1 + c) * r * L + 4 * c * Real.exp 1)) by
    conv_rhs => rw [Real.exp_add, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.2
  have hDm : Real.log (C * (1 + 2/p)) ≤ max (Real.log (C * (1 + 2/p))) 0 := le_max_left _ _
  simp only [hc, cst] at *
  linarith

set_option maxHeartbeats 1000000 in
lemma bnd_le_exp_all {C p r : ℝ} (hC : 0 < C) (hp : 0 < p) (hr : 0 ≤ r) :
    bnd C p r ≤ rexp ((4 * (1 + cst p)) * r * Real.log r
      + (4 * cst p * Real.exp 1 + max (Real.log (C * (1 + 2/p))) 0 + 4 * (1 + cst p))) := by
  have hc0 : 0 ≤ cst p := (cst_pos p).le
  have hA0 : 0 ≤ 4 * (1 + cst p) := by linarith
  have h1 : bnd C p r ≤ bnd C p (max r 1) := bnd_mono hC hp hr (le_max_left _ _)
  have h2 := bnd_le_exp_one hC hp (le_max_right r 1)
  have h3 : r * Real.log r ≥ -1 := by
    rcases eq_or_lt_of_le hr with rfl | hr'
    · simp
    · exact mul_log_ge_neg_one hr'
  have h4 : max r 1 * Real.log (max r 1) ≤ r * Real.log r + 1 := by
    rcases le_or_gt 1 r with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h.le]
      simp only [mul_one, Real.log_one, mul_zero]
      linarith
  refine h1.trans (h2.trans ?_)
  apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left h4 hA0
  nlinarith

lemma exists_xi_growth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ,
    ‖completedRiemannZeta₀ z‖ ≤ rexp (A * ‖z‖ * Real.log ‖z‖ + B) := by
  obtain ⟨C, p, hC, hp, hker⟩ := exists_kernel_bound
  refine ⟨4 * (1 + cst p),
    4 * cst p * Real.exp 1 + max (Real.log (C * (1 + 2/p))) 0 + 4 * (1 + cst p), ?_, ?_, ?_⟩
  · have := (cst_pos p).le
    linarith
  · have h1 : 0 ≤ 4 * cst p * Real.exp 1 :=
      mul_nonneg (mul_nonneg (by norm_num) (cst_pos p).le) (Real.exp_pos 1).le
    have h2 : 0 ≤ max (Real.log (C * (1 + 2/p))) 0 := le_max_right _ _
    have h3 : 0 ≤ 4 * (1 + cst p) := by
      have := (cst_pos p).le
      linarith
    linarith
  · intro z
    exact le_trans (norm_completedRiemannZeta₀_le hC hp hker z) (bnd_le_exp_all hC hp (norm_nonneg z))

/-- **Z2, complete**: the divisor mass of `Λ₀` in the disk of radius `T` is
    `O(T log T)`. -/
theorem completedRiemannZeta₀_divisor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor completedRiemannZeta₀ (Metric.closedBall 0 T) u) ≤
        C * T * (Real.log T + 1) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_xi_growth
  exact zeroCount_le_of_xi_growth hA hB hbd


end XiGrowth

/-- On the line `re s = 3`, the completed zeta is bounded by a constant. -/
theorem norm_completedRiemannZeta₀_le_on_re_three {s : ℂ} (hs : s.re = 3) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 / Real.pi + 5 / 6 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hGammaR : Complex.Gammaℝ s ≠ 0 := by
    unfold Complex.Gammaℝ
    apply mul_ne_zero
    · intro h
      have h1 : ‖((Real.pi : ℂ) ^ (-s / 2))‖ = 0 := by rw [h]; simp
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at h1
      have h2 : (0:ℝ) < Real.pi ^ ((-s/2).re) := Real.rpow_pos_of_pos Real.pi_pos _
      linarith
    · apply Complex.Gamma_ne_zero
      intro m hm
      have h := congrArg Complex.re hm
      simp at h
      linarith
  have hLam : completedRiemannZeta₀ s =
      riemannZeta s * Complex.Gammaℝ s + 1 / s + 1 / (1 - s) := by
    have h1 : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
      riemannZeta_def_of_ne_zero hs0
    have h2 : completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
      completedRiemannZeta_eq s
    rw [h1, h2]
    field_simp
    ring
  rw [hLam]
  have hG : ‖Complex.Gammaℝ s‖ ≤ Real.pi ^ (-3/2:ℝ) * Real.sqrt Real.pi := by
    unfold Complex.Gammaℝ
    rw [norm_mul]
    have h1 : ‖((Real.pi : ℂ) ^ (-s / 2))‖ = Real.pi ^ (-3/2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 1
      simp [hs]
    rw [h1]
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply norm_Gamma_le_sqrt_pi
    · have h : (s/2).re = 3/2 := by simp [hs]
      rw [h]; norm_num
    · have h : (s/2).re = 3/2 := by simp [hs]
      rw [h]
  have hz : ‖riemannZeta s‖ ≤ 2 := norm_riemannZeta_le_two (by rw [hs]; norm_num)
  have h1s : ‖(1:ℂ) / s‖ ≤ 1 / 3 := by
    rw [norm_div, norm_one]
    have h3 : (3:ℝ) ≤ ‖s‖ := by
      have := Complex.re_le_norm s
      rw [hs] at this
      linarith
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h1s' : ‖(1:ℂ) / (1 - s)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    have h2 : (2:ℝ) ≤ ‖1 - s‖ := by
      have h := Complex.abs_re_le_norm (1 - s)
      simp only [Complex.sub_re, Complex.one_re] at h
      rw [hs] at h
      rw [show (1 - 3 : ℝ) = -2 by norm_num, abs_neg,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
      linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  have htri : ‖riemannZeta s * Complex.Gammaℝ s + 1 / s + 1 / (1 - s)‖ ≤
      ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ + (1 / 3 + 1 / 2) := by
    calc ‖riemannZeta s * Complex.Gammaℝ s + 1 / s + 1 / (1 - s)‖
        ≤ ‖riemannZeta s * Complex.Gammaℝ s + 1 / s‖ + ‖1 / (1 - s)‖ := norm_add_le _ _
      _ ≤ (‖riemannZeta s * Complex.Gammaℝ s‖ + ‖1 / s‖) + ‖1 / (1 - s)‖ := by
          have := norm_add_le (riemannZeta s * Complex.Gammaℝ s) (1 / s)
          linarith
      _ = ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ + (‖1 / s‖ + ‖1 / (1 - s)‖) := by
          rw [norm_mul]; ring
      _ ≤ ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ + (1 / 3 + 1 / 2) := by
          have := add_le_add h1s h1s'
          linarith
  refine htri.trans ?_
  have hprod : ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ ≤ 2 * (Real.pi ^ (-3/2:ℝ) * Real.sqrt Real.pi) := by
    apply mul_le_mul hz hG (norm_nonneg _) (by norm_num)
  have hpi : 2 * (Real.pi ^ (-3/2:ℝ) * Real.sqrt Real.pi) = 2 / Real.pi := by
    have hsqrt : Real.sqrt Real.pi = Real.pi ^ (1/2:ℝ) := Real.sqrt_eq_rpow ..
    rw [hsqrt]
    have hcombine : Real.pi ^ (-3/2:ℝ) * Real.pi ^ (1/2:ℝ) = Real.pi ^ (-1:ℝ) := by
      rw [← Real.rpow_add Real.pi_pos]
      norm_num
    rw [hcombine, Real.rpow_neg_one]
    ring
  nlinarith [hprod]

/-- Mirror of the boundary bound at `re = -2` via the functional equation. -/
theorem norm_completedRiemannZeta₀_le_on_re_neg_two {s : ℂ} (hs : s.re = -2) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 / Real.pi + 5 / 6 := by
  have h := norm_completedRiemannZeta₀_le_on_re_three (s := 1 - s) (by rw [Complex.sub_re, Complex.one_re, hs]; norm_num)
  rwa [completedRiemannZeta₀_one_sub] at h


/-- `(s - 1) ζ s` written through `Λ₀`, entire on `re s > -2` (the denominator's gamma
    factor has poles only at `s = -2m - 2`). Unlike `(s-1)ζ s` it is also defined at `1`,
    where it takes the value `1` (the residue). -/
noncomputable def zetaSubMul (s : ℂ) : ℂ :=
  ((s - 1) * s * completedRiemannZeta₀ s - (s - 1) + s) /
    (2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1))

theorem pi_cpow_ne_zero (s : ℂ) : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
  intro h
  have h1 : ‖((Real.pi : ℂ) ^ (-s / 2))‖ = 0 := by rw [h]; simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at h1
  have h2 : (0:ℝ) < Real.pi ^ ((-s/2).re) := Real.rpow_pos_of_pos Real.pi_pos _
  linarith

theorem zen_den_ne {s : ℂ} (hre : -1 ≤ s.re) :
    (2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (by norm_num) (pi_cpow_ne_zero s))
  apply Complex.Gamma_ne_zero
  intro m hm
  have h := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.div_re, Complex.natCast_re,
    Complex.neg_re, Complex.one_re] at h
  norm_num at h
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

set_option maxHeartbeats 1000000 in
theorem zetaSubMul_eq {s : ℂ} (hre : -1 ≤ s.re) (hs : s ≠ 1) :
    zetaSubMul s = (s - 1) * riemannZeta s := by
  rw [zetaSubMul, riemannZeta_eq_mul_completedRiemannZeta₀]
  have hden := zen_den_ne hre
  have hs1 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem differentiableAt_zetaSubMul {s : ℂ} (hre : -1 ≤ s.re) :
    DifferentiableAt ℂ zetaSubMul s := by
  have hden := zen_den_ne hre
  have hpi : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s := by
    have hfun : DifferentiableAt ℂ (fun s : ℂ => -s / 2) s := by fun_prop
    exact hfun.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hG : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2 + 1)) s := by
    have hfun : DifferentiableAt ℂ (fun s : ℂ => s / 2 + 1) s := by fun_prop
    have hgamma : DifferentiableAt ℂ Complex.Gamma (s / 2 + 1) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.div_re, Complex.natCast_re,
        Complex.neg_re, Complex.one_re] at h
      norm_num at h
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h := hgamma.comp (x := s) hfun
    simpa [Function.comp_def] using h
  have hΛ : DifferentiableAt ℂ completedRiemannZeta₀ s := differentiable_completedZeta₀ s
  have hnum : DifferentiableAt ℂ (fun s : ℂ =>
      (s - 1) * s * completedRiemannZeta₀ s - (s - 1) + s) s := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (s - 1) * s * completedRiemannZeta₀ s) s :=
      ((differentiableAt_id.sub (differentiableAt_const _)).mul differentiableAt_id).mul hΛ
    exact (h1.sub (differentiableAt_id.sub (differentiableAt_const _))).add differentiableAt_id
  have hden' : DifferentiableAt ℂ
      (fun s : ℂ => 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)) s :=
    ((differentiableAt_const _).mul hpi).mul hG
  exact hnum.div hden' hden


/-- `(s-1)ζ(s)/(s+2)³`, the function the strip Phragmén-Lindelöf argument applies to. -/
noncomputable def stripG (s : ℂ) : ℂ := zetaSubMul s / (s + 2) ^ 3

theorem norm_stripG_le_on_re_two {s : ℂ} (hs : s.re = 2) : ‖stripG s‖ ≤ 3 / 8 := by
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hs] at this
    norm_num at this
  have heq := zetaSubMul_eq (by rw [hs]; norm_num) hs1
  unfold stripG
  rw [heq, div_eq_mul_inv, norm_mul, norm_inv, norm_pow]
  have hζ2 : ‖riemannZeta s‖ ≤ 2 := norm_riemannZeta_le_two (by rw [hs])
  have hR : (4:ℝ) ≤ ‖s + 2‖ := by
    have h := Complex.re_le_norm (s + 2)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    rw [hs] at h
    norm_num at h
    linarith
  have hpos : (0:ℝ) < ‖s + 2‖ := by linarith
  have h1 : ‖s - 1‖ * ‖riemannZeta s‖ ≤ (‖s + 2‖ + 4) * 2 := by
    refine mul_le_mul ?_ hζ2 (norm_nonneg _) (by positivity)
    have h2 : s - 1 = (s + 2) - 3 := by ring
    calc ‖s - 1‖ = ‖(s + 2) - 3‖ := by rw [h2]
      _ ≤ ‖s + 2‖ + ‖(3:ℂ)‖ := norm_sub_le _ _
      _ = ‖s + 2‖ + 3 := by norm_num
      _ ≤ ‖s + 2‖ + 4 := by linarith
  have h3 : (‖s + 2‖ + 4) * 2 ≤ 3/8 * ‖s + 2‖ ^ 3 := by
    have hR0 : (0:ℝ) ≤ ‖s + 2‖ := hpos.le
    have hR3 : (64:ℝ) ≤ ‖s + 2‖ ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hR 3
      norm_num at h
      exact h
    nlinarith [sq_nonneg (‖s + 2‖ - 4), hR, hR3, hR0]
  rw [inv_eq_one_div, ← div_eq_mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < ‖s + 2‖ ^ 3)]
  rw [norm_mul]
  linarith


/-- On `re s = -1`, `ζ` is polynomially bounded: the functional equation transports
    the `re = 2` bound, with `Γ` at `re = 2` (Stirling) cancelled by `cos`. -/
theorem exists_norm_riemannZeta_le_on_re_neg_one :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = -1 →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 1) ^ (3/2 : ℝ) := by
  obtain ⟨c₁, c₂, T, hc1, hc2, hΓ⟩ := exists_norm_Gamma_bounds (3/2) (5/2) (by norm_num)
  have hT : (0:ℝ) < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- compact piece: ζ is continuous on the closed segment
  have hK : IsCompact {z : ℂ | z.re = -1 ∧ |z.im| ≤ max T 1} := by
    have h1 : {z : ℂ | z.re = -1 ∧ |z.im| ≤ max T 1} =
        (fun t : ℝ => (-1 : ℂ) + t * Complex.I) '' Set.Icc (-(max T 1)) (max T 1) := by
      ext z
      constructor
      · rintro ⟨hre, him⟩
        rw [abs_le] at him
        exact ⟨z.im, ⟨him.1, him.2⟩, by
          apply Complex.ext <;> simp [hre]⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨by simp, ?_⟩
        have him : ((fun t : ℝ => (-1 : ℂ) + t * Complex.I) t).im = t := by simp
        rw [him]
        rw [abs_le]
        exact ht
    rw [h1]
    exact isCompact_Icc.image_of_continuousOn (by fun_prop)
  have hcont : ContinuousOn riemannZeta {z : ℂ | z.re = -1 ∧ |z.im| ≤ max T 1} := by
    intro z hz
    exact (differentiableAt_riemannZeta (by
      rintro rfl
      have h := hz.1
      norm_num at h)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M (c₂ / Real.pi ^ 2), ?_, fun s hs => ?_⟩
  · refine lt_max_of_lt_right ?_
    positivity
  have hs0re : (1 - s).re = 2 := by rw [Complex.sub_re, Complex.one_re, hs]; norm_num
  have hs0im : (1 - s).im = -s.im := by simp
  have hfe : riemannZeta s = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) *
      Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) := by
    have h := riemannZeta_one_sub (s := 1 - s) (fun n hn => by
      have hre : (2:ℝ) = -(n:ℝ) := by
        have h' := congrArg Complex.re hn
        rw [hs0re] at h'
        simpa using h'
      have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith) (by intro h; have := congrArg Complex.re h; rw [hs0re] at this; norm_num at this)
    rwa [show 1 - (1 - s) = s by ring] at h
  have hζ0 : ‖riemannZeta (1 - s)‖ ≤ 2 := norm_riemannZeta_le_two (by rw [hs0re])
  have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have hpow : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ = (2 * Real.pi) ^ (-2 : ℝ) := by
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    congr 1
    rw [Complex.neg_re, hs0re]
  by_cases hcase : max T 1 ≤ |s.im|
  · rw [hfe]
    have hTle : T ≤ |s.im| := le_trans (le_max_left _ _) hcase
    have hΓ0 : ‖Complex.Gamma (1 - s)‖ ≤ c₂ * |s.im| ^ (3/2 : ℝ) *
        Real.exp (-(Real.pi * |s.im| / 2)) := by
      have h := (hΓ (1 - s) (by rw [hs0re]; norm_num) (by rw [hs0im]; simpa using hTle)).2
      rw [hs0re, hs0im, abs_neg] at h
      rwa [show (2:ℝ) - 1/2 = 3/2 by norm_num] at h
    have hcos : ‖Complex.cos (Real.pi * (1 - s) / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
      have h := norm_cos_le_exp_im (Real.pi * (1 - s) / 2)
      refine h.trans ?_
      apply Real.exp_le_exp.mpr
      rw [show (Real.pi * (1 - s) / 2).im = -(Real.pi * s.im / 2) by
        simp [Complex.div_im, Complex.mul_im]
        ring]
      rw [abs_neg, show Real.pi * s.im / 2 = (Real.pi / 2) * s.im by ring, abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi / 2)]
      exact le_of_eq (by ring)
    have hπhalf : Real.exp (-(Real.pi * |s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
      rw [← Real.exp_add]
      simp
    have hprod : ‖2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)‖ ≤
        c₂ / Real.pi ^ 2 * |s.im| ^ (3/2 : ℝ) := by
      have h1norm : ‖(2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ ≤
          2 * (2 * Real.pi) ^ (-2 : ℝ) := by
        rw [show (2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
          (((2 * (Real.pi : ℂ)) ^ (-(1 - s))) * 2) by ring, norm_mul, hpow]
        rw [show ‖(2:ℂ)‖ = 2 by simp]
        exact le_of_eq (by ring)
      have hΓcos : ‖Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2)‖ ≤
          c₂ * |s.im| ^ (3/2 : ℝ) := by
        have hm := norm_mul_le (Complex.Gamma (1 - s)) (Complex.cos (Real.pi * (1 - s) / 2))
        have hstep : ‖Complex.Gamma (1 - s)‖ *
            ‖Complex.cos (Real.pi * (1 - s) / 2)‖ ≤
            (c₂ * |s.im| ^ (3/2 : ℝ) * Real.exp (-(Real.pi * |s.im| / 2))) *
              Real.exp (Real.pi * |s.im| / 2) := by
          apply mul_le_mul hΓ0 hcos (norm_nonneg _) (by positivity)
        have hEF : (c₂ * |s.im| ^ (3/2 : ℝ) * Real.exp (-(Real.pi * |s.im| / 2))) *
              Real.exp (Real.pi * |s.im| / 2) = c₂ * |s.im| ^ (3/2 : ℝ) := by
          rw [mul_assoc, hπhalf, mul_one]
        exact hm.trans (hstep.trans (le_of_eq hEF))
      calc ‖(2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
            Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)‖
          = ‖(2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ *
            ‖Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)‖ := by
            rw [show (2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
              Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) =
              (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s))) *
              (Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) *
                riemannZeta (1 - s)) by ring]
            rw [norm_mul]
        _ ≤ (2 * (2 * Real.pi) ^ (-2 : ℝ)) * (c₂ * |s.im| ^ (3/2 : ℝ) * 2) := by
            apply mul_le_mul h1norm _ (norm_nonneg _) (by positivity)
            rw [norm_mul]
            exact mul_le_mul hΓcos hζ0 (norm_nonneg _) (by positivity)
        _ = c₂ / Real.pi ^ 2 * |s.im| ^ (3/2 : ℝ) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two]
            field_simp
    refine hprod.trans ?_
    have h1 : |s.im| ≤ |s.im| + 1 := by linarith [abs_nonneg s.im]
    have h2 : |s.im| ^ (3/2 : ℝ) ≤ (|s.im| + 1) ^ (3/2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
    have hpos : (0:ℝ) ≤ |s.im| ^ (3/2 : ℝ) := by positivity
    have hmax : c₂ / Real.pi ^ 2 ≤ max M (c₂ / Real.pi ^ 2) := le_max_right _ _
    have hmax0 : 0 ≤ max M (c₂ / Real.pi ^ 2) :=
      le_trans (div_nonneg hc2.le (by positivity)) hmax
    exact mul_le_mul hmax h2 hpos hmax0
  · have hlt : |s.im| < max T 1 := lt_of_not_ge hcase
    have hM' : ‖riemannZeta s‖ ≤ M := hM s ⟨hs, hlt.le⟩
    refine hM'.trans ?_
    have hmax : M ≤ max M (c₂ / Real.pi ^ 2) := le_max_left _ _
    have h1 : (1:ℝ) ≤ (|s.im| + 1) ^ (3/2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM'
    have hmax0 : 0 ≤ max M (c₂ / Real.pi ^ 2) := le_trans hM0 hmax
    nlinarith [h1, hM0, hmax0, hmax]

set_option maxHeartbeats 1000000 in
/-- Left-region bound: on `-6 ≤ re s ≤ -1` and `|im s| ≥ 2`, `ζ` is bounded by
    `|im s|^(13/2)`. The functional equation transports the `re ≥ 2` bound; the
    Gamma factor at `re ∈ [2,7]` is cancelled by `cos` at the same height. -/
theorem exists_norm_riemannZeta_le_on_re_le_neg_one :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -6 ≤ s.re → s.re ≤ -1 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ (13/2 : ℝ) := by
  obtain ⟨c₁, c₂, T, hc1, hc2, hΓ⟩ := exists_norm_Gamma_bounds 2 7 (by norm_num)
  have hT : (0:ℝ) < max T 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : IsCompact {z : ℂ | z.re ∈ Set.Icc (-6:ℝ) (-1) ∧ |z.im| ≤ max T 1} := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    constructor
    · have h1 : IsClosed {z : ℂ | z.re ∈ Set.Icc (-6:ℝ) (-1)} :=
        isClosed_Icc.preimage Complex.continuous_re
      have h2 : IsClosed {z : ℂ | |z.im| ≤ max T 1} := by
        have hEq : {z : ℂ | |z.im| ≤ max T 1} =
            Complex.im ⁻¹' Set.Icc (-(max T 1)) (max T 1) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
          rw [abs_le]
        rw [hEq]
        exact isClosed_Icc.preimage Complex.continuous_im
      simpa only [Set.ofPred_and] using h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0:ℂ))
        (r := 6 + max T 1 + 1)).subset ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 6 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have him : |z.im| ≤ max T 1 := hz.2
      linarith
  have hcont : ContinuousOn riemannZeta
      {z : ℂ | z.re ∈ Set.Icc (-6:ℝ) (-1) ∧ |z.im| ≤ max T 1} := by
    intro z hz
    exact (differentiableAt_riemannZeta (by
      rintro rfl
      have h := hz.1.2
      norm_num at h)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)), lt_max_of_lt_right (by positivity), ?_⟩
  intro s hs1 hs2 ht
  have hs0re : (1 - s).re = 1 - s.re := by simp
  have hs0im : (1 - s).im = -s.im := by simp
  have hfe : riemannZeta s = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) *
      Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) := by
    have h := riemannZeta_one_sub (s := 1 - s) (fun n hn => by
      have h' := congrArg Complex.re hn
      rw [hs0re] at h'
      simp only [Complex.neg_re, Complex.natCast_re] at h'
      have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith) (by
        intro h
        have := congrArg Complex.re h
        rw [hs0re] at this
        simp at this
        linarith)
    rwa [show 1 - (1 - s) = s by ring] at h
  have hζ0 : ‖riemannZeta (1 - s)‖ ≤ 2 := by
    apply norm_riemannZeta_le_two
    rw [hs0re]
    linarith
  have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have hpow : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ ≤ (2 * Real.pi) ^ (-2 : ℝ) := by
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    rw [Complex.neg_re, hs0re]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2 * Real.pi)
    linarith
  have hπhalf : Real.exp (-(Real.pi * |s.im| / 2)) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hcos : ‖Complex.cos (Real.pi * (1 - s) / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    have h := norm_cos_le_exp_im (Real.pi * (1 - s) / 2)
    refine h.trans ?_
    apply Real.exp_le_exp.mpr
    rw [show (Real.pi * (1 - s) / 2).im = -(Real.pi * s.im / 2) by
      simp [Complex.mul_im]
      ring]
    rw [abs_neg, show Real.pi * s.im / 2 = (Real.pi / 2) * s.im by ring, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi / 2)]
    exact le_of_eq (by ring)
  by_cases hcase : max T 1 ≤ |s.im|
  · have hTle : T ≤ |s.im| := le_trans (le_max_left _ _) hcase
    have hΓ0 : ‖Complex.Gamma (1 - s)‖ ≤ c₂ * |s.im| ^ (13/2 : ℝ) *
        Real.exp (-(Real.pi * |s.im| / 2)) := by
      have h := (hΓ (1 - s) (by rw [Set.mem_Icc, hs0re]; constructor <;> linarith)
        (by rw [hs0im, abs_neg]; exact hTle)).2
      rw [hs0im, abs_neg] at h
      refine h.trans ?_
      have hA1 : (1:ℝ) ≤ |s.im| := by linarith
      have hexp : (1 - s).re - 1/2 ≤ 13/2 := by rw [hs0re]; linarith
      have hle : |s.im| ^ ((1 - s).re - 1/2) ≤ |s.im| ^ (13/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA1 hexp
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc2.le) (by positivity)
    have hΓcos : ‖Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2)‖ ≤
        c₂ * |s.im| ^ (13/2 : ℝ) := by
      have hm := norm_mul_le (Complex.Gamma (1 - s)) (Complex.cos (Real.pi * (1 - s) / 2))
      have hstep : ‖Complex.Gamma (1 - s)‖ *
          ‖Complex.cos (Real.pi * (1 - s) / 2)‖ ≤
          (c₂ * |s.im| ^ (13/2 : ℝ) * Real.exp (-(Real.pi * |s.im| / 2))) *
            Real.exp (Real.pi * |s.im| / 2) := by
        apply mul_le_mul hΓ0 hcos (norm_nonneg _) (by positivity)
      have hEF : (c₂ * |s.im| ^ (13/2 : ℝ) * Real.exp (-(Real.pi * |s.im| / 2))) *
            Real.exp (Real.pi * |s.im| / 2) = c₂ * |s.im| ^ (13/2 : ℝ) := by
        rw [mul_assoc, hπhalf, mul_one]
      exact hm.trans (hstep.trans (le_of_eq hEF))
    have hprod : ‖2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)‖ ≤
        c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ) * |s.im| ^ (13/2 : ℝ) := by
      have h1norm : ‖(2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ ≤
          2 * (2 * Real.pi) ^ (-2 : ℝ) := by
        rw [show (2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
          2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) by ring, norm_mul]
        rw [show ‖(2:ℂ)‖ = 2 by simp]
        exact mul_le_mul (le_refl 2) hpow (by positivity) (by norm_num)
      calc ‖2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
            Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)‖
          = ‖(2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ *
            ‖Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) *
              riemannZeta (1 - s)‖ := by
            rw [show (2:ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
              Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) =
              (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s))) *
              (Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) *
                riemannZeta (1 - s)) by ring]
            rw [norm_mul]
        _ ≤ (2 * (2 * Real.pi) ^ (-2 : ℝ)) * (c₂ * |s.im| ^ (13/2 : ℝ) * 2) := by
            apply mul_le_mul h1norm _ (norm_nonneg _) (by positivity)
            rw [norm_mul]
            exact mul_le_mul hΓcos hζ0 (norm_nonneg _) (by positivity)
        _ = c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ) * |s.im| ^ (13/2 : ℝ) := by ring
    rw [hfe]
    exact hprod.trans (mul_le_mul (le_max_right _ _) (le_refl _) (by positivity)
      (le_trans (by positivity) (le_max_right _ _)))
  · have hlt : |s.im| < max T 1 := lt_of_not_ge hcase
    have hM' : ‖riemannZeta s‖ ≤ M := hM s ⟨⟨hs1, hs2⟩, hlt.le⟩
    have hmax : M ≤ max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)) := le_max_left _ _
    have hC0 : 0 ≤ max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)) :=
      le_trans (by positivity) (le_max_right _ _)
    have h1 : (1:ℝ) ≤ |s.im| ^ (13/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc ‖riemannZeta s‖ ≤ M := hM'
      _ ≤ max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)) := hmax
      _ = max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ max M (c₂ * 4 * (2 * Real.pi) ^ (-2 : ℝ)) * |s.im| ^ (13/2 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hC0


/-- On the closed strip `-2 ≤ re z ≤ 3`, the completed zeta is bounded by the boundary
constant. Phragmén-Lindelöf fills the strip from the two boundary bounds, the global order-one
growth supplying its a priori hypothesis. -/
theorem norm_completedRiemannZeta₀_le_on_strip {z : ℂ} (h1 : -2 ≤ z.re) (h2 : z.re ≤ 3) :
    ‖completedRiemannZeta₀ z‖ ≤ 2 / Real.pi + 5 / 6 := by
  obtain ⟨A, B, hA, hB, hbd⟩ := XiGrowth.exists_xi_growth
  have hA0 : 0 ≤ A := hA
  have hB0 : 0 ≤ B := hB
  refine PhragmenLindelof.vertical_strip (f := completedRiemannZeta₀) (a := -2) (b := 3)
    (C := 2 / Real.pi + 5 / 6) differentiable_completedZeta₀.diffContOnCl ?_ ?_ ?_ h1 h2
  · -- a priori growth in the strip, from the global order-one bound
    refine ⟨1/2, by linarith [Real.pi_gt_three], A + B + 1, ?_⟩
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hpow' : ∀ᶠ u : ℝ in Filter.atTop, (u + 4) ^ 2 ≤ Real.exp (1/2 * u) := by
      filter_upwards [Filter.eventually_ge_atTop (48:ℝ)] with u hu
      have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/2 * u by linarith) 5
      have h4 : (1/2 * u)^4 / 24 ≤ ∑ i ∈ Finset.range 5, (1/2*u)^i / (i.factorial : ℝ) := by
        have hmem : (4:ℕ) ∈ Finset.range 5 := by simp
        have h' := Finset.single_le_sum (f := fun i : ℕ => (1/2*u)^i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
        rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num] at h'
        exact h'
      have hquart : (u+4)^2 ≤ (1/2*u)^4 / 24 := by
        nlinarith [sq_nonneg (u - 48), sq_nonneg u]
      linarith [h4, h]
    have hsmall : ∀ᶠ u : ℝ in Filter.atTop,
        A * ((u + 4) * Real.log (u + 4)) + B ≤ (A + B + 1) * Real.exp (1/2 * u) := by
      filter_upwards [hpow', Filter.eventually_ge_atTop (1:ℝ)] with u hu hu1
      have hu4 : (1:ℝ) ≤ u + 4 := by linarith
      have hlog : Real.log (u + 4) ≤ u + 4 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hmul : (u + 4) * Real.log (u + 4) ≤ (u + 4) ^ 2 := by
        have hlog' : Real.log (u + 4) ≤ u + 4 :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        nlinarith [mul_nonneg (show (0:ℝ) ≤ u + 4 by linarith)
          (show (0:ℝ) ≤ u + 4 - Real.log (u + 4) by linarith)]
      have hexp1 : (1:ℝ) ≤ Real.exp (1/2 * u) := Real.one_le_exp (by linarith)
      have hAexp : A * ((u + 4) * Real.log (u + 4)) ≤ A * Real.exp (1/2 * u) :=
        mul_le_mul_of_nonneg_left (hmul.trans hu) hA0
      have hBexp : B ≤ B * Real.exp (1/2 * u) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp1 hB0]
      nlinarith [Real.exp_pos (1/2 * u), hexp1]
    have hu : ∀ᶠ z : ℂ in Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-2) 3),
        (1:ℝ) ≤ |z.im| ∧ z ∈ Complex.re ⁻¹' Set.Ioo (-2) 3 := by
      rw [Filter.eventually_inf_principal]
      rw [Filter.eventually_comap]
      filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with b hb a hab ha
      have hab' : |a.im| = b := hab
      exact ⟨by rw [hab']; exact hb, ha⟩
    have hsmall'' : ∀ᶠ z : ℂ in Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-2) 3),
        A * ((|z.im| + 4) * Real.log (|z.im| + 4)) + B ≤ (A + B + 1) * Real.exp (1/2 * |z.im|) := by
      rw [Filter.eventually_inf_principal]
      rw [Filter.eventually_comap]
      filter_upwards [hsmall] with b hb a hab ha
      have hab' : |a.im| = b := hab
      rw [hab']
      exact hb
    filter_upwards [hu, hsmall''] with z hz hsmall'
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hmem : z ∈ Complex.re ⁻¹' Set.Ioo (-2) 3 := hz.2
    have hre : |z.re| ≤ 3 := by
      rw [abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hnorm : ‖z‖ ≤ |z.im| + 4 :=
      (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have hnorm1 : (1:ℝ) ≤ ‖z‖ := le_trans hz.1 (Complex.abs_im_le_norm z)
    have hlogmono : ‖z‖ * Real.log ‖z‖ ≤ (|z.im| + 4) * Real.log (|z.im| + 4) := by
      apply mul_le_mul hnorm (Real.log_le_log (by linarith) hnorm)
      exact Real.log_nonneg hnorm1
      linarith
    calc ‖completedRiemannZeta₀ z‖ ≤ Real.exp (A * ‖z‖ * Real.log ‖z‖ + B) := hbd z
      _ ≤ Real.exp ((A + B + 1) * Real.exp (1/2 * |z.im|)) := by
          apply Real.exp_le_exp.2
          nlinarith [hsmall']
  · intro z hz
    exact norm_completedRiemannZeta₀_le_on_re_neg_two (by simpa using hz)
  · intro z hz
    exact norm_completedRiemannZeta₀_le_on_re_three (by simpa using hz)


/-- On the left edge `re s = -1` the strip function is bounded by a constant. -/
theorem exists_norm_stripG_le_on_re_neg_one :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, s.re = -1 → ‖stripG s‖ ≤ D := by
  obtain ⟨C, hC, hζ⟩ := exists_norm_riemannZeta_le_on_re_neg_one
  refine ⟨16 * C + 1, by positivity, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hs] at this
    norm_num at this
  have hn1 : (1:ℝ) ≤ ‖s + 2‖ := by
    have h := Complex.abs_re_le_norm (s + 2)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    rw [hs] at h
    norm_num at h
    exact h
  have him : |s.im| ≤ ‖s + 2‖ := by
    have h := Complex.abs_im_le_norm (s + 2)
    simpa using h
  have hRpos : (0:ℝ) < ‖s + 2‖ := lt_of_lt_of_le zero_lt_one hn1
  have heq := zetaSubMul_eq (by rw [hs]) hs1
  unfold stripG
  rw [heq, div_eq_mul_inv, norm_mul, norm_inv, norm_pow,
    inv_eq_one_div, ← div_eq_mul_one_div, div_le_iff₀ (pow_pos hRpos 3)]
  set u : ℝ := |s.im| + 1 with hu
  set w : ℝ := u ^ (3/2 : ℝ) with hw
  have hu1 : (1:ℝ) ≤ u := by rw [hu]; linarith [abs_nonneg s.im]
  have hu0 : (0:ℝ) < u := lt_of_lt_of_le zero_lt_one hu1
  have hun : u ≤ 2 * ‖s + 2‖ := by rw [hu]; linarith
  have hs1u : ‖s - 1‖ ≤ 2 * u := by
    refine (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    rw [hs, hu]
    rw [show (-1 - 1 : ℝ) = -2 by norm_num, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [abs_nonneg s.im]
  have huw : u ≤ w := by
    rw [hw]
    calc u = u ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ u ^ (3/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hww : w * w = u ^ 3 := by
    rw [hw, ← Real.rpow_add hu0]
    norm_num
  have h8 : u ^ 3 ≤ 8 * ‖s + 2‖ ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ u) hun 3
    rwa [show (2 * ‖s + 2‖) ^ 3 = 8 * ‖s + 2‖ ^ 3 by ring] at h
  have hzζ := hζ s (by rw [hs])
  have hw0 : (0:ℝ) ≤ w := by rw [hw]; positivity
  have hu0' : (0:ℝ) ≤ u := hu0.le
  rw [norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖
      ≤ (2 * u) * (C * w) :=
        mul_le_mul hs1u hzζ (norm_nonneg _) (by positivity)
    _ ≤ (2 * w) * (C * w) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * C * (w * w) := by ring
    _ = 2 * C * u ^ 3 := by rw [hww]
    _ ≤ 2 * C * (8 * ‖s + 2‖ ^ 3) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ ≤ (16 * C + 1) * ‖s + 2‖ ^ 3 := by
        have hp3 : (0:ℝ) ≤ ‖s + 2‖ ^ 3 := by positivity
        nlinarith


/-- From a bound on the strip function, a polynomial bound for `ζ` on the strip. -/
theorem norm_riemannZeta_le_of_stripG {D : ℝ}
    (hD : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖stripG s‖ ≤ D)
    {s : ℂ} (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 27 * D * |s.im| ^ 2 := by
  have hs1 : s ≠ 1 := by
    intro h
    have : s.im = 0 := by rw [h]; simp
    rw [this] at ht
    simp at ht
    linarith
  have heq := zetaSubMul_eq h1 hs1
  have hD' := hD s h1 h2
  have hnorm1 : (2:ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith
  have hnorm2 : ‖s + 2‖ ≤ 3 * |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s + 2)
    have him2 : |(s + 2).im| = |s.im| := by simp
    have hre : |(s + 2).re| ≤ 4 := by
      have h2 : (s + 2).re = s.re + 2 := by simp
      rw [h2]
      have h' : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |s.re + 2| ≤ |s.re| + |(2:ℝ)| := abs_add_le _ _
        _ = |s.re| + 2 := by norm_num
        _ ≤ 4 := by linarith
    rw [him2] at h
    linarith [abs_nonneg s.im]
  have hnpos : (0:ℝ) < ‖s + 2‖ := by
    have h := Complex.abs_re_le_norm (s + 2)
    have hre : (s + 2).re = s.re + 2 := by simp
    rw [hre] at h
    have h1 : (1:ℝ) ≤ |s.re + 2| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  have ht0 : (0:ℝ) < |s.im| := by linarith
  have hpos : (0:ℝ) < ‖s - 1‖ := by linarith
  have hstep : ‖riemannZeta s‖ = ‖stripG s‖ * ‖s + 2‖ ^ 3 / ‖s - 1‖ := by
    have hstrip : stripG s = (s - 1) * riemannZeta s / (s + 2) ^ 3 := by
      unfold stripG
      rw [heq]
    rw [hstrip, norm_div, norm_mul, norm_pow]
    field_simp
  have hD0 : (0:ℝ) ≤ D := le_trans (norm_nonneg _) hD'
  have hnum : ‖stripG s‖ * ‖s + 2‖ ^ 3 ≤ D * (3 * |s.im|) ^ 3 :=
    mul_le_mul hD' (pow_le_pow_left₀ (norm_nonneg _) hnorm2 3) (by positivity) (by positivity)
  rw [hstep]
  have hmid : ‖stripG s‖ * ‖s + 2‖ ^ 3 / ‖s - 1‖ ≤ D * (3 * |s.im|) ^ 3 / |s.im| := by
    rw [div_le_div_iff₀ hpos (by linarith : (0:ℝ) < |s.im|)]
    have hp1 : ‖stripG s‖ * ‖s + 2‖ ^ 3 * |s.im| ≤ (D * (3 * |s.im|) ^ 3) * |s.im| :=
      mul_le_mul_of_nonneg_right hnum ht0.le
    have hp2 : D * (3 * |s.im|) ^ 3 * |s.im| ≤ D * (3 * |s.im|) ^ 3 * ‖s - 1‖ :=
      mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (s - 1)) (by positivity)
    linarith [hp1, hp2]
  refine hmid.trans ?_
  rw [show D * (3 * |s.im|) ^ 3 / |s.im| = 27 * D * |s.im| ^ 2 by
    have h3 : (3 * |s.im|) ^ 3 = 27 * |s.im| ^ 3 := by ring
    rw [h3]
    have h4 : 27 * |s.im| ^ 3 / |s.im| = 27 * |s.im| ^ 2 := by
      rw [show (27:ℝ) * |s.im| ^ 3 = 27 * |s.im| ^ 2 * |s.im| by ring]
      rw [mul_div_cancel_right₀ _ ht0.ne']
    rw [show D * (27 * |s.im| ^ 3) / |s.im| = D * (27 * |s.im| ^ 3 / |s.im|) by ring, h4]
    ring]


/-- The mirror pairs the non-trivial zeros above the reference line with those
    below it: the two sides are the same type, so only the accounting
    distinguishes them. -/
def nontrivialZeroAboveEquivBelow :
    {s : ℂ // FortyTwoI.Analytic.NontrivialZero s ∧ 1/2 < s.re} ≃
      {s : ℂ // FortyTwoI.Analytic.NontrivialZero s ∧ s.re < 1/2} where
  toFun s := ⟨1 - s.1, FortyTwoI.Analytic.h_zero_symmetry s.1 s.2.1, by
    have := s.2.2
    simp only [Complex.sub_re, Complex.one_re]
    linarith⟩
  invFun s := ⟨1 - s.1, FortyTwoI.Analytic.h_zero_symmetry s.1 s.2.1, by
    have := s.2.2
    simp only [Complex.sub_re, Complex.one_re]
    linarith⟩
  left_inv s := by
    apply Subtype.ext
    simp
  right_inv s := by
    apply Subtype.ext
    simp

section StripGrowth

open Filter Asymptotics Bornology Complex
open scoped Topology Pointwise

set_option maxHeartbeats 1000000 in
/-- A priori growth of the strip function in the strip `-1 < re s < 2`: bounded `Λ₀`
    and a lower Stirling bound for `1/Γ` give `exp`-of-norm growth, the hypothesis of
    Phragmén-Lindelöf. -/
theorem exists_stripG_growth :
    ∃ A B : ℝ, stripG =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)]
      (fun w => Real.exp (B * ‖w‖ ^ A)) := by
  obtain ⟨c₁, c₂, T, hc1, hc2, hΓ⟩ := exists_norm_Gamma_bounds (1/2) 2 (by norm_num)
  set T' : ℝ := max T 1 with hT'
  have hT'1 : (1:ℝ) ≤ T' := le_max_right _ _
  have hT'T : T ≤ T' := le_max_left _ _
  refine ⟨1, Real.pi / 4 + 1, ?_⟩
  refine Asymptotics.IsBigO.of_bound (4 * ((2 / Real.pi + 5 / 6) + 1) * (Real.pi / (2 * c₁))) ?_
  have ht : Tendsto (fun w : ℂ => ‖w‖) (cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * T' + 2)),
    (eventually_mem_principal (Complex.re ⁻¹' Set.Ioo (-1) 2)).filter_mono
      (inf_le_right : _ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2) ≤ _)]
    with w hwN hw
  have hw1 : -1 < w.re := hw.1
  have hw2 : w.re < 2 := hw.2
  have him : 2 * T' ≤ |w.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    have hre : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_nonneg w.im]
  -- the Gamma argument
  set z : ℂ := w / 2 + 1 with hz
  have hzre : z.re = w.re / 2 + 1 := by simp [hz]
  have hzim : |z.im| = |w.im| / 2 := by simp [hz, abs_div]
  have hzre1 : (1/2 : ℝ) ≤ z.re := by rw [hzre]; linarith
  have hzre2 : z.re ≤ 2 := by rw [hzre]; linarith
  have hzimT : T ≤ |z.im| := by
    rw [hzim]
    have : T ≤ 2 * T' := by linarith
    linarith
  have hzim1 : (1:ℝ) ≤ |z.im| := by
    rw [hzim]
    have : (1:ℝ) ≤ 2 * T' := by linarith
    linarith
  have hGz := (hΓ z ⟨hzre1, hzre2⟩ hzimT).1
  have hpow1 : (1:ℝ) ≤ |z.im| ^ (z.re - 1/2) := Real.one_le_rpow hzim1 (by linarith)
  have hGz' : c₁ * Real.exp (-(Real.pi * |w.im| / 4)) ≤ ‖Complex.Gamma (w / 2 + 1)‖ := by
    have hEq : Real.exp (-(Real.pi * |z.im| / 2)) = Real.exp (-(Real.pi * |w.im| / 4)) := by
      rw [hzim]; ring_nf
    rw [← hEq, ← hz]
    calc c₁ * Real.exp (-(Real.pi * |z.im| / 2))
        = c₁ * 1 * Real.exp (-(Real.pi * |z.im| / 2)) := by ring
      _ ≤ c₁ * |z.im| ^ (z.re - 1/2) * Real.exp (-(Real.pi * |z.im| / 2)) := by
          gcongr
      _ ≤ ‖Complex.Gamma z‖ := hGz
  -- the pi power
  have hpi : (Real.pi : ℝ)⁻¹ ≤ ‖(Real.pi : ℂ) ^ (-w / 2)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have h : (-w / 2).re = -w.re / 2 := by simp
    rw [h]
    have h1 : (-1:ℝ) ≤ -w.re / 2 := by linarith
    have h2 : Real.pi ^ (-1:ℝ) ≤ Real.pi ^ (-w.re / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) h1
    rwa [Real.rpow_neg_one] at h2
  -- denominator lower bound
  have hden : 2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4))) ≤
      ‖2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)‖ := by
    rw [norm_mul, norm_mul]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num)) hGz'
      (by positivity) (by positivity)
  -- numerator bound
  have hΛ : ‖completedRiemannZeta₀ w‖ ≤ 2 / Real.pi + 5 / 6 :=
    norm_completedRiemannZeta₀_le_on_strip (by linarith) (by linarith)
  set R : ℝ := ‖w‖ + 2 with hR
  have hR0 : (0:ℝ) ≤ R := by rw [hR]; positivity
  have hR1 : (1:ℝ) ≤ R := by rw [hR]; linarith [norm_nonneg w]
  have hw1' : ‖w - 1‖ ≤ R := by
    rw [hR]
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + 1 := by norm_num
      _ ≤ ‖w‖ + 2 := by linarith
  have hw' : ‖w‖ ≤ R := by rw [hR]; linarith
  have hnum : ‖(w - 1) * w * completedRiemannZeta₀ w - (w - 1) + w‖ ≤
      (2 / Real.pi + 5 / 6) * R ^ 2 + 1 := by
    have hres : (w - 1) * w * completedRiemannZeta₀ w - (w - 1) + w =
        (w - 1) * w * completedRiemannZeta₀ w + 1 := by ring
    rw [hres]
    calc ‖(w - 1) * w * completedRiemannZeta₀ w + 1‖
        ≤ ‖(w - 1) * w * completedRiemannZeta₀ w‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ = ‖w - 1‖ * ‖w‖ * ‖completedRiemannZeta₀ w‖ + 1 := by
          rw [norm_mul, norm_mul]; norm_num
      _ ≤ R * R * (2 / Real.pi + 5 / 6) + 1 := by
          have hM0 : (0:ℝ) ≤ 2 / Real.pi + 5 / 6 := by positivity
          have := mul_le_mul (mul_le_mul hw1' hw' (norm_nonneg _) hR0) hΛ (norm_nonneg _) (by positivity)
          linarith
      _ = (2 / Real.pi + 5 / 6) * R ^ 2 + 1 := by ring
  -- pointwise bound on stripG
  have hzetaSub : zetaSubMul w =
      ((w - 1) * w * completedRiemannZeta₀ w - (w - 1) + w) /
        (2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)) := rfl
  have hdenpos : (0:ℝ) < 2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4))) := by
    have : (0:ℝ) < (Real.pi : ℝ)⁻¹ := by positivity
    positivity
  have hden0 : (0:ℝ) ≤ 2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4))) := hdenpos.le
  have hzsm : ‖zetaSubMul w‖ ≤
      ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) * (Real.pi / (2 * c₁)) *
        Real.exp (Real.pi * |w.im| / 4) := by
    rw [hzetaSub, norm_div]
    have hdiv : ‖(w - 1) * w * completedRiemannZeta₀ w - (w - 1) + w‖ /
        ‖2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)‖ ≤
        ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) /
          (2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4)))) := by
      rw [div_le_div_iff₀ (norm_pos_iff.mpr (zen_den_ne (le_of_lt hw1))) hdenpos]
      calc ‖(w - 1) * w * completedRiemannZeta₀ w - (w - 1) + w‖ *
            (2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4))))
          ≤ ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) *
            (2 * (Real.pi : ℝ)⁻¹ * (c₁ * Real.exp (-(Real.pi * |w.im| / 4)))) := by
            gcongr
        _ ≤ ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) *
            ‖2 * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1)‖ := by
            gcongr
    refine hdiv.trans (le_of_eq ?_)
    field_simp
    rw [← Real.exp_add, show -(Real.pi * |w.im| / 4) + Real.pi * |w.im| / 4 = 0 by ring,
      Real.exp_zero]
  have hden3 : (1:ℝ) ≤ ‖w + 2‖ ^ 3 := by
    have h : (1:ℝ) ≤ ‖w + 2‖ := by
      have h' := Complex.re_le_norm (w + 2)
      have hre : (w + 2).re = w.re + 2 := by simp
      rw [hre] at h'
      linarith
    calc (1:ℝ) = 1 ^ 3 := by norm_num
      _ ≤ ‖w + 2‖ ^ 3 := by gcongr
  have hstrip : ‖stripG w‖ ≤
      ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) * (Real.pi / (2 * c₁)) *
        Real.exp (Real.pi * |w.im| / 4) := by
    have hunfold : stripG w = zetaSubMul w / (w + 2) ^ 3 := rfl
    rw [hunfold, norm_div, norm_pow]
    refine (div_le_self (by positivity) hden3).trans hzsm
  -- absorb the polynomial factor into exp
  set u : ℝ := ‖w‖ with hu
  have hu0 : (0:ℝ) ≤ u := by rw [hu]; positivity
  have hpoly : (2 / Real.pi + 5 / 6) * R ^ 2 + 1 ≤ 4 * ((2 / Real.pi + 5 / 6) + 1) * Real.exp u := by
    have hM0 : (0:ℝ) ≤ 2 / Real.pi + 5 / 6 := by positivity
    have hR2 : R ^ 2 = (u + 2) ^ 2 := by rw [hR, hu]
    have hexp : (u + 2) ^ 2 ≤ 4 * Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu0 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      nlinarith [sq_nonneg u, sq_nonneg (u - 2)]
    have h1 : (2 / Real.pi + 5 / 6) * R ^ 2 + 1 ≤
        ((2 / Real.pi + 5 / 6) + 1) * R ^ 2 := by
      have : (1:ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith
    calc (2 / Real.pi + 5 / 6) * R ^ 2 + 1
        ≤ ((2 / Real.pi + 5 / 6) + 1) * R ^ 2 := h1
      _ ≤ ((2 / Real.pi + 5 / 6) + 1) * (4 * Real.exp u) := by
          gcongr
      _ = 4 * ((2 / Real.pi + 5 / 6) + 1) * Real.exp u := by ring
  have habs : |w.im| ≤ u := by rw [hu]; exact Complex.abs_im_le_norm w
  have hexpim : Real.exp (Real.pi * |w.im| / 4) ≤ Real.exp (Real.pi * u / 4) := by
    apply Real.exp_le_exp.mpr
    have hpi4 : (0:ℝ) ≤ Real.pi / 4 := by positivity
    have h := mul_le_mul_of_nonneg_left habs hpi4
    rw [show Real.pi * |w.im| / 4 = Real.pi / 4 * |w.im| by ring,
      show Real.pi * u / 4 = Real.pi / 4 * u by ring]
    exact h
  have hfinal : ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) * (Real.pi / (2 * c₁)) *
        Real.exp (Real.pi * |w.im| / 4) ≤
      4 * ((2 / Real.pi + 5 / 6) + 1) * (Real.pi / (2 * c₁)) *
        Real.exp ((Real.pi / 4 + 1) * u) := by
    have hc : (0:ℝ) < Real.pi / (2 * c₁) := by positivity
    calc ((2 / Real.pi + 5 / 6) * R ^ 2 + 1) * (Real.pi / (2 * c₁)) *
          Real.exp (Real.pi * |w.im| / 4)
        ≤ (4 * ((2 / Real.pi + 5 / 6) + 1) * Real.exp u) * (Real.pi / (2 * c₁)) *
          Real.exp (Real.pi * u / 4) := by
          gcongr
      _ = 4 * ((2 / Real.pi + 5 / 6) + 1) * (Real.pi / (2 * c₁)) *
          Real.exp ((Real.pi / 4 + 1) * u) := by
          have hrew : 4 * ((2 / Real.pi + 5 / 6) + 1) * Real.exp u * (Real.pi / (2 * c₁)) *
                Real.exp (Real.pi * u / 4) =
              4 * ((2 / Real.pi + 5 / 6) + 1) * (Real.pi / (2 * c₁)) *
                (Real.exp u * Real.exp (Real.pi * u / 4)) := by ring
          rw [hrew, ← Real.exp_add]
          congr 1
          ring
  refine hstrip.trans ?_
  rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_one]
  exact hfinal

set_option maxHeartbeats 1000000 in
/-- Phragmén-Lindelöf fills the strip: the two edge bounds for `stripG` (`re = 2` and
    `re = -1`) and its a priori growth give a uniform bound on `-1 ≤ re s ≤ 2`. -/
theorem exists_norm_stripG_le_on_closed_strip :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖stripG s‖ ≤ D := by
  obtain ⟨D, hDpos, hD⟩ := exists_norm_stripG_le_on_re_neg_one
  obtain ⟨A, B, hg⟩ := exists_stripG_growth
  have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2) ⊆ Complex.re ⁻¹' Set.Icc (-1) 2 := by
    intro z hz
    have h1 : z.re ∈ Complex.re '' closure (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2) := ⟨z, hz, rfl⟩
    have h2 : Complex.re '' closure (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2) ⊆
        closure (Complex.re '' (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2)) :=
      image_closure_subset_closure_image continuous_re
    have h3 : Complex.re '' (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2) = Set.Ioo (-1:ℝ) 2 :=
      Set.image_preimage_eq _ Complex.re_surjective
    rw [h3, closure_Ioo (by norm_num)] at h2
    exact h2 h1
  have hderiv : ∀ z : ℂ, -1 ≤ z.re → DifferentiableAt ℂ stripG z := by
    intro z hz
    have hden : (z + 2) ^ 3 ≠ 0 := by
      apply pow_ne_zero
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (differentiableAt_zetaSubMul hz).div
      ((differentiableAt_id.add (differentiableAt_const _)).pow 3) hden
  have hdiff : DiffContOnCl ℂ stripG (Complex.re ⁻¹' Set.Ioo (-1:ℝ) 2) := by
    refine ⟨fun z hz => (hderiv z (le_of_lt hz.1)).differentiableWithinAt, fun z hz => ?_⟩
    exact (hderiv z (hcl hz).1).continuousAt.continuousWithinAt
  refine ⟨max D (3/8), lt_max_of_lt_left hDpos, fun s h1 h2 => ?_⟩
  exact TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num) hdiff ⟨A, B, hg⟩
    (fun w hw => (hD w hw).trans (le_max_left _ _))
    (fun w hw => (norm_stripG_le_on_re_two hw).trans (le_max_right _ _))
    ⟨h1, h2⟩

/-- The strip bound on `ζ` itself: on `-1 ≤ re s ≤ 2` and `|im s| ≥ 2`, the
    polynomial bound inherited from `stripG`. -/
theorem exists_norm_riemannZeta_le_on_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ 2 := by
  obtain ⟨D, hDpos, hD⟩ := exists_norm_stripG_le_on_closed_strip
  exact ⟨27 * D, by positivity, fun s h1 h2 ht => by
    simpa using norm_riemannZeta_le_of_stripG hD h1 h2 ht⟩

set_option maxHeartbeats 1000000 in
/-- On the disc of radius `8` about `2 + T i` (`T ≥ 10`), `ζ` is `O(T^(13/2))`:
    the strip bound, the `re ≥ 2` bound and the left-region bound, with the disc
    contained in `-6 ≤ re ≤ 10` and `|im| ≤ T + 8 ≤ 2(T+1)`. -/
theorem exists_norm_riemannZeta_le_on_disc :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ s : ℂ, ‖s - (2 + T * Complex.I)‖ ≤ 8 →
      ‖riemannZeta s‖ ≤ C * (T + 1) ^ (13/2 : ℝ) := by
  obtain ⟨C₀, hC₀, hstrip⟩ := exists_norm_riemannZeta_le_on_strip
  obtain ⟨C₁, hC₁, hleft⟩ := exists_norm_riemannZeta_le_on_re_le_neg_one
  refine ⟨max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)), lt_max_of_lt_left (by norm_num),
    fun T hT s hs => ?_⟩
  have hre : |s.re - 2| ≤ 8 := by
    have h := Complex.abs_re_le_norm (s - (2 + T * Complex.I))
    have h' : |(s - (2 + T * Complex.I)).re| = |s.re - 2| := by simp
    rw [h'] at h
    exact h.trans hs
  have him : |s.im - T| ≤ 8 := by
    have h := Complex.abs_im_le_norm (s - (2 + T * Complex.I))
    have h' : |(s - (2 + T * Complex.I)).im| = |s.im - T| := by simp
    rw [h'] at h
    exact h.trans hs
  have hsre1 : -6 ≤ s.re := by have h := (abs_le.mp hre).1; linarith
  have himle : |s.im| ≤ T + 8 := by
    rw [abs_le]
    have h := abs_le.mp him
    constructor <;> linarith
  have him2 : 2 ≤ |s.im| := by
    have h := (abs_le.mp him).1
    have h1 : (2:ℝ) ≤ s.im := by linarith
    exact le_trans h1 (le_abs_self s.im)
  have hT1 : (1:ℝ) ≤ T + 1 := by linarith
  have h2T : T + 8 ≤ 2 * (T + 1) := by linarith
  have hpow2 : (T + 1) ^ 2 ≤ (T + 1) ^ (13/2 : ℝ) := by
    rw [show ((T + 1) ^ 2 : ℝ) = (T + 1) ^ (2:ℝ) by rw [Real.rpow_two]]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hC : (0:ℝ) ≤ (T + 1) ^ (13/2 : ℝ) := by positivity
  have hCmax0 : (0:ℝ) ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) :=
    le_trans (by norm_num) (le_max_left _ _)
  rcases le_or_gt 2 s.re with h2 | h2
  · have h := norm_riemannZeta_le_two h2
    have h1 : (1:ℝ) ≤ (T + 1) ^ (13/2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    have hm : (2:ℝ) ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) := le_max_left _ _
    calc ‖riemannZeta s‖ ≤ 2 := h
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) * (T + 1) ^ (13/2 : ℝ) :=
          mul_le_mul hm h1 (by norm_num) hCmax0
  · rcases le_or_gt s.re (-1) with h3 | h3
    · have h := hleft s hsre1 h3 him2
      refine h.trans ?_
      have himle' : |s.im| ≤ 2 * (T + 1) := himle.trans h2T
      have himpow : |s.im| ^ (13/2 : ℝ) ≤
          (2:ℝ) ^ (13/2 : ℝ) * (T + 1) ^ (13/2 : ℝ) := by
        calc |s.im| ^ (13/2 : ℝ) ≤ (2 * (T + 1)) ^ (13/2 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) himle' (by norm_num)
          _ = (2:ℝ) ^ (13/2 : ℝ) * (T + 1) ^ (13/2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by linarith)
      have hm : (2:ℝ) ^ (13/2 : ℝ) * C₁ ≤
          max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc C₁ * |s.im| ^ (13/2 : ℝ) ≤
            C₁ * ((2:ℝ) ^ (13/2 : ℝ) * (T + 1) ^ (13/2 : ℝ)) :=
            mul_le_mul_of_nonneg_left himpow hC₁.le
        _ = ((2:ℝ) ^ (13/2 : ℝ) * C₁) * (T + 1) ^ (13/2 : ℝ) := by ring_nf
        _ ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) * (T + 1) ^ (13/2 : ℝ) :=
            mul_le_mul_of_nonneg_right hm hC
    · have h := hstrip s h3.le h2.le him2
      refine h.trans ?_
      have himle' : |s.im| ≤ 2 * (T + 1) := himle.trans h2T
      have himsq : |s.im| ^ 2 ≤ 4 * (T + 1) ^ 2 := by
        calc |s.im| ^ 2 ≤ (2 * (T + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) himle' 2
          _ = 4 * (T + 1) ^ 2 := by ring
      have hm : 4 * C₀ ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc C₀ * |s.im| ^ 2 ≤ C₀ * (4 * (T + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left himsq hC₀.le
        _ = 4 * C₀ * (T + 1) ^ 2 := by ring
        _ ≤ 4 * C₀ * (T + 1) ^ (13/2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ ≤ max 2 (max (4 * C₀) ((2:ℝ) ^ (13/2 : ℝ) * C₁)) * (T + 1) ^ (13/2 : ℝ) :=
            mul_le_mul_of_nonneg_right hm hC

set_option maxHeartbeats 1000000 in
/-- On the line `re s = 2`, `ζ` is bounded below: the constant term dominates the
    absolutely convergent tail. -/
theorem norm_riemannZeta_ge_on_re_two {s : ℂ} (hs : s.re = 2) :
    (2 - Real.pi ^ 2 / 6 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsumm : Summable fun n : ℕ => (1:ℂ) / (↑n + 1 : ℂ) ^ s := by
    simpa using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs1)
  have hsplit := hsumm.tsum_eq_zero_add
  have htail : ‖∑' n : ℕ, (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ ≤
      Real.pi ^ 2 / 6 - 1 := by
    have hsumm' : Summable fun n : ℕ => (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s :=
      (summable_nat_add_iff 1).mpr hsumm
    refine (norm_tsum_le_tsum_norm hsumm'.norm).trans ?_
    have hnorm : ∀ n : ℕ, ‖(1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ = (((n:ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      have hcast : (((n + 1 : ℕ) + 1 : ℂ)) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 2)]
      rw [hs, show ((n + 2 : ℕ) : ℝ) = (n:ℝ) + 2 by push_cast; ring]
      rw [Real.rpow_two, one_div]
    rw [tsum_congr hnorm]
    have hz := hasSum_zeta_nat (k := 1) (by norm_num)
    have hfun : (fun n : ℕ => ((n:ℝ) ^ (2:ℝ))⁻¹) = fun n : ℕ => 1 / (n:ℝ)^(2*1) := by
      funext n
      rw [show (2*1 : ℕ) = 2 by norm_num, one_div]
      norm_num
    have hval : (∑' n : ℕ, ((n:ℝ) ^ (2:ℝ))⁻¹) = Real.pi ^ 2 / 6 := by
      rw [hfun, hz.tsum_eq]
      norm_num [bernoulli_two]
      ring
    have hfsum : Summable fun n : ℕ => ((n:ℝ) ^ (2:ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hrec := hfsum.sum_add_tsum_nat_add 2
    rw [hval] at hrec
    norm_num [Finset.sum_range_succ] at hrec
    linarith
  have h1 : (1:ℝ) ≤ ‖(1:ℂ) + ∑' n : ℕ, (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ +
      ‖∑' n : ℕ, (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ := by
    have h := norm_add_le ((1:ℂ) + ∑' n : ℕ, (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s)
      (-(∑' n : ℕ, (1:ℂ) / ((n + 1 : ℕ) + 1 : ℂ) ^ s))
    simpa using h
  have h0 : (1:ℂ) / ((0:ℕ) + 1 : ℂ) ^ s = 1 := by norm_num
  rw [hsplit, h0]
  linarith



set_option maxHeartbeats 2000000 in
/-- **The `ζ'/ζ` segment bound at a fixed height with a zero gap.** If every zero of
    `ζ` within `4` of the height `t ≥ 10` is at distance at least `δ` from it, then on
    the horizontal segment `im s = t`, `-1 ≤ re s ≤ 2`,

    `‖ζ'/ζ(s)‖ ≤ C (log t + 1) (1 + 1/δ)`

    with `C` absolute. Landau's local lemma on the disc of radius `8` about `2 + t i`
    (inner radius `4`), the disc bound for the size and the Jensen count for the
    number of zeros. -/
theorem exists_norm_logDeriv_le_of_sep :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ t → ∀ δ : ℝ, 0 < δ →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - t| ≤ 4 → δ ≤ |ρ.im - t|) →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = t →
        ‖logDeriv riemannZeta s‖ ≤ C * (Real.log t + 1) * (1 + 1 / δ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_riemannZeta_le_on_disc
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  set A : ℝ := max 1 (C / (2 - Real.pi ^ 2 / 6)) with hA
  have hA1 : (1:ℝ) ≤ A := le_max_left _ _
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le one_pos hA1
  have hlogA : (0:ℝ) ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 2, by positivity,
    fun t ht δ hδ hsep s hs1 hs2 hsim => ?_⟩
  have ht0 : (0:ℝ) < t := by linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  set z₀ : ℂ := 2 + t * Complex.I with hz₀
  have hz₀re : z₀.re = 2 := by simp [hz₀]
  have hz₀im : z₀.im = t := by simp [hz₀]
  -- analyticity on the disc of radius 8: the pole is at distance `√(1+t²) > 8`
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall z₀ 8) := by
    intro w hw
    have hw8 : ‖w - z₀‖ ≤ 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hne : w ≠ 1 := by
      intro h
      have h1 : ‖(1:ℂ) - z₀‖ = Real.sqrt (1 + t ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [hz₀re, hz₀im]
        ring_nf
      have h2 : ‖(1:ℂ) - z₀‖ ≤ ‖(1:ℂ) - w‖ + ‖w - z₀‖ := by
        rw [show (1:ℂ) - z₀ = ((1:ℂ) - w) + (w - z₀) by ring_nf]
        exact norm_add_le _ _
      have h3 : (8:ℝ) < Real.sqrt (1 + t ^ 2) := by
        rw [show (8:ℝ) = Real.sqrt (8^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have hw0 : ‖(1:ℂ) - w‖ = 0 := by rw [h]; simp
      linarith
    exact analyticOn_riemannZeta w (by simpa using hne)
  -- the centre does not vanish
  have hz₀0 : riemannZeta z₀ ≠ 0 := by
    have h := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    intro h0
    rw [h0] at h
    simp at h
    linarith
  -- the size ratio on the outer sphere
  set M : ℝ := max 1 (C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) with hM
  have hM1 : (1:ℝ) ≤ M := le_max_left _ _
  have hMpos : (0:ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hMbound : ∀ w ∈ Metric.sphere z₀ 8, ‖riemannZeta w‖ ≤ M * ‖riemannZeta z₀‖ := by
    intro w hw
    have hw8 : ‖w - z₀‖ = 8 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hd := hC t ht w (by simpa [hz₀] using hw8.le)
    have hzc := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    have h2 : C * (t + 1) ^ (13/2 : ℝ) ≤
        (C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) * ‖riemannZeta z₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left hzc (by positivity)
    exact hd.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  -- the point is at distance at most 3 from the centre, and not a zero
  have hz3 : ‖s - z₀‖ ≤ 3 := by
    have hre : (s - z₀).re = s.re - 2 := by simp [hz₀]
    have him : (s - z₀).im = 0 := by simp [hz₀, hsim]
    have h := Complex.norm_le_abs_re_add_abs_im (s - z₀)
    rw [hre, him, abs_zero, add_zero] at h
    have h' : |s.re - 2| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hz : ‖s - z₀‖ < 4 := by linarith
  have hfz : riemannZeta s ≠ 0 := by
    intro h0
    have him0 : |s.im - t| = 0 := by rw [hsim]; simp
    have h : δ ≤ |s.im - t| := hsep s h0 (by rw [him0]; norm_num)
    rw [him0] at h
    linarith
  -- Landau's lemma
  have hlandau := AnalyticOnNhd.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le
    (f := riemannZeta) (z₀ := z₀) (R := 8) (r := 4) (M := M) hf (by norm_num) hMbound hz hfz
  set D : Function.locallyFinsuppWithin (Metric.closedBall z₀ 4) ℤ :=
    MeromorphicOn.divisor riemannZeta (Metric.closedBall z₀ 4) with hD
  have hf4 : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall z₀ 4) :=
    hf.mono (fun x hx => by
      simp only [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      linarith)
  have hdcoe : ∀ x : ℂ, D x = MeromorphicOn.divisor riemannZeta (Metric.closedBall z₀ 4) x := by
    intro x
    simp only [hD]
  have hDnn : ∀ ρ, 0 ≤ D ρ := fun ρ => by
    rw [hdcoe ρ]
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf4 ρ
  have hlogM0 : (0:ℝ) ≤ Real.log M := Real.log_nonneg hM1
  -- the error term
  have herr : ‖logDeriv riemannZeta s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤ 28 * Real.log M := by
    refine hlandau.trans ?_
    have hnum : 4 * (4 + ‖s - z₀‖) ≤ 28 := by linarith [hz3]
    have hden : (1:ℝ) ≤ (4 - ‖s - z₀‖) ^ 2 := by nlinarith
    have hfrac : 4 * (4 + ‖s - z₀‖) / (4 - ‖s - z₀‖) ^ 2 ≤ 28 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < (4 - ‖s - z₀‖) ^ 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hfrac hlogM0
  -- the zero count by Jensen
  have hcount : ((∑ᶠ ρ, D ρ : ℤ) : ℝ) ≤ Real.log M / Real.log 2 := by
    have h := AnalyticOnNhd.sum_divisor_le_log_div_log (z₀ := z₀) (R := 8) (r := 4) (M := M)
      hf (by norm_num) (by norm_num) hz₀0 hMbound
    rw [show (8:ℝ) / 4 = 2 by norm_num] at h
    rw [hD]
    exact_mod_cast h
  -- the principal part
  have hSfin : D.support.Finite :=
    hf.meromorphicOn.divisor_support_finite_of_subset (isCompact_closedBall z₀ 8)
      (Metric.closedBall_subset_closedBall (by norm_num))
  have hsum : ‖∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤ (Real.log M / Real.log 2) / δ := by
    have hsum_eq : ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) = ∑ ρ ∈ hSfin.toFinset, (D ρ : ℂ) / (s - ρ) :=
      finsum_eq_sum_of_support_subset _ (by
        rw [hSfin.coe_toFinset]
        intro x hx
        rw [Function.mem_support] at hx ⊢
        intro hx0
        exact hx (by rw [hx0]; simp))
    rw [hsum_eq]
    have hcast : (∑ x ∈ hSfin.toFinset, (D x : ℝ)) = ((∑ᶠ x, D x : ℤ) : ℝ) := by
      have hS_eq : ∑ x ∈ hSfin.toFinset, D x = ∑ᶠ x, D x :=
        (finsum_eq_sum_of_support_subset (f := D) (by rw [hSfin.coe_toFinset])).symm
      rw [← hS_eq]
      push_cast
      ring
    calc ‖∑ ρ ∈ hSfin.toFinset, (D ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ hSfin.toFinset, ‖(D ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ) / δ := by
          apply Finset.sum_le_sum
          intro ρ hρ
          have hρsupp : ρ ∈ D.support := by
            rw [← hSfin.coe_toFinset]
            exact hρ
          have hρne : D ρ ≠ 0 := Function.mem_support.mp hρsupp
          have hρU : ρ ∈ Metric.closedBall z₀ 4 := (D.supportWithinDomain hρsupp)
          have hDne : 0 < D ρ := lt_of_le_of_ne (hDnn ρ) (Ne.symm hρne)
          have himle : |ρ.im - t| ≤ 4 := by
            have h := Complex.abs_im_le_norm (ρ - z₀)
            rw [show (ρ - z₀).im = ρ.im - t by simp [hz₀]] at h
            have h' : ‖ρ - z₀‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρU
            linarith
          have hzero : riemannZeta ρ = 0 := by
            have hord : meromorphicOrderAt riemannZeta ρ ≠ 0 := by
              intro h0
              apply hρne
              rw [hdcoe ρ, MeromorphicOn.divisor_apply hf4.meromorphicOn hρU, h0]
              simp
            have hnn : 0 ≤ meromorphicOrderAt riemannZeta ρ :=
              (hf4 ρ hρU).meromorphicOrderAt_nonneg
            have hpos : 0 < meromorphicOrderAt riemannZeta ρ := lt_of_le_of_ne' hnn hord
            exact tendsto_nhds_unique
              ((hf4 ρ hρU).continuousAt.mono_left nhdsWithin_le_nhds)
              (tendsto_zero_of_meromorphicOrderAt_pos hpos)
          have hdist : δ ≤ ‖s - ρ‖ := by
            have h := hsep ρ hzero himle
            have him : |(s - ρ).im| = |ρ.im - t| := by
              rw [show (s - ρ).im = -(ρ.im - t) by simp [hsim], abs_neg]
            have h2 := Complex.abs_im_le_norm (s - ρ)
            rw [him] at h2
            linarith
          have hDpos : (0:ℝ) < (D ρ : ℝ) := by exact_mod_cast hDne
          calc ‖(D ρ : ℂ) / (s - ρ)‖ = (D ρ : ℝ) / ‖s - ρ‖ := by
                rw [norm_div, norm_intCast, ← Int.cast_abs, abs_of_nonneg (hDnn ρ)]
            _ ≤ (D ρ : ℝ) / δ := div_le_div_of_nonneg_left hDpos.le hδ hdist
      _ = (∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ)) / δ := by rw [Finset.sum_div]
      _ ≤ (Real.log M / Real.log 2) / δ := by
          apply div_le_div_of_nonneg_right _ hδ.le
          rw [hcast]
          exact hcount
  -- combine
  have hsplit : logDeriv riemannZeta s =
      (logDeriv riemannZeta s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)) + ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add herr hsum).trans ?_
  -- arithmetic
  have hlogM : Real.log M ≤ Real.log A + 13 / 2 * Real.log 2 + 13 / 2 * Real.log t := by
    have hMle : M ≤ A * (t + 1) ^ (13/2 : ℝ) := by
      rw [hM, hA]
      refine max_le ?_ ?_
      · have : (1:ℝ) ≤ (t + 1) ^ (13/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [le_max_left (1:ℝ) (C / (2 - Real.pi ^ 2 / 6))]
      · have h2 : C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6) ≤
            max 1 (C / (2 - Real.pi ^ 2 / 6)) * (t + 1) ^ (13/2 : ℝ) := by
          rw [show C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6) =
            (C / (2 - Real.pi ^ 2 / 6)) * (t + 1) ^ (13/2 : ℝ) by ring_nf]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact h2
    have hlog : Real.log M ≤ Real.log (A * (t + 1) ^ (13/2 : ℝ)) :=
      Real.log_le_log hMpos hMle
    rw [Real.log_mul hA0.ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    have hlogt1 : Real.log (t + 1) ≤ Real.log 2 + Real.log t := by
      rw [← Real.log_mul (by norm_num) ht0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogt0 : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht1
  have hL0 : (0:ℝ) ≤ Real.log A + 13 / 2 * Real.log 2 + 13 / 2 := by
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hLM : Real.log M ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) := by
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (13/2 : ℝ) * Real.log t ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * Real.log t :=
      mul_le_mul_of_nonneg_right (by linarith) hlogt0
    have h4 : Real.log A + 13 / 2 * Real.log 2 ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 1 := by linarith
    nlinarith [hlogM, h3, h4]
  have hLx : (0:ℝ) ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) :=
    mul_nonneg hL0 (by linarith)
  have hinv : (1:ℝ) / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2]
    linarith
  have hmain1 : 28 * Real.log M ≤ 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) *
      (Real.log t + 1) := by nlinarith [hLM]
  have hmain2 : Real.log M / Real.log 2 / δ ≤ 2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) *
      (Real.log t + 1) / δ := by
    have hstep : Real.log M / Real.log 2 = Real.log M * (1 / Real.log 2) := by ring_nf
    rw [hstep]
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith [mul_le_mul_of_nonneg_left hinv hlogM0]
  have h1δ : (1:ℝ) ≤ 1 + 1 / δ := by
    have : (0:ℝ) < 1 / δ := by positivity
    linarith
  have hδ' : (0:ℝ) ≤ 1 / δ := le_of_lt (by positivity)
  calc 28 * Real.log M + Real.log M / Real.log 2 / δ
      ≤ 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) +
        2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ :=
        add_le_add hmain1 hmain2
    _ ≤ 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) := by
        calc 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) +
              2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ
            = 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
              2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) / δ := by ring
          _ ≤ 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) := by
              have hX : 0 ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ :=
                div_nonneg hLx hδ.le
              have h1 : 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) ≤
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) := by
                nlinarith [hLx]
              have h2 : 2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) ≤
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) := by
                linarith
              rw [show 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) / δ =
                  28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) by ring,
                show 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) =
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) by ring]
              linarith
    _ = 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 2 *
        (Real.log t + 1) * (1 + 1 / δ) := by ring

set_option maxHeartbeats 1000000 in
/-- A local zero count for `ζ` near height `T`: the zeros in the disc of radius `2`
    about `2 + T i` are `O(log T)`. The strip bound supplies the growth on the
    circle of radius `3`; Jensen's inequality counts the zeros. -/
theorem exists_local_zero_count_shifted :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + (2 + T * Complex.I)))
        (Metric.closedBall 0 (5/2)) u) ≤ K * (Real.log T + 1) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_riemannZeta_le_on_strip
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨(max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) + 1) /
    Real.log (6/5), by positivity, fun T hT => ?_⟩
  have hT0 : (0:ℝ) < T := by linarith
  have hT2 : (2:ℝ) ≤ T := by linarith
  set c : ℂ := 2 + T * Complex.I with hc
  set g : ℂ → ℂ := fun w => riemannZeta (w + c) with hg
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  -- analyticity on the ball of radius 3
  have hana : AnalyticOnNhd ℂ g (Metric.closedBall 0 3) := by
    intro w hw
    have hw3 : ‖w‖ ≤ 3 := by simpa using hw
    have hsne : w + c ≠ 1 := by
      intro h
      have hnorm : w = 1 - c := by rw [← h]; ring
      have him : (1 - c).im = -T := by simp [hc]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have hle : ‖w‖ ≤ 3 := hw3
      rw [hnorm] at hle
      have h' : ‖(1 - c : ℂ)‖ = Real.sqrt (1 + T ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
        ring_nf
      rw [h'] at hle
      have : (3:ℝ) < Real.sqrt (1 + T ^ 2) := by
        rw [show (3:ℝ) = Real.sqrt (3^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    have hanaζ : AnalyticAt ℂ riemannZeta (w + c) :=
      analyticOn_riemannZeta (w + c) (by simpa using hsne)
    exact AnalyticAt.comp (x := w) (f := fun w : ℂ => w + c) hanaζ
      (analyticAt_id.add analyticAt_const)
  have hg0 : g 0 ≠ 0 := by
    have h := norm_riemannZeta_ge_on_re_two (s := c) hcre
    have hne : riemannZeta c ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
      linarith
    simpa [hg, hc] using hne
  -- the circle bound
  have hM1 : (1:ℝ) ≤ max 2 (C * (T + 3) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
  have hbound : ∀ z ∈ Metric.sphere (0:ℂ) |(3:ℝ)|, ‖g z‖ ≤ max 2 (C * (T + 3) ^ 2) := by
    intro z hz
    have hz3 : ‖z‖ = 3 := by simpa using hz
    have hzre : |z.re| ≤ 3 := by
      rw [← hz3]; exact Complex.abs_re_le_norm z
    have hzim : |z.im| ≤ 3 := by
      rw [← hz3]; exact Complex.abs_im_le_norm z
    have hsre : (z + c).re = z.re + 2 := by simp [hc]
    have hsim : (z + c).im = z.im + T := by simp [hc]
    have h1 : -1 ≤ (z + c).re := by
      rw [hsre]
      linarith [neg_abs_le z.re, abs_nonneg z.re]
    have him : 2 ≤ |(z + c).im| := by
      rw [hsim, add_comm z.im T]
      have h' : T - |z.im| ≤ |T + z.im| := by
        have h := abs_add_le (T + z.im) (-z.im)
        rw [add_neg_cancel_right, abs_neg, abs_of_pos hT0] at h
        linarith
      linarith
    by_cases h2 : (z + c).re ≤ 2
    · have h := hC (z + c) h1 h2 him
      have himle : |(z + c).im| ≤ T + 3 := by
        rw [hsim]
        have h := abs_add_le z.im T
        rw [abs_of_pos hT0] at h
        linarith [abs_nonneg z.im]
      have hsq : |(z + c).im| ^ 2 ≤ (T + 3) ^ 2 := by
        have h0 : (0:ℝ) ≤ |(z + c).im| := abs_nonneg _
        have hy : (0:ℝ) ≤ T + 3 := by linarith
        nlinarith [himle, h0, hy]
      calc ‖riemannZeta (z + c)‖ ≤ C * |(z + c).im| ^ 2 := h
        _ ≤ C * (T + 3) ^ 2 := mul_le_mul_of_nonneg_left hsq hCpos.le
        _ ≤ max 2 (C * (T + 3) ^ 2) := le_max_right _ _
    · have h := norm_riemannZeta_le_two (le_of_lt (not_le.mp h2))
      exact h.trans (le_max_left _ _)
  -- Jensen
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := 5/2) (R := 3)
    (M := max 2 (C * (T + 3) ^ 2)) (f := g) (by norm_num) (by norm_num) hM1 hana hg0 hbound
  rw [show |(5/2:ℝ)| = 5/2 by norm_num,
    show (3:ℝ) / (5/2) = 6/5 by norm_num] at hjensen
  refine hjensen.trans ?_
  -- the log ratio is O(log T)
  have hge : 2 - Real.pi ^ 2 / 6 ≤ ‖g 0‖ := by
    have h := norm_riemannZeta_ge_on_re_two (s := c) hcre
    simpa [hg, hc] using h
  have hnorm0 : (0:ℝ) < ‖g 0‖ := lt_of_lt_of_le hc0 hge
  have hMle : max 2 (C * (T + 3) ^ 2) ≤ (C + 2) * (T + 3) ^ 2 := by
    have hT3 : (1:ℝ) ≤ (T + 3) ^ 2 := by nlinarith
    have h1 : 2 ≤ (2:ℝ) * (T + 3) ^ 2 := by nlinarith
    have h2 : C * (T + 3) ^ 2 ≤ (C + 2) * (T + 3) ^ 2 := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact max_le (h1.trans (by nlinarith)) h2
  have hM0 : (0:ℝ) < max 2 (C * (T + 3) ^ 2) := lt_of_lt_of_le zero_lt_one hM1
  have hlog : Real.log (max 2 (C * (T + 3) ^ 2) / ‖g 0‖) / Real.log (6/5) ≤
      (max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) + 1) *
        (Real.log T + 1) / Real.log (6/5) := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < Real.log (6/5))
      (by positivity : (0:ℝ) < Real.log (6/5))]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlog3 : Real.log (6/5) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/5)
      linarith
    have hsplit : Real.log (max 2 (C * (T + 3) ^ 2) / ‖g 0‖) =
        Real.log (max 2 (C * (T + 3) ^ 2)) - Real.log ‖g 0‖ :=
      Real.log_div hM0.ne' hnorm0.ne'
    have hlogM : Real.log (max 2 (C * (T + 3) ^ 2)) ≤ Real.log (C + 2) + 2 * Real.log (T + 3) := by
      have hpos : (0:ℝ) < (C + 2) * (T + 3) ^ 2 := by positivity
      calc Real.log (max 2 (C * (T + 3) ^ 2)) ≤ Real.log ((C + 2) * (T + 3) ^ 2) :=
            Real.log_le_log hM0 hMle
        _ = Real.log (C + 2) + 2 * Real.log (T + 3) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast
            ring
    have hlogT3 : Real.log (T + 3) ≤ Real.log 2 + Real.log T := by
      rw [← Real.log_mul (by norm_num) hT0.ne']
      apply Real.log_le_log (by positivity)
      linarith
    have hlower : Real.log (2 - Real.pi ^ 2 / 6) ≤ Real.log ‖g 0‖ := Real.log_le_log hc0 hge
    have hkey : Real.log (max 2 (C * (T + 3) ^ 2) / ‖g 0‖) ≤
        (max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6))) + 2 * Real.log T := by
      rw [hsplit]
      have h1 : Real.log ‖g 0‖ ≥ Real.log (2 - Real.pi ^ 2 / 6) := hlower
      have hmax : Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6) ≤
          max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) :=
        le_max_right _ _
      linarith [hlogM, hlogT3, hlower]
    have h2 : (max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) + 2 * Real.log T) ≤
        (max 2 (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) + 1) *
          (Real.log T + 1) := by
      nlinarith [le_max_left (2:ℝ) (Real.log (C + 2) + 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)),
        hlogT, hlog2]
    exact mul_le_mul_of_nonneg_right (hkey.trans h2) (by positivity)
  rw [div_mul_eq_mul_div]
  exact hlog

set_option maxHeartbeats 1000000 in
/-- The local zero count on the actual disc about `2 + T i`. -/
theorem exists_local_zero_count :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + T * Complex.I) (5/2)) u) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count_shifted
  refine ⟨K, hK, fun T hT => ?_⟩
  set c : ℂ := 2 + T * Complex.I with hc
  have hset : Metric.closedBall (0:ℂ) (5/2) + ({c} : Set ℂ) = Metric.closedBall c (5/2) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    · intro hx
      refine ⟨x - c, ?_, c, rfl, by ring⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hcongr : (∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + c))
        (Metric.closedBall 0 (5/2)) u)
      = ∑ᶠ v, MeromorphicOn.divisor riemannZeta (Metric.closedBall c (5/2)) v := by
    have h1 : ∀ u : ℂ, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + c))
        (Metric.closedBall 0 (5/2)) u =
        MeromorphicOn.divisor riemannZeta (Metric.closedBall c (5/2)) (u + c) := by
      intro u
      have h := MeromorphicOn.divisor_comp_add_const_eq_divisor
        (U := Metric.closedBall (0:ℂ) (5/2)) (c := c) (f := riemannZeta) (x := u + c)
      rw [hset] at h
      simpa [Function.comp_def] using h
    rw [finsum_congr h1]
    exact finsum_comp (fun u : ℂ => u + c) (Equiv.addRight c).bijective
  rw [← hcongr]
  exact hK' T hT

set_option maxHeartbeats 1000000 in
/-- The local zero count at the radius Landau's lemma needs: zeros of `ζ` in the
    disc of radius `7/2` about `2 + T i` are `O(log T)`. Jensen on the disc of
    radius `7`, whose size is the disc bound `O(T^(13/2))`. -/
theorem exists_local_zero_count_rad_seven_halves :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 10 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + (2 + T * Complex.I)))
        (Metric.closedBall 0 (7/2)) u) ≤ K * (Real.log T + 1) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_riemannZeta_le_on_disc
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨(max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) +
    13 / 2 + 1) / Real.log 2, by positivity, fun T hT => ?_⟩
  have hT0 : (0:ℝ) < T := by linarith
  set c : ℂ := 2 + T * Complex.I with hc
  set g : ℂ → ℂ := fun w => riemannZeta (w + c) with hg
  have hcre : c.re = 2 := by simp [hc]
  -- analyticity on the ball of radius 7
  have hana : AnalyticOnNhd ℂ g (Metric.closedBall 0 7) := by
    intro w hw
    have hw7 : ‖w‖ ≤ 7 := by simpa using hw
    have hsne : w + c ≠ 1 := by
      intro h
      have hnorm : w = 1 - c := by rw [← h]; ring
      have him : (1 - c).im = -T := by simp [hc]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have hle : ‖w‖ ≤ 7 := hw7
      rw [hnorm] at hle
      have h' : ‖(1 - c : ℂ)‖ = Real.sqrt (1 + T ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
        ring_nf
      rw [h'] at hle
      have : (7:ℝ) < Real.sqrt (1 + T ^ 2) := by
        rw [show (7:ℝ) = Real.sqrt (7^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    have hanaζ : AnalyticAt ℂ riemannZeta (w + c) :=
      analyticOn_riemannZeta (w + c) (by simpa using hsne)
    exact AnalyticAt.comp (x := w) (f := fun w : ℂ => w + c) hanaζ
      (analyticAt_id.add analyticAt_const)
  have hg0 : g 0 ≠ 0 := by
    have h := norm_riemannZeta_ge_on_re_two (s := c) hcre
    have hne : riemannZeta c ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
      linarith
    simpa [hg, hc] using hne
  -- the circle bound, straight from the disc bound
  have hM1 : (1:ℝ) ≤ max 2 (C * (T + 1) ^ (13/2 : ℝ)) := le_trans (by norm_num) (le_max_left _ _)
  have hbound : ∀ z ∈ Metric.sphere (0:ℂ) (7:ℝ),
      ‖g z‖ ≤ max 2 (C * (T + 1) ^ (13/2 : ℝ)) := by
    intro z hz
    have hz7 : ‖z‖ = 7 := by simpa using hz
    have h := hC T hT (z + c) (by simpa [hc] using hz7.le.trans (by norm_num : (7:ℝ) ≤ 8))
    exact h.trans (le_max_right _ _)
  -- Jensen
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := 7/2) (R := 7)
    (M := max 2 (C * (T + 1) ^ (13/2 : ℝ))) (f := g) (by norm_num) (by norm_num)
    hM1 hana hg0 hbound
  rw [show |(7/2:ℝ)| = 7/2 by norm_num,
    show (7:ℝ) / (7/2) = 2 by norm_num] at hjensen
  refine hjensen.trans ?_
  have hge : 2 - Real.pi ^ 2 / 6 ≤ ‖g 0‖ := by
    have h := norm_riemannZeta_ge_on_re_two (s := c) hcre
    simpa [hg, hc] using h
  have hnorm0 : (0:ℝ) < ‖g 0‖ := lt_of_lt_of_le hc0 hge
  have hMle : max 2 (C * (T + 1) ^ (13/2 : ℝ)) ≤ (C + 2) * (T + 1) ^ (13/2 : ℝ) := by
    have hT1 : (1:ℝ) ≤ (T + 1) ^ (13/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h1 : 2 ≤ (2:ℝ) * (T + 1) ^ (13/2 : ℝ) := by linarith
    have h2 : C * (T + 1) ^ (13/2 : ℝ) ≤ (C + 2) * (T + 1) ^ (13/2 : ℝ) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact max_le (h1.trans (by nlinarith [hT1])) h2
  have hM0 : (0:ℝ) < max 2 (C * (T + 1) ^ (13/2 : ℝ)) := lt_of_lt_of_le zero_lt_one hM1
  have hlog : Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ)) / ‖g 0‖) / Real.log 2 ≤
      (max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) +
        13 / 2 + 1) * (Real.log T + 1) / Real.log 2 := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < Real.log 2)
      (by positivity : (0:ℝ) < Real.log 2)]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hsplit : Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ)) / ‖g 0‖) =
        Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ))) - Real.log ‖g 0‖ :=
      Real.log_div hM0.ne' hnorm0.ne'
    have hlogM : Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ))) ≤
        Real.log (C + 2) + 13 / 2 * Real.log (T + 1) := by
      have hpos : (0:ℝ) < (C + 2) * (T + 1) ^ (13/2 : ℝ) := by positivity
      calc Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ)))
          ≤ Real.log ((C + 2) * (T + 1) ^ (13/2 : ℝ)) := Real.log_le_log hM0 hMle
        _ = Real.log (C + 2) + 13 / 2 * Real.log (T + 1) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have hlogT1 : Real.log (T + 1) ≤ Real.log 2 + Real.log T := by
      rw [← Real.log_mul (by norm_num) hT0.ne']
      apply Real.log_le_log (by positivity)
      linarith
    have hlower : Real.log (2 - Real.pi ^ 2 / 6) ≤ Real.log ‖g 0‖ := Real.log_le_log hc0 hge
    have hkey : Real.log (max 2 (C * (T + 1) ^ (13/2 : ℝ)) / ‖g 0‖) ≤
        (max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6))) +
          13 / 2 * Real.log T := by
      rw [hsplit]
      have hmax : Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6) ≤
          max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) :=
        le_max_right _ _
      linarith [hlogM, hlogT1, hlower]
    have h2 : (max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) +
        13 / 2 * Real.log T) ≤
        (max 2 (Real.log (C + 2) + 13 / 2 * Real.log 2 - Real.log (2 - Real.pi ^ 2 / 6)) +
          13 / 2 + 1) * (Real.log T + 1) := by
      nlinarith [le_max_left (2:ℝ) (Real.log (C + 2) + 13 / 2 * Real.log 2 -
        Real.log (2 - Real.pi ^ 2 / 6)), hlogT, hlog2]
    exact mul_le_mul_of_nonneg_right (hkey.trans h2) (by positivity)
  rw [div_mul_eq_mul_div]
  exact hlog

set_option maxHeartbeats 1000000 in
/-- The radius-`7/2` zero count on the actual disc about `2 + T i`. -/
theorem exists_local_zero_count_seven_halves :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 10 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + T * Complex.I) (7/2)) u) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count_rad_seven_halves
  refine ⟨K, hK, fun T hT => ?_⟩
  set c : ℂ := 2 + T * Complex.I with hc
  have hset : Metric.closedBall (0:ℂ) (7/2) + ({c} : Set ℂ) = Metric.closedBall c (7/2) := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    · intro hx
      refine ⟨x - c, ?_, c, rfl, by ring⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hcongr : (∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + c))
        (Metric.closedBall 0 (7/2)) u)
      = ∑ᶠ v, MeromorphicOn.divisor riemannZeta (Metric.closedBall c (7/2)) v := by
    have h1 : ∀ u : ℂ, MeromorphicOn.divisor (fun w : ℂ => riemannZeta (w + c))
        (Metric.closedBall 0 (7/2)) u =
        MeromorphicOn.divisor riemannZeta (Metric.closedBall c (7/2)) (u + c) := by
      intro u
      have h := MeromorphicOn.divisor_comp_add_const_eq_divisor
        (U := Metric.closedBall (0:ℂ) (7/2)) (c := c) (f := riemannZeta) (x := u + c)
      rw [hset] at h
      simpa [Function.comp_def] using h
    rw [finsum_congr h1]
    exact finsum_comp (fun u : ℂ => u + c) (Equiv.addRight c).bijective
  rw [← hcongr]
  exact hK' T hT

/-- Zeros of `ζ` cannot accumulate at a point away from the pole: the identity
    principle on the connected domain `{1}ᶜ` would make `ζ` vanish at `2`. -/
theorem false_of_frequently_zero {z : ℂ} (hz : z ≠ 1)
    (hfreq : ∃ᶠ x in 𝓝[≠] z, riemannZeta x = 0) : False := by
  have hanaU : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact analyticOn_riemannZeta w (by simpa using hw)
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1:ℂ)).isPreconnected
  have hzU : z ∈ ({1}ᶜ : Set ℂ) := by simpa using hz
  have hzero := hanaU.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hzU hfreq
  have h2 : (2:ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  exact riemannZeta_ne_zero_of_one_le_re (by norm_num) (hzero h2)

/-- `ζ` is not locally zero away from its pole. -/
theorem riemannZeta_not_eventually_zero {z : ℂ} (hz : z ≠ 1) :
    ¬ (riemannZeta =ᶠ[𝓝 z] 0) := by
  intro h
  exact false_of_frequently_zero hz (h.filter_mono nhdsWithin_le_nhds).frequently

set_option maxHeartbeats 2000000 in
/-- Zeros of `ζ` in the disc of radius `6` about `2 + T i` are `O(log T)`: Jensen
    with `r = 6`, `R = 8`, and the disc bound for the size. -/
theorem exists_local_zero_count_six :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 10 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall (2 + T * Complex.I) 6) u) ≤
        K * (Real.log T + 1) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_riemannZeta_le_on_disc
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  set A : ℝ := max 1 (C / (2 - Real.pi ^ 2 / 6)) with hA
  have hA1 : (1:ℝ) ≤ A := le_max_left _ _
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le one_pos hA1
  have hlogA : (0:ℝ) ≤ Real.log A := Real.log_nonneg hA1
  have hlog86 : (0:ℝ) < Real.log (8/6) := Real.log_pos (by norm_num)
  refine ⟨(Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) + 1, by positivity,
    fun T hT => ?_⟩
  have ht0 : (0:ℝ) < T := by linarith
  have ht1 : (1:ℝ) ≤ T := by linarith
  set z₀ : ℂ := 2 + T * Complex.I with hz₀
  have hz₀re : z₀.re = 2 := by simp [hz₀]
  have hf8 : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall z₀ 8) := by
    intro w hw
    have hw8 : ‖w - z₀‖ ≤ 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hne : w ≠ 1 := by
      intro h
      have h1 : ‖(1:ℂ) - z₀‖ = Real.sqrt (1 + T ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have hre : ((1:ℂ) - z₀).re = -1 := by
          simp only [hz₀, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, add_zero]
          norm_num
        have him : ((1:ℂ) - z₀).im = -T := by
          simp only [hz₀, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, zero_add, sub_zero]
          norm_num
        rw [hre, him]
        norm_num
      have h2 : ‖(1:ℂ) - z₀‖ ≤ ‖(1:ℂ) - w‖ + ‖w - z₀‖ := by
        rw [show (1:ℂ) - z₀ = ((1:ℂ) - w) + (w - z₀) by ring]
        exact norm_add_le _ _
      have h3 : (8:ℝ) < Real.sqrt (1 + T ^ 2) := by
        rw [show (8:ℝ) = Real.sqrt (8^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have hw0 : ‖(1:ℂ) - w‖ = 0 := by rw [h]; simp
      linarith
    exact analyticOn_riemannZeta w (by simpa using hne)
  have hz₀0 : riemannZeta z₀ ≠ 0 := by
    have h := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    intro h0
    rw [h0] at h
    simp at h
    linarith
  set M : ℝ := max 1 (C * (T + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) with hM
  have hM1 : (1:ℝ) ≤ M := le_max_left _ _
  have hMpos : (0:ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hMbound : ∀ w ∈ Metric.sphere z₀ 8, ‖riemannZeta w‖ ≤ M * ‖riemannZeta z₀‖ := by
    intro w hw
    have hw8 : ‖w - z₀‖ = 8 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hd := hC T hT w (by simpa [hz₀] using hw8.le)
    have hzc := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    have h2 : C * (T + 1) ^ (13/2 : ℝ) ≤
        (C * (T + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) * ‖riemannZeta z₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left hzc (by positivity)
    exact hd.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have h := AnalyticOnNhd.sum_divisor_le_log_div_log (z₀ := z₀) (R := 8) (r := 6) (M := M)
    hf8 (by norm_num) (by norm_num) hz₀0 hMbound
  refine h.trans ?_
  have hlogM : Real.log M ≤ Real.log A + 13 / 2 * Real.log 2 + 13 / 2 * Real.log T := by
    have hMle : M ≤ A * (T + 1) ^ (13/2 : ℝ) := by
      rw [hM, hA]
      refine max_le ?_ ?_
      · have : (1:ℝ) ≤ (T + 1) ^ (13/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [le_max_left (1:ℝ) (C / (2 - Real.pi ^ 2 / 6))]
      · rw [show C * (T + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6) =
          (C / (2 - Real.pi ^ 2 / 6)) * (T + 1) ^ (13/2 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlog : Real.log M ≤ Real.log (A * (T + 1) ^ (13/2 : ℝ)) :=
      Real.log_le_log hMpos hMle
    rw [Real.log_mul hA0.ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    have hlogT1 : Real.log (T + 1) ≤ Real.log 2 + Real.log T := by
      rw [← Real.log_mul (by norm_num) ht0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlogT0 : (0:ℝ) ≤ Real.log T := Real.log_nonneg ht1
  have hML : Real.log M ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log T + 1) := by
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (13/2 : ℝ) * Real.log T ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) hlogT0
    have h4 : Real.log A + 13 / 2 * Real.log 2 ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 1 := by linarith
    nlinarith [hlogM, h3, h4]
  have hmain : Real.log M / Real.log (8/6) ≤
      (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) * (Real.log T + 1) := by
    calc Real.log M / Real.log (8/6)
        ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log T + 1) / Real.log (8/6) :=
          div_le_div_of_nonneg_right hML hlog86.le
      _ = (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) * (Real.log T + 1) := by
          ring
  have hfinal : Real.log M / Real.log (8/6) ≤
      ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) + 1) * (Real.log T + 1) := by
    have hx : (0:ℝ) ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) * (Real.log T + 1) := by
      have : (0:ℝ) ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) / Real.log (8/6) := by positivity
      exact mul_nonneg this (by linarith)
    have hy : (0:ℝ) ≤ Real.log T + 1 := by linarith
    nlinarith [hmain, hy]
  exact hfinal


/-- A zero of `ζ` that is not real is a nontrivial zero: for `re ≤ 0` the zeros are the
    trivial ones `-2(n+1)`, and for `re ≥ 1` there are none. -/
theorem nontrivialZero_of_zero_im_ne {ρ : ℂ} (hρ : riemannZeta ρ = 0) (him : ρ.im ≠ 0) :
    FortyTwoI.Analytic.NontrivialZero ρ := by
  refine ⟨hρ, ?_, ?_, ?_⟩
  · intro h
    subst h
    simpa using him
  · rcases le_or_gt ρ.re 0 with h | h
    · exfalso
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hρ
      rw [hn] at him
      simp at him
    · exact h
  · by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h) hρ

set_option maxHeartbeats 2000000 in
/-- **A height separated from all zeros within `4`.** For `T ≥ 20` there is
    `t ∈ [T, T+1]` such that every zero of `ζ` within `4` of `t` is at distance at
    least `1/(8(K(log T + 1) + 1))` from it. The zeros in the disc of radius `6` about
    `2 + T i` are at most `K(log T + 1)` in number, and a grid of `N+1` heights
    cannot all be close to `N` zeros. -/
theorem exists_height_separated :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 20 ≤ T → ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - t| ≤ 4 →
        1 / (8 * (K * (Real.log T + 1) + 1)) ≤ |t - ρ.im| := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count_six
  refine ⟨K, hK, fun T hT => ?_⟩
  have hT10 : (10:ℝ) ≤ T := by linarith
  have hT1 : (1:ℝ) ≤ T := by linarith
  set c : ℂ := 2 + T * Complex.I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  have hf8 : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c 8) := by
    intro w hw
    have hw8 : ‖w - c‖ ≤ 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hne : w ≠ 1 := by
      intro h
      have h1 : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have hre : ((1:ℂ) - c).re = -1 := by
          simp only [hc, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, add_zero]
          norm_num
        have him : ((1:ℂ) - c).im = -T := by
          simp only [hc, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, zero_add, sub_zero]
          norm_num
        rw [hre, him]
        norm_num
      have h2 : ‖(1:ℂ) - c‖ ≤ ‖(1:ℂ) - w‖ + ‖w - c‖ := by
        rw [show (1:ℂ) - c = ((1:ℂ) - w) + (w - c) by ring]
        exact norm_add_le _ _
      have h3 : (8:ℝ) < Real.sqrt (1 + T ^ 2) := by
        rw [show (8:ℝ) = Real.sqrt (8^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have hw0 : ‖(1:ℂ) - w‖ = 0 := by rw [h]; simp
      linarith
    exact analyticOn_riemannZeta w (by simpa using hne)
  have hf6 : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c 6) :=
    hf8.mono (fun x hx => by
      simp only [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      linarith)
  set D : Function.locallyFinsuppWithin (Metric.closedBall c 6) ℤ :=
    MeromorphicOn.divisor riemannZeta (Metric.closedBall c 6) with hD
  have hdcoe : ∀ x : ℂ, D x = MeromorphicOn.divisor riemannZeta (Metric.closedBall c 6) x := by
    intro x
    simp only [hD]
  have hDnn : ∀ ρ, 0 ≤ D ρ := fun ρ => by
    rw [hdcoe ρ]
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf6 ρ
  have hSfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c 6)
  have hcastS : (∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ)) =
      ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall c 6) u : ℤ) : ℝ) := by
    have h2 : ∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ) = ((∑ ρ ∈ hSfin.toFinset, D ρ : ℤ) : ℝ) := by
      push_cast
      ring
    have h3 : ∑ ρ ∈ hSfin.toFinset, D ρ = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset (f := D) (by rw [hSfin.coe_toFinset])).symm
    have h4 : (∑ᶠ u, D u) = ∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall c 6) u :=
      finsum_congr (fun x => hdcoe x)
    rw [h2, h3, h4]
  have hcard : (hSfin.toFinset.card : ℝ) ≤ K * (Real.log T + 1) := by
    have h1 : (hSfin.toFinset.card : ℝ) = ∑ ρ ∈ hSfin.toFinset, (1:ℝ) := by simp
    rw [h1]
    refine (Finset.sum_le_sum (f := fun _ => (1:ℝ)) (g := fun x => (D x : ℝ)) (fun ρ hρ => ?_)).trans ?_
    · have hρsupp : ρ ∈ D.support := by
        rw [← hSfin.coe_toFinset]
        exact hρ
      have hρne : D ρ ≠ 0 := Function.mem_support.mp hρsupp
      have hDpos : (1:ℤ) ≤ D ρ := by
        have := hDnn ρ
        omega
      exact_mod_cast hDpos
    · rw [hcastS]
      exact_mod_cast hK' T hT10
  set N : ℕ := ⌈K * (Real.log T + 1)⌉₊ with hN
  have hcardN : hSfin.toFinset.card ≤ N := by
    have h1 := hcard
    have h2 : K * (Real.log T + 1) ≤ (N : ℝ) := Nat.le_ceil _
    exact_mod_cast (h1.trans h2)
  set δ : ℝ := 1 / (8 * (K * (Real.log T + 1) + 1)) with hδdef
  have hlogT : (0:ℝ) ≤ Real.log T := Real.log_nonneg hT1
  have hKlog : (0:ℝ) < K * (Real.log T + 1) :=
    mul_pos hK (by linarith)
  have hδ0 : (0:ℝ) < δ := by
    rw [hδdef]
    exact one_div_pos.mpr (by linarith)
  have hC0 : (0:ℝ) < K * (Real.log T + 1) + 1 := by linarith
  have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have h2δ : 2 * δ < ((N:ℝ) + 1)⁻¹ := by
    have hNle : (N:ℝ) ≤ K * (Real.log T + 1) + 1 := by
      have := Nat.ceil_lt_add_one hKlog.le
      linarith
    have hlt : (N:ℝ) + 1 < 4 * (K * (Real.log T + 1) + 1) := by nlinarith
    rw [hδdef, show 2 * (1 / (8 * (K * (Real.log T + 1) + 1))) =
      1 / (4 * (K * (Real.log T + 1) + 1)) by field_simp; ring]
    simpa only [one_div] using one_div_lt_one_div_of_lt hN1 hlt
  by_contra hcon
  push Not at hcon
  -- every equally spaced height is within `δ` of a zero
  have hex : ∀ k ∈ Finset.range (N + 1), ∃ ρ ∈ hSfin.toFinset,
      |(T + (k:ℝ) / ((N:ℝ) + 1)) - ρ.im| < δ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hkN : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hk
    have hfrac1 : (k:ℝ) / ((N:ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN1]
      linarith
    have ht1 : T ≤ T + (k:ℝ) / ((N:ℝ) + 1) := by
      have : (0:ℝ) ≤ (k:ℝ) / ((N:ℝ) + 1) := by positivity
      linarith
    have ht2 : T + (k:ℝ) / ((N:ℝ) + 1) ≤ T + 1 := by linarith
    obtain ⟨ρ, hρ, himle, hδlt⟩ := hcon _ ht1 ht2
    have himne : ρ.im ≠ 0 := by
      intro h0
      rw [h0] at himle
      have habs : |(0:ℝ) - (T + (k:ℝ) / ((N:ℝ) + 1))| = T + (k:ℝ) / ((N:ℝ) + 1) := by
        rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      rw [habs] at himle
      linarith
    obtain ⟨hζ0, hne, hre1, hre2⟩ := nontrivialZero_of_zero_im_ne hρ himne
    have hmem : ρ ∈ Metric.closedBall c 6 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖ρ - c‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - T) ^ 2 := by
        have h1 : (ρ - c).re = ρ.re - 2 := by rw [Complex.sub_re, hcre]
        have h2 : (ρ - c).im = ρ.im - T := by rw [Complex.sub_im, hcim]
        rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
        ring
      have himT : |ρ.im - T| ≤ 5 := by
        have h1 : |ρ.im - T| ≤ |ρ.im - (T + (k:ℝ) / ((N:ℝ) + 1))| +
            |(T + (k:ℝ) / ((N:ℝ) + 1)) - T| := by
          have h := abs_add_le (ρ.im - (T + (k:ℝ) / ((N:ℝ) + 1)))
            ((T + (k:ℝ) / ((N:ℝ) + 1)) - T)
          rw [show ρ.im - (T + (k:ℝ) / ((N:ℝ) + 1)) + ((T + (k:ℝ) / ((N:ℝ) + 1)) - T) =
            ρ.im - T by ring] at h
          exact h
        have h2 : |(T + (k:ℝ) / ((N:ℝ) + 1)) - T| = (k:ℝ) / ((N:ℝ) + 1) := by
          rw [show T + (k:ℝ) / ((N:ℝ) + 1) - T = (k:ℝ) / ((N:ℝ) + 1) by ring,
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hN1.le)]
        rw [h2] at h1
        linarith [abs_le.mp himle, hfrac1]
      have hre : |ρ.re - 2| < 2 := by
        rw [abs_lt]
        constructor <;> linarith
      nlinarith [abs_nonneg (ρ.im - T), sq_abs (ρ.re - 2), sq_abs (ρ.im - T),
        norm_nonneg (ρ - c)]
    have hsupp : ρ ∈ D.support := by
      apply Function.mem_support.mpr
      intro hD0
      have hρ1 : ρ ≠ 1 := by
        intro h
        rw [h] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have h1c : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          have hre : ((1:ℂ) - c).re = -1 := by
            simp only [hc, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, add_zero]
            norm_num
          have him : ((1:ℂ) - c).im = -T := by
            simp only [hc, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, zero_add, sub_zero]
            norm_num
          rw [hre, him]
          norm_num
        have hgt : (6:ℝ) < Real.sqrt (1 + T ^ 2) := by
          rw [show (6:ℝ) = Real.sqrt (6^2) by simp]
          apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
        rw [h1c] at hmem
        linarith
      have hord : meromorphicOrderAt riemannZeta ρ = 0 := by
        have h := MeromorphicOn.divisor_apply hf6.meromorphicOn hmem
        have hD0' : MeromorphicOn.divisor riemannZeta (Metric.closedBall c 6) ρ = 0 := by
          rw [← hdcoe ρ]
          exact hD0
        rw [hD0'] at h
        have h0 : (meromorphicOrderAt riemannZeta ρ).untop₀ = 0 := h.symm
        rw [WithTop.untop₀_eq_zero] at h0
        rcases h0 with h0 | htop
        · exact h0
        · exfalso
          rw [meromorphicOrderAt_eq_top_iff] at htop
          exact false_of_frequently_zero hρ1 htop.frequently
      have htend : Tendsto riemannZeta (𝓝[≠] ρ) (𝓝 0) := by
        simpa only [hζ0] using ((hf6 ρ hmem).continuousAt.mono_left nhdsWithin_le_nhds)
      have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hf6 ρ hmem).meromorphicAt).mp htend
      rw [hord] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨ρ, hSfin.mem_toFinset.mpr hsupp, hδlt⟩
  -- choose one zero per height
  choose f hfS hfδ using hex
  -- distinct heights give distinct chosen zeros
  have hinj : ∀ k hk k' hk', f k hk = f k' hk' → k = k' := by
    intro k hk k' hk' heq
    by_contra hne
    have hdiff : (1:ℝ) ≤ |(k:ℝ) - (k':ℝ)| := by
      have hz : ((1:ℤ) ≤ |(k:ℤ) - (k':ℤ)|) := by
        apply Int.one_le_abs
        exact sub_ne_zero.mpr (by exact_mod_cast hne)
      have hcast : ((|(k:ℤ) - (k':ℤ)| : ℤ) : ℝ) = |(k:ℝ) - (k':ℝ)| := by
        rw [Int.cast_abs]
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hz
    have hspace : ((N:ℝ) + 1)⁻¹ ≤
        |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))| := by
      rw [show (T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1)) =
        ((k:ℝ) - k') / ((N:ℝ) + 1) by ring]
      rw [abs_div, abs_of_pos hN1, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hdiff (le_of_lt (inv_pos.mpr hN1))
      simpa [one_mul] using this
    have hsum : |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))| ≤
        |(T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im| +
          |(f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1))| := by
      calc |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))|
          = |((T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im) +
              ((f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hlt : |(T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im| +
          |(f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1))| < 2 * δ := by
      have h1 := hfδ k hk
      have h2 := hfδ k' hk'
      rw [← heq] at h2
      rw [abs_sub_comm] at h2
      linarith
    linarith [hspace, hsum, hlt, h2δ]
  -- an injection from N+1 points into S, whose card is at most N
  let F : ℕ → ℂ := fun k => if hk : k ∈ Finset.range (N + 1) then f k hk else 0
  have hFinj : ∀ k ∈ Finset.range (N + 1), ∀ k' ∈ Finset.range (N + 1), F k = F k' → k = k' := by
    intro k hk k' hk' heq
    simp only [F, dite_eq_left hk, dite_eq_left hk'] at heq
    exact hinj k hk k' hk' heq
  have himg : (Finset.range (N + 1)).image F ⊆ hSfin.toFinset := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    simp only [F, dite_eq_left hk]
    exact hfS k hk
  have hcimg : ((Finset.range (N + 1)).image F).card = N + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k hk k' hk' heq
      exact hFinj k hk k' hk' heq
  have hle := Finset.card_le_card himg
  rw [hcimg] at hle
  omega

set_option maxHeartbeats 2000000 in
/-- **The `ζ'/ζ` segment bound at a good height.** There is an absolute `C` with
    `‖ζ'/ζ‖ ≤ C log²T` on some horizontal segment `im s = t`, `T ≤ t ≤ T+1`, and on
    `-1 ≤ re s ≤ 2`. Combines `exists_height_separated` with the fixed-height bound
    `exists_norm_logDeriv_le_of_sep`. -/
theorem exists_norm_logDeriv_le_on_segment :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = t →
        ‖logDeriv riemannZeta s‖ ≤ C * (Real.log T + 1) ^ 2 := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_logDeriv_le_of_sep
  obtain ⟨K, hK, hK'⟩ := exists_height_separated
  refine ⟨C * (8 * K + 9) * 2, by positivity, fun T hT => ?_⟩
  obtain ⟨t, ht1, ht2, hsep⟩ := hK' T hT
  refine ⟨t, ht1, ht2, fun s hs1 hs2 hsim => ?_⟩
  have ht10 : (10:ℝ) ≤ t := by linarith
  have hlogT0 : (0:ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
  set δ : ℝ := 1 / (8 * (K * (Real.log T + 1) + 1)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hsepδ : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - t| ≤ 4 → δ ≤ |ρ.im - t| := by
    intro ρ hρ him
    have h := hsep ρ hρ him
    rw [hδ]
    simpa only [abs_sub_comm] using h
  have h := hC' t ht10 δ hδ0 hsepδ s hs1 hs2 hsim
  refine h.trans ?_
  have hlogT1 : Real.log (T + 1) ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by linarith : T ≠ 0)]
    exact Real.log_le_log (by linarith) (by linarith)
  have htlog : Real.log t ≤ Real.log T + Real.log 2 := by
    calc Real.log t ≤ Real.log (T + 1) := Real.log_le_log (by linarith) ht2
      _ ≤ Real.log 2 + Real.log T := hlogT1
      _ = Real.log T + Real.log 2 := by ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have htlog2 : Real.log t + 1 ≤ 2 * (Real.log T + 1) := by linarith
  have hinv : 1 / δ = 8 * (K * (Real.log T + 1) + 1) := by
    rw [hδ]
    field_simp
  have h2 : 1 + 1 / δ ≤ (8 * K + 9) * (Real.log T + 1) := by
    rw [hinv]
    have h3 : (1:ℝ) ≤ Real.log T + 1 := by linarith
    nlinarith
  calc C * (Real.log t + 1) * (1 + 1 / δ)
      ≤ C * (2 * (Real.log T + 1)) * ((8 * K + 9) * (Real.log T + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left htlog2 hC.le) h2 (by positivity) (by positivity)
    _ = C * (8 * K + 9) * 2 * (Real.log T + 1) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
/-- At a zero inside a ball where `ζ` is analytic, the divisor is at least `1`. -/
theorem one_le_divisor_closedBall {c : ℂ} {R : ℝ} (_hR : 0 < R)
    (h1 : (1:ℂ) ∉ Metric.closedBall c R) {ρ : ℂ} (hρ : ρ ∈ Metric.closedBall c R)
    (hζ : riemannZeta ρ = 0) :
    (1:ℤ) ≤ MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) ρ := by
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R) := by
    intro z hz
    have hzne : z ≠ 1 := fun h => h1 (h ▸ hz)
    exact analyticOn_riemannZeta z (by simpa using hzne)
  have hmero : MeromorphicOn riemannZeta (Metric.closedBall c R) := hana.meromorphicOn
  set h : ℂ → ℂ := dslope riemannZeta ρ with hh
  have hhan : AnalyticOnNhd ℂ h (Metric.closedBall c R) := hana.dslope ρ
  have hmeroh : MeromorphicOn h (Metric.closedBall c R) := hhan.meromorphicOn
  have hmerol : MeromorphicOn (fun z : ℂ => z - ρ) (Metric.closedBall c R) := by fun_prop
  have hζeq : ∀ w : ℂ, riemannZeta w = (w - ρ) * h w := by
    intro w
    have hw := sub_smul_dslope riemannZeta ρ w
    simp only [smul_eq_mul, hζ, sub_zero] at hw
    exact hw.symm
  have heq : (fun z : ℂ => (z - ρ) * h z) = riemannZeta := funext fun x => (hζeq x).symm
  -- finiteness of the two orders
  have hord_l : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt (fun z : ℂ => z - ρ) z ≠ ⊤ := by
    intro z _
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (by fun_prop)]
    rcases eq_or_ne z ρ with rfl | hzρ
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_ne_zero.mpr hw
    · have hnb : ∀ᶠ w : ℂ in 𝓝 z, w ≠ ρ :=
        (isClosed_singleton.isOpen_compl.mem_nhds hzρ)
      filter_upwards [self_mem_nhdsWithin, hnb.filter_mono nhdsWithin_le_nhds] with w hw hwρ
      exact sub_ne_zero.mpr hwρ
  have hord_h : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt h z ≠ ⊤ := by
    intro z hz
    have hz1 : z ≠ 1 := fun hh1 => h1 (hh1 ▸ hz)
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hmeroh z hz)]
    by_contra hcon
    rw [not_eventually] at hcon
    simp only [not_ne_iff] at hcon
    apply false_of_frequently_zero hz1
    exact hcon.mono (fun w hw => by rw [hζeq w, hw, mul_zero])
  have hmul := MeromorphicOn.divisor_fun_mul (f₁ := fun z : ℂ => z - ρ) (f₂ := h)
    hmerol hmeroh hord_l hord_h
  have happly := congrArg (fun d => d ρ) hmul
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] at happly
  have hlin : MeromorphicOn.divisor (fun z : ℂ => z - ρ) (Metric.closedBall c R) ρ = 1 :=
    MeromorphicOn.divisor_sub_const_self hρ
  have hnonneg : (0:ℤ) ≤ MeromorphicOn.divisor h (Metric.closedBall c R) ρ := by
    rw [MeromorphicOn.divisor_apply hmeroh hρ, WithTop.untop₀_nonneg]
    exact (hhan ρ hρ).meromorphicOrderAt_nonneg
  rw [heq, hlin] at happly
  linarith

set_option maxHeartbeats 1000000 in
/-- Any finite set of nontrivial zeros in the window `0 ≤ re ≤ 1`, `|im - T| ≤ 1`
    has `O(log T)` elements, from the local divisor count. -/
theorem exists_nontrivialZero_count_le :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ |ρ.im - T| ≤ 1) →
      (S.card : ℝ) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count
  refine ⟨K, hK, fun T hT S hS => ?_⟩
  set c : ℂ := 2 + T * Complex.I with hc
  set R : ℝ := 5/2 with hR
  have hR0 : (0:ℝ) < R := by rw [hR]; norm_num
  have hT0 : (0:ℝ) < T := by linarith
  have hcne : (1:ℂ) ∉ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have him : (1 - c).im = -T := by simp [hc]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (5/2:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (5/2:ℝ) = Real.sqrt ((5/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R) := by
    intro z hz
    have hzne : z ≠ 1 := fun hh => hcne (hh ▸ hz)
    exact analyticOn_riemannZeta z (by simpa using hzne)
  have hmero : MeromorphicOn riemannZeta (Metric.closedBall c R) := hana.meromorphicOn
  set d : ℂ → ℤ := fun u => MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) u with hd
  have hfin : d.support.Finite :=
    hmero.divisor_support_finite_of_subset (isCompact_closedBall c R) subset_rfl
  have hnonneg : ∀ u, 0 ≤ d u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall c R
    · rw [hd]
      beta_reduce
      rw [MeromorphicOn.divisor_apply hmero hu, WithTop.untop₀_nonneg]
      exact (hana u hu).meromorphicOrderAt_nonneg
    · rw [hd]
      beta_reduce
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hρball : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c R := by
    intro ρ hρ
    obtain ⟨⟨hζ, hne, hre1, hre2⟩, him⟩ := hS ρ hρ
    rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : (ρ - c).re = ρ.re - 2 := by simp [hc]
    have him' : (ρ - c).im = ρ.im - T := by simp [hc]
    rw [hre, him', hR, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
    have h2 : (ρ.im - T) ^ 2 ≤ 1 := by
      have := abs_le.mp him
      nlinarith
    nlinarith
  have hSsub : ∀ ρ ∈ S, ρ ∈ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, ne_eq]
    have hone : (1:ℤ) ≤ d ρ := by
      rw [hd]
      beta_reduce
      exact one_le_divisor_closedBall hR0 hcne (hρball ρ hρ) (hS ρ hρ).1.1
    intro hzero
    rw [hzero] at hone
    norm_num at hone
  have hcard : (S.card : ℤ) ≤ ∑ u ∈ hfin.toFinset, d u := by
    have h1 : (S.card : ℤ) = ∑ ρ ∈ S, (1:ℤ) := by simp
    rw [h1]
    refine (Finset.sum_le_sum (fun ρ hρ => one_le_divisor_closedBall hR0 hcne
      (hρball ρ hρ) (hS ρ hρ).1.1)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun u _ _ => hnonneg u)
  have hsum : (∑ u ∈ hfin.toFinset, d u) = ∑ᶠ u, d u := by
    rw [finsum_eq_sum_of_support_subset_of_finite d (subset_refl _) hfin]
  have hbound : ((∑ᶠ u, d u : ℤ) : ℝ) ≤ K * (Real.log T + 1) := by
    have := hK' T hT
    simpa [hd] using this
  have hcardR : (S.card : ℝ) ≤ ((∑ᶠ u, d u : ℤ) : ℝ) := by
    have := hcard
    rw [hsum] at this
    exact_mod_cast this
  exact hcardR.trans hbound

set_option maxHeartbeats 1000000 in
/-- The zero-side oscillator `x ↦ x^ρ`, and the block estimate: the zeros in the
    window `|im - T| ≤ 1` contribute `O(x log T / T)` to the explicit-formula sum,
    because there are `O(log T)` of them and each term is at most `x / (T - 1)`. -/
theorem exists_norm_sum_zeroOscillator_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (T x : ℝ), 5 ≤ T → 1 ≤ x → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ |ρ.im - T| ≤ 1) →
      ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖ ≤ K * (Real.log T + 1) * x / (T - 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_nontrivialZero_count_le
  refine ⟨K, hK, fun T x hT hx S hS => ?_⟩
  have hT0 : (0:ℝ) < T := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  have hT1 : (4:ℝ) ≤ T - 1 := by linarith
  have hden : (0:ℝ) < T - 1 := by linarith
  have hterm : ∀ ρ ∈ S, ‖(x : ℂ) ^ ρ / ρ‖ ≤ x / (T - 1) := by
    intro ρ hρ
    obtain ⟨⟨hζ, hne, hre1, hre2⟩, him⟩ := hS ρ hρ
    have hρim : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have himle : T - 1 ≤ |ρ.im| := by
      have hpos : (0:ℝ) ≤ ρ.im := by
        have := (abs_le.mp him).1
        linarith
      rw [abs_of_nonneg hpos]
      linarith [(abs_le.mp him).1]
    have hnormρ : (T - 1) ≤ ‖ρ‖ := by linarith
    have hnormρ0 : (0:ℝ) < ‖ρ‖ := by linarith
    rw [norm_div]
    have hxp : ‖(x : ℂ) ^ ρ‖ ≤ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ ρ.re ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (le_of_lt hre2)
        _ = x := Real.rpow_one _
    rw [div_le_div_iff₀ hnormρ0 hden]
    calc ‖(x : ℂ) ^ ρ‖ * (T - 1) ≤ x * (T - 1) := by gcongr
      _ ≤ x * ‖ρ‖ := by gcongr
  calc ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖ ≤ ∑ ρ ∈ S, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, x / (T - 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (x / (T - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * (Real.log T + 1)) * (x / (T - 1)) := by
        apply mul_le_mul_of_nonneg_right (hK' T hT S hS) (by positivity)
    _ = K * (Real.log T + 1) * x / (T - 1) := by ring

set_option maxHeartbeats 1000000 in
/-- Summing the unit-window oscillator blocks: over the zeros with
    `5 ≤ im ρ ≤ T`, `‖Σ x^ρ/ρ‖ = O(x (log T)²)`. The window at height `k` has
    `O(log k)` zeros, each at most `x/k`. -/
theorem exists_norm_sum_zeroOscillator_le_of_im_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (T x : ℝ), 5 ≤ T → 1 ≤ x → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ 5 ≤ ρ.im ∧ ρ.im ≤ T) →
      ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖ ≤ K * x * (Real.log T + 1) ^ 2 := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_norm_sum_zeroOscillator_le
  refine ⟨2 * K₀, by positivity, fun T x hT hx S hS => ?_⟩
  have hT0 : (0:ℝ) < T := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  -- the fiber index
  set g : ℂ → ℕ := fun ρ => ⌊ρ.im⌋₊ with hgdef
  -- each fiber is a window
  have hblock : ∀ k ∈ S.image g,
      ‖∑ ρ ∈ S.filter (fun ρ => g ρ = k), (x : ℂ) ^ ρ / ρ‖ ≤
        K₀ * (Real.log ((k:ℝ) + 1) + 1) * x / (k:ℝ) := by
    intro k hk
    obtain ⟨ρ₀, hρ₀, hkρ⟩ := Finset.mem_image.mp hk
    have him5 : (5:ℝ) ≤ ρ₀.im := (hS ρ₀ hρ₀).2.1
    have hk5 : 5 ≤ k := by
      rw [← hkρ, hgdef]
      exact Nat.le_floor (by exact_mod_cast him5)
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk5' : (5:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk5
    have hTk : (5:ℝ) ≤ (k:ℝ) + 1 := by linarith
    have := hK ((k:ℝ) + 1) x hTk hx (S.filter (fun ρ => g ρ = k)) ?_
    · -- denominator (k+1)-1 = k
      simpa using this
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hρS, hρk⟩ := hρ
      have him := (hS ρ hρS).2.1
      refine ⟨(hS ρ hρS).1, ?_⟩
      have hfloor : (k:ℝ) ≤ ρ.im := by
        rw [← hρk, hgdef]
        exact Nat.floor_le (by linarith)
      have hfloor_lt : ρ.im < (k:ℝ) + 1 := by
        rw [← hρk, hgdef]
        exact Nat.lt_floor_add_one ρ.im
      rw [abs_le]
      constructor <;> linarith
  -- split the sum into fibers
  have hsplit : ∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ =
      ∑ k ∈ S.image g, ∑ ρ ∈ S.filter (fun ρ => g ρ = k), (x : ℂ) ^ ρ / ρ :=
    (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem g hρ) _).symm
  -- each k in the image is at most T and at least 5
  have hk_le : ∀ k ∈ S.image g, k ≤ ⌊T⌋₊ := by
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.floor_mono ((hS ρ hρ).2.2)
  have hk_ge : ∀ k ∈ S.image g, 1 ≤ k := by
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
    have him5 : (5:ℝ) ≤ ρ.im := (hS ρ hρ).2.1
    exact le_trans (by norm_num : 1 ≤ 5) (Nat.le_floor (by exact_mod_cast him5))
  -- bound the harmonic sum by harmonic ⌊T⌋
  have hharm : ∑ k ∈ S.image g, ((k:ℝ))⁻¹ ≤ ((harmonic ⌊T⌋₊ : ℚ) : ℝ) := by
    rw [show ((harmonic ⌊T⌋₊ : ℚ) : ℝ) =
        ∑ i ∈ Finset.Icc 1 ⌊T⌋₊, ((i:ℝ))⁻¹ by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => by positivity)
    intro k hk
    rw [Finset.mem_Icc]
    exact ⟨hk_ge k hk, hk_le k hk⟩
  have hharm_le : ((harmonic ⌊T⌋₊ : ℚ) : ℝ) ≤ 1 + Real.log T :=
    harmonic_floor_le_one_add_log T (by linarith)
  -- the log factor is uniform
  have hlog_le : ∀ k ∈ S.image g, Real.log ((k:ℝ) + 1) + 1 ≤ Real.log (T + 1) + 1 := by
    intro k hk
    have hk0 : (0:ℝ) < k := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) (hk_ge k hk))
    have hkT : (k:ℝ) ≤ T :=
      le_trans (by exact_mod_cast hk_le k hk) (Nat.floor_le (by linarith))
    have hx1 : (0:ℝ) < (k:ℝ) + 1 := by linarith
    have hxy : (k:ℝ) + 1 ≤ T + 1 := by linarith
    simpa [add_comm] using add_le_add_right (Real.log_le_log hx1 hxy) 1
  have hlogT1 : Real.log (T + 1) + 1 ≤ 2 * (Real.log T + 1) := by
    have h1 : Real.log (T + 1) ≤ Real.log (2 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    linarith
  calc ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖
      = ‖∑ k ∈ S.image g, ∑ ρ ∈ S.filter (fun ρ => g ρ = k), (x : ℂ) ^ ρ / ρ‖ := by rw [hsplit]
    _ ≤ ∑ k ∈ S.image g, ‖∑ ρ ∈ S.filter (fun ρ => g ρ = k), (x : ℂ) ^ ρ / ρ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ S.image g, K₀ * (Real.log ((k:ℝ) + 1) + 1) * x / (k:ℝ) :=
        Finset.sum_le_sum hblock
    _ = ∑ k ∈ S.image g, K₀ * x * ((Real.log ((k:ℝ) + 1) + 1) * ((k:ℝ))⁻¹) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [div_eq_mul_inv]
        ring
    _ ≤ ∑ k ∈ S.image g, K₀ * x * ((Real.log (T + 1) + 1) * ((k:ℝ))⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hlog_le k hk) (by positivity)) (by positivity)
    _ = K₀ * x * (Real.log (T + 1) + 1) * ∑ k ∈ S.image g, ((k:ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ K₀ * x * (Real.log (T + 1) + 1) * (1 + Real.log T) := by
        apply mul_le_mul_of_nonneg_left (hharm.trans hharm_le)
        have h1 : (0:ℝ) ≤ Real.log (T + 1) + 1 := by
          linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T + 1)]
        positivity
    _ ≤ 2 * K₀ * x * (Real.log T + 1) ^ 2 := by
        have hstep : K₀ * x * (Real.log (T + 1) + 1) * (1 + Real.log T) ≤
            (2 * K₀ * x) * (Real.log T + 1) ^ 2 := by
          have h2 : (1 + Real.log T) = Real.log T + 1 := by ring
          rw [h2]
          have hnn : (0:ℝ) ≤ Real.log T + 1 := by
            linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T)]
          have hlogT' : (0:ℝ) ≤ Real.log T + 1 := by
            linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T)]
          have hmid : (Real.log (T + 1) + 1) * (Real.log T + 1) ≤
              (2 * (Real.log T + 1)) * (Real.log T + 1) :=
            mul_le_mul_of_nonneg_right hlogT1 hlogT'
          have hAx : (0:ℝ) ≤ K₀ * x := by positivity
          calc K₀ * x * (Real.log (T + 1) + 1) * (Real.log T + 1)
              = K₀ * x * ((Real.log (T + 1) + 1) * (Real.log T + 1)) := by ring
            _ ≤ K₀ * x * ((2 * (Real.log T + 1)) * (Real.log T + 1)) :=
                mul_le_mul_of_nonneg_left hmid hAx
            _ = (2 * K₀ * x) * (Real.log T + 1) ^ 2 := by ring
        simpa using hstep

set_option maxHeartbeats 1000000 in
/-- The zero-side oscillator sum on both halves of the plane: for zeros with
    `5 ≤ |im ρ| ≤ T`, `‖Σ x^ρ/ρ‖ = O(x (log T)²)`. -/
theorem exists_norm_sum_zeroOscillator_le_of_abs_im_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (T x : ℝ), 5 ≤ T → 1 ≤ x → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ 5 ≤ |ρ.im| ∧ |ρ.im| ≤ T) →
      ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖ ≤ K * x * (Real.log T + 1) ^ 2 := by
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_sum_zeroOscillator_le_of_im_le
  refine ⟨2 * K₁, by positivity, fun T x hT hx S hS => ?_⟩
  have hx0 : (0:ℝ) < x := by linarith
  let Sp : Finset ℂ := S.filter (fun ρ => 0 ≤ ρ.im)
  let Sn : Finset ℂ := S.filter (fun ρ => ρ.im < 0)
  have hsplit : ∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ =
      ∑ ρ ∈ Sp, (x : ℂ) ^ ρ / ρ + ∑ ρ ∈ Sn, (x : ℂ) ^ ρ / ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun ρ => 0 ≤ ρ.im)
      (f := fun ρ => (x : ℂ) ^ ρ / ρ)]
    have hp : S.filter (fun ρ => ¬ 0 ≤ ρ.im) = Sn := by
      dsimp only [Sn]
      apply Finset.filter_congr
      intro ρ _
      simp [not_le]
    rw [hp]
  -- upper half
  have hSp : ‖∑ ρ ∈ Sp, (x : ℂ) ^ ρ / ρ‖ ≤ K₁ * x * (Real.log T + 1) ^ 2 := by
    apply hK₁' T x hT hx
    intro ρ hρ
    simp only [Sp, Finset.mem_filter] at hρ
    obtain ⟨hρS, hρim⟩ := hρ
    obtain ⟨h1, h2, h3⟩ := hS ρ hρS
    refine ⟨h1, ?_, ?_⟩
    · have : ρ.im = |ρ.im| := (abs_of_nonneg hρim).symm
      linarith [h2]
    · linarith [h3, abs_nonneg ρ.im, le_abs_self ρ.im]
  -- lower half, conjugated
  have hSn : ‖∑ ρ ∈ Sn, (x : ℂ) ^ ρ / ρ‖ ≤ K₁ * x * (Real.log T + 1) ^ 2 := by
    have hconj_inj : ∀ a ∈ Sn, ∀ b ∈ Sn, (starRingEnd ℂ) a = (starRingEnd ℂ) b → a = b := by
      intro a _ b _ h
      simpa using congrArg (starRingEnd ℂ) h
    have hsum : ∑ ρ ∈ Sn, (x : ℂ) ^ ρ / ρ =
        (starRingEnd ℂ) (∑ ρ ∈ Sn.image (starRingEnd ℂ), (x : ℂ) ^ ρ / ρ) := by
      rw [map_sum]
      rw [Finset.sum_image (f := fun ρ => (starRingEnd ℂ) ((x : ℂ) ^ ρ / ρ)) hconj_inj]
      apply Finset.sum_congr rfl
      intro ρ hρ
      have harg : (x : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hx0.le]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.cpow_conj (x : ℂ) ρ harg
      rw [show (starRingEnd ℂ) (x : ℂ) = (x : ℂ) by simp] at hcp
      have h1 : (starRingEnd ℂ) ((x : ℂ) ^ (starRingEnd ℂ) ρ) = (x : ℂ) ^ ρ := by
        rw [hcp]
        simp
      have h2 : (starRingEnd ℂ) ((starRingEnd ℂ) ρ) = ρ := by simp
      rw [map_div₀]
      rw [h1, h2]
    have hnorm : ‖(starRingEnd ℂ) (∑ ρ ∈ Sn.image (starRingEnd ℂ), (x : ℂ) ^ ρ / ρ)‖ =
        ‖∑ ρ ∈ Sn.image (starRingEnd ℂ), (x : ℂ) ^ ρ / ρ‖ := norm_star _
    rw [hsum, hnorm]
    apply hK₁' T x hT hx
    intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hρ'
    obtain ⟨h1, h2, h3⟩ := hS ρ (Finset.mem_filter.mp hρ).1
    have hρneg : ρ.im < 0 := (Finset.mem_filter.mp hρ).2
    rw [abs_of_neg hρneg] at h2 h3
    have hconjnz : FortyTwoI.Analytic.NontrivialZero ((starRingEnd ℂ) ρ) := by
      obtain ⟨hζ, hne, hre1, hre2⟩ := h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [riemannZeta_conj, hζ, map_zero]
      · intro h
        apply hne
        have := congrArg (starRingEnd ℂ) h
        simpa using this
      · simpa using hre1
      · simpa using hre2
    refine ⟨hconjnz, ?_, ?_⟩
    · simpa [Complex.conj_im] using h2
    · simpa [Complex.conj_im] using h3
  calc ‖∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ‖
      = ‖∑ ρ ∈ Sp, (x : ℂ) ^ ρ / ρ + ∑ ρ ∈ Sn, (x : ℂ) ^ ρ / ρ‖ := by rw [hsplit]
    _ ≤ ‖∑ ρ ∈ Sp, (x : ℂ) ^ ρ / ρ‖ + ‖∑ ρ ∈ Sn, (x : ℂ) ^ ρ / ρ‖ := norm_add_le _ _
    _ ≤ K₁ * x * (Real.log T + 1) ^ 2 + K₁ * x * (Real.log T + 1) ^ 2 := add_le_add hSp hSn
    _ = 2 * K₁ * x * (Real.log T + 1) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
/-- **A good height.** Given a finite set of zeros in the window `|im - T| ≤ 1`
    (`T ≥ 5`), there is `t ∈ [T, T+1]` at distance at least `δ = 1/(8(C+1))`
    from every zero, where `C = K (log T + 1)` bounds the count. The `N + 1`
    equally spaced heights cannot all be close to one of at most `N` zeros. -/
theorem exists_good_height_of_card {K : ℝ} (hK : 0 < K) :
    ∀ T : ℝ, 5 ≤ T → ∀ S : Finset ℂ,
      (S.card : ℝ) ≤ K * (Real.log (T + 1/2) + 1) →
      ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
        ∀ ρ ∈ S, 1 / (8 * (K * (Real.log (T + 1/2) + 1) + 1)) ≤ |t - ρ.im| := by
  intro T hT S hcardS
  set C : ℝ := K * (Real.log (T + 1/2) + 1) with hC
  have hC0 : (0:ℝ) < C := by
    have : (0:ℝ) < Real.log (T + 1/2) + 1 := by
      linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T + 1/2)]
    positivity
  have hC1 : (0:ℝ) ≤ C := hC0.le
  set N : ℕ := ⌈C⌉₊ with hN
  have hcard : S.card ≤ N := by
    have h1 : (S.card : ℝ) ≤ C := hcardS
    have h2 : C ≤ (N : ℝ) := Nat.le_ceil C
    exact_mod_cast (h1.trans h2)
  set δ : ℝ := 1 / (8 * (C + 1)) with hδ
  have hδ0 : (0:ℝ) < δ := by rw [hδ]; positivity
  have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have h2δ : 2 * δ < ((N:ℝ) + 1)⁻¹ := by
    have hNle : (N:ℝ) ≤ C + 1 := by
      have := Nat.ceil_lt_add_one hC1
      linarith
    have hlt : (N:ℝ) + 1 < 4 * (C + 1) := by nlinarith
    rw [hδ, show 2 * (1 / (8 * (C + 1))) = 1 / (4 * (C + 1)) by field_simp; ring]
    simpa only [one_div] using one_div_lt_one_div_of_lt hN1 hlt
  by_contra hcon
  push Not at hcon
  -- every equally spaced height is within δ of a zero
  have hex : ∀ k ∈ Finset.range (N + 1), ∃ ρ ∈ S, |(T + (k:ℝ) / ((N:ℝ) + 1)) - ρ.im| < δ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hkN : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hk
    have hfrac1 : (k:ℝ) / ((N:ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN1]
      linarith
    have ht1 : T ≤ T + (k:ℝ) / ((N:ℝ) + 1) := by
      have : (0:ℝ) ≤ (k:ℝ) / ((N:ℝ) + 1) := by positivity
      linarith
    have ht2 : T + (k:ℝ) / ((N:ℝ) + 1) ≤ T + 1 := by linarith
    exact hcon _ ht1 ht2
  -- choose one zero per height
  choose f hfS hfδ using hex
  -- distinct heights give distinct chosen zeros
  have hinj : ∀ k hk k' hk', f k hk = f k' hk' → k = k' := by
    intro k hk k' hk' heq
    by_contra hne
    have hdiff : (1:ℝ) ≤ |(k:ℝ) - (k':ℝ)| := by
      have hz : ((1:ℤ) ≤ |(k:ℤ) - (k':ℤ)|) := by
        apply Int.one_le_abs
        exact sub_ne_zero.mpr (by exact_mod_cast hne)
      have hcast : ((|(k:ℤ) - (k':ℤ)| : ℤ) : ℝ) = |(k:ℝ) - (k':ℝ)| := by
        rw [Int.cast_abs]
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hz
    have hspace : ((N:ℝ) + 1)⁻¹ ≤
        |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))| := by
      rw [show (T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1)) =
        ((k:ℝ) - k') / ((N:ℝ) + 1) by ring]
      rw [abs_div, abs_of_pos hN1, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hdiff (le_of_lt (inv_pos.mpr hN1))
      simpa [one_mul] using this
    have hsum : |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))| ≤
        |(T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im| +
          |(f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1))| := by
      calc |(T + (k:ℝ) / ((N:ℝ) + 1)) - (T + (k':ℝ) / ((N:ℝ) + 1))|
          = |((T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im) +
              ((f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hlt : |(T + (k:ℝ) / ((N:ℝ) + 1)) - (f k hk).im| +
          |(f k hk).im - (T + (k':ℝ) / ((N:ℝ) + 1))| < 2 * δ := by
      have h1 := hfδ k hk
      have h2 := hfδ k' hk'
      rw [← heq] at h2
      rw [abs_sub_comm] at h2
      linarith
    linarith [hspace, hsum, hlt, h2δ]
  -- an injection from N+1 points into S, whose card is at most N
  let F : ℕ → ℂ := fun k => if hk : k ∈ Finset.range (N + 1) then f k hk else 0
  have hFinj : ∀ k ∈ Finset.range (N + 1), ∀ k' ∈ Finset.range (N + 1), F k = F k' → k = k' := by
    intro k hk k' hk' heq
    simp only [F, dite_eq_left hk, dite_eq_left hk'] at heq
    exact hinj k hk k' hk' heq
  have himg : (Finset.range (N + 1)).image F ⊆ S := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    simp only [F, dite_eq_left hk]
    exact hfS k hk
  have hcimg : ((Finset.range (N + 1)).image F).card = N + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k hk k' hk' heq
      exact hFinj k hk k' hk' heq
  have hle := Finset.card_le_card himg
  rw [hcimg] at hle
  omega

set_option maxHeartbeats 1000000 in
/-- **A good height.** Given a finite set of zeros in the window `|im - T| ≤ 1`
    (`T ≥ 5`), there is `t ∈ [T, T+1]` at distance at least `δ = 1/(8(C+1))`
    from every zero, where `C = K (log T + 1)` bounds the count. The `N + 1`
    equally spaced heights cannot all be close to one of at most `N` zeros. -/
theorem exists_good_height :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ |ρ.im - (T + 1/2)| ≤ 1) →
      ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
        ∀ ρ ∈ S, 1 / (8 * (K * (Real.log (T + 1/2) + 1) + 1)) ≤ |t - ρ.im| := by
  obtain ⟨K, hK, hK'⟩ := exists_nontrivialZero_count_le
  refine ⟨K, hK, fun T hT S hS => exists_good_height_of_card hK T hT S ?_⟩
  exact hK' (T + 1/2) (by linarith) S hS

noncomputable def riemannXi (s : ℂ) : ℂ :=
  1/2 + 1/2 * s * (s - 1) * completedRiemannZeta₀ s

theorem riemannXi_zero : riemannXi 0 = 1/2 := by
  simp [riemannXi]

theorem riemannXi_one : riemannXi 1 = 1/2 := by
  simp [riemannXi]

/-- Away from `0` and `1`, `ξ` is `1/2 s (s-1) Λ`. -/
theorem riemannXi_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = 1/2 * s * (s - 1) * completedRiemannZeta s := by
  unfold riemannXi
  have h := completedRiemannZeta_eq s
  rw [h]
  field_simp
  ring

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  have h1 : Differentiable ℂ (fun s : ℂ => (1:ℂ)/2 * s) :=
    (differentiable_const _).mul differentiable_id
  have h2 : Differentiable ℂ (fun s : ℂ => s - 1) :=
    differentiable_id.sub (differentiable_const _)
  exact (differentiable_const _).add ((h1.mul h2).mul differentiable_completedZeta₀)


/-- `Λ₀` does not vanish at a non-trivial zero, so its divisor is not the zero set
    of `ζ`: at such a `ρ`, `Λ₀ ρ = 1/(ρ (1-ρ))`. This is why the `Λ₀` count does
    not count the zeros of `ζ`. -/
theorem completedRiemannZeta₀_ne_zero_of_nontrivialZero {ρ : ℂ}
    (hρ : FortyTwoI.Analytic.NontrivialZero ρ) : completedRiemannZeta₀ ρ ≠ 0 := by
  obtain ⟨hζ, hne, hre1, hre2⟩ := hρ
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hre1
    simp at hre1
  have hΛ : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hρ0
    rw [hζ] at h
    have hG : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1
    field_simp [hG] at h
    simpa using h.symm
  intro h0
  have heq := completedRiemannZeta_eq ρ
  rw [hΛ, h0] at heq
  have h1m : (1 - ρ) ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp h).symm
  field_simp [hρ0, h1m] at heq
  norm_num at heq

theorem riemannXi_zero_ne : riemannXi 0 ≠ 0 := by
  rw [riemannXi_zero]
  norm_num


set_option maxHeartbeats 1000000 in
theorem exists_riemannXi_growth :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ,
      ‖riemannXi z‖ ≤ Real.exp (A * ‖z‖ * Real.log ‖z‖ + B) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := XiGrowth.exists_xi_growth
  refine ⟨A + 1, B + 2 * A + 6, by linarith, by linarith, fun z => ?_⟩
  set R : ℝ := ‖z‖ with hR
  have hR0 : (0:ℝ) ≤ R := by rw [hR]; positivity
  have hΛ := hbd z
  have hz1 : ‖z - 1‖ ≤ R + 1 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = R + 1 := by rw [hR]; norm_num
  have hnorm : ‖riemannXi z‖ ≤
      1 + R * (R + 1) * Real.exp (A * R * Real.log R + B) := by
    rw [riemannXi]
    have hsplit : ((1:ℂ)/2 + (1:ℂ)/2 * z * (z - 1) * completedRiemannZeta₀ z) =
        (1:ℂ)/2 + ((1:ℂ)/2 * z * (z - 1)) * completedRiemannZeta₀ z := by ring
    rw [hsplit]
    have h1 : ‖(1:ℂ)/2 + ((1:ℂ)/2 * z * (z - 1)) * completedRiemannZeta₀ z‖ ≤
        ‖(1:ℂ)/2‖ + ‖((1:ℂ)/2 * z * (z - 1)) * completedRiemannZeta₀ z‖ := norm_add_le _ _
    have h2 : ‖((1:ℂ)/2 * z * (z - 1)) * completedRiemannZeta₀ z‖ ≤
        (1/2 * R * (R + 1)) * Real.exp (A * R * Real.log R + B) := by
      rw [norm_mul, norm_mul, norm_mul]
      have hc : ‖(1:ℂ)/2‖ = 1/2 := by norm_num
      rw [hc, hR]
      have hΛ' : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (A * R * Real.log R + B) := by
        simpa [hR] using hΛ
      have hfac : (1/2 * R * ‖z - 1‖) ≤ (1/2 * R * (R + 1)) := by
        apply mul_le_mul_of_nonneg_left hz1 (by positivity)
      exact mul_le_mul hfac hΛ' (norm_nonneg _) (by positivity)
    rw [show ‖(1:ℂ)/2‖ = 1/2 by norm_num] at h1
    have hE0 : (0:ℝ) ≤ Real.exp (A * R * Real.log R + B) := Real.exp_pos _ |>.le
    have hRR : (0:ℝ) ≤ R * (R + 1) := by positivity
    nlinarith [h1, h2]
  have hpoly : 1 + R * (R + 1) ≤ Real.exp (R * Real.log R + 5) := by
    rcases eq_or_lt_of_le hR0 with hRz | hRpos
    · rw [← hRz]
      simp only [zero_mul, Real.log_zero, mul_zero, zero_add]
      have := Real.one_le_exp (show (0:ℝ) ≤ 5 by norm_num)
      linarith
    · have hexp : Real.exp (R * Real.log R) = R ^ R := by
        rw [Real.rpow_def_of_pos hRpos]
        congr 1
        ring
      have h7 : (7:ℝ) ≤ Real.exp 5 := by
        have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 5 by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      have hE5 : (0:ℝ) < Real.exp 5 := Real.exp_pos 5
      rcases le_or_gt R 1 with hR1 | hR1
      · have hm := XiGrowth.mul_log_ge_neg_one hRpos
        have hexp4 : Real.exp 4 ≤ Real.exp (R * Real.log R + 5) :=
          Real.exp_le_exp.mpr (by linarith)
        have h4 : (5:ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp 4
          linarith
        have hRR : R * (R + 1) ≤ 2 := by nlinarith
        linarith
      · have hR1' : (1:ℝ) ≤ R := hR1.le
        rcases le_or_gt R 2 with hR2 | hR2
        · have hpow : (1:ℝ) ≤ R ^ R := Real.one_le_rpow hR1' (by linarith)
          have hexp5 : Real.exp (R * Real.log R + 5) = R ^ R * Real.exp 5 := by
            rw [Real.exp_add, hexp]
          rw [hexp5]
          have hRR : R * (R + 1) ≤ 6 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hpow hE5.le]
        · have hpow : R ^ (2:ℕ) ≤ R ^ R := by
            rw [show R ^ (2:ℕ) = R ^ (2:ℝ) from (Real.rpow_natCast R 2).symm]
            exact Real.rpow_le_rpow_of_exponent_le hR1' (by linarith)
          have hexp5 : Real.exp (R * Real.log R + 5) = R ^ R * Real.exp 5 := by
            rw [Real.exp_add, hexp]
          rw [hexp5]
          have hR2' : (2:ℝ) ≤ R := hR2.le
          have hE3 : (3:ℝ) ≤ Real.exp 5 := by linarith
          have hmul : (3:ℝ) * R ^ 2 ≤ R ^ R * Real.exp 5 := by
            have h1 : (3:ℝ) * R ^ 2 ≤ Real.exp 5 * R ^ 2 := by
              exact mul_le_mul_of_nonneg_right hE3 (by positivity)
            have h2 : Real.exp 5 * R ^ 2 ≤ Real.exp 5 * R ^ R :=
              mul_le_mul_of_nonneg_left hpow hE5.le
            linarith
          have hRR : 1 + R * (R + 1) ≤ 3 * R ^ 2 := by nlinarith
          linarith
  have habs_e : |A * R * Real.log R + B| ≤ A * R * Real.log R + B + 2 * A := by
    have hm : -1 ≤ R * Real.log R := by
      rcases eq_or_lt_of_le hR0 with h | h
      · rw [← h]; simp
      · exact XiGrowth.mul_log_ge_neg_one h
    have h1 : |A * R * Real.log R + B| ≤ |A * R * Real.log R| + |B| := abs_add_le _ _
    have h2 : |A * R * Real.log R| = A * |R * Real.log R| := by
      rw [show A * R * Real.log R = A * (R * Real.log R) by ring, abs_mul, abs_of_nonneg hA]
    have h3 : |R * Real.log R| ≤ R * Real.log R + 2 := by
      rw [abs_le]
      constructor <;> linarith
    have h4 : |B| = B := abs_of_nonneg hB
    have h5 : A * |R * Real.log R| ≤ A * (R * Real.log R + 2) :=
      mul_le_mul_of_nonneg_left h3 hA
    linarith
  have h1E : 1 + Real.exp (A * R * Real.log R + B) ≤
      Real.exp (1 + |A * R * Real.log R + B|) := by
    set e := A * R * Real.log R + B with he
    rcases le_or_gt 0 e with h0 | h0
    · rw [abs_of_nonneg h0]
      have hE1 : (1:ℝ) ≤ Real.exp e := Real.one_le_exp h0
      have h2 : (2:ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      nlinarith [Real.exp_pos e, Real.exp_pos (1 + e), Real.exp_add 1 e]
    · rw [abs_of_neg h0]
      have hE1 : Real.exp e ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr h0.le
      have h2 : (1:ℝ) ≤ Real.exp (-e) := Real.one_le_exp (by linarith)
      have h3 : Real.exp (1 + -e) = Real.exp 1 * Real.exp (-e) := Real.exp_add _ _
      have h4 : (2:ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      nlinarith [Real.exp_pos 1, Real.exp_pos (-e)]
  calc ‖riemannXi z‖ ≤ 1 + R * (R + 1) * Real.exp (A * R * Real.log R + B) := hnorm
    _ ≤ (1 + R * (R + 1)) * (1 + Real.exp (A * R * Real.log R + B)) := by
        nlinarith [hR0, Real.exp_pos (A * R * Real.log R + B)]
    _ ≤ Real.exp (R * Real.log R + 5) * Real.exp (1 + |A * R * Real.log R + B|) := by
        exact mul_le_mul hpoly h1E (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp ((A + 1) * R * Real.log R + (B + 2 * A + 6)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have := habs_e
        nlinarith


/-- At a non-trivial zero, `ξ` vanishes: `ξ = 1/2 s(s-1) Λ` and `Λ = Γℝ ζ`. -/
theorem riemannXi_eq_zero_of_nontrivialZero {ρ : ℂ}
    (hρ : FortyTwoI.Analytic.NontrivialZero ρ) : riemannXi ρ = 0 := by
  obtain ⟨hζ, hne, hre1, hre2⟩ := hρ
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hre1
    simp at hre1
  rw [riemannXi_eq hρ0 hne]
  have hΛ : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hρ0
    rw [hζ] at h
    have hG : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1
    field_simp [hG] at h
    simpa using h.symm
  rw [hΛ, mul_zero]

set_option maxHeartbeats 1000000 in
/-- The divisor count for `ξ`: its zeros are the non-trivial zeros of `ζ`, so this
    is the count the `Λ₀` version only appeared to give. -/
theorem riemannXi_divisor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor riemannXi (Metric.closedBall 0 T) u) ≤
        C * T * (Real.log T + 1) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_riemannXi_growth
  have hf : AnalyticOnNhd ℂ riemannXi Set.univ :=
    differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have hM1 : ∀ R : ℝ, 2 ≤ R → 1 ≤ Real.exp (A * R * Real.log R + B) := by
    intro R hR
    apply Real.one_le_exp
    have h0 : (0:ℝ) ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have hMlog : ∀ R : ℝ, 2 ≤ R →
      Real.log (Real.exp (A * R * Real.log R + B)) ≤ A * R * Real.log R + B :=
    fun R _ => (Real.log_exp _).le
  refine ⟨(2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖riemannXi 0‖|) / Real.log 2 + 1, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : 0 ≤ 2 * A * (Real.log 2 + 1) + |B| + |Real.log ‖riemannXi 0‖| := by positivity
    linarith [div_nonneg hX hlog2.le]
  · intro T hT
    exact sum_divisor_le_of_growth' hA hf riemannXi_zero_ne hM1 hMlog hbd hT

set_option maxHeartbeats 1000000 in
/-- **Carrying the good height forward.** For a finite set `Z` of non-trivial zeros
    with `|im ρ| ∈ [T - 1/2, T + 3/2]`, some `t ∈ [T, T+1]` makes the border of the
    rectangle `[-1 - t i, 2 + t i]` zero-free. That border is exactly the side
    condition `hZ` of the rectangle residue theorem in `Perron`. -/
theorem exists_height_avoiding_border {T : ℝ} (hT : 5 ≤ T) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, FortyTwoI.Analytic.NontrivialZero ρ)
    (hwin : ∀ ρ ∈ Z, |ρ.im| ∈ Set.Icc (T - 1/2) (T + 3/2)) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ ρ ∈ Z, ρ ∉ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I) := by
  obtain ⟨K, hK, hK'⟩ := exists_good_height
  -- the positive half and the conjugated negative half
  set Zp : Finset ℂ := Z.filter (fun ρ => 0 ≤ ρ.im) with hZp
  set Zm : Finset ℂ := (Z.filter (fun ρ => ρ.im < 0)).image (starRingEnd ℂ) with hZm
  have hS : ∀ x ∈ Zp ∪ Zm, FortyTwoI.Analytic.NontrivialZero x ∧ |x.im - (T + 1/2)| ≤ 1 := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · simp only [Zp, Finset.mem_filter] at hx
      obtain ⟨hxZ, hxpos⟩ := hx
      obtain ⟨h2, h3⟩ := hwin x hxZ
      refine ⟨hZ x hxZ, ?_⟩
      rw [abs_le]
      constructor
      · rw [abs_of_nonneg hxpos] at h2
        linarith
      · rw [abs_of_nonneg hxpos] at h3
        linarith
    · simp only [Zm, Finset.mem_image] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      simp only [Finset.mem_filter] at hρ
      obtain ⟨hρZ, hρneg⟩ := hρ
      obtain ⟨h2, h3⟩ := hwin ρ hρZ
      have hconjnz : FortyTwoI.Analytic.NontrivialZero ((starRingEnd ℂ) ρ) := by
        obtain ⟨hζ, hne, hre1, hre2⟩ := hZ ρ hρZ
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [riemannZeta_conj, hζ, map_zero]
        · intro h
          apply hne
          have := congrArg (starRingEnd ℂ) h
          simpa using this
        · simpa using hre1
        · simpa using hre2
      refine ⟨hconjnz, ?_⟩
      have him : ((starRingEnd ℂ) ρ).im = -ρ.im := by simp
      rw [him, abs_le]
      constructor
      · rw [abs_of_neg hρneg] at h2
        linarith
      · rw [abs_of_neg hρneg] at h3
        linarith
  obtain ⟨t, ht1, ht2, hgood⟩ := hK' T hT (Zp ∪ Zm) hS
  have ht0 : (0:ℝ) < t := by linarith
  have hδ0 : (0:ℝ) < 1 / (8 * (K * (Real.log (T + 1/2) + 1) + 1)) := by
    have hlog : (0:ℝ) ≤ Real.log (T + 1/2) := Real.log_nonneg (by linarith)
    positivity
  have hbchar : ∀ ρ ∈ Z, ρ ∈ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I) →
      ρ.im = -t ∨ ρ.im = t := by
    intro ρ hρ hb
    by_contra hcon
    push Not at hcon
    obtain ⟨hζ, hne, hre1, hre2⟩ := hZ ρ hρ
    rw [RectangleBorder] at hb
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff] at hb
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, sub_zero, mul_one] at hb
    have hre1' : ρ.re ≠ -1 := by linarith
    have hre2' : ρ.re ≠ 2 := by linarith
    simp [hcon.1, hcon.2, hre1', hre2'] at hb
  refine ⟨t, ht1, ht2, fun ρ hρ => ?_⟩
  intro hb
  obtain ⟨hζ, hne, hre1, hre2⟩ := hZ ρ hρ
  rcases le_or_gt 0 ρ.im with hpos | hneg
  · have hmem : ρ ∈ Zp ∪ Zm := by
      apply Finset.mem_union.mpr
      left
      simp only [Zp, Finset.mem_filter]
      exact ⟨hρ, hpos⟩
    have hm := hgood ρ hmem
    rcases hbchar ρ hρ hb with h | h
    · linarith
    · rw [h] at hm
      simp at hm
      have : (0:ℝ) < 8⁻¹ * (K * (Real.log (T + 1/2) + 1) + 1)⁻¹ := by
        have hlog : (0:ℝ) ≤ Real.log (T + 1/2) := Real.log_nonneg (by linarith)
        positivity
      linarith
  · have hmem : (starRingEnd ℂ) ρ ∈ Zp ∪ Zm := by
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨ρ, by simp only [Finset.mem_filter]; exact ⟨hρ, hneg⟩, rfl⟩
    have hm := hgood ((starRingEnd ℂ) ρ) hmem
    have him : ((starRingEnd ℂ) ρ).im = -ρ.im := by simp
    rw [him] at hm
    rcases hbchar ρ hρ hb with h | h
    · rw [h] at hm
      simp at hm
      have : (0:ℝ) < 8⁻¹ * (K * (Real.log (T + 1/2) + 1) + 1)⁻¹ := by
        have hlog : (0:ℝ) ≤ Real.log (T + 1/2) := Real.log_nonneg (by linarith)
        positivity
      linarith
    · linarith

set_option maxHeartbeats 1000000 in
/-- **The principal part of `ζ'/ζ` at a zero.** If `ρ ≠ 1` and `ζ ρ = 0`, then
    `ζ'/ζ - m/(s-ρ)` extends analytically at `ρ`, where `m` is the order of the
    zero. This is the local bookkeeping of the contour shift. -/
theorem exists_analyticAt_logDeriv_sub {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
      (fun s => logDeriv riemannZeta s -
        (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)) =ᶠ[𝓝[≠] ρ] h := by
  have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    exact false_of_frequently_zero hρ1 (h.filter_mono nhdsWithin_le_nhds).frequently
  set m : ℕ := analyticOrderNatAt riemannZeta ρ with hm
  have hm_cast : ((m : ℕ∞)) = analyticOrderAt riemannZeta ρ := Nat.cast_analyticOrderNatAt htop
  have horder_ne0 : analyticOrderAt riemannZeta ρ ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hana, hρ⟩
  have hm0 : m ≠ 0 := by
    intro h
    exact horder_ne0 (by rw [← hm_cast, h]; rfl)
  obtain ⟨g, hgan, hgne, hgfac⟩ :=
    (hana.analyticOrderAt_eq_natCast (n := m)).mp hm_cast.symm
  -- on the punctured neighbourhood
  have hfac' : ∀ᶠ z in 𝓝[≠] ρ, riemannZeta z = (z - ρ) ^ m * g z := by
    filter_upwards [hgfac.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  have hzne : ∀ᶠ z in 𝓝[≠] ρ, z - ρ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_ne_zero.mpr hz
  have hgne' : ∀ᶠ z in 𝓝[≠] ρ, g z ≠ 0 := by
    filter_upwards [hgan.continuousAt.eventually (isOpen_ne.mem_nhds hgne) |>.filter_mono
      nhdsWithin_le_nhds] with z hz
    exact hz
  have hfunlog : logDeriv riemannZeta =ᶠ[𝓝[≠] ρ]
      logDeriv (fun z => (z - ρ) ^ m * g z) :=
    logDeriv_congr_nhdsNE (by filter_upwards [hfac'] with w hw; exact hw)
  have hgdiff : ∀ᶠ z in 𝓝[≠] ρ, DifferentiableAt ℂ g z := by
    filter_upwards [hgan.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz
    exact hz.differentiableAt
  have hprincipal : ∀ᶠ z in 𝓝[≠] ρ,
      logDeriv riemannZeta z - (m : ℂ) / (z - ρ) = logDeriv g z := by
    filter_upwards [hfunlog, hzne, hgne', hgdiff] with z hzlog hz0 hg0 hgd
    rw [hzlog]
    have hzp : (z - ρ) ^ m ≠ 0 := pow_ne_zero m hz0
    rw [show (fun z => (z - ρ) ^ m * g z) = ((fun z => (z - ρ) ^ m) * g) from rfl]
    rw [logDeriv_mul z hzp hg0 (by fun_prop) hgd]
    rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - ρ) z) m]
    have hsub : logDeriv (fun z : ℂ => z - ρ) z = 1 / (z - ρ) := by
      rw [logDeriv_apply]
      simp
    rw [hsub]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    field_simp
    ring
  refine ⟨logDeriv g, ?_, hprincipal⟩
  have hdg : AnalyticAt ℂ (deriv g) ρ := hgan.deriv
  have hdiv : AnalyticAt ℂ (fun z => deriv g z / g z) ρ := hdg.div hgan hgne
  change AnalyticAt ℂ (fun z => deriv g z / g z) ρ
  exact hdiv

/-- Zeros of `ξ` cannot accumulate: the identity principle on `ℂ` would make
    `ξ` vanish at `0`, but `ξ 0 = 1/2`. -/
theorem false_of_frequently_zero_xi {z : ℂ}
    (hfreq : ∃ᶠ x in 𝓝[≠] z, riemannXi x = 0) : False := by
  have hana : AnalyticOnNhd ℂ riemannXi Set.univ :=
    differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z) hfreq
  have h0 := hzero (Set.mem_univ (0:ℂ))
  rw [riemannXi_zero] at h0
  norm_num at h0

set_option maxHeartbeats 1000000 in
/-- At a zero of `ξ` in a ball, the divisor is at least `1`. -/
theorem one_le_divisor_riemannXi_closedBall {T : ℝ} (_hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall 0 T) (hρ0 : riemannXi ρ = 0) :
    (1:ℤ) ≤ MeromorphicOn.divisor riemannXi (Metric.closedBall 0 T) ρ := by
  have hana : AnalyticOnNhd ℂ riemannXi (Metric.closedBall 0 T) :=
    (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hmero : MeromorphicOn riemannXi (Metric.closedBall 0 T) := hana.meromorphicOn
  set h : ℂ → ℂ := dslope riemannXi ρ with hh
  have hhan : AnalyticOnNhd ℂ h (Metric.closedBall 0 T) := hana.dslope ρ
  have hmeroh : MeromorphicOn h (Metric.closedBall 0 T) := hhan.meromorphicOn
  have hmerol : MeromorphicOn (fun z : ℂ => z - ρ) (Metric.closedBall 0 T) := by fun_prop
  have heq0 : ∀ w : ℂ, riemannXi w = (w - ρ) * h w := by
    intro w
    have hw := sub_smul_dslope riemannXi ρ w
    simp only [smul_eq_mul, hρ0, sub_zero] at hw
    exact hw.symm
  have heq : (fun z : ℂ => (z - ρ) * h z) = riemannXi := funext fun x => (heq0 x).symm
  have hord_l : ∀ z ∈ Metric.closedBall 0 T,
      meromorphicOrderAt (fun z : ℂ => z - ρ) z ≠ ⊤ := by
    intro z _
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (by fun_prop)]
    rcases eq_or_ne z ρ with rfl | hzρ
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_ne_zero.mpr hw
    · have hnb : ∀ᶠ w : ℂ in 𝓝 z, w ≠ ρ :=
        (isClosed_singleton.isOpen_compl.mem_nhds hzρ)
      filter_upwards [self_mem_nhdsWithin, hnb.filter_mono nhdsWithin_le_nhds] with w hw hwρ
      exact sub_ne_zero.mpr hwρ
  have hord_h : ∀ z ∈ Metric.closedBall 0 T, meromorphicOrderAt h z ≠ ⊤ := by
    intro z hz
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hmeroh z hz)]
    by_contra hcon
    rw [not_eventually] at hcon
    simp only [not_ne_iff] at hcon
    exact false_of_frequently_zero_xi
      (hcon.mono (fun w hw => by rw [heq0 w, hw, mul_zero]))
  have hmul := MeromorphicOn.divisor_fun_mul (f₁ := fun z : ℂ => z - ρ) (f₂ := h)
    hmerol hmeroh hord_l hord_h
  have happly := congrArg (fun d => d ρ) hmul
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] at happly
  have hlin : MeromorphicOn.divisor (fun z : ℂ => z - ρ) (Metric.closedBall 0 T) ρ = 1 :=
    MeromorphicOn.divisor_sub_const_self hρ
  have hnonneg : (0:ℤ) ≤ MeromorphicOn.divisor h (Metric.closedBall 0 T) ρ := by
    rw [MeromorphicOn.divisor_apply hmeroh hρ, WithTop.untop₀_nonneg]
    exact (hhan ρ hρ).meromorphicOrderAt_nonneg
  rw [heq, hlin] at happly
  linarith


set_option maxHeartbeats 1000000 in
/-- The `ξ` count as a count of non-trivial zeros: any finite set of them in the
    ball of radius `T` has `O(T log T)` elements. -/
theorem exists_nontrivialZero_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, FortyTwoI.Analytic.NontrivialZero ρ ∧ ‖ρ‖ ≤ T) →
      (S.card : ℝ) ≤ C * T * (Real.log T + 1) := by
  obtain ⟨C, hC, hC'⟩ := riemannXi_divisor_le
  refine ⟨C, hC, fun T hT S hS => ?_⟩
  have hT0 : (0:ℝ) ≤ T := by linarith
  have hana : AnalyticOnNhd ℂ riemannXi (Metric.closedBall 0 T) :=
    (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hmero : MeromorphicOn riemannXi (Metric.closedBall 0 T) := hana.meromorphicOn
  set d : ℂ → ℤ := fun u => MeromorphicOn.divisor riemannXi (Metric.closedBall 0 T) u with hd
  have hfin : d.support.Finite := hmero.divisor_support_finite_of_subset
    (isCompact_closedBall 0 T) subset_rfl
  have hnonneg : ∀ u, 0 ≤ d u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall 0 T
    · rw [hd]; beta_reduce
      rw [MeromorphicOn.divisor_apply hmero hu, WithTop.untop₀_nonneg]
      exact (hana u hu).meromorphicOrderAt_nonneg
    · rw [hd]; beta_reduce
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hρball : ∀ ρ ∈ S, ρ ∈ Metric.closedBall 0 T := by
    intro ρ hρ
    simpa using (hS ρ hρ).2
  have hSsub : ∀ ρ ∈ S, ρ ∈ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, ne_eq]
    have hone : (1:ℤ) ≤ d ρ := by
      rw [hd]; beta_reduce
      exact one_le_divisor_riemannXi_closedBall hT0 (hρball ρ hρ)
        (riemannXi_eq_zero_of_nontrivialZero (hS ρ hρ).1)
    intro hzero
    rw [hzero] at hone
    norm_num at hone
  have hcard : (S.card : ℤ) ≤ ∑ u ∈ hfin.toFinset, d u := by
    have h1 : (S.card : ℤ) = ∑ ρ ∈ S, (1:ℤ) := by simp
    rw [h1]
    calc ∑ ρ ∈ S, (1:ℤ) ≤ ∑ ρ ∈ S, d ρ :=
          Finset.sum_le_sum (fun ρ hρ => by
            rw [hd]; beta_reduce
            exact one_le_divisor_riemannXi_closedBall hT0 (hρball ρ hρ)
              (riemannXi_eq_zero_of_nontrivialZero (hS ρ hρ).1))
      _ ≤ ∑ u ∈ hfin.toFinset, d u :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun u _ _ => hnonneg u)
  have hsum : (∑ u ∈ hfin.toFinset, d u) = ∑ᶠ u, d u := by
    rw [finsum_eq_sum_of_support_subset_of_finite d (subset_refl _) hfin]
  have hbound : ((∑ᶠ u, d u : ℤ) : ℝ) ≤ C * T * (Real.log T + 1) := by
    have := hC' T hT
    simpa [hd] using this
  have hcardR : (S.card : ℝ) ≤ ((∑ᶠ u, d u : ℤ) : ℝ) := by
    have := hcard
    rw [hsum] at this
    exact_mod_cast this
  exact hcardR.trans hbound

set_option maxHeartbeats 1000000 in
/-- **The two bases of the Klein qubit agree.** Pairing the four orbit points along
    `conj` or along `kleinTumble` gives the same real oscillator sum: the orbit
    has one real address, whichever generator you slice it by. -/
theorem zeroOscillator_pair_re_eq (x : ℝ) (hx : 0 ≤ x) (ρ : ℂ) :
    ((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (1 - ρ) / (1 - ρ)).re =
      ((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (1 - (starRingEnd ℂ) ρ) /
        (1 - (starRingEnd ℂ) ρ)).re := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_ne_zero.symm
  have hconj : ∀ z : ℂ, (starRingEnd ℂ) ((x : ℂ) ^ z / z) =
      (x : ℂ) ^ ((starRingEnd ℂ) z) / ((starRingEnd ℂ) z) := by
    intro z
    have hxconj : (starRingEnd ℂ) (x : ℂ) = (x : ℂ) := by simp
    have h1 : (starRingEnd ℂ) ((x : ℂ) ^ z) = (x : ℂ) ^ ((starRingEnd ℂ) z) := by
      have hc := Complex.cpow_conj (x : ℂ) z harg
      rw [hxconj] at hc
      rw [hc]
    rw [map_div₀, h1]
  have hAB : ((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (1 - ρ) / (1 - ρ)) +
        (starRingEnd ℂ) ((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (1 - ρ) / (1 - ρ)) =
      ((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (1 - (starRingEnd ℂ) ρ) /
          (1 - (starRingEnd ℂ) ρ)) +
        (starRingEnd ℂ) ((x : ℂ) ^ ρ / ρ +
          (x : ℂ) ^ (1 - (starRingEnd ℂ) ρ) / (1 - (starRingEnd ℂ) ρ)) := by
    simp only [map_add, hconj, map_sub, map_one]
    rw [show (starRingEnd ℂ) ((starRingEnd ℂ) ρ) = ρ by simp]
    ring
  have h1 := congrArg Complex.re hAB
  have hstar : ∀ z : ℂ, ((starRingEnd ℂ) z).re = z.re := fun z => Complex.conj_re z
  simp only [map_add, Complex.add_re, hstar] at h1 ⊢
  linarith

/-- The two addresses of the all-ones model agree for `re s > 1`: the Dirichlet sum
    over every positive integer and the Euler product over primes. -/
theorem riemannZeta_sum_eq_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (1:ℂ) / (n + 1 : ℂ) ^ s) =
      ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  calc (∑' n : ℕ, (1:ℂ) / (n + 1 : ℂ) ^ s) = riemannZeta s :=
        (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
    _ = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ := (riemannZeta_eulerProduct_tprod hs).symm

/-- A full scan closes: the prime oscillation is `2π`-periodic in the angle. -/
theorem exp_mul_I_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    Complex.exp ((θ + 2 * Real.pi * k) * Complex.I) = Complex.exp (θ * Complex.I) := by
  have h := Complex.exp_periodic.int_mul k
  have harg : (↑θ + 2 * ↑Real.pi * ↑k : ℂ) * Complex.I =
      ↑θ * Complex.I + ↑k * (2 * ↑Real.pi * Complex.I) := by ring
  rw [harg]
  exact h _

/-- The mean of one full turn of the oscillation is zero. -/
theorem integral_exp_mul_I :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Complex.exp (θ * Complex.I) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) (2 * Real.pi), HasDerivAt
      (fun θ : ℝ => -Complex.I * Complex.exp (θ * Complex.I))
      (Complex.exp (θ * Complex.I)) θ := by
    intro θ _
    have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I)
    have h3 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      (Complex.hasDerivAt_exp _).comp θ h2
    have h4 := h3.const_mul (-Complex.I)
    have hderiv_eq : -Complex.I * (Complex.exp (↑θ * Complex.I) * Complex.I) =
        Complex.exp (↑θ * Complex.I) := by
      rw [show -Complex.I * (Complex.exp (↑θ * Complex.I) * Complex.I) =
        -(Complex.I * Complex.I) * Complex.exp (↑θ * Complex.I) by ring, Complex.I_mul_I]
      ring
    simpa [hderiv_eq] using h4
  have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (θ * Complex.I))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp [Complex.exp_two_pi_mul_I]

/-- On a compact set avoiding both the pole and the zeros, `|ζ|` has a positive
    minimum. This is the bounded-height half of the lower-bound split: no
    rotation is needed there, compactness suffices. -/
theorem exists_min_norm_riemannZeta {K : Set ℂ} (hK : IsCompact K) (h1 : (1:ℂ) ∉ K)
    (hne : ∀ s ∈ K, riemannZeta s ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ K, m ≤ ‖riemannZeta s‖ := by
  have hcont : ContinuousOn (fun s => ‖riemannZeta s‖) K := by
    apply ContinuousOn.norm
    intro s hs
    exact (differentiableAt_riemannZeta (fun h => h1 (h ▸ hs))).continuousAt.continuousWithinAt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hKne hcont
    exact ⟨‖riemannZeta x‖, norm_pos_iff.mpr (hne x hxK), fun s hs => hxmin hs⟩

/-- The bridge in its explicit form: "no non-trivial zero without wobble" is
    "every non-trivial zero has real part `1/2`". -/
theorem h_pos_iff_re_eq_half :
    FortyTwoI.Analytic.H_pos ↔
      ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → s.re = 1/2 := by
  constructor
  · intro h s hs
    have hw := h s hs
    unfold FortyTwoI.Analytic.Wobble at hw
    rw [abs_eq_zero] at hw
    linarith
  · intro h s hs
    have hre := h s hs
    unfold FortyTwoI.Analytic.Wobble
    rw [hre]
    norm_num

/-- The critical strip is a wobble bound: a non-trivial zero is at distance
    strictly less than `1/2` from the reference line. The bridge is the one
    further step, from `< 1/2` to `= 0`. -/
theorem wobble_lt_half_of_nontrivialZero {s : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s) : FortyTwoI.Analytic.Wobble s < 1/2 := by
  obtain ⟨-, -, h1, h2⟩ := hs
  unfold FortyTwoI.Analytic.Wobble
  rw [abs_lt]
  constructor <;> linarith

/-- In the half-plane `re ≥ 3/2` the Dirichlet series bounds `ζ` uniformly. -/
theorem norm_riemannZeta_le_tsum_of_three_halves {s : ℂ} (hs : 3/2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ (3/2 : ℝ))⁻¹ := by
  refine (norm_riemannZeta_le_tsum (by linarith)).trans ?_
  have hσ : Summable fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have h2 : Summable fun n : ℕ => ((n : ℝ) ^ (3/2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  apply hσ.tsum_le_tsum (g := fun n : ℕ => ((n : ℝ) ^ (3/2 : ℝ))⁻¹) ?_ h2
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpos : (0:ℝ) < (n:ℝ) := by linarith
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hpos _)).mpr
      (Real.rpow_le_rpow_of_exponent_le hn1 hs)

set_option maxHeartbeats 1000000 in
/-- **`ζ'/ζ` is bounded on `re = 2`.** The ball of radius `1/2` about a point of
    `re = 2` stays in `re ≥ 3/2`, where the Dirichlet series bounds `ζ`, and the
    denominator is bounded below by `2 - π²/6`. Cauchy's estimate gives the
    derivative. -/
theorem exists_norm_logDeriv_le_on_re_two :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 2 →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C := by
  set M₀ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3/2 : ℝ))⁻¹ with hM₀
  have hM₀0 : (0:ℝ) ≤ M₀ := tsum_nonneg (fun n => by positivity)
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨2 * max 2 M₀ / (2 - Real.pi ^ 2 / 6) + 1, by positivity, fun s hs => ?_⟩
  have hlow := norm_riemannZeta_ge_on_re_two hs
  have hlow0 : (0:ℝ) < ‖riemannZeta s‖ := lt_of_lt_of_le hc0 hlow
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball s (1/2)) := by
    have hd' : DifferentiableOn ℂ riemannZeta (Metric.closedBall s (1/2)) := by
      intro z hz
      have hzne : z ≠ 1 := by
        intro h
        rw [h] at hz
        have h1 : (1:ℝ) ≤ ‖(1:ℂ) - s‖ := by
          have := Complex.abs_re_le_norm ((1:ℂ) - s)
          simp only [Complex.sub_re, Complex.one_re] at this
          rw [hs] at this
          norm_num at this
          exact this
        have h2 : ‖(1:ℂ) - s‖ ≤ 1/2 := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          simpa using hz
        linarith
      exact (differentiableAt_riemannZeta hzne).differentiableWithinAt
    exact (hd'.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hsphere : ∀ z ∈ Metric.sphere s (1/2), ‖riemannZeta z‖ ≤ max 2 M₀ := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 1/2 := by
      have h := Complex.abs_re_le_norm (z - s)
      rw [hz] at h
      simpa [hs] using h
    have hzre : (3/2:ℝ) ≤ z.re := by
      have := (abs_le.mp hre).1
      linarith
    by_cases h2 : 2 ≤ z.re
    · exact (norm_riemannZeta_le_two h2).trans (le_max_left _ _)
    · exact (norm_riemannZeta_le_tsum_of_three_halves hzre).trans (le_max_right _ _)
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) (R := 1/2) (C := max 2 M₀) (f := riemannZeta) (by norm_num) hdiff hsphere
  rw [norm_div]
  have h1 : ‖deriv riemannZeta s‖ ≤ 2 * max 2 M₀ := by
    rw [show (max 2 M₀ : ℝ) / (1/2) = 2 * max 2 M₀ by ring] at hderiv
    exact hderiv
  calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
      ≤ (2 * max 2 M₀) / (2 - Real.pi ^ 2 / 6) := by
        rw [div_le_div_iff₀ hlow0 (by positivity)]
        calc ‖deriv riemannZeta s‖ * (2 - Real.pi ^ 2 / 6)
            ≤ (2 * max 2 M₀) * (2 - Real.pi ^ 2 / 6) := by gcongr
          _ ≤ (2 * max 2 M₀) * ‖riemannZeta s‖ := by gcongr
    _ ≤ 2 * max 2 M₀ / (2 - Real.pi ^ 2 / 6) + 1 := by linarith

/-- **Wobble is conserved.** On a mirror-invariant finite set, the signed
    departures sum to zero: a zero off the line is matched by its mirror with
    the opposite departure. So wobble cannot appear on one side only. -/
theorem sum_departure_eq_zero {S : Finset ℂ} (hS : ∀ ρ ∈ S, 1 - ρ ∈ S) :
    ∑ ρ ∈ S, FortyTwoI.Analytic.Departure ρ = 0 := by
  have h1 : ∑ ρ ∈ S, FortyTwoI.Analytic.Departure ρ =
      ∑ ρ ∈ S, FortyTwoI.Analytic.Departure (1 - ρ) := by
    apply Finset.sum_bij (fun ρ _ => 1 - ρ)
    · intro a ha
      exact hS a ha
    · intro a1 _ a2 _ h
      have := congrArg (fun z : ℂ => (1:ℂ) - z) h
      simpa using this
    · intro b hb
      exact ⟨1 - b, hS b hb, by ring⟩
    · intro a ha
      simp
  have h2 : ∑ ρ ∈ S, FortyTwoI.Analytic.Departure (1 - ρ) =
      - ∑ ρ ∈ S, FortyTwoI.Analytic.Departure ρ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    exact FortyTwoI.Analytic.departure_one_sub ρ
  rw [h2] at h1
  linarith

/-- If the bridge fails, it fails on both sides at once: an off-line zero and its
    mirror. There is no one-sided counterexample. -/
theorem exists_below_and_above_of_not_h_pos (h : ¬ FortyTwoI.Analytic.H_pos) :
    (∃ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ∧ s.re < 1/2) ∧
      (∃ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ∧ 1/2 < s.re) := by
  obtain ⟨s, hs, hne⟩ := not_h_pos_iff_exists_off_line.mp h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨⟨s, hs, hlt⟩, ⟨1 - s, FortyTwoI.Analytic.h_zero_symmetry s hs, by simp; linarith⟩⟩
  · exact ⟨⟨1 - s, FortyTwoI.Analytic.h_zero_symmetry s hs, by simp; linarith⟩, ⟨s, hs, hgt⟩⟩

/-- The bridge as a landing condition: every non-trivial zero is `1/2 + i·(height)`,
    i.e. `s - 1/2` points along the imaginary axis. -/
theorem h_pos_iff_eq_half_add_im :
    FortyTwoI.Analytic.H_pos ↔
      ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → s = 1/2 + s.im * Complex.I := by
  rw [h_pos_iff_re_eq_half]
  constructor
  · intro h s hs
    have hre := h s hs
    apply Complex.ext
    · simp [hre]
    · simp
  · intro h s hs
    have := h s hs
    rw [this]
    simp

/-- A conjugate pair of oscillators is real: the off-line zero's ripple reaches
    the real axis as `2·Re`, it does not stay in the complex plane. -/
theorem zeroOscillator_conj_pair (x : ℝ) (hx : 0 ≤ x) (ρ : ℂ) :
    (x : ℂ) ^ ρ / ρ + (x : ℂ) ^ ((starRingEnd ℂ) ρ) / ((starRingEnd ℂ) ρ) =
      2 * ((x : ℂ) ^ ρ / ρ).re := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_ne_zero.symm
  have hconj : (starRingEnd ℂ) ((x : ℂ) ^ ρ / ρ) =
      (x : ℂ) ^ ((starRingEnd ℂ) ρ) / ((starRingEnd ℂ) ρ) := by
    rw [map_div₀]
    have hxconj : (starRingEnd ℂ) (x : ℂ) = (x : ℂ) := by simp
    have h1 : (starRingEnd ℂ) ((x : ℂ) ^ ρ) = (x : ℂ) ^ ((starRingEnd ℂ) ρ) := by
      have hc := Complex.cpow_conj (x : ℂ) ρ harg
      rw [hxconj] at hc
      rw [hc]
    rw [h1]
  rw [← hconj]
  have := Complex.add_conj ((x : ℂ) ^ ρ / ρ)
  rw [this]
  push_cast
  ring

/-- The 42i plane theorem applied to the zeros: the `Is42iBalanced` hypothesis for
    `NontrivialZero` is exactly `H_bridge`. The mirror half is proved
    (`h_zero_symmetry`); the barrier is the target. -/
theorem is42iBalanced_nontrivialZero_iff :
    FortyTwoI.Plane.Is42iBalanced FortyTwoI.Analytic.NontrivialZero ↔
      FortyTwoI.Analytic.H_bridge := by
  constructor
  · intro hbal s hs
    have h := hbal.left_barrier s hs
    unfold FortyTwoI.Analytic.Departure
    linarith
  · intro hb
    refine ⟨?_, ?_⟩
    · intro s hs
      simpa [FortyTwoI.Plane.reflect] using FortyTwoI.Analytic.h_zero_symmetry s hs
    · intro s hs
      have h := hb s hs
      unfold FortyTwoI.Analytic.Departure at h
      linarith

/-- The quarter turn does not preserve the wobble: it swaps the roles of the real
    and imaginary parts, `Wobble (i s) = |im s + 1/2|`. A "moving lock" is a
    moving wobble unless the wobble is redefined about the new lock. -/
theorem wobble_mul_I (s : ℂ) :
    FortyTwoI.Analytic.Wobble (Complex.I * s) = |s.im + 1/2| := by
  unfold FortyTwoI.Analytic.Wobble
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul]
  rw [show (0:ℝ) - s.im - 1/2 = -(s.im + 1/2) by ring, abs_neg]

/-- A concrete witness: the reference point has wobble `0`, its quarter turn `14.5`. -/
example : FortyTwoI.Analytic.Wobble (Complex.I * ((1/2 : ℂ) + 14 * Complex.I)) = 14.5 := by
  rw [wobble_mul_I]
  norm_num

/-- The null reference carries the maximal negative charge. -/
theorem departure_zero : FortyTwoI.Analytic.Departure 0 = -1/2 := by
  unfold FortyTwoI.Analytic.Departure
  norm_num

/-- Its partner carries the maximal positive charge. -/
theorem departure_one : FortyTwoI.Analytic.Departure 1 = 1/2 := by
  unfold FortyTwoI.Analytic.Departure
  norm_num

/-- A non-trivial zero is strictly inside the band whose endpoints are the
    reference charges: `|Departure| < 1/2`. `H_bridge` excludes exactly the
    negative half of that band. -/
theorem abs_departure_lt_half_of_nontrivialZero {s : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s) : |FortyTwoI.Analytic.Departure s| < 1/2 := by
  have h := wobble_lt_half_of_nontrivialZero hs
  unfold FortyTwoI.Analytic.Wobble at h
  unfold FortyTwoI.Analytic.Departure
  exact h

/-- One half of the strip suffices: an off-line zero above the reference line iff
    one below it, by the mirror. So the scan does not need the full strip. -/
theorem nontrivialZero_nonempty_above_iff_below :
    Nonempty {s : ℂ // FortyTwoI.Analytic.NontrivialZero s ∧ 1/2 < s.re} ↔
      Nonempty {s : ℂ // FortyTwoI.Analytic.NontrivialZero s ∧ s.re < 1/2} := by
  constructor
  · rintro ⟨x⟩
    exact ⟨nontrivialZeroAboveEquivBelow x⟩
  · rintro ⟨x⟩
    exact ⟨nontrivialZeroAboveEquivBelow.symm x⟩

/-- **Exactness of the 42i bridge.** For any predicate closed under the mirror, being
    42i-balanced is *equivalent* to being contained in the reference line: the
    bridge is not a weakening. Instantiating `P` at the zeros of an `L`-function
    gives the corresponding (E)RH statement. -/
theorem is42iBalanced_iff_subset_half {P : ℂ → Prop}
    (hP : ∀ s, P s → P (FortyTwoI.Plane.reflect s)) :
    FortyTwoI.Plane.Is42iBalanced P ↔ ∀ s, P s → s.re = 1/2 := by
  constructor
  · intro hbal s hs
    exact FortyTwoI.Plane.onNominalPlane_of_balanced hbal hs
  · intro h
    refine ⟨hP, fun s hs => ?_⟩
    have := h s hs
    linarith

section
open scoped ComplexConjugate

/-- `ζ'/ζ` is conjugation-symmetric: `‖ζ'/ζ(conj s)‖ = ‖ζ'/ζ(s)‖`. So a bound on
    the upper half-plane covers the lower one, and the Perron integral over
    `[-t, t]` needs only `t ≥ 0`. -/
theorem norm_logDeriv_riemannZeta_conj (s : ℂ) :
    ‖logDeriv riemannZeta (conj s)‖ = ‖logDeriv riemannZeta s‖ := by
  have hderiv : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
    have h := deriv_conj_conj (f := riemannZeta)
    have hf : (conj ∘ riemannZeta ∘ conj) = riemannZeta := by
      funext z
      simp only [Function.comp_apply, riemannZeta_conj, conj_conj]
    rw [hf] at h
    have := congrArg (fun g : ℂ → ℂ => g (conj s)) h
    simpa only [Function.comp_apply, conj_conj] using this
  simp only [logDeriv, Pi.div_apply]
  rw [hderiv, riemannZeta_conj, norm_div, norm_div, norm_conj, norm_conj]

end
set_option maxHeartbeats 1000000 in
/-- On `re s > 1`, `‖ζ'/ζ(s)‖` is bounded by the real von Mangoldt sum at `re s`:
    `‖ζ'/ζ(s)‖ ≤ Σ' n, Λ n / n^(re s)`. From `ζ'/ζ = -L(Λ)`, the triangle inequality
    and `LSeries.norm_term_eq` - the imaginary part of `s` drops out. -/
theorem norm_logDeriv_riemannZeta_le_vonMangoldt_sum {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv riemannZeta s‖ ≤
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs
  have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs).norm
  calc ‖logDeriv riemannZeta s‖
      = ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := by
        rw [logDeriv, Pi.div_apply, h, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
        apply tsum_congr
        intro n
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · subst hn
          rw [show ((0:ℕ):ℝ) = 0 by norm_num,
            Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hs)), div_zero]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- The norm of the von Mangoldt term depends only on `re s`, and equals
    `Λ n / n^(re s)`. -/
theorem norm_term_vonMangoldt {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ =
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn
    rw [show ((0:ℕ):ℝ) = 0 by norm_num, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hs)),
      div_zero]
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

set_option maxHeartbeats 2000000 in
/-- The real von Mangoldt sum is the norm of `ζ'/ζ` on the real axis. -/
theorem vonMangoldt_sum_eq_norm_logDeriv {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ) =
      ‖logDeriv riemannZeta (σ : ℂ)‖ := by
  have hσc : (1:ℝ) < ((σ : ℂ)).re := by simpa using hσ
  have hcast : ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => by
      simp only [LSeries.term, ofReal_div, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
      split_ifs with hn
      · simp [hn]
      · rfl)
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (σ : ℂ)) hσc
  have hζ : logDeriv riemannZeta (σ : ℂ) = - ((∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [logDeriv, Pi.div_apply, hcast, hL]
    ring
  have hpos : ∀ n : ℕ, (0:ℝ) ≤ (n : ℝ) ^ σ := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) σ
  have hnn : (0:ℝ) ≤ ∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ :=
    tsum_nonneg (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (hpos n))
  rw [hζ, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]

set_option maxHeartbeats 2000000 in
/-- The real-axis bound for `ζ'/ζ`: on `(1, 2]`,
    `‖ζ'/ζ(σ)‖ ≤ C/(σ-1) + C`. Near `1` the Laurent expansion of `ζ'/ζ` is
    `-1/(s-1) + O(1)` (`log_deriv_riemannZeta_add_inv_sub_bounded`); the rest of
    the range follows from the von Mangoldt sum being antitone in `σ`. -/
theorem exists_norm_logDeriv_le_on_Ioc_one_two_real :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖logDeriv riemannZeta (σ : ℂ)‖ ≤ C / (σ - 1) + C := by
  obtain ⟨B, hB⟩ := log_deriv_riemannZeta_add_inv_sub_bounded
  have hBfac : ∀ᶠ s : ℂ in 𝓝[≠] (1:ℂ),
      ‖logDeriv riemannZeta s + (s - 1)⁻¹‖ ≤ B := by
    filter_upwards [hB.bound] with s hs
    simpa only [logDeriv, Pi.div_apply, norm_one, mul_one] using hs
  obtain ⟨ε, hε0, hε⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hBfac)
  have key : ∀ σ : ℝ, 1 < σ → σ < 1 + ε → ‖logDeriv riemannZeta (σ : ℂ)‖ ≤ B + 1/(σ-1) := by
    intro σ h1 h2
    have hσ0 : (0:ℝ) < σ - 1 := by linarith
    have hne : (σ : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hcast : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    have hdist : dist (σ : ℂ) (1 : ℂ) < ε := by
      rw [dist_eq_norm, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
      linarith
    have hb := hε hdist hne
    rw [hcast] at hb
    have hnorm : ‖(((σ - 1 : ℝ)) : ℂ)⁻¹‖ = 1/(σ-1) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0, one_div]
    calc ‖logDeriv riemannZeta (σ : ℂ)‖
        = ‖(logDeriv riemannZeta (σ : ℂ) + ((σ - 1 : ℝ) : ℂ)⁻¹) - ((σ - 1 : ℝ) : ℂ)⁻¹‖ := by
          ring_nf
      _ ≤ ‖logDeriv riemannZeta (σ : ℂ) + ((σ - 1 : ℝ) : ℂ)⁻¹‖ + ‖((σ - 1 : ℝ) : ℂ)⁻¹‖ :=
          norm_sub_le _ _
      _ ≤ B + 1/(σ-1) := by rw [hnorm]; linarith [hb]
  have hsumm : ∀ {x : ℝ}, 1 < x → Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ x) := by
    intro x hx
    have hxc : (1:ℝ) < ((x : ℂ)).re := by simpa using hx
    exact ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (x : ℂ)) hxc).norm).congr
      (fun n => norm_term_vonMangoldt hxc n)
  refine ⟨max 1 (B + 2/ε), lt_max_of_lt_left one_pos, fun σ hσ1 hσ2 => ?_⟩
  set C : ℝ := max 1 (B + 2/ε) with hC
  have hC1 : (1:ℝ) ≤ C := le_max_left _ _
  have hCB : B ≤ C := by
    have h2 : B ≤ B + 2/ε := by
      have : 0 < 2/ε := by positivity
      linarith
    exact h2.trans (le_max_right _ _)
  have hσ0 : (0:ℝ) < σ - 1 := by linarith
  rcases lt_or_ge σ (1 + ε/2) with hlt | hge
  · have h := key σ hσ1 (by linarith)
    refine h.trans ?_
    have hdiv : 1/(σ-1) ≤ C/(σ-1) := div_le_div_of_nonneg_right hC1 hσ0.le
    linarith
  · have hA := norm_logDeriv_riemannZeta_le_vonMangoldt_sum (s := (σ : ℂ)) (by simpa using hσ1)
    have hBσ := vonMangoldt_sum_eq_norm_logDeriv hσ1
    rw [← hBσ] at hA
    have hmono : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ) ≤
        ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + ε/2) := by
      have hfg : (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ) ≤
          (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + ε/2)) := by
        intro n
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          change (ArithmeticFunction.vonMangoldt 0 : ℝ) / ((0:ℕ) : ℝ) ^ σ ≤
            (ArithmeticFunction.vonMangoldt 0 : ℝ) / ((0:ℕ) : ℝ) ^ (1 + ε/2)
          rw [show ((0:ℕ):ℝ) = 0 by norm_num,
            Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hσ1)),
            Real.zero_rpow (ne_of_gt (by linarith : (0:ℝ) < 1 + ε/2))]
        · apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
            (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hge
      exact Summable.tsum_le_tsum hfg (hsumm hσ1) (hsumm (by linarith))
    have hmid : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + ε/2)) ≤
        B + 2/ε := by
      have hk := key (1 + ε/2) (by linarith) (by linarith [hε0])
      have heq : B + 1/((1 + ε/2) - 1) = B + 2/ε := by
        have h : (1 + ε/2) - 1 = ε/2 := by ring
        rw [h]
        field_simp
      rw [heq] at hk
      rw [vonMangoldt_sum_eq_norm_logDeriv (by linarith : (1:ℝ) < 1 + ε/2)]
      exact hk
    have hC2 : B + 2/ε ≤ C := le_max_right _ _
    have hfin : C ≤ C/(σ-1) + C := by
      have : 0 ≤ C/(σ-1) := by positivity
      linarith
    linarith

set_option maxHeartbeats 1000000 in
/-- The right-edge bound: for `1 < re s ≤ 2`,
    `‖ζ'/ζ(s)‖ ≤ C/(re s - 1) + C`, uniformly in `im s`. On the sharp Perron line
    `σ = 1 + 1/log x` this is `O(log x)`; `σ = 2` is covered as well. -/
theorem exists_norm_logDeriv_le_on_Ioc_one_two :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖logDeriv riemannZeta s‖ ≤ C / (s.re - 1) + C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_logDeriv_le_on_Ioc_one_two_real
  refine ⟨C, hC0, fun s hs1 hs2 => ?_⟩
  have hA := norm_logDeriv_riemannZeta_le_vonMangoldt_sum hs1
  rw [vonMangoldt_sum_eq_norm_logDeriv hs1] at hA
  exact hA.trans (hC s.re hs1 hs2)

set_option maxHeartbeats 2000000 in
/-- **The `ζ'/ζ` segment bound with a norm gap.** If every zero of `ζ` in the disc of
    radius `4` about `2 + t i` is at distance at least `δ` from `s`, then on the
    horizontal segment `im s = t`, `-1 ≤ re s ≤ 2`,

    `‖ζ'/ζ(s)‖ ≤ C (log t + 1) (1 + 1/δ)`

    with `C` absolute. Landau's local lemma on the disc of radius `8` about `2 + t i`
    (inner radius `4`), the disc bound for the size and the Jensen count for the
    number of zeros. -/
theorem exists_norm_logDeriv_le_of_sep_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ t → ∀ δ : ℝ, 0 < δ →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - (2 + t * Complex.I)‖ ≤ 4 → δ ≤ ‖s - ρ‖) →
        ‖logDeriv riemannZeta s‖ ≤ C * (Real.log t + 1) * (1 + 1 / δ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_riemannZeta_le_on_disc
  have hc0 : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  set A : ℝ := max 1 (C / (2 - Real.pi ^ 2 / 6)) with hA
  have hA1 : (1:ℝ) ≤ A := le_max_left _ _
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le one_pos hA1
  have hlogA : (0:ℝ) ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 2, by positivity,
    fun t ht δ hδ s hs1 hs2 hsim hsep => ?_⟩
  have ht0 : (0:ℝ) < t := by linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  set z₀ : ℂ := 2 + t * Complex.I with hz₀
  have hz₀re : z₀.re = 2 := by simp [hz₀]
  have hz₀im : z₀.im = t := by simp [hz₀]
  -- analyticity on the disc of radius 8: the pole is at distance `√(1+t²) > 8`
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall z₀ 8) := by
    intro w hw
    have hw8 : ‖w - z₀‖ ≤ 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hne : w ≠ 1 := by
      intro h
      have h1 : ‖(1:ℂ) - z₀‖ = Real.sqrt (1 + t ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [hz₀re, hz₀im]
        ring_nf
      have h2 : ‖(1:ℂ) - z₀‖ ≤ ‖(1:ℂ) - w‖ + ‖w - z₀‖ := by
        rw [show (1:ℂ) - z₀ = ((1:ℂ) - w) + (w - z₀) by ring_nf]
        exact norm_add_le _ _
      have h3 : (8:ℝ) < Real.sqrt (1 + t ^ 2) := by
        rw [show (8:ℝ) = Real.sqrt (8^2) by simp]
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have hw0 : ‖(1:ℂ) - w‖ = 0 := by rw [h]; simp
      linarith
    exact analyticOn_riemannZeta w (by simpa using hne)
  -- the centre does not vanish
  have hz₀0 : riemannZeta z₀ ≠ 0 := by
    have h := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    intro h0
    rw [h0] at h
    simp at h
    linarith
  -- the size ratio on the outer sphere
  set M : ℝ := max 1 (C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) with hM
  have hM1 : (1:ℝ) ≤ M := le_max_left _ _
  have hMpos : (0:ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hMbound : ∀ w ∈ Metric.sphere z₀ 8, ‖riemannZeta w‖ ≤ M * ‖riemannZeta z₀‖ := by
    intro w hw
    have hw8 : ‖w - z₀‖ = 8 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hd := hC t ht w (by simpa [hz₀] using hw8.le)
    have hzc := norm_riemannZeta_ge_on_re_two (s := z₀) hz₀re
    have h2 : C * (t + 1) ^ (13/2 : ℝ) ≤
        (C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6)) * ‖riemannZeta z₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left hzc (by positivity)
    exact hd.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  -- the point is at distance at most 3 from the centre, and not a zero
  have hz3 : ‖s - z₀‖ ≤ 3 := by
    have hre : (s - z₀).re = s.re - 2 := by simp [hz₀]
    have him : (s - z₀).im = 0 := by simp [hz₀, hsim]
    have h := Complex.norm_le_abs_re_add_abs_im (s - z₀)
    rw [hre, him, abs_zero, add_zero] at h
    have h' : |s.re - 2| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hz : ‖s - z₀‖ < 4 := by linarith
  have hfz : riemannZeta s ≠ 0 := by
    intro h0
    have h : δ ≤ ‖s - s‖ := hsep s h0 (by simpa [hz₀] using hz3.trans (by norm_num : (3:ℝ) ≤ 4))
    rw [sub_self, norm_zero] at h
    linarith
  -- Landau's lemma
  have hlandau := AnalyticOnNhd.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le
    (f := riemannZeta) (z₀ := z₀) (R := 8) (r := 4) (M := M) hf (by norm_num) hMbound hz hfz
  set D : Function.locallyFinsuppWithin (Metric.closedBall z₀ 4) ℤ :=
    MeromorphicOn.divisor riemannZeta (Metric.closedBall z₀ 4) with hD
  have hf4 : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall z₀ 4) :=
    hf.mono (fun x hx => by
      simp only [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      linarith)
  have hdcoe : ∀ x : ℂ, D x = MeromorphicOn.divisor riemannZeta (Metric.closedBall z₀ 4) x := by
    intro x
    simp only [hD]
  have hDnn : ∀ ρ, 0 ≤ D ρ := fun ρ => by
    rw [hdcoe ρ]
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf4 ρ
  have hlogM0 : (0:ℝ) ≤ Real.log M := Real.log_nonneg hM1
  -- the error term
  have herr : ‖logDeriv riemannZeta s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤ 28 * Real.log M := by
    refine hlandau.trans ?_
    have hnum : 4 * (4 + ‖s - z₀‖) ≤ 28 := by linarith [hz3]
    have hden : (1:ℝ) ≤ (4 - ‖s - z₀‖) ^ 2 := by nlinarith
    have hfrac : 4 * (4 + ‖s - z₀‖) / (4 - ‖s - z₀‖) ^ 2 ≤ 28 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < (4 - ‖s - z₀‖) ^ 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hfrac hlogM0
  -- the zero count by Jensen
  have hcount : ((∑ᶠ ρ, D ρ : ℤ) : ℝ) ≤ Real.log M / Real.log 2 := by
    have h := AnalyticOnNhd.sum_divisor_le_log_div_log (z₀ := z₀) (R := 8) (r := 4) (M := M)
      hf (by norm_num) (by norm_num) hz₀0 hMbound
    rw [show (8:ℝ) / 4 = 2 by norm_num] at h
    rw [hD]
    exact_mod_cast h
  -- the principal part
  have hSfin : D.support.Finite :=
    hf.meromorphicOn.divisor_support_finite_of_subset (isCompact_closedBall z₀ 8)
      (Metric.closedBall_subset_closedBall (by norm_num))
  have hsum : ‖∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ ≤ (Real.log M / Real.log 2) / δ := by
    have hsum_eq : ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) = ∑ ρ ∈ hSfin.toFinset, (D ρ : ℂ) / (s - ρ) :=
      finsum_eq_sum_of_support_subset _ (by
        rw [hSfin.coe_toFinset]
        intro x hx
        rw [Function.mem_support] at hx ⊢
        intro hx0
        exact hx (by rw [hx0]; simp))
    rw [hsum_eq]
    have hcast : (∑ x ∈ hSfin.toFinset, (D x : ℝ)) = ((∑ᶠ x, D x : ℤ) : ℝ) := by
      have hS_eq : ∑ x ∈ hSfin.toFinset, D x = ∑ᶠ x, D x :=
        (finsum_eq_sum_of_support_subset (f := D) (by rw [hSfin.coe_toFinset])).symm
      rw [← hS_eq]
      push_cast
      ring
    calc ‖∑ ρ ∈ hSfin.toFinset, (D ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ hSfin.toFinset, ‖(D ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ) / δ := by
          apply Finset.sum_le_sum
          intro ρ hρ
          have hρsupp : ρ ∈ D.support := by
            rw [← hSfin.coe_toFinset]
            exact hρ
          have hρne : D ρ ≠ 0 := Function.mem_support.mp hρsupp
          have hρU : ρ ∈ Metric.closedBall z₀ 4 := (D.supportWithinDomain hρsupp)
          have h' : ‖ρ - z₀‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρU
          have hDne : 0 < D ρ := lt_of_le_of_ne (hDnn ρ) (Ne.symm hρne)
          have himle : |ρ.im - t| ≤ 4 := by
            have h := Complex.abs_im_le_norm (ρ - z₀)
            rw [show (ρ - z₀).im = ρ.im - t by simp [hz₀]] at h
            have h' : ‖ρ - z₀‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρU
            linarith
          have hzero : riemannZeta ρ = 0 := by
            have hord : meromorphicOrderAt riemannZeta ρ ≠ 0 := by
              intro h0
              apply hρne
              rw [hdcoe ρ, MeromorphicOn.divisor_apply hf4.meromorphicOn hρU, h0]
              simp
            have hnn : 0 ≤ meromorphicOrderAt riemannZeta ρ :=
              (hf4 ρ hρU).meromorphicOrderAt_nonneg
            have hpos : 0 < meromorphicOrderAt riemannZeta ρ := lt_of_le_of_ne' hnn hord
            exact tendsto_nhds_unique
              ((hf4 ρ hρU).continuousAt.mono_left nhdsWithin_le_nhds)
              (tendsto_zero_of_meromorphicOrderAt_pos hpos)
          have hdist : δ ≤ ‖s - ρ‖ := hsep ρ hzero h' 
          have hDpos : (0:ℝ) < (D ρ : ℝ) := by exact_mod_cast hDne
          calc ‖(D ρ : ℂ) / (s - ρ)‖ = (D ρ : ℝ) / ‖s - ρ‖ := by
                rw [norm_div, norm_intCast, ← Int.cast_abs, abs_of_nonneg (hDnn ρ)]
            _ ≤ (D ρ : ℝ) / δ := div_le_div_of_nonneg_left hDpos.le hδ hdist
      _ = (∑ ρ ∈ hSfin.toFinset, (D ρ : ℝ)) / δ := by rw [Finset.sum_div]
      _ ≤ (Real.log M / Real.log 2) / δ := by
          apply div_le_div_of_nonneg_right _ hδ.le
          rw [hcast]
          exact hcount
  -- combine
  have hsplit : logDeriv riemannZeta s =
      (logDeriv riemannZeta s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)) + ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add herr hsum).trans ?_
  -- arithmetic
  have hlogM : Real.log M ≤ Real.log A + 13 / 2 * Real.log 2 + 13 / 2 * Real.log t := by
    have hMle : M ≤ A * (t + 1) ^ (13/2 : ℝ) := by
      rw [hM, hA]
      refine max_le ?_ ?_
      · have : (1:ℝ) ≤ (t + 1) ^ (13/2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [le_max_left (1:ℝ) (C / (2 - Real.pi ^ 2 / 6))]
      · have h2 : C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6) ≤
            max 1 (C / (2 - Real.pi ^ 2 / 6)) * (t + 1) ^ (13/2 : ℝ) := by
          rw [show C * (t + 1) ^ (13/2 : ℝ) / (2 - Real.pi ^ 2 / 6) =
            (C / (2 - Real.pi ^ 2 / 6)) * (t + 1) ^ (13/2 : ℝ) by ring_nf]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact h2
    have hlog : Real.log M ≤ Real.log (A * (t + 1) ^ (13/2 : ℝ)) :=
      Real.log_le_log hMpos hMle
    rw [Real.log_mul hA0.ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    have hlogt1 : Real.log (t + 1) ≤ Real.log 2 + Real.log t := by
      rw [← Real.log_mul (by norm_num) ht0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogt0 : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht1
  have hL0 : (0:ℝ) ≤ Real.log A + 13 / 2 * Real.log 2 + 13 / 2 := by
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hLM : Real.log M ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) := by
    have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (13/2 : ℝ) * Real.log t ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * Real.log t :=
      mul_le_mul_of_nonneg_right (by linarith) hlogt0
    have h4 : Real.log A + 13 / 2 * Real.log 2 ≤
        (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 1 := by linarith
    nlinarith [hlogM, h3, h4]
  have hLx : (0:ℝ) ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) :=
    mul_nonneg hL0 (by linarith)
  have hinv : (1:ℝ) / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2]
    linarith
  have hmain1 : 28 * Real.log M ≤ 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) *
      (Real.log t + 1) := by nlinarith [hLM]
  have hmain2 : Real.log M / Real.log 2 / δ ≤ 2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) *
      (Real.log t + 1) / δ := by
    have hstep : Real.log M / Real.log 2 = Real.log M * (1 / Real.log 2) := by ring_nf
    rw [hstep]
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith [mul_le_mul_of_nonneg_left hinv hlogM0]
  have h1δ : (1:ℝ) ≤ 1 + 1 / δ := by
    have : (0:ℝ) < 1 / δ := by positivity
    linarith
  have hδ' : (0:ℝ) ≤ 1 / δ := le_of_lt (by positivity)
  calc 28 * Real.log M + Real.log M / Real.log 2 / δ
      ≤ 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) +
        2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ :=
        add_le_add hmain1 hmain2
    _ ≤ 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) := by
        calc 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) +
              2 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ
            = 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
              2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) / δ := by ring
          _ ≤ 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) := by
              have hX : 0 ≤ (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ :=
                div_nonneg hLx hδ.le
              have h1 : 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) ≤
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) := by
                nlinarith [hLx]
              have h2 : 2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) ≤
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) := by
                linarith
              rw [show 28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) / δ =
                  28 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  2 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) by ring,
                show 56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) * (1 + 1 / δ) =
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1)) +
                  56 * ((Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * (Real.log t + 1) / δ) by ring]
              linarith
    _ = 28 * (Real.log A + 13 / 2 * Real.log 2 + 13 / 2) * 2 *
        (Real.log t + 1) * (1 + 1 / δ) := by ring


set_option maxHeartbeats 2000000 in
/-- **The left-edge bound at every height.** On `re s = -1`, `s.im = t ≥ 10`,
    `‖ζ'/ζ(s)‖ ≤ C (log t + 1)` - no good-height choice is needed. A zero in the
    disc of radius `4` about `2 + t i` is at distance at least `1` from `s`:
    real zeros are far in height, and non-real zeros are nontrivial with
    `0 < re < 1`. -/
theorem exists_norm_logDeriv_le_on_re_neg_one :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ t → ∀ s : ℂ, s.re = -1 → s.im = t →
      ‖logDeriv riemannZeta s‖ ≤ C * (Real.log t + 1) := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_logDeriv_le_of_sep_norm
  refine ⟨C * 2, by positivity, fun t ht s hre him => ?_⟩
  have hs1 : -1 ≤ s.re := by rw [hre]
  have hs2 : s.re ≤ 2 := by rw [hre]; norm_num
  have hsep : ∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - (2 + t * Complex.I)‖ ≤ 4 → (1:ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ _
    rcases eq_or_ne ρ.im 0 with h0 | h0
    · have h2 := Complex.abs_im_le_norm (s - ρ)
      rw [show (s - ρ).im = t - ρ.im by simp [him], h0, sub_zero,
        abs_of_nonneg (by linarith)] at h2
      linarith
    · obtain ⟨-, -, hre1, hre2⟩ := nontrivialZero_of_zero_im_ne hρ h0
      have h2 := Complex.abs_re_le_norm (s - ρ)
      rw [show (s - ρ).re = -1 - ρ.re by simp [hre]] at h2
      have h3 : (1:ℝ) ≤ |(-1) - ρ.re| := by
        rw [abs_of_neg (by linarith)]
        linarith
      linarith
  have h := hC' t ht 1 one_pos s hs1 hs2 him hsep
  refine h.trans_eq ?_
  ring

set_option maxHeartbeats 1000000 in
/-- **The horizontal-segment contribution.** For `x > 1`, `t > 0`, and `ζ'/ζ`
    bounded by `B` on the horizontal segment `im = t`, `-1 ≤ re ≤ c` (`c ≤ 2`),

    `‖∫_{σ=-1}^{c} -ζ'/ζ(σ+it) · x^(σ+it)/(σ+it) dσ‖ ≤ B x^c (c+1) / t`.

    The crude length bound is enough: with `c = 1 + 1/log x`, `x^c = e x` and
    `t ≥ T`, so the contribution is `O(x log²T / T)`, inside the
    `C x log²x / T` error the explicit-formula interface allows. -/
theorem norm_intervalIntegral_logDeriv_mul_cpow_div_le
    {x B t c : ℝ} (hx : 1 < x) (ht : 0 < t) (hB0 : 0 ≤ B)
    (hc1 : -1 ≤ c)
    (hB : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta (σ + t * Complex.I)‖ ≤ B) :
    ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ + t * Complex.I)) *
        (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I)‖ ≤
      B * x ^ c * (c + 1) / t := by
  have hx0 : (0:ℝ) < x := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * x ^ c / t) ?_).trans_eq ?_
  · intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    obtain ⟨hσ1, hσ2⟩ := hσ
    have hσ2le : σ ≤ c := by rcases hσ2 with h | h <;> linarith
    have h1 : ‖logDeriv riemannZeta (σ + t * Complex.I)‖ ≤ B := hB σ (by linarith) hσ2le
    have h2 : ‖(x : ℂ) ^ (σ + t * Complex.I)‖ = x ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    have h3 : t ≤ ‖(σ : ℂ) + t * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + t * Complex.I)
      simpa [abs_of_pos ht] using this
    have h4 : x ^ σ ≤ x ^ c := (Real.rpow_le_rpow_left_iff hx).mpr hσ2le
    calc ‖(-logDeriv riemannZeta (σ + t * Complex.I)) *
          (x : ℂ) ^ (σ + t * Complex.I) / ((σ : ℂ) + t * Complex.I)‖
        = ‖logDeriv riemannZeta (σ + t * Complex.I)‖ *
            ‖(x : ℂ) ^ (σ + t * Complex.I)‖ / ‖(σ : ℂ) + t * Complex.I‖ := by
          rw [norm_div, norm_mul, norm_neg]
      _ = ‖logDeriv riemannZeta (σ + t * Complex.I)‖ * x ^ σ /
            ‖(σ : ℂ) + t * Complex.I‖ := by rw [h2]
      _ ≤ B * x ^ c / t := by
          have hnum : ‖logDeriv riemannZeta (σ + t * Complex.I)‖ * x ^ σ ≤ B * x ^ c :=
            mul_le_mul h1 h4 (by positivity) (by positivity)
          have hN : 0 ≤ B * x ^ c := mul_nonneg hB0 (by positivity)
          have hNt : 0 ≤ B * x ^ c / t := div_nonneg hN ht.le
          have hkey : (B * x ^ c / t) * t ≤ (B * x ^ c / t) * ‖(σ : ℂ) + t * Complex.I‖ :=
            mul_le_mul_of_nonneg_left h3 hNt
          have hid : (B * x ^ c / t) * t = B * x ^ c := by field_simp
          have hne : (σ : ℂ) + t * Complex.I ≠ 0 := by
            intro h
            have him := congrArg Complex.im h
            simp at him
            linarith
          rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
          rw [← hid] at hnum
          exact hnum.trans hkey
  · rw [show c - (-1) = c + 1 by ring, abs_of_nonneg (by linarith : (0:ℝ) ≤ c + 1)]
    ring

set_option maxHeartbeats 1000000 in
/-- **The horizontal-segment contribution at the good height**, with the Perron
    line `c = 1 + 1/log x`: for `T ≥ 20` there is `t ∈ [T, T+1]` with

    `‖∫_{σ=-1}^{c} -ζ'/ζ(σ+it) x^(σ+it)/(σ+it) dσ‖ ≤ C x (log T + 1)² / T`

    for every `x ≥ e`. Uses `x^c = e x` and `c + 1 ≤ 3`. -/
theorem exists_norm_horizontalIntegral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
        ‖∫ σ in (-1)..(1 + 1 / Real.log x),
            (-logDeriv riemannZeta (σ + t * Complex.I)) *
              (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I)‖ ≤
          C * x * (Real.log T + 1) ^ 2 / T := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := exists_norm_logDeriv_le_on_segment
  have he1 : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  refine ⟨C₁ * 3 * Real.exp 1, by positivity, fun T hT => ?_⟩
  obtain ⟨t, ht1, ht2, ht⟩ := hC₁ T hT
  refine ⟨t, ht1, ht2, fun x hx => ?_⟩
  have hx1 : (1:ℝ) < x := lt_of_lt_of_le he1 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogx1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  set c : ℝ := 1 + 1 / Real.log x with hc
  have hc1 : -1 ≤ c := by have := one_div_pos.mpr hlogx; linarith
  have hc2 : c ≤ 2 := by
    have h : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx]
      exact hlogx1
    linarith
  have hc3 : c + 1 ≤ 3 := by linarith
  have hB0 : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 := by positivity
  have hB : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta (σ + t * Complex.I)‖ ≤ C₁ * (Real.log T + 1) ^ 2 := by
    intro σ hσ1 hσ2
    exact ht ((σ : ℂ) + t * Complex.I) (by simpa using hσ1) (by simpa using (by linarith : σ ≤ 2))
      (by simp)
  have h := norm_intervalIntegral_logDeriv_mul_cpow_div_le hx1 (by linarith : (0:ℝ) < t) hB0 hc1 hB
  have hxc : x ^ c = x * Real.exp 1 := by
    rw [hc, Real.rpow_add hx0, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos hx0, one_div, mul_inv_cancel₀ hlogx.ne']
  rw [hxc] at h
  refine h.trans ?_
  have ht0 : (0:ℝ) < t := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hA : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) := by positivity
  have hN : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) :=
    mul_nonneg hA (by linarith)
  have hstep1 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) / t ≤
      C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t := by
    apply div_le_div_of_nonneg_right _ ht0.le
    nlinarith [hA, hc3]
  have hstep2 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t ≤
      C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by
    have hN3 : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 := by positivity
    have h12 : (1:ℝ) / t ≤ 1 / T := one_div_le_one_div_of_le hT0 ht1
    calc C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t
        = (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / t) := by ring
      _ ≤ (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / T) :=
          mul_le_mul_of_nonneg_left h12 hN3
      _ = C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by ring
  exact hstep1.trans hstep2

set_option maxHeartbeats 1000000 in
/-- On the bounded part of the left edge, `‖ζ'/ζ‖` is bounded: `re s = -1`,
    `|im s| ≤ 10`. The segment is compact and `ζ` does not vanish on it
    (`-1` is not a zero: the zeros with `re ≤ 0` are `-2(n+1)`). Together with
    `exists_norm_logDeriv_le_on_re_neg_one` this covers the whole Perron edge. -/
theorem exists_norm_logDeriv_le_on_re_neg_one_of_abs_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = -1 → |s.im| ≤ 10 → ‖logDeriv riemannZeta s‖ ≤ C := by
  have hK : IsCompact {z : ℂ | z.re = -1 ∧ |z.im| ≤ 10} := by
    have h1 : {z : ℂ | z.re = -1 ∧ |z.im| ≤ 10} =
        (fun t : ℝ => (-1 : ℂ) + t * Complex.I) '' Set.Icc (-10) 10 := by
      ext z
      constructor
      · rintro ⟨hre, him⟩
        rw [abs_le] at him
        exact ⟨z.im, ⟨him.1, him.2⟩, by
          apply Complex.ext <;> simp [hre]⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨by simp, ?_⟩
        have him : ((fun t : ℝ => (-1 : ℂ) + t * Complex.I) t).im = t := by simp
        rw [him, abs_le]
        exact ht
    rw [h1]
    exact isCompact_Icc.image_of_continuousOn (by fun_prop)
  have hcont : ContinuousOn (logDeriv riemannZeta) {z : ℂ | z.re = -1 ∧ |z.im| ≤ 10} := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      subst h
      have := hs.1
      norm_num at this
    have hana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
    have hz : riemannZeta s ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ :=
        (riemannZeta_eq_zero_iff_of_re_nonpos (by rw [hs.1]; norm_num)).mp h0
      have hre : s.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]
        have hcast : (-2 * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, Complex.ofReal_re]
      rw [hs.1] at hre
      have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact ((hana.deriv.continuousAt).div hana.continuousAt hz).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun s hs1 hs2 => ?_⟩
  exact (hC s ⟨hs1, hs2⟩).trans (le_max_left _ _)

set_option maxHeartbeats 1000000 in
/-- **The truncated Perron error for the von Mangoldt series.** For `x > 0`,
`c > 1`, `T > 0` and `x` not a prime power, the truncated Perron integral of
`-ζ'/ζ` on the line `re = c` differs from the sharp partial sum of `Λ` below
`⌈x⌉` by at most the smoothed-step series. This is TauCeti's arithmetic Perron
formula at `f = Λ`, with `L(Λ) = -ζ'/ζ`. -/
theorem norm_perronIntegral_vonMangoldt_sub_sum_le
    {x T c : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T)
    (hoff : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n ≠ 0 → x ≠ n) :
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        (-logDeriv riemannZeta ((c : ℂ) + t * Complex.I)) * TauCeti.perronIntegrand x c t) -
      ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, (ArithmeticFunction.vonMangoldt n : ℂ)‖
    ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := by
  have h := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hx (by linarith) hT
    (fun n hn => hoff n (fun h => hn (by rw [h]; simp)))
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc))
  have hint : ∫ t in -T..T,
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * Complex.I) *
        TauCeti.perronIntegrand x c t =
      ∫ t in -T..T, (-logDeriv riemannZeta ((c : ℂ) + t * Complex.I)) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (c : ℂ) + t * Complex.I) (by simp; linarith)
    rw [hL, logDeriv_apply]
    ring
  have hnorm : ∑' n : ℕ, ‖(fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n‖ *
        ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := by
    apply tsum_congr
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [hint, hnorm] at h
  exact h

section
open DirichletCharacter

/-- Nontrivial zeros of a Dirichlet L-function: zeros in the critical strip. -/
def NonTrivialLZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0

/-- The generalized Riemann hypothesis: every nontrivial zero of every primitive
    Dirichlet L-function lies on the critical line. -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, NonTrivialLZero χ s → s.re = 1 / 2

/-- The archimedean factor does not vanish in the critical strip. -/
theorem gammaFactor_ne_zero_of_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) : χ.gammaFactor s ≠ 0 := by
  intro hzero
  rcases even_or_odd χ with he | ho
  · rw [gammaFactor_eq_zero_iff_of_even he] at hzero
    obtain ⟨n, hn⟩ := hzero
    have hre := congrArg Complex.re hn
    simp at hre
    have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · rw [gammaFactor_eq_zero_iff_of_odd ho] at hzero
    obtain ⟨n, hn⟩ := hzero
    have hre := congrArg Complex.re hn
    simp at hre
    have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- **The character mirror.** A nontrivial zero of `L(·, χ)` at `s` gives one of
    `L(·, χ⁻¹)` at `1 - s`: the functional equation pairs the characters, and the
    archimedean factor is finite and nonzero in the strip. -/
theorem nonTrivialLZero_reflect {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : NonTrivialLZero χ s) :
    NonTrivialLZero χ⁻¹ (1 - s) := by
  obtain ⟨h0, h1, hL⟩ := hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have h0' : (0:ℝ) < (1 - s).re := by simp; linarith
  have h1' : (1 - s).re < 1 := by simp; linarith
  have hs0' : (1 - s) ≠ 0 := by
    intro h
    rw [h] at h0'
    simp at h0'
  refine ⟨h0', h1', ?_⟩
  have hΛ : completedLFunction χ s = 0 := by
    have h := LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
    rw [hL] at h
    rcases div_eq_zero_iff.mp h.symm with h' | h'
    · exact h'
    · exact absurd h' (gammaFactor_ne_zero_of_re χ h0 h1)
  have hΛinv : completedLFunction χ⁻¹ (1 - s) = 0 := by
    have h := hχ.inv.completedLFunction_one_sub s
    rw [inv_inv, hΛ, mul_zero] at h
    exact h
  have h := LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl hs0')
  rw [h, hΛinv, zero_div]

/-- The 42i bridge for the character pair `{χ, χ⁻¹}` is exactly the on-line
    statement for both: the pair predicate is closed under `s ↦ 1 - s`. -/
theorem is42iBalanced_lZeroPair_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) :
    FortyTwoI.Plane.Is42iBalanced (fun s => NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s) ↔
      ∀ s, (NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s) → s.re = 1 / 2 := by
  refine is42iBalanced_iff_subset_half ?_
  intro s hs
  rcases hs with h | h
  · exact Or.inr (by simpa [FortyTwoI.Plane.reflect] using nonTrivialLZero_reflect hχ h)
  · exact Or.inl (by simpa [FortyTwoI.Plane.reflect] using nonTrivialLZero_reflect hχ.inv h)

/-- `GRH` is exactly the 42i-balanced statement for the character pair of every
    primitive character. -/
theorem grh_iff_is42iBalanced :
    GRH ↔ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      FortyTwoI.Plane.Is42iBalanced (fun s => NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s) := by
  constructor
  · intro h N hN χ hχ
    exact (is42iBalanced_lZeroPair_iff χ hχ).mpr (fun s hs => by
      rcases hs with h' | h'
      · exact h N χ hχ s h'
      · exact h N χ⁻¹ hχ.inv s h')
  · intro h N hN χ hχ s hs
    have := (is42iBalanced_lZeroPair_iff χ hχ).mp (h N χ hχ)
    exact this s (Or.inl hs)

end

set_option maxHeartbeats 1000000 in
/-- **The Perron error sum: far terms bounded.** For `x > 1`, `c > 1`, `T > 0`,

    `∑' n, Λ n · (x/n)^c / (π T |log (x/n)|)`
      `≤ x^c/(π T log 2) · ‖ζ'/ζ(c)‖ + ∑_{n ∈ [1, 2x]} ...`

    For `n > 2x` the ratio `x/n` is at most `1/2`, so `|log (x/n)| ≥ log 2` and
    the terms are dominated by the von Mangoldt series at `c`, whose sum is
    `‖ζ'/ζ(c)‖`. The near terms are left as the finite sum. -/
theorem perron_error_sum_le {x T c : ℝ} (hx : 1 < x) (hc : 1 < c) (hT : 0 < T) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)))
      ≤ x ^ c / (Real.pi * T * Real.log 2) * ‖logDeriv riemannZeta (c : ℂ)‖ +
        ∑ n ∈ Finset.Icc 1 ⌈2 * x⌉₊, (ArithmeticFunction.vonMangoldt n : ℝ) *
          ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := by
  have hx0 : (0:ℝ) < x := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : (1:ℝ) < ((c : ℂ)).re := by simpa using hc
  set f : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) *
      ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) with hf
  set S : Finset ℕ := Finset.Icc 1 ⌈2 * x⌉₊ with hS
  have hgc : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) :=
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) hc').norm).congr
      (fun n => norm_term_vonMangoldt hc' n)
  have hbound : ∀ n : ℕ, n ∉ S → f n ≤
      x ^ c / (Real.pi * T * Real.log 2) * ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
    intro n hnS
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [hf]
    · have hnS' : ¬ (1 ≤ n ∧ n ≤ ⌈2 * x⌉₊) := by
        simpa [hS, Finset.mem_Icc] using hnS
      have hle : (2 * x : ℝ) ≤ (⌈2 * x⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : ((⌈2 * x⌉₊ : ℕ) : ℝ) < n := by
        have h1 : ¬ n ≤ ⌈2 * x⌉₊ := fun h =>
          hnS' ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn), h⟩
        exact_mod_cast lt_of_not_ge h1
      have hn2x : 2 * x < n := by linarith
      have hnpos : (0:ℝ) < n := by positivity
      have hxn0 : (0:ℝ) < x / n := by positivity
      have hxn : x / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hnpos]
        linarith
      have hlog : Real.log 2 ≤ |Real.log (x / n)| := by
        have hneg : Real.log (x / n) < 0 := Real.log_neg hxn0 (by linarith)
        rw [abs_of_neg hneg]
        have heq : Real.log (x / n) = -Real.log (n / x) := by
          rw [← Real.log_inv]
          congr 1
          field_simp
        rw [heq, neg_neg]
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ hx0]
        linarith
      have hrpow : (x / n) ^ c = x ^ c / (n : ℝ) ^ c :=
        Real.div_rpow hx0.le (Nat.cast_nonneg n) c
      have hΛ : (0:ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hden : Real.pi * T * Real.log 2 ≤ Real.pi * T * |Real.log (x / n)| := by
        have hπT : (0:ℝ) ≤ Real.pi * T := by positivity
        exact mul_le_mul_of_nonneg_left hlog hπT
      rw [hf]
      simp only
      rw [hrpow]
      calc (ArithmeticFunction.vonMangoldt n : ℝ) * (x ^ c / (n : ℝ) ^ c /
            (Real.pi * T * |Real.log (x / n)|))
          = (ArithmeticFunction.vonMangoldt n : ℝ) * (x ^ c / (n : ℝ) ^ c) /
            (Real.pi * T * |Real.log (x / n)|) := by ring
        _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (x ^ c / (n : ℝ) ^ c) /
            (Real.pi * T * Real.log 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = x ^ c / (Real.pi * T * Real.log 2) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by ring
  have h1 : Summable (fun n : ℕ => if n ∈ S then f n else 0) :=
    summable_of_ne_finset_zero (s := S) (fun n hn => by simp [hn])
  have h2 : Summable (fun n : ℕ => if n ∈ S then 0 else f n) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (hgc.mul_left (x ^ c / (Real.pi * T * Real.log 2)))
    · split_ifs with hn
      · exact le_refl 0
      · positivity
    · split_ifs with hn
      · positivity
      · exact hbound n hn
  have hsplit : (∑' n, f n) =
      (∑' n, if n ∈ S then f n else 0) + (∑' n, if n ∈ S then 0 else f n) := by
    rw [← h1.tsum_add h2]
    apply tsum_congr
    intro n
    split_ifs <;> simp
  rw [hsplit]
  have hnear : (∑' n, if n ∈ S then f n else 0) = ∑ n ∈ S, f n := by
    rw [tsum_eq_sum (s := S) (fun n hn => by rw [if_neg hn])]
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos hn]
  have hfar : (∑' n, if n ∈ S then 0 else f n) ≤
      x ^ c / (Real.pi * T * Real.log 2) * ‖logDeriv riemannZeta (c : ℂ)‖ := by
    have hg2 : Summable (fun n : ℕ =>
        x ^ c / (Real.pi * T * Real.log 2) * ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c)) :=
      hgc.mul_left _
    have hpt : ∀ n : ℕ, (if n ∈ S then 0 else f n) ≤
        x ^ c / (Real.pi * T * Real.log 2) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
      intro n
      split_ifs with hn
      · positivity
      · exact hbound n hn
    have hmain := Summable.tsum_le_tsum
      (f := fun n : ℕ => if n ∈ S then 0 else f n)
      (g := fun n : ℕ => x ^ c / (Real.pi * T * Real.log 2) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c)) hpt h2 hg2
    have hscale : (∑' n : ℕ, x ^ c / (Real.pi * T * Real.log 2) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c))
        = x ^ c / (Real.pi * T * Real.log 2) * ‖logDeriv riemannZeta (c : ℂ)‖ := by
      rw [tsum_mul_left, vonMangoldt_sum_eq_norm_logDeriv hc]
    linarith [hmain, hscale]
  rw [hnear]
  linarith [hfar]

set_option maxHeartbeats 2000000 in
/-- **The convexity bound at the current edges.** On `-1 ≤ re s ≤ 2`,
    `‖ζ₀ s‖ ≤ C (1+|im s|)^((2-re s)/2)` where `ζ₀ s = ζ s - 1/(s-1)` is entire.
    Polynomial-edge Phragmén-Lindelöf on the strip with edge exponents `3/2` at
    `re = -1` and `0` at `re = 2`. -/
theorem exists_norm_riemannZeta₀_le_interp :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖riemannZeta₀ s‖ ≤ C * (1 + |s.im|) ^ ((2 - s.re) / 2) := by
  obtain ⟨Cζ, hCζ, hCζ'⟩ := exists_norm_riemannZeta_le_on_strip
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_norm_riemannZeta_le_on_re_neg_one
  have hd : DiffContOnCl ℂ riemannZeta₀ (Complex.re ⁻¹' Set.Ioo (-1) 2) :=
    differentiable_riemannZeta₀.diffContOnCl
  -- `ζ₀ = ζ - 1/(s-1)` away from `1`
  have hzeta0 : ∀ w : ℂ, w ≠ 1 → riemannZeta₀ w = riemannZeta w - 1/(w - 1) := by
    intro w hw
    have h := riemannZeta_eq_inv_sub_add (s := w) hw
    rw [h]
    ring
  -- growth on the strip: a polynomial bound, hence `exp` of `‖w‖`
  have hgrow : ∃ A B : ℝ, riemannZeta₀ =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)]
      (fun w => Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, 1, ?_⟩
    refine Asymptotics.IsBigO.of_bound (6 * (Cζ + 2)) ?_
    have ht : Tendsto (fun w : ℂ => ‖w‖) (cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2))
        atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
    filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),
      (eventually_mem_principal (Complex.re ⁻¹' Set.Ioo (-1) 2)).filter_mono
        (inf_le_right : _ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2) ≤ _)]
      with w hwN hw
    have hwre1 : -1 ≤ w.re := hw.1.le
    have hwre2 : w.re ≤ 2 := hw.2.le
    have him : 2 ≤ |w.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im w
      have hre : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_nonneg w.im]
    have hw1 : (1:ℝ) ≤ ‖w - 1‖ := by
      have h := norm_sub_norm_le w 1
      rw [norm_one] at h
      linarith
    have hw1ne : w ≠ 1 := by
      intro h
      rw [h] at hw1
      simp only [sub_self, norm_zero] at hw1
      linarith
    have h1 : ‖riemannZeta w‖ ≤ Cζ * |w.im| ^ 2 := hCζ' w hwre1 hwre2 him
    have h4 : ‖1/(w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact div_le_one_of_le₀ hw1 (by positivity)
    have h3 : ‖riemannZeta₀ w‖ ≤ (Cζ + 1) * (1 + ‖w‖) ^ 2 := by
      rw [hzeta0 w hw1ne]
      have himw : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      have h5 : |w.im| ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) himw 2
      have h6 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
      have h7 : Cζ * |w.im| ^ 2 ≤ Cζ * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 hCζ.le
      have h8 : Cζ * ‖w‖ ^ 2 ≤ Cζ * (1 + ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h6 hCζ.le
      have h9 := norm_sub_le (riemannZeta w) (1/(w - 1))
      nlinarith [h1, h4, h7, h8, h9]
    have hexp : (Cζ + 1) * (1 + ‖w‖) ^ 2 ≤ 6 * (Cζ + 2) * Real.exp (1 * ‖w‖ ^ (1:ℝ)) := by
      simp only [Real.rpow_one, mul_one, one_mul]
      have hp := Real.pow_div_factorial_le_exp ‖w‖ (norm_nonneg w) 2
      have he1 : (1:ℝ) ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
      have her : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
      have hC0 : (0:ℝ) ≤ Cζ := hCζ.le
      have hA : (Cζ + 1) * (1 + ‖w‖) ^ 2 = (Cζ + 1) * (1 + 2*‖w‖ + ‖w‖^2) := by ring
      rw [hA]
      have hp2 : (Cζ + 1) * ‖w‖ ^ 2 ≤ 2 * (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [hp, hC0]
      have hp3 : (Cζ + 1) * (2 * ‖w‖) ≤ 2 * (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [her, hC0]
      have hp4 : (Cζ + 1) * 1 ≤ (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [he1, hC0]
      have he0 : (0:ℝ) ≤ Real.exp ‖w‖ := (Real.exp_pos _).le
      have hsum : (Cζ + 1) * (1 + 2*‖w‖ + ‖w‖^2) ≤ 5 * (Cζ + 1) * Real.exp ‖w‖ := by
        nlinarith [hp2, hp3, hp4]
      have hfin : 5 * (Cζ + 1) * Real.exp ‖w‖ ≤ 6 * (Cζ + 2) * Real.exp ‖w‖ := by
        nlinarith [hC0, he0]
      exact hsum.trans hfin
    exact h3.trans (hexp.trans (le_of_eq (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])))
  -- the two edge bounds
  have ha : (fun t : ℝ => riemannZeta₀ (-1 + t * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (3/2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((C₁ + 1) * 2 ^ (3/2 : ℝ)) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))] with t ht
    have ht1 : (1:ℝ) ≤ |t| := by simpa using ht
    have hnorm : ‖|t| ^ (3/2 : ℝ)‖ = |t| ^ (3/2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rw [hnorm]
    have h := hC₁' (-1 + t * Complex.I) (by simp)
    have him : |(-1 + t * Complex.I).im| = |t| := by simp
    rw [him] at h
    have hs1ne : (-1 + t * Complex.I) ≠ 1 := by
      intro h'
      have hre := congrArg Complex.re h'
      norm_num at hre
    have h4 : ‖1/((-1 + t * Complex.I) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      apply div_le_one_of_le₀ _ (by positivity)
      have h5 := Complex.abs_re_le_norm ((-1 + t * Complex.I) - 1)
      have h5' : (2:ℝ) ≤ ‖(-1 + t * Complex.I) - 1‖ := by
        have hre : ((-1 + t * Complex.I) - 1).re = -2 := by
          rw [Complex.sub_re]
          simp
          norm_num
        rw [hre] at h5
        simpa using h5
      linarith [h5']
    rw [hzeta0 _ hs1ne]
    have hpos : (0:ℝ) < |t| ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : (1:ℝ) ≤ |t| ^ (3/2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have h2 : |t| ^ (3/2 : ℝ) ≤ 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
      have h3 : (1:ℝ) ≤ 2 ^ (3/2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      nlinarith
    have hC1 : (0:ℝ) ≤ C₁ := hC₁.le
    calc ‖riemannZeta (-1 + t * Complex.I) - 1/((-1 + t * Complex.I) - 1)‖
        ≤ ‖riemannZeta (-1 + t * Complex.I)‖ + ‖1/((-1 + t * Complex.I) - 1)‖ :=
          norm_sub_le _ _
      _ ≤ C₁ * (|t| + 1) ^ (3/2 : ℝ) + 1 := add_le_add h h4
      _ ≤ (C₁ + 1) * 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
          have h2 : (|t| + 1) ^ (3/2 : ℝ) ≤ 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
            rw [show (2:ℝ) ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) = (2 * |t|) ^ (3/2 : ℝ) by
              rw [Real.mul_rpow (by norm_num) (abs_nonneg t)]]
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h1 : (1:ℝ) ≤ |t| ^ (3/2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
          have hpos : (0:ℝ) < |t| ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          nlinarith [h2, h1, hpos, hC1]

  have hb : (fun t : ℝ => riemannZeta₀ (2 + t * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (0:ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards with t
    have h1 : ‖riemannZeta (2 + t * Complex.I)‖ ≤ 2 :=
      norm_riemannZeta_le_two (by simp)
    have hs1ne : (2 + t * Complex.I) ≠ 1 := by
      intro h'
      have := congrArg Complex.re h'
      simp at this
    have h4 : ‖1/((2 + t * Complex.I) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      apply div_le_one_of_le₀ _ (by positivity)
      have h5 := Complex.abs_re_le_norm ((2 + t * Complex.I) - 1)
      have hre : ((2 + t * Complex.I) - 1).re = 1 := by
        rw [Complex.sub_re]
        simp
        norm_num
      rw [hre] at h5
      norm_num at h5
      linarith
    rw [hzeta0 _ hs1ne, Real.rpow_zero]
    have h6 := norm_sub_le (riemannZeta (2 + t * Complex.I)) (1/((2 + t * Complex.I) - 1))
    calc ‖riemannZeta (2 + t * Complex.I) - 1/((2 + t * Complex.I) - 1)‖ ≤ 2 + 1 := by
          nlinarith [h6, h1, h4]
      _ = 3 * 1 := by norm_num
  obtain ⟨C, hCpos, hC⟩ := TauCeti.PhragmenLindelof.exists_norm_le_mul_rpow_interp_of_isBigO_exp_rpow
    (f := riemannZeta₀) (a := -1) (b := 2) (d := 1) (p := 3/2) (q := 0)
    (by norm_num) one_pos hd hgrow ha hb
  refine ⟨C, hCpos, fun s hs1 hs2 => ?_⟩
  have h := hC s ⟨hs1, hs2⟩
  refine h.trans_eq ?_
  congr 1
  ring_nf

set_option maxHeartbeats 2000000 in
/-- **The convexity bound on the critical line:** `‖ζ(1/2 + it)‖ ≤ C (1+|t|)^(3/4)`.
    From the interpolation at `re = 1/2`, where the exponent is
    `(2 - 1/2)/2 = 3/4`, plus the pole term `1/|s-1| ≤ 2`. -/
theorem exists_norm_riemannZeta_le_on_critical_line :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 1/2 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (3/4 : ℝ) := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_riemannZeta₀_le_interp
  refine ⟨C + 2, by positivity, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have h0 := hC' s (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  rw [hs] at h0
  norm_num at h0
  have h2 : (1/2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [show (s - 1).re = -(1/2) by simp [hs]; norm_num] at h
    rw [abs_neg] at h
    linarith
  have h1 : ‖1/(s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one]
    rw [div_le_iff₀ (by linarith : (0:ℝ) < ‖s - 1‖)]
    linarith
  have heq : riemannZeta s = riemannZeta₀ s + 1/(s - 1) := by
    have h := riemannZeta_eq_inv_sub_add (s := s) hs1
    rw [h]
    ring
  have hpos : (0:ℝ) ≤ (1 + |s.im|) ^ (3/4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hone : (1:ℝ) ≤ (1 + |s.im|) ^ (3/4 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  rw [heq]
  calc ‖riemannZeta₀ s + 1/(s - 1)‖
      ≤ ‖riemannZeta₀ s‖ + ‖1/(s - 1)‖ := norm_add_le _ _
    _ ≤ C * (1 + |s.im|) ^ (3/4 : ℝ) + 2 := by linarith
    _ ≤ (C + 2) * (1 + |s.im|) ^ (3/4 : ℝ) := by nlinarith

/-- **A full turn of the angle is invisible.** For `x > 0`, `x ≠ 1`, the Perron
    weight `s ↦ x^s` is unchanged by `s ↦ s + 2πi/log x`: the added term is one
    whole turn `exp (2πi) = 1`. So the "same angle" identifies exactly these
    complex exponents, and nothing else. -/
theorem cpow_add_two_pi_I_div_log {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (s : ℂ) :
    (x : ℂ) ^ (s + 2 * Real.pi * Complex.I / Real.log x) = (x : ℂ) ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_ne_zero_of_pos_of_ne_one hx hx1)
  have hlog' : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_log hx.le]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog']
  have harg : (Real.log x : ℂ) * (s + 2 * Real.pi * Complex.I / (Real.log x : ℂ)) =
      (Real.log x : ℂ) * s + 2 * Real.pi * Complex.I := by
    rw [mul_add]
    congr 1
    field_simp
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog']

/-- **A half turn flips the Perron weight.** For `x > 0`, `x ≠ 1`, shifting
    `s` by `πi/log x` reverses the direction of `x^s`: same unoriented
    alignment (same line through the origin), opposite sign. -/
theorem cpow_add_pi_I_div_log {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (s : ℂ) :
    (x : ℂ) ^ (s + Real.pi * Complex.I / Real.log x) = - (x : ℂ) ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_ne_zero_of_pos_of_ne_one hx hx1)
  have hlog' : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_log hx.le]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog']
  have harg : (Real.log x : ℂ) * (s + Real.pi * Complex.I / (Real.log x : ℂ)) =
      (Real.log x : ℂ) * s + Real.pi * Complex.I := by
    rw [mul_add]
    congr 1
    field_simp
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog']
  ring

/-- Iterating half turns multiplies the Perron weight by `(-1)^n`. -/
theorem cpow_add_nat_mul_pi_I_div_log {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (s : ℂ) (n : ℕ) :
    (x : ℂ) ^ (s + (n : ℂ) * (Real.pi * Complex.I / Real.log x)) =
      (-1 : ℂ) ^ n * (x : ℂ) ^ s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : s + ((Nat.succ n : ℕ) : ℂ) *
            (Real.pi * Complex.I / Real.log x) =
          (s + (n : ℂ) * (Real.pi * Complex.I / Real.log x)) +
            Real.pi * Complex.I / Real.log x := by
        push_cast
        ring
      rw [hstep, cpow_add_pi_I_div_log hx hx1, ih, pow_succ]
      ring

/-- A half turn preserves the alignment squared (the unoriented line): `(x^s)^2`
    cannot tell `x^s` from `-x^s`. -/
theorem cpow_half_turn_sq_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (s : ℂ) :
    ((x : ℂ) ^ (s + Real.pi * Complex.I / Real.log x)) ^ 2 =
      ((x : ℂ) ^ s) ^ 2 := by
  rw [cpow_add_pi_I_div_log hx hx1]
  ring

/-- Concrete alignment witness at `x = 2`: the half turn sends `1` to `-1`
    while preserving the squared value, so alignment knows the line but not
    the sign. -/
theorem half_turn_alignment_witness :
    (2 : ℂ) ^ (Real.pi * Complex.I / Real.log 2) = -((2 : ℂ) ^ (0 : ℂ)) ∧
      ((2 : ℂ) ^ (Real.pi * Complex.I / Real.log 2)) ^ 2 =
        ((2 : ℂ) ^ (0 : ℂ)) ^ 2 := by
  have hx2 : (2 : ℝ) ≠ 1 := by norm_num
  have hhalf : (2 : ℂ) ^ (Real.pi * Complex.I / Real.log 2) =
      -((2 : ℂ) ^ (0 : ℂ)) := by
    simpa using cpow_add_pi_I_div_log (x := (2 : ℝ)) (by norm_num) hx2 0
  constructor
  · exact hhalf
  · rw [hhalf]
    simp

set_option maxHeartbeats 2000000 in
/-- **The convexity bound at edges `-1` and `b`.** For `1 < b ≤ 2`, on
    `-1 ≤ re s ≤ b`, `‖ζ₀ s‖ ≤ C (1+|im s|)^(3/2·(b-re s)/(b+1))` where
    `ζ₀ s = ζ s - 1/(s-1)` is entire. Polynomial-edge Phragmén-Lindelöf with
    edge exponents `3/2` at `re = -1` and `0` at `re = b`, where
    `‖ζ‖ ≤ Σ n^{-b}` by absolute convergence. -/
theorem exists_norm_riemannZeta₀_le_interp_of_le {b : ℝ} (hb1 : 1 < b) (hb2 : b ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ b →
      ‖riemannZeta₀ s‖ ≤ C * (1 + |s.im|) ^ (3/2 * (b - s.re) / (b + 1)) := by
  obtain ⟨Cζ, hCζ, hCζ'⟩ := exists_norm_riemannZeta_le_on_strip
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_norm_riemannZeta_le_on_re_neg_one
  have hd : DiffContOnCl ℂ riemannZeta₀ (Complex.re ⁻¹' Set.Ioo (-1) b) :=
    differentiable_riemannZeta₀.diffContOnCl
  -- `ζ₀ = ζ - 1/(s-1)` away from `1`
  have hzeta0 : ∀ w : ℂ, w ≠ 1 → riemannZeta₀ w = riemannZeta w - 1/(w - 1) := by
    intro w hw
    have h := riemannZeta_eq_inv_sub_add (s := w) hw
    rw [h]
    ring
  -- growth on the strip: a polynomial bound, hence `exp` of `‖w‖`
  have hgrow : ∃ A B : ℝ, riemannZeta₀ =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) b)]
      (fun w => Real.exp (B * ‖w‖ ^ A)) := by
    refine ⟨1, 1, ?_⟩
    refine Asymptotics.IsBigO.of_bound (6 * (Cζ + 2)) ?_
    have ht : Tendsto (fun w : ℂ => ‖w‖) (cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) b))
        atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
    filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),
      (eventually_mem_principal (Complex.re ⁻¹' Set.Ioo (-1) b)).filter_mono
        (inf_le_right : _ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) b) ≤ _)]
      with w hwN hw
    have hwre1 : -1 ≤ w.re := hw.1.le
    have hwre2 : w.re ≤ 2 := by have := hw.2.le; linarith
    have him : 2 ≤ |w.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im w
      have hre : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_nonneg w.im]
    have hw1 : (1:ℝ) ≤ ‖w - 1‖ := by
      have h := norm_sub_norm_le w 1
      rw [norm_one] at h
      linarith
    have hw1ne : w ≠ 1 := by
      intro h
      rw [h] at hw1
      simp only [sub_self, norm_zero] at hw1
      linarith
    have h1 : ‖riemannZeta w‖ ≤ Cζ * |w.im| ^ 2 := hCζ' w hwre1 hwre2 him
    have h4 : ‖1/(w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact div_le_one_of_le₀ hw1 (by positivity)
    have h3 : ‖riemannZeta₀ w‖ ≤ (Cζ + 1) * (1 + ‖w‖) ^ 2 := by
      rw [hzeta0 w hw1ne]
      have himw : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      have h5 : |w.im| ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) himw 2
      have h6 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
      have h7 : Cζ * |w.im| ^ 2 ≤ Cζ * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 hCζ.le
      have h8 : Cζ * ‖w‖ ^ 2 ≤ Cζ * (1 + ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h6 hCζ.le
      have h9 := norm_sub_le (riemannZeta w) (1/(w - 1))
      nlinarith [h1, h4, h7, h8, h9]
    have hexp : (Cζ + 1) * (1 + ‖w‖) ^ 2 ≤ 6 * (Cζ + 2) * Real.exp (1 * ‖w‖ ^ (1:ℝ)) := by
      simp only [Real.rpow_one, mul_one, one_mul]
      have hp := Real.pow_div_factorial_le_exp ‖w‖ (norm_nonneg w) 2
      have he1 : (1:ℝ) ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
      have her : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
      have hC0 : (0:ℝ) ≤ Cζ := hCζ.le
      have hA : (Cζ + 1) * (1 + ‖w‖) ^ 2 = (Cζ + 1) * (1 + 2*‖w‖ + ‖w‖^2) := by ring
      rw [hA]
      have hp2 : (Cζ + 1) * ‖w‖ ^ 2 ≤ 2 * (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [hp, hC0]
      have hp3 : (Cζ + 1) * (2 * ‖w‖) ≤ 2 * (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [her, hC0]
      have hp4 : (Cζ + 1) * 1 ≤ (Cζ + 1) * Real.exp ‖w‖ := by nlinarith [he1, hC0]
      have he0 : (0:ℝ) ≤ Real.exp ‖w‖ := (Real.exp_pos _).le
      have hsum : (Cζ + 1) * (1 + 2*‖w‖ + ‖w‖^2) ≤ 5 * (Cζ + 1) * Real.exp ‖w‖ := by
        nlinarith [hp2, hp3, hp4]
      have hfin : 5 * (Cζ + 1) * Real.exp ‖w‖ ≤ 6 * (Cζ + 2) * Real.exp ‖w‖ := by
        nlinarith [hC0, he0]
      exact hsum.trans hfin
    exact h3.trans (hexp.trans (le_of_eq (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])))
  -- the two edge bounds
  have ha : (fun t : ℝ => riemannZeta₀ (-1 + t * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (3/2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((C₁ + 1) * 2 ^ (3/2 : ℝ)) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))] with t ht
    have ht1 : (1:ℝ) ≤ |t| := by simpa using ht
    have hnorm : ‖|t| ^ (3/2 : ℝ)‖ = |t| ^ (3/2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rw [hnorm]
    have h := hC₁' (-1 + t * Complex.I) (by simp)
    have him : |(-1 + t * Complex.I).im| = |t| := by simp
    rw [him] at h
    have hs1ne : (-1 + t * Complex.I) ≠ 1 := by
      intro h'
      have hre := congrArg Complex.re h'
      norm_num at hre
    have h4 : ‖1/((-1 + t * Complex.I) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      apply div_le_one_of_le₀ _ (by positivity)
      have h5 := Complex.abs_re_le_norm ((-1 + t * Complex.I) - 1)
      have h5' : (2:ℝ) ≤ ‖(-1 + t * Complex.I) - 1‖ := by
        have hre : ((-1 + t * Complex.I) - 1).re = -2 := by
          rw [Complex.sub_re]
          simp
          norm_num
        rw [hre] at h5
        simpa using h5
      linarith [h5']
    rw [hzeta0 _ hs1ne]
    have hpos : (0:ℝ) < |t| ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : (1:ℝ) ≤ |t| ^ (3/2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have h2 : |t| ^ (3/2 : ℝ) ≤ 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
      have h3 : (1:ℝ) ≤ 2 ^ (3/2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      nlinarith
    have hC1 : (0:ℝ) ≤ C₁ := hC₁.le
    calc ‖riemannZeta (-1 + t * Complex.I) - 1/((-1 + t * Complex.I) - 1)‖
        ≤ ‖riemannZeta (-1 + t * Complex.I)‖ + ‖1/((-1 + t * Complex.I) - 1)‖ :=
          norm_sub_le _ _
      _ ≤ C₁ * (|t| + 1) ^ (3/2 : ℝ) + 1 := add_le_add h h4
      _ ≤ (C₁ + 1) * 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
          have h2 : (|t| + 1) ^ (3/2 : ℝ) ≤ 2 ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) := by
            rw [show (2:ℝ) ^ (3/2 : ℝ) * |t| ^ (3/2 : ℝ) = (2 * |t|) ^ (3/2 : ℝ) by
              rw [Real.mul_rpow (by norm_num) (abs_nonneg t)]]
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h1 : (1:ℝ) ≤ |t| ^ (3/2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
          have hpos : (0:ℝ) < |t| ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          nlinarith [h2, h1, hpos, hC1]

  set S : ℝ := ∑' n : ℕ, ((n : ℝ) ^ b)⁻¹ with hS
  have hb : (fun t : ℝ => riemannZeta₀ (b + t * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (0:ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (S + 1/(b-1)) ?_
    filter_upwards with t
    have hζ : ‖riemannZeta ((b : ℂ) + t * Complex.I)‖ ≤ S := by
      have h := norm_riemannZeta_le_tsum (s := (b : ℂ) + t * Complex.I) (by simp; linarith)
      rwa [show ((b : ℂ) + t * Complex.I).re = b by simp] at h
    have hq : ‖1/(((b : ℂ) + t * Complex.I) - 1)‖ ≤ 1/(b-1) := by
      rw [norm_div, norm_one]
      apply div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
      have h := Complex.abs_re_le_norm (((b : ℂ) + t * Complex.I) - 1)
      rw [show (((b : ℂ) + t * Complex.I) - 1).re = b - 1 by simp] at h
      exact le_trans (le_abs_self _) h
    have hne : ((b : ℂ) + t * Complex.I) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [hzeta0 _ hne, Real.rpow_zero, norm_one, mul_one]
    calc ‖riemannZeta ((b : ℂ) + t * Complex.I) - 1/(((b : ℂ) + t * Complex.I) - 1)‖
        ≤ ‖riemannZeta ((b : ℂ) + t * Complex.I)‖ + ‖1/(((b : ℂ) + t * Complex.I) - 1)‖ :=
          norm_sub_le _ _
      _ ≤ S + 1/(b-1) := add_le_add hζ hq
  obtain ⟨C, hCpos, hC⟩ := TauCeti.PhragmenLindelof.exists_norm_le_mul_rpow_interp_of_isBigO_exp_rpow
    (f := riemannZeta₀) (a := -1) (b := b) (d := 1) (p := 3/2) (q := 0)
    (by linarith) one_pos hd hgrow ha hb
  refine ⟨C, hCpos, fun s hs1 hs2 => ?_⟩
  have h := hC s ⟨hs1, hs2⟩
  refine h.trans_eq ?_
  have h1 : (s.re - -1) / (b - -1) = 1 - (b - s.re) / (b + 1) := by
    rw [show b - -1 = b + 1 by ring, show s.re - -1 = s.re + 1 by ring, eq_sub_iff_add_eq,
      ← add_div, show (s.re + 1) + (b - s.re) = b + 1 by ring,
      div_self (by linarith : (b + 1 : ℝ) ≠ 0)]
  rw [h1]
  ring



set_option maxHeartbeats 2000000 in
/-- **The convexity bound on the critical line at edges `-1` and `b`:**
    `‖ζ(1/2+it)‖ ≤ C (1+|t|)^(3/2·(b-1/2)/(b+1))`. At `b = 2` this is `3/4`; it
    decreases to `3/8` as `b → 1`. Plus the pole term `1/|s-1| ≤ 2`. -/
theorem exists_norm_riemannZeta_le_on_critical_line_of_edges {b : ℝ}
    (hb1 : 1 < b) (hb2 : b ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = 1/2 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (3/2 * (b - 1/2) / (b + 1)) := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_riemannZeta₀_le_interp_of_le hb1 hb2
  refine ⟨C + 2, by positivity, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have h0 := hC' s (by rw [hs]; norm_num) (by rw [hs]; linarith)
  rw [hs] at h0
  have h2 : (1/2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [show (s - 1).re = -(1/2) by simp [hs]; norm_num] at h
    rw [abs_neg] at h
    linarith
  have h1 : ‖1/(s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one]
    rw [div_le_iff₀ (by linarith : (0:ℝ) < ‖s - 1‖)]
    linarith
  have heq : riemannZeta s = riemannZeta₀ s + 1/(s - 1) := by
    have h := riemannZeta_eq_inv_sub_add (s := s) hs1
    rw [h]
    ring
  have hpos : (0:ℝ) ≤ (1 + |s.im|) ^ (3/2 * (b - 1/2) / (b + 1)) := Real.rpow_nonneg (by positivity) _
  have hone : (1:ℝ) ≤ (1 + |s.im|) ^ (3/2 * (b - 1/2) / (b + 1)) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by apply div_nonneg <;> nlinarith)
  rw [heq]
  calc ‖riemannZeta₀ s + 1/(s - 1)‖
      ≤ ‖riemannZeta₀ s‖ + ‖1/(s - 1)‖ := norm_add_le _ _
    _ ≤ C * (1 + |s.im|) ^ (3/2 * (b - 1/2) / (b + 1)) + 2 := by linarith
    _ ≤ (C + 2) * (1 + |s.im|) ^ (3/2 * (b - 1/2) / (b + 1)) := by nlinarith

/-- The residue of `-ζ'/ζ · x^s/s` at `s = 0` is `-ζ'/ζ(0) = -log (2π)`. This is the
    `s = 0` term of the Perron residue ledger. -/
theorem neg_logDeriv_riemannZeta_zero :
    -logDeriv riemannZeta 0 = -Complex.log (2 * (Real.pi : ℂ)) := by
  rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero]
  field_simp

/-- The principal part of `ζ'/ζ` at the pole `s = 1`: there is a function `G`,
    analytic at `1` with `G 1 = γ`, agreeing with `ζ'/ζ + 1/(s-1)` on a punctured
    neighbourhood of `1`. So `ζ'/ζ = -1/(s-1) + analytic` with the constant `γ`,
    which is the `s = 1` entry of the Perron residue ledger. -/
theorem exists_analyticAt_logDeriv_add_inv_sub :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 = (Real.eulerMascheroniConstant : ℂ) ∧
      G =ᶠ[𝓝[≠] 1] (fun s => logDeriv riemannZeta s + (s - 1)⁻¹) := by
  refine ⟨fun s => deriv riemannZeta₁ s / riemannZeta₁ s, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ riemannZeta₁ 1 := differentiable_riemannZeta₁.analyticAt 1
    exact h1.deriv.div h1 (by simp)
  · simp [riemannZeta₁_one, deriv_riemannZeta₁_one]
  · filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add] with s hs
    rw [logDeriv_apply, hs]
    ring

/-- Scalars pull out of the rectangle integral. -/
theorem rectangleIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    RectangleIntegral (fun s => c * f s) z w = c * RectangleIntegral f z w := by
  have h1 : ∀ y : ℝ, HIntegral (fun s => c * f s) z.re w.re y = c * HIntegral f z.re w.re y := by
    intro y
    simp only [HIntegral, intervalIntegral.integral_const_mul]
  have h2 : ∀ x y₁ y₂ : ℝ,
      VIntegral (fun s => c * f s) x y₁ y₂ = c * VIntegral f x y₁ y₂ := by
    intro x y₁ y₂
    simp only [VIntegral, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  simp only [RectangleIntegral, h1, h2]
  ring

/-- Continuity of a multiset sum of weighted simple-pole terms, off the poles. -/
theorem continuousOn_multiset_sum_smul_inv_sub (Z : Multiset ℂ) (c : ℂ → ℂ) {S : Set ℂ}
    (hZ : ∀ ρ ∈ Z, ρ ∉ S) :
    ContinuousOn (fun s : ℂ => (Z.map fun ρ => c ρ * (s - ρ)⁻¹).sum) S := by
  induction Z using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons p Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ContinuousOn.add ?_ (ih fun x hx => hZ x (Multiset.mem_cons_of_mem hx))
    exact continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs =>
        sub_ne_zero.2 (fun h => hZ _ (Multiset.mem_cons_self _ Z) (h ▸ hs)))

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The rectangle residue theorem with coefficients.** For `h`, `φ` holomorphic on the
    rectangle and a multiset `Z` of `(point, coefficient)` pairs whose points are off
    the border, the integral of `(Σ c/(s-ρ) + φ) h` is `2πi` times the weighted sum of
    `h` at the interior points. Extends `rectangleIntegral_multiset_sum_inv_sub_add_mul`
    to complex coefficients (needed for `-ζ'/ζ`, whose residues are `-m_ρ` at the zeros
    and `+1` at `s = 1`). -/
theorem rectangleIntegral_multiset_sum_smul_inv_sub_add_mul {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) {φ h : ℂ → ℂ} (hφ : HolomorphicOn φ (Complex.Rectangle z w))
    (hh : HolomorphicOn h (Complex.Rectangle z w)) (Z : Multiset ℂ) (c : ℂ → ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∉ RectangleBorder z w) :
    RectangleIntegral (fun s => ((Z.map fun ρ => c ρ * (s - ρ)⁻¹).sum + φ s) * h s) z w =
      2 * Real.pi * Complex.I *
        ((Z.filter (· ∈ Complex.Rectangle z w)).map (fun ρ => c ρ * h ρ)).sum := by
  classical
  have hsub := rectangleBorder_subset_rectangle z w
  induction Z using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, zero_add, Multiset.filter_zero, mul_zero]
    exact HolomorphicOn.vanishesOnRectangle (U := Complex.Rectangle z w) (hφ.mul hh) subset_rfl
  | cons ρ Z ih =>
    have hZ' : ∀ x ∈ Z, x ∉ RectangleBorder z w := fun x hx =>
      hZ x (Multiset.mem_cons_of_mem hx)
    have hρ : ρ ∉ RectangleBorder z w := hZ ρ (Multiset.mem_cons_self ρ Z)
    have hfun : (fun s => (((ρ ::ₘ Z).map fun ρ => c ρ * (s - ρ)⁻¹).sum + φ s) * h s) =
        (fun s => c ρ * (s - ρ)⁻¹ * h s) +
          fun s => ((Z.map fun ρ => c ρ * (s - ρ)⁻¹).sum + φ s) * h s := by
      funext s
      simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
      ring
    have hint₁ : RectangleBorderIntegrable (fun s => c ρ * (s - ρ)⁻¹ * h s) z w := by
      refine ContinuousOn.rectangleBorder_integrable ((continuousOn_const.mul ?_).mul
        (hh.continuousOn.mono hsub))
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun s hs =>
        sub_ne_zero.2 fun h => hρ (h ▸ hs)
    have hint₂ : RectangleBorderIntegrable
        (fun s => ((Z.map fun ρ => c ρ * (s - ρ)⁻¹).sum + φ s) * h s) z w :=
      ContinuousOn.rectangleBorder_integrable
        (((continuousOn_multiset_sum_smul_inv_sub Z c hZ').add
          (hφ.continuousOn.mono hsub)).mul (hh.continuousOn.mono hsub))
    rw [hfun, RectangleBorderIntegrable.add hint₁ hint₂, ih hZ']
    have hsingle : RectangleIntegral (fun s => c ρ * (s - ρ)⁻¹ * h s) z w =
        if ρ ∈ Complex.Rectangle z w then 2 * Real.pi * Complex.I * (c ρ * h ρ) else 0 := by
      rw [show (fun s => c ρ * (s - ρ)⁻¹ * h s) =
          fun s => c ρ * ((s - ρ)⁻¹ * h s) by funext s; ring]
      rw [rectangleIntegral_const_mul, FortyTwoI.Perron.rectangleIntegral_inv_sub_mul hre him hh hρ]
      split_ifs <;> ring
    rw [hsingle]
    split_ifs with hmem
    · rw [Multiset.filter_cons_of_pos _ hmem, Multiset.map_cons, Multiset.sum_cons]
      ring
    · rw [Multiset.filter_cons_of_neg _ hmem, zero_add]

set_option maxHeartbeats 1000000 in
/-- **The log-derivative of `ξ` against `Λ`.** For `s` not `0`, `1`, and not a zero
    of `Λ`, `ξ'/ξ = 1/s + 1/(s-1) + Λ'/Λ`. This is the first link of the Hadamard
    route: `ξ = 1/2·s(s-1)·Λ`, and `Λ`'s zeros are the nontrivial ones. -/
theorem logDeriv_riemannXi_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hΛ : completedRiemannZeta s ≠ 0) :
    logDeriv riemannXi s =
      1/s + 1/(s-1) + logDeriv completedRiemannZeta s := by
  have hne : riemannXi =ᶠ[𝓝 s] fun z =>
      (1/2 : ℂ) * (z * (z - 1) * completedRiemannZeta z) := by
    filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1] with z hz0 hz1
    rw [riemannXi_eq hz0 hz1]
    ring
  have hdiff : DifferentiableAt ℂ completedRiemannZeta s := by
    have heq : completedRiemannZeta =ᶠ[𝓝 s]
        fun z => completedRiemannZeta₀ z - 1/z - 1/(1 - z) := by
      filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1] with z hz0 hz1
      rw [completedRiemannZeta_eq]
    refine heq.differentiableAt_iff.mpr ?_
    have h1 : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    exact ((differentiable_completedZeta₀ s).sub ((differentiableAt_const (1:ℂ)).div differentiableAt_id hs0)).sub
      ((differentiableAt_const (1:ℂ)).div (differentiableAt_const 1 |>.sub differentiableAt_id) h1)
  rw [(logDeriv_congr_nhds hne).eq_of_nhds]
  rw [logDeriv_const_mul (f := fun z : ℂ => z * (z - 1) * completedRiemannZeta z) (a := (1/2:ℂ)) (x := s) (by norm_num)]
  rw [show (fun z : ℂ => z * (z - 1) * completedRiemannZeta z) =
      (fun z : ℂ => z * (z - 1)) * completedRiemannZeta from rfl]
  rw [logDeriv_mul]
  · rw [show (fun z : ℂ => z * (z - 1)) = id * (fun z : ℂ => z - 1) from rfl]
    rw [logDeriv_mul]
    · rw [logDeriv_id]
      have hsub : logDeriv (fun z : ℂ => z - 1) s = 1/(s-1) := by
        rw [logDeriv_apply]
        rw [show deriv (fun z : ℂ => z - 1) s = 1 by simp]
      rw [hsub]
    · simpa using hs0
    · simpa using sub_ne_zero.mpr hs1
    · fun_prop
    · fun_prop
  · have : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    simpa using this
  · exact hΛ
  · fun_prop
  · exact hdiff

set_option maxHeartbeats 1000000 in
/-- **The log-derivative of `Λ` splits.** For `re s > 0`, `s ≠ 1` and `ζ s ≠ 0`,
    `Λ'/Λ = Γℝ'/Γℝ + ζ'/ζ`. (`Λ = Γℝ·ζ` wherever `Γℝ ≠ 0`.) -/
theorem logDeriv_completedRiemannZeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have heq : completedRiemannZeta =ᶠ[𝓝 s] fun z => Gammaℝ z * riemannZeta z := by
    have hopen : IsOpen {z : ℂ | (0:ℝ) < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [isOpen_ne.mem_nhds hs0, hopen.mem_nhds hs] with z hz0 hz
    have h := riemannZeta_def_of_ne_zero hz0
    rw [h]
    have hΓ : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hz
    field_simp
  rw [(logDeriv_congr_nhds heq).eq_of_nhds]
  have hdiffΓ : DifferentiableAt ℂ Gammaℝ s := by
    rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from
      funext Gammaℝ_def]
    refine DifferentiableAt.mul ?_ ?_
    · exact DifferentiableAt.cpow (differentiableAt_const _) (by fun_prop)
        (Or.inl (by simpa using Real.pi_pos))
    · refine DifferentiableAt.comp s (differentiableAt_Gamma (s / 2) (fun m hm => ?_))
        (differentiableAt_id.div_const 2)
      have hre := congrArg Complex.re hm
      simp at hre
      have hm0 : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
  rw [show (fun z : ℂ => Gammaℝ z * riemannZeta z) = Gammaℝ * riemannZeta from rfl]
  rw [logDeriv_mul s hΓ hζ hdiffΓ (differentiableAt_riemannZeta (by
    rintro rfl
    exact hs1 rfl))]

set_option maxHeartbeats 1000000 in
/-- **The zero-series form of `ζ'/ζ`.** Off the zeros and the poles, and in the right
    half of the plane,

    `ζ'/ζ(z) = P'(z) + Σ'_ρ (1/(z-ρ) + 1/ρ) - 1/z - 1/(z-1) - Γℝ'/Γℝ(z)`

    with `P` the Hadamard polynomial of `ξ` (`degree ≤ 1`). This is the analytic
    remainder of the Perron integrand made explicit: all the poles on the right are
    the zeros `ρ`, and the rest is analytic. -/
theorem exists_logDeriv_riemannZeta_eq_polynomial_add_tsum {z : ℂ} (hz : 0 < z.re)
    (hz1 : z ≠ 1) (hΛ : completedRiemannZeta z ≠ 0)
    (hzz : ∀ p : Complex.Hadamard.divisorZeroIndex₀ riemannXi Set.univ,
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧
      logDeriv riemannZeta z = Polynomial.eval z P.derivative +
        (∑' p : Complex.Hadamard.divisorZeroIndex₀ riemannXi Set.univ,
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p))
        - 1/z - 1/(z-1) - logDeriv Gammaℝ z := by
  have hxi : Complex.riemannXi = riemannXi := by
    funext u
    rw [show Complex.riemannXi u = (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 from rfl]
    rw [show riemannXi u = 1/2 + 1/2 * u * (u - 1) * completedRiemannZeta₀ u from rfl]
    ring
  rw [← hxi] at hzz
  obtain ⟨P, hPdeg, hP⟩ := exists_riemannXi_logDeriv_eq_polynomial_derivative_add_tsum (z := z) hzz
  rw [hxi] at hP
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hζ : riemannZeta z ≠ 0 := by
    have h := riemannZeta_def_of_ne_zero hz0
    rw [h]
    exact div_ne_zero hΛ (Gammaℝ_ne_zero_of_re_pos hz)
  have hxi := logDeriv_riemannXi_eq hz0 hz1 hΛ
  have hLam := logDeriv_completedRiemannZeta_eq hz hz1 hζ
  rw [hP, hLam] at hxi
  refine ⟨P, hPdeg, ?_⟩
  rw [hxi]
  ring

set_option maxHeartbeats 1000000 in
/-- **The Perron remainder is analytic off the exceptional set.** For `s` not a zero
    in `S`, not `0` or `1`, and not a zero of `ζ`, the function

    `φ(u) = -ζ'/ζ(u)/u - Σ_{ρ∈S} c ρ/(u-ρ) - 1/(u-1) - (-ζ'/ζ(0))/u`

    is analytic at `s`. This is the easy half of the patching: the hard half is the
    extension to the finitely many exceptional points, where the terms cancel. -/
theorem analyticAt_perronRemainder_of_ne {S : Finset ℂ} {c : ℂ → ℂ} {s : ℂ}
    (hsS : s ∉ S) (hs1 : s ≠ 1) (hs0 : s ≠ 0) (hζ : riemannZeta s ≠ 0) :
    AnalyticAt ℂ (fun u => -logDeriv riemannZeta u / u - ∑ ρ ∈ S, c ρ / (u - ρ)
      - (u - 1)⁻¹ - (-logDeriv riemannZeta 0) / u) s := by
  have hana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have hld : AnalyticAt ℂ (fun u => logDeriv riemannZeta u) s := by
    have h := hana.deriv.div hana hζ
    change AnalyticAt ℂ (deriv riemannZeta / riemannZeta) s
    exact h
  refine AnalyticAt.sub (AnalyticAt.sub (AnalyticAt.sub ?_ ?_) ?_) ?_
  · exact hld.neg.div analyticAt_id (by simpa using hs0)
  · have h := Finset.analyticAt_sum (𝕜 := ℂ) (N := S)
      (f := fun ρ : ℂ => fun u : ℂ => c ρ / (u - ρ))
      (fun ρ hρ => analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (show s - ρ ≠ 0 by
          rw [sub_ne_zero]
          intro h
          rw [← h] at hρ
          exact hsS hρ))
    exact h.congr (Filter.EventuallyEq.of_eq (by funext u; rw [Finset.sum_apply]))
  · exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs1)
  · exact analyticAt_const.div analyticAt_id (by simpa using hs0)

/-- The mirror `s ↦ 1 - s` acts on the `n`-th derivative by `(-1)^n`: for a
    differentiable `f`,
    `(f ∘ mirror)⁽ⁿ⁾ = (-1)ⁿ · (f⁽ⁿ⁾ ∘ mirror)`.
    Odd derivatives flip sign under the mirror, even ones are mirror-invariant -
    which is why the de Bruijn-Newman heat flow `exp (t ∂²)`, a sum over even
    derivatives, preserves the mirror. -/
theorem iteratedDeriv_tumble : ∀ (n : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
    iteratedDeriv n (fun s => f (1 - s)) =
      fun s => (-1)^n * iteratedDeriv n f (1 - s)
  | 0, f, hf => by simp
  | n + 1, f, hf => by
    have hg : Differentiable ℂ (iteratedDeriv n f) := by
      induction n with
      | zero => simpa using hf
      | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
    have hstep : deriv (fun s => iteratedDeriv n f (1 - s)) =
        fun s => -(iteratedDeriv (n+1) f (1 - s)) := by
      funext s
      rw [show (fun s : ℂ => iteratedDeriv n f (1 - s)) =
        (iteratedDeriv n f) ∘ (fun s : ℂ => 1 - s) from rfl]
      rw [deriv_comp s (hg.differentiableAt) (by fun_prop)]
      have hT : deriv (fun s : ℂ => 1 - s) s = -1 := by simp
      rw [hT, ← iteratedDeriv_succ]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_tumble n f hf]
    rw [show deriv (fun s => (-1)^n * iteratedDeriv n f (1 - s)) =
        fun s => (-1)^n * deriv (fun s => iteratedDeriv n f (1 - s)) s from by
      funext s
      exact deriv_const_mul_field _]
    rw [hstep]
    funext s
    rw [pow_succ]
    ring

/-- A mirror-symmetric function has mirror-symmetric even derivatives. So any
    even-order differential operator - in particular the de Bruijn-Newman heat
    flow `exp (t ∂²)` - preserves the mirror symmetry of `ξ`. -/
theorem iteratedDeriv_even_mirror {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmirror : ∀ s, f (1 - s) = f s) (k : ℕ) (s : ℂ) :
    iteratedDeriv (2 * k) f (1 - s) = iteratedDeriv (2 * k) f s := by
  have h := iteratedDeriv_tumble (2 * k) f hf
  have hfun : (fun s => f (1 - s)) = f := funext hmirror
  have h1 : ((-1 : ℂ))^(2*k) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hfun, h1] at h
  simp only [one_mul] at h
  rw [← congrFun h s]

/-- Shared zeros of the heat flow: an even-order derivative of a mirror-symmetric
    function has a mirror-invariant zero set - `s` is a zero exactly when `1 - s`
    is. The flow moves the zeros; what it preserves is this symmetry of the set. -/
theorem zero_set_mirror_invariant_of_even_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : ∀ s, f (1 - s) = f s) (k : ℕ) (s : ℂ) :
    iteratedDeriv (2 * k) f s = 0 ↔ iteratedDeriv (2 * k) f (1 - s) = 0 := by
  rw [iteratedDeriv_even_mirror hf hm k s]

/-- A mirror-symmetric function has mirror-antisymmetric odd derivatives. The
    parity of the derivative order is the arrow: an even-order operator is a
    symmetry of the mirror, an odd-order one is not - which is why the heat
    operator, first order in time and second in space, has an arrow in `t` but
    none in `s`. -/
theorem iteratedDeriv_odd_mirror {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmirror : ∀ s, f (1 - s) = f s) (k : ℕ) (s : ℂ) :
    iteratedDeriv (2 * k + 1) f (1 - s) = - iteratedDeriv (2 * k + 1) f s := by
  have h := iteratedDeriv_tumble (2 * k + 1) f hf
  have hfun : (fun s => f (1 - s)) = f := funext hmirror
  have h1 : ((-1 : ℂ))^(2*k+1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hfun, h1] at h
  simp only [neg_one_mul] at h
  have hfin := congrFun h s
  rw [hfin, neg_neg]

/-- **The mirror is blind to the arrow of time.** The heat flow `exp (t ∂²)` is a sum of
    even-order operators, each mirror-symmetric in both time directions
    (`iteratedDeriv_even_mirror`), while the dissipative semigroup is one-way
    (`exp (-t) ≠ exp t`, the thermal arrow; the NS reading is
    `FortyTwoI.Lab.TimeArrow.dissipation_breaks_time_reversal` in the lab).
    So the 42i mirror is a symmetry of the flow, not the direction of it - the
    same blindness `no_invariant_separates_half` records for the side of the line. -/
theorem heat_flow_mirror_blind_to_arrow :
    (∀ (k : ℕ) (f : ℂ → ℂ), Differentiable ℂ f → (∀ s, f (1 - s) = f s) → ∀ s,
      iteratedDeriv (2 * k) f (1 - s) = iteratedDeriv (2 * k) f s) ∧
    ¬ (∀ t : ℝ, Real.exp (-t) = Real.exp t) := by
  refine ⟨fun k f hf hm s => iteratedDeriv_even_mirror hf hm k s, fun h => ?_⟩
  have h1 := h 1
  have h2 : (-1 : ℝ) = 1 := Real.exp_injective h1
  norm_num at h2

/-- The FortyTwoI.ConjugateWaveClosure.tumble is the half-turn about the null point: `FortyTwoI.ConjugateWaveClosure.tumble s = 1/2 - (s - 1/2)`.
    It is a Möbius map of order `2` with fixed points `1/2` and `∞`, so it lies in
    the circle of Möbius maps `s ↦ 1/2 + (s - 1/2) z` with `‖z‖ = 1`. -/
theorem tumble_eq_half_sub (s : ℂ) : FortyTwoI.ConjugateWaveClosure.tumble s = 1/2 - (s - 1/2) := by
  unfold FortyTwoI.ConjugateWaveClosure.tumble
  ring

/-- Every map of the circle `s ↦ 1/2 + (s - 1/2) z`, `‖z‖ = 1`, preserves the
    distance to the null point. The `V₄` orbit is four points of this continuous
    orbit (the ring), at `z = ±1, ±(conj)`. -/
theorem norm_half_add_mul_sub {z : ℂ} (hz : ‖z‖ = 1) (s : ℂ) :
    ‖1/2 + (s - 1/2) * z - 1/2‖ = ‖s - 1/2‖ := by
  rw [show (1/2 : ℂ) + (s - 1/2) * z - 1/2 = (s - 1/2) * z by ring, norm_mul, hz, mul_one]

/-- The address determines the radius: the ring radius is
    `√(Wobble² + im²)`. So the continuous quotient (radius only) is coarser than
    the `V₄` quotient (address). -/
theorem sq_norm_sub_half_eq_wobble_sq_add_im_sq (s : ℂ) :
    ‖s - 1/2‖ ^ 2 = FortyTwoI.Plane.Wobble s ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 : (s - 1/2).re = s.re - 1/2 := by simp
  have h2 : (s - 1/2).im = s.im := by simp
  rw [h1, h2]
  show (s.re - 1/2) * (s.re - 1/2) + s.im * s.im = |s.re - 1/2| ^ 2 + s.im ^ 2
  rw [sq_abs]
  ring

section
open scoped ComplexConjugate

/-- Conjugation of a complex power at a natural base. -/
theorem conj_natCast_cpow {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (starRingEnd ℂ) ((n : ℂ) ^ s) = (n : ℂ) ^ ((starRingEnd ℂ) s) := by
  have h := Complex.conj_cpow (n : ℂ) s (by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; norm_num,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  have h2 : (starRingEnd ℂ) ((n : ℂ) ^ s) =
      (starRingEnd ℂ) ((starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ) s)) := by
    rw [h]
  simpa only [starRingEnd_apply, star_star] using h2

/-- The L-series commutes with conjugation: `L (conj ∘ f) (conj s) = conj (L f s)`. -/
theorem LSeries_conj (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => (starRingEnd ℂ) (f n)) ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (LSeries f s) := by
  rw [LSeries, LSeries]
  have h : ∀ n : ℕ, LSeries.term (fun n => (starRingEnd ℂ) (f n)) ((starRingEnd ℂ) s) n =
      (starRingEnd ℂ) (LSeries.term f s n) := by
    intro n
    rw [LSeries.term_def, LSeries.term_def]
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · simp only [hn, ite_false]
      rw [map_div₀, conj_natCast_cpow hn]
  rw [tsum_congr h, Complex.conj_tsum]

end

section
open scoped ComplexConjugate

/-- For a Dirichlet character with values in `ℂ`, the inverse is the conjugate:
    `χ⁻¹ n = conj (χ n)`. The character value is `0` off the coprime integers and
    a root of unity on them (Euler's theorem), where inverse and conjugate agree. -/
theorem DirichletCharacter.inv_apply_eq_conj {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (χ⁻¹ : DirichletCharacter ℂ N) n = (starRingEnd ℂ) (χ n) := by
  have hinv : (χ⁻¹ : DirichletCharacter ℂ N) n = (χ n)⁻¹ := MulChar.inv_apply_eq_inv' χ (n : ZMod N)
  rw [hinv]
  rcases eq_or_ne (χ (n : ZMod N)) 0 with h0 | h0
  · rw [h0]
    simp
  · have hunit : IsUnit ((n : ZMod N)) := by
      by_contra h
      exact h0 (MulChar.map_nonunit χ h)
    have hcop : Nat.Coprime n N := (ZMod.isUnit_iff_coprime n N).mp hunit
    have h2 : ((n ^ N.totient : ℕ) : ZMod N) = 1 := by
      have h3 : ((n ^ N.totient : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) :=
        (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.ModEq.pow_totient hcop)
      simpa using h3
    have hpow : (χ (n : ZMod N)) ^ N.totient = 1 := by
      have hmap : χ ((n : ZMod N) ^ N.totient) = (χ (n : ZMod N)) ^ N.totient :=
        map_pow χ (n : ZMod N) N.totient
      rw [← hmap, ← Nat.cast_pow, h2, map_one]
    have hphi : N.totient ≠ 0 := by
      have := Nat.totient_pos.mpr (NeZero.pos N)
      omega
    have hnorm : ‖χ (n : ZMod N)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hphi
    exact Complex.inv_eq_conj hnorm

end

section
open scoped ComplexConjugate
open _root_.DirichletCharacter

set_option maxHeartbeats 1000000 in
/-- **Conjugation of a Dirichlet L-function.** For a nontrivial character and
    `s ≠ 1`, `L(χ⁻¹, s̄) = conj (L(χ, s))`. Both sides agree with the L-series
    for `re s > 1` and are analytic off `1`, so the identity theorem extends the
    agreement everywhere. -/
theorem LFunction_conj {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∀ s : ℂ, s ≠ 1 → LFunction χ⁻¹ ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (LFunction χ s) := by
  have hχ' : (χ⁻¹ : DirichletCharacter ℂ N) ≠ 1 := by
    intro h
    apply hχ
    have := congrArg (·⁻¹) h
    simpa using this
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1:ℂ)).isPreconnected
  have hf : AnalyticOnNhd ℂ
      ((starRingEnd ℂ) ∘ (LFunction χ⁻¹) ∘ (starRingEnd ℂ)) ({1}ᶜ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro u _
    have h := ((differentiable_LFunction hχ').differentiableAt
      (x := (starRingEnd ℂ) u)).conj_conj
    have h' : DifferentiableAt ℂ ((starRingEnd ℂ) ∘ (LFunction χ⁻¹) ∘ (starRingEnd ℂ)) u := by
      simpa only [Complex.conj_conj] using h
    exact h'.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun u => LFunction χ u) ({1}ᶜ) := fun u _ =>
    (differentiable_LFunction hχ).analyticAt u
  have hevent : ((starRingEnd ℂ) ∘ (LFunction χ⁻¹) ∘ (starRingEnd ℂ))
      =ᶠ[𝓝 (2:ℂ)] (fun u => LFunction χ u) := by
    have hopen : IsOpen {u : ℂ | (1:ℝ) < u.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)] with u hu
    have hcu : (1:ℝ) < ((starRingEnd ℂ) u).re := by simpa using hu
    rw [Function.comp_apply, Function.comp_apply,
      LFunction_eq_LSeries χ⁻¹ hcu, LFunction_eq_LSeries χ hu]
    have hfun : (fun n : ℕ => χ⁻¹ ((n : ZMod N))) =
        fun n : ℕ => (starRingEnd ℂ) (χ ((n : ZMod N))) :=
      funext (fun n => DirichletCharacter.inv_apply_eq_conj χ n)
    rw [hfun, LSeries_conj]
    simp
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hU
    (z₀ := (2:ℂ)) (by norm_num) hevent
  intro s hs
  have h1 : (starRingEnd ℂ) (LFunction χ⁻¹ ((starRingEnd ℂ) s)) = LFunction χ s := by
    have := heq (by simpa using hs)
    simpa only [Function.comp_apply] using this
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa using h2

end

section
open scoped ComplexConjugate
open _root_.DirichletCharacter

/-- Nontrivial zeros of `L(·, χ)` reflect under conjugation to those of `χ⁻¹`. -/
theorem nonTrivialLZero_conj {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hs : NonTrivialLZero χ s) : NonTrivialLZero χ⁻¹ ((starRingEnd ℂ) s) := by
  obtain ⟨h0, h1, hL⟩ := hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    norm_num at h1
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [LFunction_conj hχ s hs1, hL, map_zero]

/-- The character-pair predicate is closed under conjugation as well as the
    mirror, so `{χ, χ⁻¹}` carries the full `V₄` orbit. -/
theorem lZeroPair_conj {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s) :
    NonTrivialLZero χ ((starRingEnd ℂ) s) ∨ NonTrivialLZero χ⁻¹ ((starRingEnd ℂ) s) := by
  have hχ' : (χ⁻¹ : DirichletCharacter ℂ N) ≠ 1 := by
    intro h
    apply hχ
    have := congrArg (·⁻¹) h
    simpa using this
  rcases hs with h | h
  · exact Or.inr (nonTrivialLZero_conj hχ h)
  · have := nonTrivialLZero_conj hχ' h
    rw [inv_inv] at this
    exact Or.inl this

end

section
open scoped ComplexConjugate
open _root_.DirichletCharacter

/-- **The character pair carries the full `V₄` orbit for every primitive
    character.** Conjugation and the mirror both preserve the pair predicate; the
    principal character is the `ζ` case at level `1` (where `L = ζ`), and a
    primitive character of level `> 1` is nontrivial. -/
theorem lZeroPair_conj_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : NonTrivialLZero χ s ∨ NonTrivialLZero χ⁻¹ s) :
    NonTrivialLZero χ ((starRingEnd ℂ) s) ∨ NonTrivialLZero χ⁻¹ ((starRingEnd ℂ) s) := by
  by_cases hN : N = 1
  · subst hN
    have hχ1 : χ = 1 := level_one χ
    have hs' : NonTrivialLZero χ s := by
      rcases hs with h | h
      · exact h
      · rw [hχ1] at h
        simp only [inv_one] at h
        rwa [hχ1]
    obtain ⟨h0, h1, hz⟩ := hs'
    have hz' : riemannZeta s = 0 := by
      rwa [LFunction_modOne_eq] at hz
    refine Or.inl ⟨?_, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · rw [LFunction_modOne_eq, riemannZeta_conj, hz', map_zero]
  · have hχ1 : χ ≠ 1 := by
      intro h
      have hc : χ.conductor = 1 := eq_one_iff_conductor_eq_one.mp h
      rw [isPrimitive_def] at hχ
      rw [hχ] at hc
      exact hN hc
    exact lZeroPair_conj hχ1 hs

end

section
open scoped ComplexConjugate

/-- The multiplicative Klein orbit of `z`: generated by inversion and conjugation
    (which commute). Its fixed points are `±1`, the multiplicative null points. -/
def MulOrbit (z w : ℂ) : Prop :=
  w = z ∨ w = z⁻¹ ∨ w = (starRingEnd ℂ) z ∨ w = ((starRingEnd ℂ) z)⁻¹

/-- The multiplicative address: `(|log ‖z‖|, cos (arg z))`. Inversion flips the
    logarithm's sign and keeps the angle; conjugation keeps both-modulo-sign of
    the angle. Two nonzero points of one orbit share the address. -/
noncomputable def mulAddress (z : ℂ) : ℝ × ℝ := (|Real.log ‖z‖|, z.re / ‖z‖)

theorem mulAddress_inv {z : ℂ} (hz : z ≠ 0) : mulAddress z⁻¹ = mulAddress z := by
  have h0 : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  simp only [mulAddress, norm_inv, Real.log_inv, abs_neg]
  congr 1
  rw [Complex.inv_re, inv_eq_one_div]
  have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.normSq_apply, ← hsq]
  field_simp

theorem mulAddress_conj (z : ℂ) : mulAddress ((starRingEnd ℂ) z) = mulAddress z := by
  simp only [mulAddress, Complex.norm_conj, Complex.conj_re]

/-- The multiplicative address is constant on a multiplicative orbit. -/
theorem mulAddress_of_mulOrbit {z w : ℂ} (hz : z ≠ 0) (h : MulOrbit z w) :
    mulAddress w = mulAddress z := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact mulAddress_inv hz
  · exact mulAddress_conj z
  · rw [mulAddress_inv (by simpa using hz), mulAddress_conj]

/-- The multiplicative null points are the fixed points of inversion: `±1`. -/
theorem mulOrbit_inv_fixed_iff {z : ℂ} (hz : z ≠ 0) : z⁻¹ = z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have h1 : z * z = 1 := by
      nth_rewrite 2 [← h]
      exact mul_inv_cancel₀ hz
    have h2 : (z - 1) * (z + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (by linear_combination h')
  · rintro (rfl | rfl) <;> simp

end

section
open scoped ComplexConjugate

/-- The multiplicative orbit is exactly the level set of the multiplicative
    address: `MulOrbit z w ↔ mulAddress w = mulAddress z` for nonzero `z`, `w`.
    The two coordinates are `|log ‖z‖|` (which leaves `‖z‖` and `‖z‖⁻¹`) and
    `cos (arg z)` (which leaves the angle up to sign), so the orbit is the
    `V₄` fiber, as in the additive frame. -/
theorem mulOrbit_iff_mulAddress_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    MulOrbit z w ↔ mulAddress w = mulAddress z := by
  constructor
  · intro h
    exact mulAddress_of_mulOrbit hz h
  · intro h
    have h0 : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : (0:ℝ) < ‖w‖ := norm_pos_iff.mpr hw
    simp only [mulAddress, Prod.mk.injEq] at h
    obtain ⟨hlog, hcos⟩ := h
    have hmod : ‖w‖ = ‖z‖ ∨ ‖w‖ = ‖z‖⁻¹ := by
      rcases abs_eq_abs.mp hlog with h' | h'
      · left
        have := congrArg Real.exp h'
        rwa [Real.exp_log h1, Real.exp_log h0] at this
      · right
        have h2 : Real.exp (Real.log ‖w‖) = Real.exp (-Real.log ‖z‖) := by rw [h']
        rwa [Real.exp_log h1, Real.exp_neg, Real.exp_log h0] at h2
    have hsq : ∀ q : ℂ, ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      intro q
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rcases hmod with hmod | hmod
    · have hre : w.re = z.re := by
        rw [hmod] at hcos
        exact mul_right_cancel₀ h0.ne' ((div_eq_div_iff h0.ne' h0.ne').mp hcos)
      have him : w.im = z.im ∨ w.im = -z.im := by
        have h2 := hsq w
        have h3 := hsq z
        rw [hmod, hre] at h2
        have : w.im ^ 2 = z.im ^ 2 := by linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases him with him | him
      · exact Or.inl (Complex.ext hre him)
      · exact Or.inr (Or.inr (Or.inl (Complex.ext hre (by rw [him]; simp [Complex.conj_im]))))
    · have hre : w.re = z.re / ‖z‖ ^ 2 := by
        have h' : w.re = ‖w‖ * (z.re / ‖z‖) := by
          rw [← hcos]
          field_simp
        rw [h', hmod]
        field_simp
      have him2 : w.im ^ 2 = (z.im / ‖z‖ ^ 2) ^ 2 := by
        have h2 := hsq w
        have h3 := hsq z
        rw [hmod, hre] at h2
        have hz2 : (0:ℝ) < ‖z‖ ^ 2 := by positivity
        field_simp at h2
        field_simp
        nlinarith [h2, h3]
      have hzn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have hz2 : (0:ℝ) < ‖z‖ ^ 2 := by positivity
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with him | him
      · refine Or.inr (Or.inr (Or.inr ?_))
        apply Complex.ext
        · rw [hre, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
            Complex.normSq_eq_norm_sq]
        · rw [him, Complex.inv_im, Complex.normSq_conj, Complex.conj_im,
            Complex.normSq_eq_norm_sq]
          ring
      · refine Or.inr (Or.inl ?_)
        apply Complex.ext
        · rw [hre, Complex.inv_re, Complex.normSq_eq_norm_sq]
        · rw [him, Complex.inv_im, Complex.normSq_eq_norm_sq]
          ring

end

/-- The 42i orbit space is the quadrant `[0,∞) × [0,∞)` (`orbit_eq_fiber`,
    `exists_wobble_abs_im`), and a quadrant is convex, hence contractible: as a
    shape the orbit space is a point. It carries no manifold information. -/
theorem contractible_orbitSpace :
    ContractibleSpace ↥(Set.range (fun s : ℂ => (FortyTwoI.ConjugateWaveClosure.Wobble s, |s.im|))) := by
  have hrange : Set.range (fun s : ℂ => (FortyTwoI.ConjugateWaveClosure.Wobble s, |s.im|)) =
      Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ) := by
    ext ⟨w, h⟩
    constructor
    · rintro ⟨s, hs⟩
      have hs' : (FortyTwoI.ConjugateWaveClosure.Wobble s, |s.im|) = (w, h) := hs
      rw [← hs', Set.mem_prod]
      simp only [Set.mem_Ici]
      exact ⟨abs_nonneg _, abs_nonneg _⟩
    · rintro ⟨hw, hh⟩
      obtain ⟨s, hs1, hs2⟩ := FortyTwoI.ConjugateWaveClosure.exists_wobble_abs_im hw hh
      refine ⟨s, ?_⟩
      show (FortyTwoI.ConjugateWaveClosure.Wobble s, |s.im|) = (w, h)
      rw [hs1, hs2]
  rw [hrange]
  exact ((convex_Ici (0:ℝ)).prod (convex_Ici (0:ℝ))).contractibleSpace
    ⟨(0, 0), by simp⟩


/-- On the unit circle the multiplicative address is just the cosine:
    `(|log 1|, cos) = (0, cos)`. So a charge measured in the multiplicative frame
    transfers to the additive frame through `cos`. -/
theorem mulAddress_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : mulAddress z = (0, z.re) := by
  simp [mulAddress, hz]

theorem im_sq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z.im ^ 2 = 1 - z.re ^ 2 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  norm_num at h
  linarith

/-- The additive address on the unit circle is determined by the multiplicative
    one: `(Wobble, |im|) = (|cos - 1/2|, √(1 - cos²))`. -/
theorem address_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    (FortyTwoI.ConjugateWaveClosure.Wobble z, |z.im|) =
      (|z.re - 1/2|, Real.sqrt (1 - z.re ^ 2)) := by
  have h := im_sq_of_norm_one hz
  rw [show |z.im| = Real.sqrt (z.im ^ 2) from (Real.sqrt_sq_eq_abs z.im).symm, h]
  rfl

/-- On the unit circle the multiplicative address determines the additive one:
    both are functions of `z.re`, and the multiplicative address already fixes it. -/
theorem additive_address_eq_of_mulAddress_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : mulAddress z = mulAddress w) :
    (FortyTwoI.ConjugateWaveClosure.Wobble z, |z.im|) =
      (FortyTwoI.ConjugateWaveClosure.Wobble w, |w.im|) := by
  rw [mulAddress_of_norm_one hz, mulAddress_of_norm_one hw] at h
  have hre : z.re = w.re := congrArg Prod.snd h
  rw [address_of_norm_one hz, address_of_norm_one hw, hre]

section
open _root_.DirichletCharacter

/-- `GRH` implies `RH`: the ζ frame is the level-1 frame, where the Dirichlet
    L-function is ζ. The hierarchy is an inclusion of quantifiers. -/
theorem rh_of_grh (h : GRH) {s : ℂ} (hs : FortyTwoI.Analytic.NontrivialZero s) :
    s.re = 1/2 := by
  obtain ⟨hζ, hne, h0, h1⟩ := hs
  refine h 1 1 ?_ s ⟨h0, h1, ?_⟩
  · rw [isPrimitive_def, conductor_one]
  · rwa [LFunction_modOne_eq]

end

/-- The alternating eta series has a positive limit for `σ > 0`:
    `0 < η` and `Σ_{i<n} (-1)^i (i+1)^(-σ) → η`. (For `0 < σ ≤ 1` it is only
    conditionally convergent, so this is a sequential limit, not a `tsum`.) -/
theorem exists_pos_alternating_limit {σ : ℝ} (hσ : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (-1)^i * (((i : ℝ) + 1) ^ (-σ))) atTop (𝓝 η) := by
  have hanti : Antitone fun i : ℕ => (((i : ℝ) + 1) ^ (-σ)) := by
    intro m n hmn
    have h1 : (0:ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have h3 : ((m : ℝ) + 1) ^ σ ≤ ((n : ℝ) + 1) ^ σ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hσ.le
    change (((n : ℝ) + 1) ^ (-σ)) ≤ (((m : ℝ) + 1) ^ (-σ))
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le]
    exact (inv_le_inv₀ (by positivity : (0:ℝ) < ((n : ℝ) + 1) ^ σ)
      (by positivity : (0:ℝ) < ((m : ℝ) + 1) ^ σ)).mpr h3
  have hbase : Tendsto (fun i : ℕ => ((i : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp hbase
  have hten : Tendsto (fun i : ℕ => (((i : ℝ) + 1) ^ (-σ))) atTop (𝓝 0) := by
    have h : (fun i : ℕ => (((i : ℝ) + 1) ^ (-σ))) = fun i : ℕ => (((i : ℝ) + 1) ^ σ)⁻¹ := by
      funext i
      rw [Real.rpow_neg (by positivity)]
    rw [h]
    exact hpow.inv_tendsto_atTop
  have hcs := hanti.cauchySeq_alternating_series_of_tendsto_zero hten
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨η, ?_, hη⟩
  have hle := hanti.alternating_series_le_tendsto hη 1
  have hval : ∑ i ∈ Finset.range (2 * 1), (-1)^i * (((i : ℝ) + 1) ^ (-σ)) = 1 - 2 ^ (-σ) := by
    rw [show (2 * 1 : ℕ) = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Real.rpow_neg (by norm_num)]
    norm_num
    ring
  rw [hval] at hle
  have h2 : (2:ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by norm_num) hσ
  have h2p : (0:ℝ) < 2 ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

end StripGrowth

section HadamardRectangle

open Complex.Hadamard

/-- Zeros of `riemannXi` lying in a rectangle are finite (the rectangle is bounded). -/
theorem finite_riemannXi_zeroIndex₀_mem_rectangle (z w : ℂ) :
    Set.Finite {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) |
      divisorZeroIndex₀_val p ∈ Complex.Rectangle z w} := by
  have hcompact : IsCompact (Complex.Rectangle z w) := by
    simpa [Complex.Rectangle] using (isCompact_uIcc.reProdIm isCompact_uIcc)
  have hbounded : Bornology.IsBounded (Complex.Rectangle z w) := hcompact.isBounded
  obtain ⟨B, hBsub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hbounded
  have hB : ∀ x ∈ Complex.Rectangle z w, ‖x‖ ≤ B := by
    intro x hx
    simpa [dist_zero_right] using Metric.mem_closedBall.mp (hBsub hx)
  have hfin : Finite {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) //
      ‖divisorZeroIndex₀_val p‖ ≤ B} :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := riemannXi) (U := Set.univ) B (by simp)
  let f : {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) |
      divisorZeroIndex₀_val p ∈ Complex.Rectangle z w} →
      {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) //
        ‖divisorZeroIndex₀_val p‖ ≤ B} :=
    fun p => ⟨p.1, hB _ p.2⟩
  have hf : Function.Injective f := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    simpa [f] using congrArg Subtype.val h
  exact Finite.of_injective f hf

/-- Weierstrass M-test term bound for the Hadamard zero series:
`‖1/(z-ρ) + 1/ρ‖ ≤ 2*‖z‖/‖ρ‖²` when `2*‖z‖ ≤ ‖ρ‖`. -/
theorem norm_one_div_sub_add_one_div_le (z ρ : ℂ) (hρ : ρ ≠ 0) (hz : 2 * ‖z‖ ≤ ‖ρ‖) :
    ‖1 / (z - ρ) + 1 / ρ‖ ≤ 2 * ‖z‖ / ‖ρ‖ ^ 2 := by
  have hρ0 : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hzne : z - ρ ≠ 0 := by
    intro h
    have : ‖ρ‖ ≤ ‖z‖ := by simpa [sub_eq_zero.mp h] using le_rfl
    linarith
  have hge : ‖ρ‖ / 2 ≤ ‖z - ρ‖ := by
    have h1 : ‖ρ‖ - ‖z‖ ≤ ‖ρ - z‖ := by
      have := norm_sub_norm_le ρ z
      linarith
    have h2 : ‖ρ - z‖ = ‖z - ρ‖ := by rw [← norm_neg (ρ - z)]; simp
    linarith
  have hcalc : 1 / (z - ρ) + 1 / ρ = z / ((z - ρ) * ρ) := by
    field_simp
    ring
  rw [hcalc, norm_div, norm_mul]
  have hpos : 0 < ‖z - ρ‖ * ‖ρ‖ := mul_pos (by linarith) hρ0
  have hρ2 : 0 < ‖ρ‖ ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos hρ2]
  have hge' : ‖ρ‖ ≤ 2 * ‖z - ρ‖ := by linarith
  have hznn : 0 ≤ ‖z‖ := norm_nonneg z
  have hρnn : 0 ≤ ‖ρ‖ := hρ0.le
  calc ‖z‖ * ‖ρ‖ ^ 2 = ‖z‖ * ‖ρ‖ * ‖ρ‖ := by ring
    _ ≤ ‖z‖ * (2 * ‖z - ρ‖) * ‖ρ‖ := by gcongr
    _ = 2 * ‖z‖ * (‖z - ρ‖ * ‖ρ‖) := by ring

/-- Split a summable tsum over `riemannXi` zero indices at a rectangle: finite
    interior sum + tail over the complement. -/
theorem tsum_riemannXi_zeroIndex₀_split_rectangle (z w : ℂ)
    (f : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) → ℂ) (hf : Summable f) :
    let S := (finite_riemannXi_zeroIndex₀_mem_rectangle z w).toFinset
    ∑ p ∈ S, f p + ∑' p : { x : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) // x ∉ S }, f p.1 =
      ∑' p, f p := by
  intro S
  exact hf.sum_add_tsum_compl (s := S)

/-- A radius containing the rectangle `[z,w]`. -/
noncomputable def rectangleRadius (z w : ℂ) : ℝ := 2 * (‖z‖ + ‖w‖) + 1

theorem norm_le_rectangleRadius {z w u : ℂ} (hu : u ∈ Complex.Rectangle z w) :
    ‖u‖ ≤ rectangleRadius z w := by
  have key : ∀ {a b x : ℝ}, x ∈ Set.uIcc a b → |x| ≤ |a| + |b| := by
    intro a b x hx
    have h2 : |x| ≤ max |a| |b| := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]
        exact ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
          by linarith [le_abs_self b, le_max_right |a| |b|]⟩
      · rw [abs_le]
        exact ⟨by linarith [neg_le_abs b, le_max_right |a| |b|],
          by linarith [le_abs_self a, le_max_left |a| |b|]⟩
    have h3 : max |a| |b| ≤ |a| + |b| := by
      apply max_le
      · linarith [abs_nonneg b]
      · linarith [abs_nonneg a]
    linarith
  have hre := key hu.1
  have him := key hu.2
  have hz : |z.re| + |z.im| ≤ 2 * ‖z‖ := by
    linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
  have hw : |w.re| + |w.im| ≤ 2 * ‖w‖ := by
    linarith [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]
  have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
  unfold rectangleRadius
  linarith

/-- The zeros of `ξ` of modulus at most `4R`, as a finset of zero indices. -/
noncomputable def nearZeros (R : ℝ) :
    Finset (divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ)) := by
  classical
  haveI := finite_divisorZeroIndex₀_subtype_norm_le (f := Complex.riemannXi) (U := Set.univ)
    (B := 4 * R) (by simp)
  exact (Set.Finite.image Subtype.val (Set.finite_univ (α := {p : divisorZeroIndex₀ Complex.riemannXi
    (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ 4 * R}))).toFinset

theorem mem_nearZeros {R : ℝ} (p : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ)) :
    p ∈ nearZeros R ↔ ‖divisorZeroIndex₀_val p‖ ≤ 4 * R := by
  classical
  unfold nearZeros
  rw [Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact q.2
  · intro h
    exact ⟨⟨p, h⟩, Set.mem_univ _, rfl⟩

-- stage 2: the far tail is differentiable on the rectangle

theorem rectangleRadius_pos (z w : ℂ) : 0 < rectangleRadius z w := by
  unfold rectangleRadius
  positivity

theorem mem_ball_rectangleRadius_add_one {z w u : ℂ} (hu : u ∈ Complex.Rectangle z w) :
    u ∈ Metric.ball (0 : ℂ) (rectangleRadius z w + 1) := by
  rw [Metric.mem_ball, dist_zero_right]
  have := norm_le_rectangleRadius hu
  have := rectangleRadius_pos z w
  linarith

/-- The Hadamard zero series over the zeros beyond the near set is differentiable on the
    ball containing the rectangle, by the Weierstrass M-test against `Σ 1/‖ρ‖²`. -/
theorem differentiableOn_tsum_riemannXi_far (z w : ℂ) :
    DifferentiableOn ℂ
      (fun u : ℂ => ∑' p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
          x ∉ nearZeros (rectangleRadius z w)},
        (1 / (u - divisorZeroIndex₀_val p.1) + 1 / divisorZeroIndex₀_val p.1))
      (Metric.ball (0 : ℂ) (rectangleRadius z w + 1)) := by
  classical
  set R := rectangleRadius z w with hR
  have hR0 : 0 < R := rectangleRadius_pos z w
  have hR1 : 1 ≤ R := by
    rw [hR]
    unfold rectangleRadius
    have hz := norm_nonneg z
    have hw := norm_nonneg w
    linarith
  have hu : Summable fun p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
      x ∉ nearZeros R} =>
      (2 * (R + 1)) * ((fun x => ‖divisorZeroIndex₀_val x‖⁻¹ ^ (2 : ℕ)) ∘ Subtype.val) p :=
    Summable.mul_left (2 * (R + 1))
      (summable_riemannXi_divisorZeroIndex₀_norm_inv_sq.subtype
        (fun x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) => x ∉ nearZeros R))
  have far_of_mem {p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
      x ∉ nearZeros R}} : 4 * R ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    by_contra hc
    exact p.2 ((mem_nearZeros (R := R) p.1).mpr (le_of_lt (not_le.mp hc)))
  refine Complex.differentiableOn_tsum_of_summable_norm (F := fun (p : {x : divisorZeroIndex₀ Complex.riemannXi
      (Set.univ : Set ℂ) // x ∉ nearZeros R}) (u : ℂ) =>
        1 / (u - divisorZeroIndex₀_val p.1) + 1 / divisorZeroIndex₀_val p.1)
    (u := fun p => (2 * (R + 1)) * ((fun x => ‖divisorZeroIndex₀_val x‖⁻¹ ^ (2 : ℕ)) ∘ Subtype.val) p) hu
    ?_ Metric.isOpen_ball ?_
  · intro p u hu
    set ρ := divisorZeroIndex₀_val p.1 with hρdef
    have hfar : 4 * R ≤ ‖ρ‖ := far_of_mem (p := p)
    have hρ : ρ ≠ 0 := by
      intro h
      rw [h] at hfar
      simp at hfar
      linarith
    have hne : u - ρ ≠ 0 := by
      intro h
      have hρu : ρ = u := (sub_eq_zero.mp h).symm
      rw [hρu] at hfar
      have hu' : ‖u‖ < R + 1 := by
        have hb := Metric.mem_ball.mp hu
        rwa [dist_zero_right] at hb
      linarith
    fun_prop (disch := assumption)
  · intro p u hu
    have hρ0 : (0 : ℝ) < ‖divisorZeroIndex₀_val p.1‖ := by
      have hfar := far_of_mem (p := p)
      have : (0 : ℝ) < R := hR0
      linarith
    have hfar := far_of_mem (p := p)
    have hu' : ‖u‖ < R + 1 := by
      have hb := Metric.mem_ball.mp hu
      rwa [dist_zero_right] at hb
    have h2u : 2 * ‖u‖ ≤ ‖divisorZeroIndex₀_val p.1‖ := by linarith
    have hbound := norm_one_div_sub_add_one_div_le u (divisorZeroIndex₀_val p.1)
      (norm_ne_zero_iff.mp hρ0.ne') h2u
    have hρ02 : 0 < ‖divisorZeroIndex₀_val p.1‖ ^ 2 := by positivity
    have hstep : 2 * ‖u‖ / ‖divisorZeroIndex₀_val p.1‖ ^ 2
        ≤ (2 * (R + 1)) * (‖divisorZeroIndex₀_val p.1‖⁻¹ ^ (2 : ℕ)) := by
      rw [inv_pow, div_eq_mul_inv]
      gcongr
    exact hbound.trans hstep

/-- The Hadamard zero series splits at the near zeros into a finite sum and a tail,
    for `u` off the zero set. -/
theorem tsum_riemannXi_eq_finset_add_far (z w : ℂ) {u : ℂ}
    (hu : ∀ p : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ),
      u ≠ divisorZeroIndex₀_val p) :
    ∑' p : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ),
        (1 / (u - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) =
      ∑ p ∈ nearZeros (rectangleRadius z w),
          (1 / (u - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) +
        ∑' p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
            x ∉ nearZeros (rectangleRadius z w)},
          (1 / (u - divisorZeroIndex₀_val p.1) + 1 / divisorZeroIndex₀_val p.1) := by
  classical
  have key : (∑' p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
        x ∉ nearZeros (rectangleRadius z w)},
      (1 / (u - divisorZeroIndex₀_val p.1) + 1 / divisorZeroIndex₀_val p.1))
      = ∑' x : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
          x ∈ ((nearZeros (rectangleRadius z w) : Finset _) : Set _)ᶜ},
      (1 / (u - divisorZeroIndex₀_val x.1) + 1 / divisorZeroIndex₀_val x.1) := by
    congr 1
  rw [key]
  exact ((summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hu).sum_add_tsum_compl
    (s := nearZeros (rectangleRadius z w))).symm

/-- The tail beyond the near zeros is differentiable on the rectangle. -/
theorem differentiableOn_tsum_riemannXi_far_rectangle (z w : ℂ) :
    DifferentiableOn ℂ
      (fun u : ℂ => ∑' p : {x : divisorZeroIndex₀ Complex.riemannXi (Set.univ : Set ℂ) //
          x ∉ nearZeros (rectangleRadius z w)},
        (1 / (u - divisorZeroIndex₀_val p.1) + 1 / divisorZeroIndex₀_val p.1))
      (Complex.Rectangle z w) := by
  refine (differentiableOn_tsum_riemannXi_far z w).mono ?_
  intro u hu
  exact mem_ball_rectangleRadius_add_one hu

open Classical in
/-- The near zeros outside the rectangle contribute an analytic function there:
    their poles lie outside it. -/
theorem differentiableOn_sum_nearZeros_not_mem_rectangle (z w : ℂ) :
    DifferentiableOn ℂ
      (fun u : ℂ => ∑ p ∈ (nearZeros (rectangleRadius z w)).filter
          (fun p => divisorZeroIndex₀_val p ∉ Complex.Rectangle z w),
        (1 / (u - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p))
      (Complex.Rectangle z w) := by
  refine DifferentiableOn.fun_sum fun p hp u hu => ?_
  rw [Finset.mem_filter] at hp
  have hne : u - divisorZeroIndex₀_val p ≠ 0 := by
    intro h
    exact hp.2 (by rw [← sub_eq_zero.mp h]; exact hu)
  fun_prop (disch := assumption)

/-- The residue theorem's `Z` is the finset of zeros read through `Multiset`: the
    multiset sum is the finset sum with the same coefficients. -/
theorem multiset_map_sum_eq_finset_sum (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)))
    (c : ℂ → ℂ) (s : ℂ) :
    ((S.val.map divisorZeroIndex₀_val).map (fun ρ => c ρ * (s - ρ)⁻¹)).sum =
      ∑ p ∈ S, c (divisorZeroIndex₀_val p) * (s - divisorZeroIndex₀_val p)⁻¹ := by
  rw [Multiset.map_map]
  rfl

/-- Dividing by `s` and adding `1/ρ` leaves a pure principal part: the constant
    `1/ρ` cancels against `1/s`, so the coefficient of `(s - ρ)⁻¹` in the
    integrand `-ζ'/ζ · x^s / s` is `-m_ρ / ρ`. -/
theorem neg_div_add_inv_div (s ρ : ℂ) (hs : s ≠ 0) (hρ : ρ ≠ 0) (hsρ : s ≠ ρ) :
    -((1 / (s - ρ) + 1 / ρ) / s) = -(1 / ρ) / (s - ρ) := by
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  field_simp
  ring

end HadamardRectangle

/-! ## The requirements of `H_bridge`

The typed form read in reverse: every field is a necessary consequence of
`H_bridge`, so refuting one refutes the bridge, and the structure is equivalent
to it (not a weakening). -/

/-- The typed requirements of `H_bridge`, one verifier per facet. -/
structure HBridgeRequirements : Prop where
  /-- Zero wobble at every non-trivial zero. -/
  pos : FortyTwoI.Analytic.H_pos
  /-- The Klein tumble fixes every non-trivial zero. -/
  klein : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s →
    FortyTwoI.ConjugateWaveClosure.kleinTumble s = s
  /-- The normalized wobble vanishes at every non-trivial zero. -/
  normalized : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s →
    FortyTwoI.ConjugateWaveClosure.normalizedWobble
      FortyTwoI.ConjugateWaveClosure.defaultMarginVector s = 0
  /-- The transverse wave is flat at every non-trivial zero. -/
  wave : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → ∀ u : ℝ, 0 < u →
    FortyTwoI.ConjugateWaveClosure.wobbleWave s u = 1
  /-- No zero is left of the line (the one-sided bridge). -/
  no_left : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s →
    0 ≤ FortyTwoI.Analytic.Departure s
  /-- The Li modulus sits on the unit circle at every non-trivial zero. -/
  li_unit : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → ‖1 - 1 / s‖ = 1

theorem hBridgeRequirements_of_h_bridge (h : FortyTwoI.Analytic.H_bridge) :
    HBridgeRequirements where
  pos := FortyTwoI.Analytic.h_pos h
  klein := fun s hs =>
    (FortyTwoI.ConjugateWaveClosure.kleinTumble_fixes_iff s).mpr
      (FortyTwoI.Analytic.h_pos h s hs)
  normalized := fun s hs =>
    (FortyTwoI.ConjugateWaveClosure.zero_normalized_wobble_iff s).mpr
      (FortyTwoI.Analytic.h_pos h s hs)
  wave := fun s hs u hu =>
    (FortyTwoI.ConjugateWaveClosure.wobbleWave_eq_one_iff s hu).mpr
      ((FortyTwoI.ConjugateWaveClosure.zero_normalized_wobble_iff s).mpr
        (FortyTwoI.Analytic.h_pos h s hs))
  no_left := fun s hs => by
    have hd : FortyTwoI.Analytic.Departure s = 0 :=
      (FortyTwoI.Analytic.departure_eq_zero_iff s).mpr (FortyTwoI.Analytic.h_pos h s hs)
    linarith
  li_unit := fun s hs => by
    have hs0 : s ≠ 0 := by
      intro hzero
      have h0 : 0 < s.re := hs.2.2.1
      rw [hzero] at h0
      simp at h0
    exact (norm_one_sub_inv_eq_one_iff hs0).mpr (FortyTwoI.Analytic.h_pos h s hs)

theorem h_bridge_of_requirements (r : HBridgeRequirements) :
    FortyTwoI.Analytic.H_bridge :=
  h_bridge_iff_h_pos.symm.mp r.pos

/-- The requirements are the bridge: each field is a verifier for one facet. -/
theorem h_bridge_iff_requirements :
    FortyTwoI.Analytic.H_bridge ↔ HBridgeRequirements :=
  ⟨hBridgeRequirements_of_h_bridge, h_bridge_of_requirements⟩

/-- Reverse test: a failed requirement disqualifies the bridge (and RH). -/
theorem not_h_bridge_of_not_requirements (h : ¬HBridgeRequirements) :
    ¬FortyTwoI.Analytic.H_bridge :=
  fun hb => h (h_bridge_iff_requirements.mp hb)

/-- A left-charged zero disqualifies the one-sided bridge directly. -/
theorem not_h_bridge_of_left_charged {s : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s)
    (hd : FortyTwoI.Analytic.Departure s < 0) :
    ¬FortyTwoI.Analytic.H_bridge :=
  fun hb => not_le_of_gt hd (hb s hs)

/-- Any charged zero disqualifies the bridge: a right zero has a left twin under
    the functional-equation symmetry. -/
theorem not_h_bridge_of_charged_zero {s : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s)
    (hw : FortyTwoI.Analytic.Departure s ≠ 0) :
    ¬FortyTwoI.Analytic.H_bridge := by
  intro hb
  have h1 : 0 ≤ FortyTwoI.Analytic.Departure s := hb s hs
  have hs' : FortyTwoI.Analytic.NontrivialZero (1 - s) :=
    FortyTwoI.Analytic.h_zero_symmetry s hs
  have h2 : 0 ≤ FortyTwoI.Analytic.Departure (1 - s) := hb _ hs'
  rw [FortyTwoI.Analytic.departure_one_sub] at h2
  exact hw (le_antisymm (by linarith) h1)

/-- Under the bridge, any point off the reference line is disqualified as a
    non-trivial zero. -/
theorem not_nontrivialZero_of_wobble_ne_zero (hb : FortyTwoI.Analytic.H_bridge)
    {s : ℂ} (hw : FortyTwoI.Analytic.Wobble s ≠ 0) :
    ¬FortyTwoI.Analytic.NontrivialZero s :=
  fun hs => hw (FortyTwoI.Analytic.h_pos hb s hs)

/-- On the reference line the strip conditions are automatic: the point is a
    non-trivial zero exactly when ζ vanishes there. Sitting on the line is not
    being a zero. -/
theorem nontrivialZero_on_line_iff (t : ℝ) :
    FortyTwoI.Analytic.NontrivialZero ((1 / 2 : ℂ) + t * Complex.I) ↔
      riemannZeta ((1 / 2 : ℂ) + t * Complex.I) = 0 := by
  unfold FortyTwoI.Analytic.NontrivialZero
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_, ?_, ?_⟩
    · intro h1
      have := congrArg Complex.re h1
      simp at this
    · norm_num
    · norm_num

/-- A citation is an implication; inverting it requires the converse, which is a
    separate citation. There is no general inversion. -/
theorem citation_inversion_requires_converse :
    ¬∀ A B : Prop, (A → B) → (B → A) := by
  intro h
  exact (h False True (fun f => f.elim)) True.intro

/-- Swapping along an involution does not change a universally quantified
    statement: the tumble may be applied to a form freely. -/
theorem forall_iff_forall_comp_of_involutive {α : Type*} (τ : α → α)
    (hτ : Function.Involutive τ) (P : α → Prop) :
    (∀ a, P a) ↔ (∀ a, P (τ a)) := by
  constructor
  · intro h a
    exact h (τ a)
  · intro h a
    have := h (τ a)
    rwa [hτ a] at this

/-- The critical strip is tumble-invariant. -/
theorem strip_tumble (s : ℂ) :
    (0 < (FortyTwoI.ConjugateWaveClosure.tumble s).re ∧
        (FortyTwoI.ConjugateWaveClosure.tumble s).re < 1) ↔
      (0 < s.re ∧ s.re < 1) := by
  rw [FortyTwoI.ConjugateWaveClosure.tumble]
  simp only [Complex.sub_re, Complex.one_re]
  constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- RH's strip form is unchanged by the tumble: the statement swaps, even though
    the signed departure does not. -/
theorem h_pos_iff_h_pos_tumble :
    FortyTwoI.Analytic.H_pos ↔
      ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero
          (FortyTwoI.ConjugateWaveClosure.tumble s) →
        FortyTwoI.Analytic.Wobble (FortyTwoI.ConjugateWaveClosure.tumble s) = 0 :=
  forall_iff_forall_comp_of_involutive _ FortyTwoI.ConjugateWaveClosure.tumble_involutive _

/-! ## Conjugate pairs close the half bridge

`ζ` has real coefficients, so `conj s` is a zero whenever `s` is (with the same
real part, hence the same charge). Composing with the functional equation gives
the Klein twin `1 - conj s`, which has the opposite charge. That is what turns
the one-sided sign into the two-sided target. -/

/-- Conjugate pairs are non-trivial zeros. -/
theorem nontrivialZero_conj {s : ℂ} (hs : FortyTwoI.Analytic.NontrivialZero s) :
    FortyTwoI.Analytic.NontrivialZero (starRingEnd ℂ s) := by
  rcases hs with ⟨hζ, hne, hpos, hlt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [riemannZeta_conj, hζ, map_zero]
  · intro h
    apply hne
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  · simpa using hpos
  · simpa using hlt

/-- **Time symmetry does not detect a paradox.** The conjugate of a nontrivial zero
    is a zero of the opposite height, so the `±t` pairing holds whether or not the
    zero is on the line. The pairing is therefore no evidence for RH - unlike the
    dissipative arrow (`heat_flow_mirror_blind_to_arrow`), which is a genuine
    asymmetry of the flow. -/
theorem time_paired_of_nontrivialZero {s : ℂ} (hs : FortyTwoI.Analytic.NontrivialZero s) :
    FortyTwoI.Analytic.NontrivialZero (starRingEnd ℂ s) ∧ (starRingEnd ℂ s).im = -s.im :=
  ⟨nontrivialZero_conj hs, by simp⟩

/-- The Klein twin `1 - conj s` of a non-trivial zero is a non-trivial zero. -/
theorem nontrivialZero_kleinTumble {s : ℂ} (hs : FortyTwoI.Analytic.NontrivialZero s) :
    FortyTwoI.Analytic.NontrivialZero
      (FortyTwoI.ConjugateWaveClosure.kleinTumble s) := by
  rw [FortyTwoI.ConjugateWaveClosure.kleinTumble_eq]
  exact FortyTwoI.Analytic.h_zero_symmetry _ (nontrivialZero_conj hs)

/-- The zero set is a union of Klein orbits - tree rings: every point of the
    orbit of a zero is a zero. A ring is four points, or two on the reference
    line. -/
theorem nontrivialZero_of_mem_kleinOrbit {s t : ℂ}
    (hs : FortyTwoI.Analytic.NontrivialZero s)
    (h : t ∈ FortyTwoI.ConjugateWaveClosure.kleinOrbit s) :
    FortyTwoI.Analytic.NontrivialZero t := by
  rcases h with rfl | rfl | rfl | rfl
  · exact hs
  · exact FortyTwoI.Analytic.h_zero_symmetry s hs
  · exact nontrivialZero_conj hs
  · exact FortyTwoI.Analytic.h_zero_symmetry _ (nontrivialZero_conj hs)

/-- So the address decides membership exactly: one representative per orbit
    settles the whole orbit. Solving by address reduces the question to a
    single ζ evaluation, and never removes it. -/
theorem nontrivialZero_iff_of_mem_kleinOrbit {s t : ℂ}
    (h : t ∈ FortyTwoI.ConjugateWaveClosure.kleinOrbit s) :
    FortyTwoI.Analytic.NontrivialZero t ↔ FortyTwoI.Analytic.NontrivialZero s := by
  constructor
  · intro ht
    have h' : s ∈ FortyTwoI.ConjugateWaveClosure.kleinOrbit t := by
      rw [FortyTwoI.ConjugateWaveClosure.mem_kleinOrbit_iff]
      rw [FortyTwoI.ConjugateWaveClosure.mem_kleinOrbit_iff] at h
      exact ⟨h.1.symm, h.2.symm⟩
    exact nontrivialZero_of_mem_kleinOrbit ht h'
  · intro hs
    exact nontrivialZero_of_mem_kleinOrbit hs h

/-- The one-sided sign already gives the two-sided target once conjugate pairs
    are zeros: the Klein twin of a left zero is a right zero. -/
theorem h_pos_of_h_pos_sign (h : FortyTwoI.Analytic.H_pos_sign) :
    FortyTwoI.Analytic.H_pos := by
  intro s hs
  have hs' := nontrivialZero_kleinTumble hs
  have h1 : 1 / 2 ≤ s.re := h s hs
  have h2 : 1 / 2 ≤ (FortyTwoI.ConjugateWaveClosure.kleinTumble s).re :=
    h _ hs'
  rw [FortyTwoI.ConjugateWaveClosure.kleinTumble_eq] at h2
  have hre : (1 - starRingEnd ℂ s).re = 1 - s.re := by simp
  rw [hre] at h2
  have hseam : s.re = 1 / 2 := by linarith
  unfold FortyTwoI.Analytic.Wobble
  rw [hseam]
  norm_num

/-- The half-proved bridge is full: one-sided sign is equivalent to the
    two-sided target. -/
theorem h_pos_sign_iff_h_pos :
    FortyTwoI.Analytic.H_pos_sign ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · exact h_pos_of_h_pos_sign
  · intro h s hs
    have hw : FortyTwoI.Analytic.Wobble s = 0 := h s hs
    unfold FortyTwoI.Analytic.Wobble at hw
    linarith [abs_nonneg (s.re - 1 / 2), abs_eq_zero.mp hw]

/-- A prime is never a non-trivial zero: it sits at real part `p > 1`,
    outside the critical strip. -/
theorem prime_not_nontrivialZero {p : ℕ} (hp : p.Prime) :
    ¬ FortyTwoI.Analytic.NontrivialZero (p : ℂ) := by
  rintro ⟨_, _, _, hlt⟩
  simp at hlt
  have := hp.two_le
  omega

end FortyTwoI.WobbleBridge

/-! ## Prime rotations of a CRT wobble shape

A wobble shape assembled from `isEven`, `mod 5`, `mod 11`, … is a function on
the residue ring `ZMod (2 * 5 * 11) = ZMod 110` (by CRT). The prime rotations act
by multiplication on that ring:

- a prime `p` coprime to the modulus is a unit, so `z ↦ p * z` is a permutation
  and every aggregate of the shape is invariant: such a rotation cannot
  interfere with the shape;
- a prime that divides the modulus is not a unit: `z ↦ p * z` collapses residue
  classes, so the shape's own primes are exactly the ones that can interfere.
-/

namespace FortyTwoI.WobbleBridge

/-- The CRT identification of the `isEven × mod 5 × mod 11` shape with `ZMod 110`. -/
noncomputable def crt110 : ZMod 110 ≃+* ZMod 2 × ZMod 5 × ZMod 11 :=
  (ZMod.chineseRemainder (by norm_num : Nat.Coprime 2 55)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _)
      (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 11)))

/-- A prime rotation coprime to the shape's modulus permutes the residue
    classes, so the total of the shape is untouched. -/
theorem prime_rotation_permutes {m p : ℕ} [NeZero m]
    (hp : Nat.Coprime p m) (W : ZMod m → ℝ) :
    ∑ z : ZMod m, W ((p : ZMod m) * z) = ∑ z : ZMod m, W z := by
  have hu : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr hp
  rcases hu with ⟨u, hu⟩
  have h := Equiv.sum_comp (Units.mulLeft u) W
  simpa [hu] using h

/-- Sharpness: a prime dividing the modulus can collapse the shape. The
    indicator of `0` in `ZMod 2` totals `1`, but under rotation by `2` it
    totals `2`. -/
theorem prime_rotation_collapses_of_dvd :
    ∑ z : ZMod 2, (if (2 : ZMod 2) * z = 0 then (1 : ℕ) else 0) ≠
      ∑ z : ZMod 2, (if z = 0 then (1 : ℕ) else 0) := by
  decide

/-- The dichotomy on one modulus: `3` is coprime to `2` and acts as a
    permutation (stationary), while `2` divides `2` and changes the total
    (follows the scale). -/
theorem prime_rotation_dichotomy :
    (∀ W : ZMod 2 → ℝ, ∑ z : ZMod 2, W ((3 : ZMod 2) * z) = ∑ z : ZMod 2, W z) ∧
    (∑ z : ZMod 2, (if (2 : ZMod 2) * z = 0 then (1 : ℕ) else 0) ≠
      ∑ z : ZMod 2, (if z = 0 then (1 : ℕ) else 0)) :=
  ⟨fun W => prime_rotation_permutes (m := 2) (p := 3) (by norm_num) W,
    prime_rotation_collapses_of_dvd⟩

end FortyTwoI.WobbleBridge

/-! ## Equating structure against structure

The same concepts are declared in several modules. Rather than silently
conflating them, each pair is equated explicitly: the three `Wobble`s are
definitionally the same function, the two `PrimeResonanceModel` structures are
equivalent, the two margins have the same capacity, and the two
`riemann_invariance_42i` shapes are equivalent.
-/

namespace FortyTwoI.WobbleBridge

/-- The chain-level wobble is the analytic wobble. -/
theorem wobble_eq_analytic (s : ℂ) :
    FortyTwoI.Wobble s = FortyTwoI.Analytic.Wobble s := rfl

/-- The wave-closure wobble is the analytic wobble. -/
theorem conjugateWobble_eq_analytic (s : ℂ) :
    FortyTwoI.ConjugateWaveClosure.Wobble s = FortyTwoI.Analytic.Wobble s := rfl

/-- The two `PrimeResonanceModel` structures carry the same data. -/
def primeResonanceModelEquiv :
    FortyTwoI.Analytic.PrimeResonanceModel ≃
      FortyTwoI.WobbleWavePipeline.PrimeResonanceModel where
  toFun M := ⟨M.psiError, M.isNontrivialZero⟩
  invFun M := ⟨M.psiError, M.isNontrivialZero⟩
  left_inv M := by cases M; rfl
  right_inv M := by cases M; rfl

/-- Both margin vectors have the same scalar capacity `2 * π * 49 * e`. -/
theorem margin_capacity_eq :
    FortyTwoI.WobbleWavePipeline.marginCapacity
        FortyTwoI.WobbleWavePipeline.defaultMarginVector =
      FortyTwoI.ConjugateWaveClosure.wobbleMargin
        FortyTwoI.ConjugateWaveClosure.defaultMarginVector := by
  rw [FortyTwoI.WobbleWavePipeline.marginCapacity_defaultMarginVector]
  unfold FortyTwoI.ConjugateWaveClosure.wobbleMargin
    FortyTwoI.ConjugateWaveClosure.defaultMarginVector
  rw [show FortyTwoI.WobbleWavePipeline.wobbleMargin =
      2 * Real.pi * 49 * Real.exp 1 from rfl]
  ring

/-- The two normalized wobbles agree at every point. -/
theorem normalizedWobble_eq (s : ℂ) :
    FortyTwoI.WobbleWavePipeline.normalizedWobble
        FortyTwoI.WobbleWavePipeline.defaultMarginVector s =
      FortyTwoI.ConjugateWaveClosure.normalizedWobble
        FortyTwoI.ConjugateWaveClosure.defaultMarginVector s := by
  unfold FortyTwoI.WobbleWavePipeline.normalizedWobble
    FortyTwoI.ConjugateWaveClosure.normalizedWobble
  rw [margin_capacity_eq, conjugateWobble_eq_analytic]

/-- The two `riemann_invariance_42i` shapes are equivalent: zero wobble at
    every point of `zeros` is the same claim as a flat transverse wave there. -/
theorem riemann_invariance_42i_equiv (zeros : ℂ → Prop) :
    FortyTwoI.WobbleWavePipeline.riemann_invariance_42i zeros ↔
      FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i zeros := by
  constructor
  · intro h s hs u hu
    rw [FortyTwoI.ConjugateWaveClosure.wobbleWave_eq_one_iff s hu,
      FortyTwoI.ConjugateWaveClosure.zero_normalized_wobble_iff]
    exact h s hs
  · intro h s hs
    have h1 := h s hs 1 zero_lt_one
    rw [FortyTwoI.ConjugateWaveClosure.wobbleWave_eq_one_iff s zero_lt_one,
      FortyTwoI.ConjugateWaveClosure.zero_normalized_wobble_iff] at h1
    exact h1

/-! ## The 42i coordinate

Adopting `42i` means adopting a coordinate shift so that `42` is the origin.
That is a legitimate convention, formalized below as a bijection - but it is
not a ring equivalence (`1` does not stay `1`), so results transfer back only
along the shift. Wanting `0 > 1` is a second, separate convention: it is the
dual order, which reverses every inequality. Adopting a framework means
adopting its conventions; it does not make them true of the standard order. -/

/-- The 42-shift: `42` becomes the origin. -/
def shift42 (x : ℝ) : ℝ := x - 42

theorem shift42_42 : shift42 42 = 0 := by
  norm_num [shift42]

/-- In the 42i frame the zero is at `42`, and `0` is *not* zero: it lands at `-42`. -/
theorem shift42_zero : shift42 0 = -42 := by
  norm_num [shift42]

theorem shift42_zero_ne : shift42 0 ≠ 0 := by
  rw [shift42_zero]
  norm_num

/-- The real part is read after the imaginary part is factored out: it is
    invariant under imaginary shifts. -/
theorem re_add_imaginary (s : ℂ) (t : ℝ) : (s + t * Complex.I).re = s.re := by
  simp

/-- A purely imaginary value has zero real part, and every zero-real-part value
    is purely imaginary: the kernel of the real projection is the imaginary axis. -/
theorem re_eq_zero_iff (s : ℂ) : s.re = 0 ↔ ∃ t : ℝ, s = t * Complex.I := by
  constructor
  · intro h
    exact ⟨s.im, by apply Complex.ext <;> simp [h]⟩
  · rintro ⟨t, rfl⟩
    simp

/-- When the imaginary part is zero the value *is* its real part. -/
theorem eq_real_iff_im_zero (s : ℂ) : s = (s.re : ℂ) ↔ s.im = 0 := by
  constructor
  · intro h
    have := congrArg Complex.im h
    simpa using this
  · intro h
    apply Complex.ext <;> simp [h]

theorem shift42_bijective : Function.Bijective shift42 := by
  constructor
  · intro a b h
    simp only [shift42] at h
    linarith
  · intro y
    exact ⟨y + 42, by simp [shift42]⟩

/-- The shift is not a ring equivalence: the unit does not stay the unit. -/
theorem shift42_one : shift42 1 = -41 := by
  norm_num [shift42]

/-- The shift preserves every inequality (it is strictly monotone). So no
    coordinate change of this kind can turn `0 < 1` into `0 > 1`. -/
theorem shift42_lt_iff (a b : ℝ) : shift42 a < shift42 b ↔ a < b := by
  unfold shift42
  constructor <;> intro h <;> linarith

/-! ## Frame offsets and the agreed frame

If `NP` were literally `P` shifted by the nonzero offset `42i`, equality would
force `42i = 0`, which is false: the model separates the classes by
construction. That is a property of the model, not a proof that `P ≠ NP`.
What is not a model: with `P ⊆ NP` known, `P = NP` is exactly the statement
that the disagreement region `NP \ P` is empty. -/

/-- A literal offset model `NP = P - 42i` cannot have `P = NP`. This says
    nothing about the actual classes. -/
theorem offset_model_not_equal {P NP : ℂ} (h : NP = P - 42 * Complex.I) : P ≠ NP := by
  intro heq
  rw [heq] at h
  have h0 : (42 : ℂ) * Complex.I = 0 := sub_eq_self.mp h.symm
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h0

/-- The valid half of the logic: if two frames agree, their offset is zero.
    This is `P = NP → offset = 0`, and it holds only because the offset is
    *defined* as the difference - it is not a statement about the analytic
    wobble. -/
theorem offset_eq_zero_of_eq {P NP r : ℂ} (h : NP = P + r) (heq : P = NP) : r = 0 := by
  rw [heq] at h
  have h' : NP + 0 = NP + r := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-- A γ-offset model also separates the classes, since γ ≠ 0 (indeed γ > 1/2).
    Again a property of the model, not a proof about `P` and `NP`. -/
theorem offset_gamma_model_not_equal {P NP : ℂ}
    (h : NP = P + (Real.eulerMascheroniConstant : ℂ)) : P ≠ NP := by
  intro heq
  have h0 := offset_eq_zero_of_eq h heq
  have hγ : (Real.eulerMascheroniConstant : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.eulerMascheroniConstant :=
      lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    exact_mod_cast hpos.ne'
  exact hγ h0

/-- The Γ reading: `Γ(1/2) = √π`, a magnitude value linking gamma to pi. -/
theorem Gamma_half : Real.Gamma (1 / 2) = Real.sqrt Real.pi :=
  Real.Gamma_one_half_eq

/-- Conjugate offsets `±42i` cannot both hold. -/
theorem conjugate_offsets_force_zero {P NP : ℂ}
    (hp : NP = P + 42 * Complex.I) (hm : NP = P - 42 * Complex.I) : False := by
  have h : (42 : ℂ) * Complex.I = -((42 : ℂ) * Complex.I) := by
    rw [hp] at hm
    linear_combination hm
  have h0 : (42 : ℂ) * Complex.I = 0 := by
    linear_combination h / 2
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h0

/-- The agreed frame: given `P ⊆ NP`, equality is exactly emptiness of the
    disagreement region. -/
theorem eq_of_subset_iff_diff_empty {P NP : Set ℂ} (h : P ⊆ NP) :
    P = NP ↔ NP \ P = ∅ := by
  rw [Set.sdiff_eq_empty]
  exact ⟨fun heq => heq.symm.subset, fun hsub => Set.Subset.antisymm h hsub⟩

/-- The NP-complete collapse, as a logical skeleton. `L` is any type of
    languages, `P` and `NP` classes, `NC` a nonempty family of NP-complete
    languages: contained in `NP`, and such that one of them in `P` forces
    `NP ⊆ P` (the Cook-Levin reduction argument plus closure of `P` under
    reductions). Then `P = NP` exactly when some complete language is in `P`.
    The complexity theory itself is not in Mathlib; this is its logic. -/
theorem collapse_iff_complete_in_P {L : Type*} {P NP NC : Set L}
    (hPN : P ⊆ NP) (hNC : NC ⊆ NP) (hne : NC.Nonempty)
    (hcomplete : ∀ l ∈ NC, l ∈ P → NP ⊆ P) :
    (∃ l, l ∈ NC ∧ l ∈ P) ↔ P = NP := by
  constructor
  · rintro ⟨l, hl, hlp⟩
    exact Set.Subset.antisymm hPN (hcomplete l hl hlp)
  · intro heq
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, hl, heq ▸ hNC hl⟩

/-- The intermediate zone: what is in `NP` but neither in `P` nor NP-complete. -/
def NPI {L : Type*} (P NP NC : Set L) : Set L := NP \ (P ∪ NC)

/-- If `P ≠ NP`, no NP-complete language is in `P`: the collapse is exactly
    completeness landing in `P`. -/
theorem disjoint_P_NPC_of_ne {L : Type*} {P NP NC : Set L}
    (hPN : P ⊆ NP) (hNC : NC ⊆ NP) (hne : NC.Nonempty)
    (hcomplete : ∀ l ∈ NC, l ∈ P → NP ⊆ P) (hneq : P ≠ NP) :
    Disjoint P NC := by
  rw [Set.disjoint_left]
  intro l hlp hlnc
  exact hneq ((collapse_iff_complete_in_P hPN hNC hne hcomplete).mp ⟨l, hlnc, hlp⟩)

/-- Three-zone partition of `NP`: assuming `P ≠ NP`, `NP` splits into the
    pairwise disjoint zones `P`, `NPC` and `NPI = NP \ (P ∪ NPC)`. -/
theorem np_three_zone_partition {L : Type*} {P NP NC : Set L}
    (hPN : P ⊆ NP) (hNC : NC ⊆ NP) (hne : NC.Nonempty)
    (hcomplete : ∀ l ∈ NC, l ∈ P → NP ⊆ P) (hneq : P ≠ NP) :
    NP = P ∪ NC ∪ NPI P NP NC ∧ Disjoint P NC ∧
      Disjoint P (NPI P NP NC) ∧ Disjoint NC (NPI P NP NC) := by
  refine ⟨?_, disjoint_P_NPC_of_ne hPN hNC hne hcomplete hneq, ?_, ?_⟩
  · ext l
    constructor
    · intro hl
      by_cases h : l ∈ P ∪ NC
      · exact Or.inl h
      · exact Or.inr ⟨hl, h⟩
    · rintro (h | ⟨hl, _⟩)
      · rcases h with hp | hc
        · exact hPN hp
        · exact hNC hc
      · exact hl
  · rw [Set.disjoint_left]
    intro l hlp hl
    exact hl.2 (Or.inl hlp)
  · rw [Set.disjoint_left]
    intro l hlc hl
    exact hl.2 (Or.inr hlc)

/-! ## Shared seams

The seam of two predicates is where they agree. Equality is the seam covering
everything; with one predicate contained in the other, the seam is the
contained one together with the complement of the container. -/

/-- The seam of two predicates: the set of points where they agree. -/
def seam {α : Type*} (S T : α → Prop) : Set α := {a | S a ↔ T a}

theorem seam_eq_univ_iff {α : Type*} {S T : α → Prop} :
    seam S T = Set.univ ↔ S = T := by
  constructor
  · intro h
    funext a
    exact propext (by
      have := h ▸ Set.mem_univ a
      exact this)
  · rintro rfl
    ext a
    simp [seam]

/-- With `S ⊆ T`, the seam is `S` together with the complement of `T`. -/
theorem seam_of_subset {α : Type*} {S T : α → Prop} (h : ∀ a, S a → T a) :
    seam S T = {a | S a} ∪ {a | ¬ T a} := by
  ext a
  by_cases hs : S a
  · have ht : T a := h a hs
    simp [seam, hs, ht]
  · simp [seam, hs]

/-- Constant factors do not change an asymptotic class: a finite speedup -
    including the speed of light - leaves a Big-O class fixed. This is why `c`
    cannot be a shared frame of `P` and `NP`; their shared frame is the machine
    model and the polynomial-time reduction. -/
theorem bigO_const_mul (p : ℕ → ℝ) (k : ℝ) :
    (fun n => k * p n) =O[Filter.atTop] p :=
  (Asymptotics.isBigO_refl p Filter.atTop).const_mul_left k

/-- Zero is not a positive constant: the zero factor is absorbed one way, but it
    cannot be inverted - `p =O 0` forces `p` to be eventually zero. The zero is a
    one-way map, not a mirror. -/
theorem zero_const_not_invertible {p : ℕ → ℝ}
    (hp : ¬ ∀ᶠ n in Filter.atTop, p n = 0) :
    ¬ (p =O[Filter.atTop] fun n => (0 : ℝ) * p n) := by
  intro h
  apply hp
  have h' : p =ᶠ[Filter.atTop] 0 := by simpa using h
  exact h'

/-- The polynomial scale with arbitrary positive constants. -/
def PolyScale : Set (ℕ → ℝ) :=
  {f | ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ f =O[Filter.atTop] (fun n => C * (n : ℝ) ^ k)}

/-- The value of the constant does not change the scale: `P` and `NP` are
    defined by the union over all constants, so only the degree matters. -/
theorem polyScale_eq :
    PolyScale = {f : ℕ → ℝ | ∃ k : ℕ, f =O[Filter.atTop] (fun n => (n : ℝ) ^ k)} := by
  ext f
  constructor
  · rintro ⟨k, C, _, hf⟩
    exact ⟨k, hf.trans (bigO_const_mul _ C)⟩
  · rintro ⟨k, hf⟩
    exact ⟨k, 1, one_pos, by simpa using hf⟩

/-- The union over degrees absorbs a shift of degree: `⋃_k O(n^k)` is unchanged
    when `k` is replaced by `k + 1`. -/
theorem polyScale_shift :
    {f : ℕ → ℝ | ∃ k : ℕ, f =O[Filter.atTop] (fun n => (n : ℝ) ^ k)} =
      {f : ℕ → ℝ | ∃ k : ℕ, f =O[Filter.atTop] (fun n => (n : ℝ) ^ (k + 1))} := by
  ext f
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, hk.trans ?_⟩
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (pow_nonneg hn0 k), abs_of_nonneg (pow_nonneg hn0 (k + 1))]
    exact pow_le_pow_right₀ hn1 (Nat.le_succ k)
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

/-- π^e is not a natural number: `3 < π < 4`. -/
theorem pi_not_nat (n : ℕ) : (Real.pi : ℝ) ≠ n := by
  intro h
  have h3 : (3 : ℕ) < n := by exact_mod_cast (h ▸ Real.pi_gt_three)
  have h4 : n < 4 := by exact_mod_cast (h ▸ Real.pi_lt_four)
  omega

/-- `π^e > 1`: another nonzero constant, in the same asymptotic class as `1`. -/
theorem one_lt_pi_rpow_exp : (1 : ℝ) < Real.pi ^ Real.exp 1 :=
  Real.one_lt_rpow (by linarith [Real.pi_gt_three]) (Real.exp_pos 1)

theorem pi_rpow_exp_ne_zero : Real.pi ^ Real.exp 1 ≠ 0 :=
  (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- `e` is not a natural number: `2 < e < 3`. -/
theorem exp_one_not_nat (n : ℕ) : Real.exp 1 ≠ n := by
  intro h
  have h2 : (2 : ℕ) < n := by exact_mod_cast (h ▸ Real.exp_one_gt_two)
  have h3 : n < 3 := by exact_mod_cast (h ▸ Real.exp_one_lt_three)
  omega

/-- All nonzero constants fall in the same asymptotic class, natural or not:
    `f =O (k·p)` is `f =O p` for every `k ≠ 0`. Zero is excluded, absorbed one
    way only. -/
theorem isBigO_const_mul_right_iff {k : ℝ} (hk : k ≠ 0) {f p : ℕ → ℝ} :
    f =O[Filter.atTop] (fun n => k * p n) ↔ f =O[Filter.atTop] p := by
  have hkabs : |k| ≠ 0 := abs_ne_zero.mpr hk
  have hp : p =O[Filter.atTop] (fun n => k * p n) := by
    refine Asymptotics.IsBigO.of_bound |k|⁻¹ ?_
    filter_upwards with n
    have h1 : ‖(k : ℝ) * p n‖ = |k| * ‖p n‖ := by
      rw [norm_mul, Real.norm_eq_abs]
    rw [h1]
    have h2 : |k|⁻¹ * (|k| * ‖p n‖) = ‖p n‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ hkabs, one_mul]
    rw [h2]
  constructor
  · intro h
    exact h.trans (bigO_const_mul p k)
  · intro h
    exact h.trans hp

/-- The split at `π^e` is trivial in the constant group: it gives the same class. -/
theorem pi_rpow_exp_absorbed {f p : ℕ → ℝ} :
    f =O[Filter.atTop] (fun n => Real.pi ^ Real.exp 1 * p n) ↔ f =O[Filter.atTop] p :=
  isBigO_const_mul_right_iff pi_rpow_exp_ne_zero

/-- The identity constant can be replaced by any prime in the asymptotic:
    `⋃_k O(p · n^k)` is the same scale for every prime `p`. -/
theorem polyScale_eq_prime {p : ℕ} (hp : p.Prime) :
    PolyScale = {f : ℕ → ℝ | ∃ k : ℕ, f =O[Filter.atTop] (fun n => (p : ℝ) * (n : ℝ) ^ k)} := by
  rw [polyScale_eq]
  ext f
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (isBigO_const_mul_right_iff (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (isBigO_const_mul_right_iff (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hk⟩

/-- Every positive natural is a frame-preserving constant. -/
theorem nat_succ_is_frame (m : ℕ) {f p : ℕ → ℝ} :
    f =O[Filter.atTop] (fun n => ((m : ℝ) + 1) * p n) ↔ f =O[Filter.atTop] p :=
  isBigO_const_mul_right_iff (by positivity)

/-- Zero is the one natural that is not: it is absorbing, so it cannot be
    inverted. -/
theorem nat_zero_not_frame :
    ¬∀ p : ℕ → ℝ, p =O[Filter.atTop] (fun n => (0 : ℝ) * p n) := by
  intro h
  have h1 : (fun _ : ℕ => (1 : ℝ)) =O[Filter.atTop]
      (fun n => (0 : ℝ) * (fun _ => (1 : ℝ)) n) := h _
  have h2 : (fun _ : ℕ => (1 : ℝ)) =ᶠ[Filter.atTop] 0 := by
    simpa using h1
  rcases Filter.eventually_atTop.mp h2 with ⟨a, ha⟩
  have := ha a le_rfl
  norm_num at this

/-- So a natural number is a frame exactly when it is not zero. -/
theorem nat_frame_iff (m : ℕ) :
    (∀ f p : ℕ → ℝ, f =O[Filter.atTop] (fun n => (m : ℝ) * p n) ↔
      f =O[Filter.atTop] p) ↔ m ≠ 0 := by
  constructor
  · intro h
    rintro rfl
    apply nat_zero_not_frame
    intro p
    exact (h p p).mpr (Asymptotics.isBigO_refl p _)
  · intro hm f p
    exact isBigO_const_mul_right_iff (Nat.cast_ne_zero.mpr hm)

/-- In 42i every nonzero natural acts as `one` on the asymptotic class. -/
theorem nat_is_one {n : ℕ} (hn : n ≠ 0) {f p : ℕ → ℝ} :
    f =O[Filter.atTop] (fun i => (n : ℝ) * p i) ↔ f =O[Filter.atTop] p :=
  isBigO_const_mul_right_iff (Nat.cast_ne_zero.mpr hn)

/-- And in `ℂ` every nonzero natural is a unit. -/
theorem isUnit_natCast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : ℂ) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)

/-- The true chain is `0 < 1 < 42`: `42` is above `1`, but it is not `0`. -/
theorem zero_lt_one_lt_fortyTwo : (0 : ℝ) < 1 ∧ (1 : ℝ) < 42 := by
  norm_num

theorem not_zero_gt_one : ¬ ((0 : ℝ) > 1) := by
  norm_num

/-- The conditional closure of the zero paradox. In the 42i frame the zero is
    `42`, which is above `1`; in the standard frame `0 < 1` and not `0 > 1`.
    Both are true, and the shift is not a ring equivalence, so the two zeros
    cannot be compared in one arithmetic. -/
theorem zero_paradox :
    (shift42 42 = 0 ∧ (1 : ℝ) < 42) ∧
      ((0 : ℝ) < 1 ∧ ¬ ((0 : ℝ) > 1)) ∧
      shift42 1 = -41 :=
  ⟨⟨shift42_42, by norm_num⟩, ⟨by norm_num, not_zero_gt_one⟩, shift42_one⟩

/-- Membership in the 42i frame: the coordinate reads `42` as its zero. -/
def In42i (x : ℝ) : Prop := shift42 x = 0

theorem in42i_42 : In42i 42 := shift42_42

/-- The standard zero is not in the frame. -/
theorem not_in42i_zero : ¬ In42i 0 := shift42_zero_ne

/-- `42 ≠ 0` in the standard frame, and `42` is the frame's zero: the two
    statements live in different frames and do not exclude each other. What
    excludes a point is `shift42 x ≠ 0`, not `x ≠ 0`. -/
theorem fortyTwo_ne_zero : (42 : ℝ) ≠ 0 := by
  norm_num

theorem in42i_42_and_ne : In42i 42 ∧ (42 : ℝ) ≠ 0 :=
  ⟨in42i_42, fortyTwo_ne_zero⟩

/-! ## Tracing a tumble

A tumble must be an involution. The frame shift is not one - it is a
translation of infinite order - so a "tumble" that is really just the shift
would pass a value check and fail a trace. Conjugating the real tumble by the
shift *is* an involution: that is the correct way to move it into the frame. -/

/-- The 42-shift on the plane. -/
def shift42C (z : ℂ) : ℂ := z - 42

/-- The shift commutes with conjugation: it creates a conjugate pairing. -/
theorem shift42C_conj (z : ℂ) :
    shift42C (starRingEnd ℂ z) = starRingEnd ℂ (shift42C z) := by
  apply Complex.ext <;> simp [shift42C]

/-- The naive frame switch: `42 ↦ 0`, everything else fixed. -/
noncomputable def naiveSwitch (x : ℝ) : ℝ := if x = 42 then 0 else x

/-- The value check passes... -/
theorem naiveSwitch_42 : naiveSwitch 42 = 0 := by
  simp [naiveSwitch]

/-- ...but the involution law fails: tracing it twice from `42` gives `0`, not `42`. -/
theorem naiveSwitch_not_involutive : ¬ Function.Involutive naiveSwitch := by
  intro h
  have := h 42
  simp [naiveSwitch] at this

/-- The 42-shift itself is not a tumble: a translation of infinite order, not
    an involution. -/
theorem shift42_not_involutive : ¬ Function.Involutive shift42 := by
  intro h
  have := h 0
  norm_num [shift42] at this

/-- Conjugating the real tumble by the shift is an involution - the correct way
    to move the tumble into the 42i frame. -/
theorem conjugated_tumble_involutive :
    Function.Involutive
      (fun z : ℂ => shift42C (FortyTwoI.ConjugateWaveClosure.tumble (z + 42))) := by
  intro z
  unfold shift42C FortyTwoI.ConjugateWaveClosure.tumble
  ring

/-- The translation between the two orders: compute in one, translate back.
    Every inequality reverses exactly once. -/
theorem orderDual_le_iff (a b : ℝ) :
    (OrderDual.toDual a : ℝᵒᵈ) ≤ OrderDual.toDual b ↔ b ≤ a :=
  OrderDual.toDual_le_toDual

/-- In the dual order `0 > 1` holds: the reverse convention is available,
    and the chain `0 < 1 < 42` reads there as `0 > 1 > 42`. -/
theorem zero_gt_one_orderDual : (0 : ℝᵒᵈ) > 1 := by
  change (OrderDual.toDual (1 : ℝ)) < (OrderDual.toDual (0 : ℝ))
  rw [OrderDual.toDual_lt_toDual]
  norm_num

/-- A one-sided bridge is dirty: without the functional-equation symmetry it is
    satisfied by a zero right of the line, where the two-sided target fails.
    Predictably, the failure sits at the right-hand zero (and, under symmetry,
    at its left twin `1 - s`). -/
theorem oneSided_bridge_insufficient :
    ∃ (zeros : ℂ → Prop) (departure : ℂ → ℝ),
      (∀ s, zeros s → 0 ≤ departure s) ∧ ¬ (∀ s, zeros s → departure s = 0) := by
  refine ⟨fun s => s = (3 / 4 : ℂ), fun s => s.re - 1 / 2, ?_, ?_⟩
  · intro s hs
    rw [hs]
    norm_num
  · intro h
    have := h (3 / 4 : ℂ) rfl
    norm_num at this

/-! ## Zero charges

A zero's charge is its signed departure. The one-sided bridge fails exactly
when a left-charged zero exists; the two-sided target fails exactly when any
charged zero exists. Under the functional-equation symmetry the charges come
in `±` pairs, so no configuration can have a `+` charge without a `−` twin. -/

/-- The one-sided bridge fails exactly at a left-charged zero. -/
theorem not_oneSided_iff_left_charged {zeros : ℂ → Prop} {departure : ℂ → ℝ} :
    ¬ (∀ s, zeros s → 0 ≤ departure s) ↔
      ∃ s, zeros s ∧ departure s < 0 := by
  constructor
  · intro h
    rw [not_forall] at h
    rcases h with ⟨s, hs⟩
    rw [not_imp, not_le] at hs
    exact ⟨s, hs⟩
  · rintro ⟨s, hs, h⟩ hall
    exact not_lt_of_ge (hall s hs) h

/-- The two-sided target fails exactly at a charged zero (either sign). -/
theorem not_twoSided_iff_charged {zeros : ℂ → Prop} {departure : ℂ → ℝ} :
    ¬ (∀ s, zeros s → departure s = 0) ↔
      ∃ s, zeros s ∧ departure s ≠ 0 := by
  constructor
  · intro h
    rw [not_forall] at h
    rcases h with ⟨s, hs⟩
    rw [not_imp] at hs
    exact ⟨s, hs⟩
  · rintro ⟨s, hs, hne⟩ hall
    exact hne (hall s hs)

/-- Under the mirror symmetry and antisymmetric departure, one charged zero
    forces both charges: the `+` zero and its `−` twin. -/
theorem symmetry_forces_both_charges {zeros : ℂ → Prop} {departure : ℂ → ℝ}
    (hsym : ∀ s, zeros s → zeros (1 - s))
    (hanti : ∀ s, departure (1 - s) = -departure s)
    (hfail : ∃ s, zeros s ∧ departure s ≠ 0) :
    (∃ s, zeros s ∧ 0 < departure s) ∧ (∃ s, zeros s ∧ departure s < 0) := by
  rcases hfail with ⟨s, hs, hne⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact ⟨⟨1 - s, hsym s hs, by rw [hanti]; linarith⟩, ⟨s, hs, hneg⟩⟩
  · exact ⟨⟨s, hs, hpos⟩, ⟨1 - s, hsym s hs, by rw [hanti]; linarith⟩⟩

/-- Consequently, with symmetry, the two-sided target can only fail together
    with the one-sided bridge: the dirty case (one-sided holds, two-sided
    fails) is impossible. -/
theorem oneSided_fails_of_twoSided_fails {zeros : ℂ → Prop} {departure : ℂ → ℝ}
    (hsym : ∀ s, zeros s → zeros (1 - s))
    (hanti : ∀ s, departure (1 - s) = -departure s)
    (h : ¬ ∀ s, zeros s → departure s = 0) :
    ¬ (∀ s, zeros s → 0 ≤ departure s) := by
  rw [not_twoSided_iff_charged] at h
  rw [not_oneSided_iff_left_charged]
  exact (symmetry_forces_both_charges hsym hanti h).2

/-- The charge ledger at the actual non-trivial zeros: an off-line zero always
    comes with a twin of the opposite charge. Uses the closed symmetry
    `h_zero_symmetry` and `departure_one_sub`. -/
theorem analytic_charges_pair
    (h : ∃ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ∧
      FortyTwoI.Analytic.Departure s ≠ 0) :
    (∃ s, FortyTwoI.Analytic.NontrivialZero s ∧ 0 < FortyTwoI.Analytic.Departure s) ∧
      (∃ s, FortyTwoI.Analytic.NontrivialZero s ∧ FortyTwoI.Analytic.Departure s < 0) :=
  symmetry_forces_both_charges FortyTwoI.Analytic.h_zero_symmetry
    FortyTwoI.Analytic.departure_one_sub h

/-- Every real number pairs uniquely with an integer: the integer whose unit
    half-open interval contains it (the fractional part). -/
theorem exists_unique_int_fract (x : ℝ) :
    ∃! k : ℤ, x - (k : ℝ) ∈ Set.Ico 0 1 := by
  refine ⟨⌊x⌋, ?_, ?_⟩
  · show x - (⌊x⌋ : ℝ) ∈ Set.Ico 0 1
    rw [Set.mem_Ico, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  · intro k hk
    rw [eq_comm, Int.floor_eq_iff]
    constructor
    · have := hk.1
      linarith
    · have := hk.2
      linarith

/-- Every complex number pairs uniquely with a Gaussian integer (an integer
    pair) whose unit cell contains it. -/
theorem exists_unique_gaussian_cell (s : ℂ) :
    ∃! g : ℂ, (∃ m n : ℤ, g = (m : ℂ) + (n : ℂ) * Complex.I) ∧
      (s - g).re ∈ Set.Ico 0 1 ∧ (s - g).im ∈ Set.Ico 0 1 := by
  obtain ⟨m, hm, hmu⟩ := exists_unique_int_fract s.re
  obtain ⟨n, hn, hnu⟩ := exists_unique_int_fract s.im
  refine ⟨(m : ℂ) + (n : ℂ) * Complex.I, ⟨⟨m, n, rfl⟩, ?_, ?_⟩, ?_⟩
  · simpa using hm
  · simpa using hn
  · rintro g ⟨⟨m', n', rfl⟩, hm', hn'⟩
    rw [hmu m' (by simpa using hm'), hnu n' (by simpa using hn')]

section Eta

open Complex Set Filter Asymptotics Bornology
open scoped Topology Pointwise

/-- The paired alternating eta term `(2k+1)^(-s) - (2k+2)^(-s)`. The pairing is what
    makes the series absolutely convergent for `re s > 0`. -/
noncomputable def etaPairTerm (k : ℕ) (s : ℂ) : ℂ :=
  (((2 * k + 1 : ℕ) : ℂ) ^ (-s)) - (((2 * k + 2 : ℕ) : ℂ) ^ (-s))

/-- The paired alternating eta series `Σ_k [(2k+1)^(-s) - (2k+2)^(-s)]`, equal to
    `Σ_n (-1)^(n-1) n^(-s)` when the latter converges. -/
noncomputable def etaPairSeries (s : ℂ) : ℂ := ∑' k, etaPairTerm k s

/-- A difference of consecutive Dirichlet monomials is bounded by `‖s‖` times the
    lower base to the `-re s - 1` (mean value theorem along the real segment). -/
theorem norm_cpow_sub_cpow_succ_le {s : ℂ} (hs : 0 < s.re) {a : ℕ} (ha : 1 ≤ a) :
    ‖(a : ℂ) ^ (-s) - ((a + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (a : ℝ) ^ (-s.re - 1) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hderiv : ∀ x ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc (a : ℝ) ((a : ℝ) + 1)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le ha0 hx.1
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1),
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (a : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le ha0 hx.1
    have hxa : (a : ℝ) ≤ x := hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, neg_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos ha0 hxa (by linarith)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := (a : ℝ)) (b := (a : ℝ) + 1)
    (f := fun t : ℝ => (t : ℂ) ^ (-s)) (f' := fun x => (-s) * (x : ℂ) ^ (-s - 1))
    (C := ‖s‖ * (a : ℝ) ^ (-s.re - 1)) hderiv hbound ((a : ℝ) + 1) ⟨by linarith, le_refl _⟩
  rw [show ((a : ℝ) + 1) - (a : ℝ) = 1 by ring, mul_one] at h
  have h1 : ((a : ℝ) : ℂ) = (a : ℂ) := Complex.ofReal_natCast a
  have h2 : (((a : ℝ) + 1 : ℝ) : ℂ) = ((a + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h1, h2, norm_sub_rev] at h
  exact h

/-- Termwise bound for the paired eta series. -/
theorem norm_etaPairTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖etaPairTerm k s‖ ≤ ‖s‖ * (((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  have ha : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 2 * k + 1 := by omega
    exact_mod_cast this
  have h := norm_cpow_sub_cpow_succ_le (s := s) hs (a := 2 * k + 1) (by omega)
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
  unfold etaPairTerm
  exact h

/-- `Σ_k (2k+1)^(-p)` converges for `p > 1`. -/
theorem summable_odd_nat_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-p)) := by
  have h1 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p :=
    Real.summable_one_div_nat_rpow.mpr hp
  have h2 : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p) 1).mpr h1
  apply h2.of_nonneg_of_le
  · intro k
    positivity
  · intro k
    have hk : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      have : (k + 1 : ℕ) ≤ 2 * k + 1 := by omega
      exact_mod_cast this
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show ((2 * k + 1 : ℕ) : ℝ) ^ (-p) = 1 / ((2 * k + 1 : ℕ) : ℝ) ^ p by
      rw [Real.rpow_neg hk.le, one_div]]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hk1.le hkn (by linarith : 0 ≤ p))

/-- The paired eta series is absolutely convergent for `re s > 0`. -/
theorem summable_etaPairTerm {s : ℂ} (hs : 0 < s.re) :
    Summable fun k => etaPairTerm k s := by
  have hodd : Summable fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
    have hodd := summable_odd_nat_rpow (p := s.re + 1) (by linarith)
    have h : (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)))
        = fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) := by
      funext k
      rw [show -s.re - 1 = -(s.re + 1) by ring]
    rw [h]
    exact hodd
  have hdom : Summable fun k : ℕ => ‖s‖ * (((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
    hodd.mul_left ‖s‖
  exact Summable.of_norm_bounded (f := fun k => etaPairTerm k s)
    (g := fun k => ‖s‖ * (((2 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1))) hdom
    (fun k => norm_etaPairTerm_le hs k)

/-- Each paired eta term is entire in `s`. -/
theorem differentiableAt_etaPairTerm (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (etaPairTerm k) s := by
  unfold etaPairTerm
  apply DifferentiableAt.sub
  · exact DifferentiableAt.const_cpow (differentiableAt_id (x := s)).neg
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  · exact DifferentiableAt.const_cpow (differentiableAt_id (x := s)).neg
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

/-- The paired eta series is analytic in the half-plane `re s > 0`. -/
theorem differentiableAt_etaPairSeries {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ etaPairSeries s₀ := by
  set r : ℝ := s₀.re / 2 with hrdef
  have hr : 0 < r := by positivity
  have hball : Metric.ball s₀ r ⊆ {s : ℂ | r < s.re} := by
    intro w hw
    have h2 : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h3 : (w - s₀).re = w.re - s₀.re := by simp
    have h4 := abs_le.mp h1
    simp only [Set.mem_setOf_eq]
    have : s₀.re - r = r := by rw [hrdef]; ring
    linarith [h4.1, h4.2]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    have h2 : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  have hu : Summable fun k : ℕ => (‖s₀‖ + r) * (((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
    have hodd : Summable fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
      have hodd := summable_odd_nat_rpow (p := r + 1) (by linarith)
      have h : (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)))
          = fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-(r + 1))) := by
        funext k
        rw [show -r - 1 = -(r + 1) by ring]
      rw [h]
      exact hodd
    exact hodd.mul_left (‖s₀‖ + r)
  have hdiff : DifferentiableOn ℂ etaPairSeries (Metric.ball s₀ r) := by
    apply differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => (‖s₀‖ + r) * (((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)))
      hu _ Metric.isOpen_ball
    · intro k w hw
      have hwr : r < w.re := hball hw
      have hw0 : 0 < w.re := lt_trans hr hwr
      refine (norm_etaPairTerm_le hw0 k).trans ?_
      have hbase : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ 2 * k + 1 := by omega
        exact_mod_cast this
      have hexp : -w.re - 1 ≤ -r - 1 := by linarith
      have hb : (((2 * k + 1 : ℕ) : ℝ) ^ (-w.re - 1)) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ (-r - 1)) :=
        Real.rpow_le_rpow_of_exponent_le hbase hexp
      have hw' : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
      exact mul_le_mul hw' hb (by positivity) (by positivity)
    · intro k w hw
      exact (differentiableAt_etaPairTerm k w).differentiableWithinAt
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- The paired eta series is differentiable in the half-plane `re s > 0`. -/
theorem differentiableOn_etaPairSeries :
    DifferentiableOn ℂ etaPairSeries {s : ℂ | 0 < s.re} :=
  fun _s hs => (differentiableAt_etaPairSeries hs).differentiableWithinAt


/-- The Dirichlet series of zeta as a sum of the monomials `(n+1)^(-s)`. -/
theorem tsum_cpow_add_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ (-s)) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1 with n
  rw [Complex.cpow_neg, inv_eq_one_div]

/-- The Dirichlet monomials `(n+1)^(-s)` are summable for `re s > 1`. -/
theorem summable_cpow_add_one {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ((n : ℂ) + 1) ^ (-s) := by
  have hg : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ s.re := by
    have h1 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ s.re :=
      Real.summable_one_div_nat_rpow.mpr hs
    have h2 : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s.re := by
      simpa using (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ s.re) 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  refine Summable.of_norm_bounded (g := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ s.re) hg ?_
  intro n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn, Complex.neg_re,
    Real.rpow_neg hn.le, one_div]

/-- The paired eta series equals `(1 - 2^(1-s)) ζ(s)` on `re s > 1`. -/
theorem etaPairSeries_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    etaPairSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsum := summable_cpow_add_one hs
  have heven : Summable fun k : ℕ => (((2 * k : ℕ) : ℂ) + 1) ^ (-s) :=
    hsum.comp_injective (f := fun n : ℕ => ((n : ℂ) + 1) ^ (-s))
      (i := fun k : ℕ => 2 * k) (mul_right_injective₀ (by norm_num))
  have hodd : Summable fun k : ℕ => (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) :=
    hsum.comp_injective (f := fun n : ℕ => ((n : ℂ) + 1) ^ (-s))
      (i := fun k : ℕ => 2 * k + 1)
      (fun a b h => mul_right_injective₀ (by norm_num) (Nat.succ.inj h))
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) heven hodd
  have hodd_eq : (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))
      = (2 : ℂ) ^ (-s) * riemannZeta s := by
    have hterm : ∀ k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)
        = (2 : ℂ) ^ (-s) * (((k : ℕ) : ℂ) + 1) ^ (-s) := by
      intro k
      have hcast : ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.natCast_mul_natCast_cpow]
      push_cast
      ring
    simp_rw [hterm]
    rw [hsum.tsum_mul_left, tsum_cpow_add_one_eq_riemannZeta hs]
  have heven_eq : (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s))
      = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    have h := hsplit
    rw [hodd_eq, ← tsum_cpow_add_one_eq_riemannZeta hs] at h
    have := eq_sub_of_add_eq h
    rw [this, tsum_cpow_add_one_eq_riemannZeta hs]
    ring
  have heta : etaPairSeries s
      = (∑' k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-s)) - ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) := by
    rw [← heven.tsum_sub hodd]
    apply tsum_congr
    intro k
    unfold etaPairTerm
    rw [show ((2 * k : ℕ) : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring]
  rw [heta, heven_eq, hodd_eq]
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [h2]
  ring

/-- The paired eta series equals `(1 - 2^(1-s)) ζ(s)` on the punctured half-plane
    `re s > 0`, `s ≠ 1`, by analytic continuation from `re s > 1`. -/
theorem etaPairSeries_eq_zeta_of_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    etaPairSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun s => (s - 1) * etaPairSeries s) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_etaPairSeries hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s)
      {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    refine (DifferentiableAt.mul ?_ differentiable_riemannZeta₁.differentiableAt).differentiableWithinAt
    exact (differentiableAt_const (1 : ℂ)).sub
      (DifferentiableAt.const_cpow ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
        (Or.inl (by norm_num)))
  have hEqOn : Set.EqOn (fun s => (s - 1) * etaPairSeries s)
      (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s) {s : ℂ | 1 < s.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; rw [h] at hz; simp at hz
    show (z - 1) * etaPairSeries z = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z
    rw [etaPairSeries_eq_zeta hz]
    have hζ1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]
      field_simp
    rw [hζ1]
    ring
  have hevent : (fun s => (s - 1) * etaPairSeries s)
      =ᶠ[𝓝 2] (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with z hz
    exact hEqOn hz
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hconn
    (z₀ := 2) (by norm_num) hevent
  have h : (s - 1) * etaPairSeries s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s := hEq hs
  have hζ1 : (s - 1) * riemannZeta s = riemannZeta₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    field_simp
  rw [← hζ1] at h
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [show (1 - (2 : ℂ) ^ (1 - s)) * ((s - 1) * riemannZeta s)
      = (s - 1) * ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) by ring] at h
  exact mul_left_cancel₀ hs1' h

/-- At a real point of the half-plane, the paired eta series is a positive real:
    every paired term is a positive real. -/
theorem etaPairSeries_ofReal_ne_zero {σ : ℝ} (h0 : 0 < σ) : etaPairSeries (σ : ℂ) ≠ 0 := by
  have hterm : ∀ k : ℕ, etaPairTerm k (σ : ℂ)
      = (((((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro k
    unfold etaPairTerm
    rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring]
    have h1 : (((2 * k + 1 : ℕ) : ℝ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := Complex.ofReal_natCast _
    have h2 : (((2 * k + 2 : ℕ) : ℝ) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := Complex.ofReal_natCast _
    rw [← h1, ← h2, ← Complex.ofReal_cpow (by positivity) (-σ),
      ← Complex.ofReal_cpow (by positivity) (-σ), ← ofReal_sub]
  have hreal_summ : Summable fun k : ℕ =>
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
    have hnorm : Summable fun k : ℕ => ‖etaPairTerm k (σ : ℂ)‖ :=
      (summable_etaPairTerm h0).norm
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖etaPairTerm k (σ : ℂ)‖) hnorm ?_
    intro k
    rw [hterm k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have h1 : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have : (2 * k + 1 : ℕ) ≤ 2 * k + 2 := by omega
      exact_mod_cast this
    linarith
  have hfirst : 0 < ((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ) := by
    have h2 : ((2 : ℝ)) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    norm_num
    linarith
  have hnonneg : ∀ k : ℕ,
      0 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := by
    intro k
    have h1 : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have : (2 * k + 1 : ℕ) ≤ 2 * k + 2 := by omega
      exact_mod_cast this
    linarith
  have hpos : 0 < ∑' k : ℕ,
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    have := Summable.tsum_lt_tsum_of_nonneg (f := fun _ : ℕ => (0 : ℝ))
      (g := fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)))
      (fun b => le_refl 0) hnonneg (i := 0) hfirst hreal_summ
    simpa using this
  have hcongr : (∑' k : ℕ, etaPairTerm k (σ : ℂ))
      = ∑' k : ℕ, (((((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) :=
    tsum_congr (fun k => hterm k)
  have hreal : etaPairSeries (σ : ℂ) = (((∑' k : ℕ,
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ))) : ℝ) : ℂ) := by
    unfold etaPairSeries
    rw [hcongr, Complex.ofReal_tsum]
  intro h
  rw [hreal] at h
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h)

/-- `ζ` has no zeros on the real segment `(0,1)`: on it `ζ(σ) < 0`. -/
theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hσ1 : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h := etaPairSeries_eq_zeta_of_pos (by simpa using h0) hσ1
  have heta := etaPairSeries_ofReal_ne_zero h0
  intro hz
  rw [hz, mul_zero] at h
  exact heta h

/-- A nontrivial zero is never real - the converse of
    `nontrivialZero_of_zero_im_ne`: a real nontrivial zero is `ζ(σ) = 0` with
    `0 < σ < 1`, which `riemannZeta_ne_zero_of_mem_Ioo` forbids. -/
theorem NontrivialZero.im_ne_zero {ρ : ℂ} (hρ : FortyTwoI.Analytic.NontrivialZero ρ) :
    ρ.im ≠ 0 := by
  obtain ⟨hζ, -, h0, h1⟩ := hρ
  intro h
  have hreal : ρ = (ρ.re : ℂ) := by
    apply Complex.ext <;> simp [h]
  rw [hreal] at hζ
  exact riemannZeta_ne_zero_of_mem_Ioo h0 h1 hζ

end Eta

section Axis

/-- `1/2` is fixed by the reflection `s ↦ 1 - s`. -/
theorem reflect_half : FortyTwoI.Plane.reflect (1 / 2) = 1 / 2 := by
  unfold FortyTwoI.Plane.reflect
  norm_num

/-- `1/2` is the unique fixed point of the reflection: it is the centre of the plane. -/
theorem reflect_eq_self_iff (s : ℂ) : FortyTwoI.Plane.reflect s = s ↔ s = 1 / 2 := by
  unfold FortyTwoI.Plane.reflect
  constructor
  · intro h
    have h2 : (2 : ℂ) * s = 1 := by linear_combination -h
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
    exact h2
  · rintro rfl
    norm_num

/-- The orbit of `1/2` under the Klein group is the singleton: nothing is left to
    tumble at the centre. -/
theorem kleinOrbit_half : FortyTwoI.ConjugateWaveClosure.kleinOrbit (1 / 2) = {1 / 2} :=
  (FortyTwoI.ConjugateWaveClosure.kleinOrbit_singleton_iff _).mpr rfl

/-- The 42i ordinal reading of `1/2` is `null`: the axis point is the null state. -/
theorem ordinalState_half : FortyTwoI.Plane.ordinalState (1 / 2) = .null := by
  unfold FortyTwoI.Plane.ordinalState FortyTwoI.Plane.Wobble FortyTwoI.Plane.signedDeparture
  norm_num

/-- `ζ(1/2) ≠ 0`: the centre of the strip is not a zero. This is a statement about
    the point `1/2` itself, unconditional and independent of RH. -/
theorem riemannZeta_ne_zero_at_half : riemannZeta (1 / 2) ≠ 0 := by
  simpa using riemannZeta_ne_zero_of_mem_Ioo (σ := 1 / 2)
    (by norm_num) (by norm_num)

end Axis

section HeatFlow

open Polynomial

/-- The iterated derivative of a polynomial function is the evaluation of the
    iterated formal derivative. -/
theorem iteratedDeriv_polynomial_eval (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) = fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [((Polynomial.derivative^[m] P).hasDerivAt s).deriv]
    rw [show Polynomial.derivative^[m + 1] P = Polynomial.derivative (Polynomial.derivative^[m] P)
      from Function.iterate_succ_apply' _ _ _]

/-- A polynomial's derivatives beyond its degree vanish, so its heat flow is a
    finite sum. -/
theorem iteratedDeriv_polynomial_eq_zero {P : Polynomial ℂ} {n : ℕ} (h : P.natDegree < n)
    (s : ℂ) : iteratedDeriv n (fun z => P.eval z) s = 0 := by
  rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero h]
  simp

/-- The heat flow on polynomials: the finite even-derivative sum. -/
noncomputable def heatFlow (t : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    (t ^ k / (k.factorial : ℂ)) • (Polynomial.derivative^[2 * k] P)

/-- Tractability: the heat flow of a polynomial is exactly the finite
    even-derivative sum of its value function - the series terminates. -/
theorem heatFlow_eval (t : ℂ) (P : Polynomial ℂ) (s : ℂ) :
    (heatFlow t P).eval s =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / (k.factorial : ℂ) * iteratedDeriv (2 * k) (fun z => P.eval z) s := by
  unfold heatFlow
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Polynomial.eval_smul, smul_eq_mul, iteratedDeriv_polynomial_eval]

/-- The heat flow translates: every term is a derivative, and derivatives
    commute with translations. -/
theorem heatFlow_translates (t : ℂ) (P : Polynomial ℂ) (a s : ℂ) :
    (∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / (k.factorial : ℂ) * iteratedDeriv (2 * k) (fun z => P.eval (z + a)) s) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / (k.factorial : ℂ) * iteratedDeriv (2 * k) (fun z => P.eval z) (s + a) := by
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [iteratedDeriv_comp_add_const (f := fun w : ℂ => P.eval w) (s := a)]

end HeatFlow


theorem coeff_iterate_derivative_eq_zero {P : Polynomial ℂ} {n m : ℕ} (hn : P.natDegree ≤ n)
    (hm : 0 < m) : (Polynomial.derivative^[m] P).coeff n = 0 := by
  induction m generalizing n with
  | zero => exact absurd rfl hm.ne'
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
    cases k with
    | zero =>
      rw [Function.iterate_zero, id]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    | succ k' =>
      rw [ih (n := n + 1) (by omega) (by omega), zero_mul]

theorem natDegree_iterate_derivative_le (P : Polynomial ℂ) (m : ℕ) :
    (Polynomial.derivative^[m] P).natDegree ≤ P.natDegree := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)

theorem heatFlow_coeff_natDegree (t : ℂ) (P : Polynomial ℂ) :
    (heatFlow t P).coeff P.natDegree = P.coeff P.natDegree := by
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, (t ^ k / (k.factorial : ℂ)) • (Polynomial.derivative^[2 * k] P)).coeff P.natDegree
        = ∑ k ∈ s,
          (((t ^ k / (k.factorial : ℂ)) • (Polynomial.derivative^[2 * k] P)).coeff P.natDegree) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  unfold heatFlow
  rw [hsum, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      coeff_iterate_derivative_eq_zero le_rfl (by omega : 0 < 2 * k), mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- **No heat death on polynomials.** The heat flow keeps the top degree and the
    leading coefficient for every time: only finitely many derivatives act, so
    the top mode never decays. The equilibrium picture belongs to the L² flow on
    a compact space; on `ℂ[s]` the flow is a finite sum. -/
theorem heatFlow_natDegree (t : ℂ) {P : Polynomial ℂ} (hP : P ≠ 0) :
    (heatFlow t P).natDegree = P.natDegree := by
  have hle : (heatFlow t P).natDegree ≤ P.natDegree := by
    unfold heatFlow
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    exact (Polynomial.natDegree_smul_le _ _).trans (natDegree_iterate_derivative_le P (2 * k))
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by
    rw [heatFlow_coeff_natDegree t P]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP)


/-- The apex is where the angle collapses: the circle of radius `r` about `1/2`
    is a single point exactly when `r = 0`. So at the null every angle is the
    same reading - there is nothing there for two readings to disagree about. -/
theorem apex_range_singleton_iff (r : ℝ) :
    (Set.range (fun θ : ℝ => (1 / 2 : ℂ) + r * Complex.exp (θ * Complex.I)) =
      {(1 / 2 : ℂ)}) ↔ r = 0 := by
  constructor
  · intro h
    have h1 : (1 / 2 : ℂ) + (r : ℂ) ∈ ({1 / 2} : Set ℂ) := by
      rw [← h]
      exact ⟨0, by simp⟩
    rw [Set.mem_singleton_iff] at h1
    have h2 : (r : ℂ) = 0 := by linear_combination h1
    exact_mod_cast h2
  · rintro rfl
    ext x
    simp


/-- A finite zero sum closed under conjugation is real: its imaginary part vanishes.
    This is the `V₄`-orbit organization of the explicit formula's zero side. -/
theorem im_sum_cpow_div_eq_zero (S : Finset ℂ) (hS : ∀ ρ ∈ S, starRingEnd ℂ ρ ∈ S)
    {x : ℝ} (hx : 0 < x) :
    (∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ).im = 0 := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  have hterm : ∀ ρ ∈ S, starRingEnd ℂ ((x : ℂ) ^ ρ / ρ) =
      (x : ℂ) ^ (starRingEnd ℂ ρ) / starRingEnd ℂ ρ := by
    intro ρ hρ
    rw [map_div₀]
    · have h := Complex.conj_cpow (x : ℂ) (starRingEnd ℂ ρ) harg
      have hss : starRingEnd ℂ ((starRingEnd ℂ) ρ) = ρ := star_star ρ
      rw [Complex.conj_ofReal, hss] at h
      rw [h.symm]
  have hmap : S.map ⟨starRingEnd ℂ, (starRingEnd ℂ).injective⟩ = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact hS w hw
    · simp
  have hre : (∑ ρ ∈ S, (x : ℂ) ^ (starRingEnd ℂ ρ) / starRingEnd ℂ ρ) =
      ∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ := by
    conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
    rfl
  have hsum : starRingEnd ℂ (∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ) = ∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ := by
    rw [map_sum, Finset.sum_congr rfl hterm, hre]
  have him := congrArg Complex.im hsum
  simp only [Complex.conj_im] at him
  have h2 : (∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ).im + (∑ ρ ∈ S, (x : ℂ) ^ ρ / ρ).im = 0 := by
    linarith
  exact add_self_eq_zero.mp h2

section PerronStitching

open Classical Filter Complex.Hadamard
open scoped Topology

/-- The Perron residue coefficient at a point of the zero ledger: the pole at `0`
    contributes `-ζ'/ζ(0)`, the pole at `1` contributes `1`, and a zero `ρ`
    contributes `-1/ρ`. -/
noncomputable def perronCoeff (ρ : ℂ) : ℂ :=
  if ρ = 0 then -logDeriv riemannZeta 0 else if ρ = 1 then 1 else -(1 / ρ)

/-- The zero ledger used by the Perron residue theorem: every zero index of `ξ`
    (with multiplicity) together with the two special points `0` and `1`. -/
noncomputable def perronZ (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))) :
    Multiset ℂ :=
  S.val.map divisorZeroIndex₀_val + ({0, 1} : Multiset ℂ)

/-- The raw analytic remainder of the Perron integrand after removing all principal
    parts in `perronZ S`. Its value at the finitely many poles is immaterial; the
    holomorphic extension is constructed separately. -/
noncomputable def perronPhiRaw
    (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s / s -
    ((perronZ S).map fun ρ => perronCoeff ρ * (s - ρ)⁻¹).sum

/-- Splitting `perronZ` into the zero-index sum and the explicit `0`/`1` terms. -/
theorem perronZ_sum_terms {S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))}
    (s : ℂ) :
    ((perronZ S).map fun ρ => perronCoeff ρ * (s - ρ)⁻¹).sum =
      (∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) *
          (s - divisorZeroIndex₀_val p)⁻¹) +
        (-logDeriv riemannZeta 0) / s + 1 / (s - 1) := by
  classical
  unfold perronZ
  rw [Multiset.map_add, Multiset.sum_add,
    multiset_map_sum_eq_finset_sum S perronCoeff s]
  simp [perronCoeff]
  ring

/-- **The Perron residue stitching, pointwise.** For every `s` and `x`, the
    logarithmic derivative of `ζ` is the sum of the principal parts packaged in
    `perronZ S` and the remainder `perronPhiRaw S`, times `x^s`. -/
theorem perron_residue_identity
    (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))) (s : ℂ) (x : ℂ) :
    -logDeriv riemannZeta s * x ^ s / s =
      (((perronZ S).map fun ρ => perronCoeff ρ * (s - ρ)⁻¹).sum +
        perronPhiRaw S s) * x ^ s := by
  unfold perronPhiRaw
  ring

/-- The local `riemannXi` agrees with `Complex.riemannXi`. -/
theorem riemannXi_eq_Complex_riemannXi : riemannXi = Complex.riemannXi := by
  funext s
  unfold riemannXi Complex.riemannXi
  ring

/-- Reflection symmetry for the local `riemannXi`. -/
theorem riemannXi_reflection (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi_eq_Complex_riemannXi]
  exact Complex.riemannXi_one_sub s

/-- `ξ` has no zeros on or to the right of the line `re s = 1`. -/
theorem riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [riemannXi_one]
    norm_num
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    have h10 : (1 : ℝ) ≤ 0 := by simpa using hs
    norm_num at h10
  intro hξ
  rw [riemannXi_eq hs0 hs1] at hξ
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  have hcomp : completedRiemannZeta s ≠ 0 := by
    intro hc
    apply hζ
    rw [riemannZeta_def_of_ne_zero hs0, hc]
    simp
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hcomp hξ

/-- A zero index of `ξ` has value a zero of `ξ`. -/
theorem divisorZeroIndex₀_riemannXi_val_eq_zero
    (p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :
    riemannXi (divisorZeroIndex₀_val p) = 0 := by
  have hsupp : MeromorphicOn.divisor riemannXi (Set.univ : Set ℂ)
      (divisorZeroIndex₀_val p) ≠ 0 :=
    divisorZeroIndex₀_val_mem_divisor_support p
  have hord : analyticOrderNatAt riemannXi (divisorZeroIndex₀_val p) ≠ 0 := by
    intro h
    apply hsupp
    rw [divisor_univ_eq_analyticOrderNatAt_int differentiable_riemannXi, h]
    simp
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hord

/-- A zero index of `ξ` has value in the open critical strip: it is a non-trivial
    zero of `ζ`. -/
theorem divisorZeroIndex₀_riemannXi_val_nontrivialZero
    (p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :
    FortyTwoI.Analytic.NontrivialZero (divisorZeroIndex₀_val p) := by
  have hξ : riemannXi (divisorZeroIndex₀_val p) = 0 :=
    divisorZeroIndex₀_riemannXi_val_eq_zero p
  have hρ0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hρ1 : divisorZeroIndex₀_val p ≠ 1 := by
    intro h
    rw [h, riemannXi_one] at hξ
    norm_num at hξ
  have hΛ : completedRiemannZeta (divisorZeroIndex₀_val p) = 0 := by
    rw [riemannXi_eq hρ0 hρ1] at hξ
    have h0 : (1 / 2 : ℂ) * divisorZeroIndex₀_val p *
        (divisorZeroIndex₀_val p - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hρ0) (sub_ne_zero.mpr hρ1)
    exact (mul_eq_zero.mp hξ).resolve_left h0
  have hζ : riemannZeta (divisorZeroIndex₀_val p) = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0, hΛ, zero_div]
  refine ⟨hζ, hρ1, ?_, ?_⟩
  · by_contra hre
    have hle : (divisorZeroIndex₀_val p).re ≤ 0 := le_of_not_gt hre
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζ
    have hqre : 1 ≤ (1 - divisorZeroIndex₀_val p).re := by
      rw [hn]
      norm_num
      positivity
    have hq : riemannXi (1 - divisorZeroIndex₀_val p) ≠ 0 :=
      riemannXi_ne_zero_of_one_le_re hqre
    exact hq (by rw [riemannXi_reflection, hξ])
  · by_contra hre
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hre) hζ

/-- Values of zero indices of `ξ` are never `1`. -/
theorem divisorZeroIndex₀_riemannXi_val_ne_one
    (p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :
    divisorZeroIndex₀_val p ≠ 1 :=
  (divisorZeroIndex₀_riemannXi_val_nontrivialZero p).2.1

open Complex.Hadamard in
/-- **The pair weight over the zeros of `ξ` is summable**: `Σ ‖ρ(1-ρ)‖⁻¹ < ∞`.
    This is the zero-counting measure's payoff for the Li series. Off a finite
    set (`‖ρ‖ ≤ 2`) one has `‖1 - ρ‖ ≥ ‖ρ‖/2`, so the weight is dominated by
    `2‖ρ‖⁻²`, and `Σ ‖ρ‖⁻² < ∞` comes from the Hadamard order-one product. -/
theorem summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub :
    Summable fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      (‖divisorZeroIndex₀_val p * (1 - divisorZeroIndex₀_val p)‖)⁻¹ := by
  classical
  have hsq : Summable fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2 := by
    have h := summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
    rw [← riemannXi_eq_Complex_riemannXi] at h
    exact h
  set s : Set (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :=
    {p | ‖divisorZeroIndex₀_val p‖ ≤ 2} with hs
  have hfin : s.Finite :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := riemannXi) (U := Set.univ) 2 (by simp)
  rw [← summable_subtype_and_compl (s := s) (f := fun p =>
    (‖divisorZeroIndex₀_val p * (1 - divisorZeroIndex₀_val p)‖)⁻¹)]
  constructor
  · haveI : Finite s := hfin.to_subtype
    exact Summable.of_finite
  · apply Summable.of_norm_bounded
      (g := fun p : {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) // p ∈ sᶜ} =>
        2 * (‖divisorZeroIndex₀_val p.1‖⁻¹ ^ 2))
    · simpa only [Function.comp_apply] using (hsq.subtype (fun x => x ∈ sᶜ)).mul_left 2
    · intro p
      have hgt : 2 < ‖divisorZeroIndex₀_val p.1‖ := by
        have h := p.2
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, hs] at h
        linarith
      have hk0 : (0:ℝ) < ‖divisorZeroIndex₀_val p.1‖ := by linarith
      have h1m : ‖divisorZeroIndex₀_val p.1‖ / 2 ≤ ‖1 - divisorZeroIndex₀_val p.1‖ := by
        have h3 : divisorZeroIndex₀_val p.1 = 1 - (1 - divisorZeroIndex₀_val p.1) := by ring
        have h4 : ‖divisorZeroIndex₀_val p.1‖ ≤ 1 + ‖1 - divisorZeroIndex₀_val p.1‖ := by
          nth_rewrite 1 [h3]
          calc ‖1 - (1 - divisorZeroIndex₀_val p.1)‖ ≤
                ‖(1:ℂ)‖ + ‖1 - divisorZeroIndex₀_val p.1‖ := norm_sub_le _ _
            _ = 1 + ‖1 - divisorZeroIndex₀_val p.1‖ := by simp
        linarith
      have hprod : ‖divisorZeroIndex₀_val p.1‖ ^ 2 / 2 ≤
          ‖divisorZeroIndex₀_val p.1‖ * ‖1 - divisorZeroIndex₀_val p.1‖ := by
        calc ‖divisorZeroIndex₀_val p.1‖ ^ 2 / 2 =
              ‖divisorZeroIndex₀_val p.1‖ * (‖divisorZeroIndex₀_val p.1‖ / 2) := by ring
          _ ≤ ‖divisorZeroIndex₀_val p.1‖ * ‖1 - divisorZeroIndex₀_val p.1‖ :=
              mul_le_mul_of_nonneg_left h1m hk0.le
      have hgoal : (‖divisorZeroIndex₀_val p.1 * (1 - divisorZeroIndex₀_val p.1)‖)⁻¹ ≤
          2 * (‖divisorZeroIndex₀_val p.1‖⁻¹ ^ 2) := by
        rw [norm_mul]
        calc (‖divisorZeroIndex₀_val p.1‖ * ‖1 - divisorZeroIndex₀_val p.1‖)⁻¹ ≤
              (‖divisorZeroIndex₀_val p.1‖ ^ 2 / 2)⁻¹ :=
              (inv_le_inv₀ (mul_pos hk0 (by linarith)) (half_pos (pow_pos hk0 2))).mpr hprod
          _ = 2 * (‖divisorZeroIndex₀_val p.1‖⁻¹ ^ 2) := by
              rw [show ‖divisorZeroIndex₀_val p.1‖ ^ 2 / 2 =
                2⁻¹ * ‖divisorZeroIndex₀_val p.1‖ ^ 2 by ring, mul_inv]
              norm_num
      rw [Real.norm_of_nonneg (by positivity)]
      exact hgoal

/-- **The order-one Li pair is summable.** `liTerm ρ 1 = 1/ρ`, so the pair
    `liTerm ρ 1 + liTerm (1-ρ) 1` is exactly the Hadamard weight `1/(ρ(1-ρ))`,
    whose absolute summability is `summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub`. -/
theorem summable_liTerm_add_one_sub_one :
    Summable fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      liTerm (divisorZeroIndex₀_val p) 1 + liTerm (1 - divisorZeroIndex₀_val p) 1 := by
  refine Summable.of_norm_bounded
    (g := fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      (‖divisorZeroIndex₀_val p * (1 - divisorZeroIndex₀_val p)‖)⁻¹)
    summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub ?_
  intro p
  rw [liPair_one _ (divisorZeroIndex₀_val_ne_zero p)
    (by
      intro h
      exact divisorZeroIndex₀_riemannXi_val_ne_one p (sub_eq_zero.mp h).symm)]
  rw [norm_div, norm_one, norm_mul, one_div]

/-- The paired Li coefficient: Li's `λₙ` grouped as `ρ` with its mirror `1-ρ`.
    Every order is absolutely convergent
    (`summable_liTerm_add_one_sub`); the `n = 1` weight is the Hadamard
    `1/(ρ(1-ρ))` (`summable_liTerm_add_one_sub_one`). -/
noncomputable def liCoeffPair (n : ℕ) : ℂ :=
  ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
    (liTerm (divisorZeroIndex₀_val p) n + liTerm (1 - divisorZeroIndex₀_val p) n)

/-- **The general-`n` Li pair bound off the unit circle.** For `‖ρ‖ ≥ 2`, with
    `z = 1 - 1/ρ` one has `‖1 - z‖ = ‖ρ‖⁻¹`, `‖z‖ ≤ 2`, `‖z‖⁻¹ ≤ 2`, and
    `2 - zⁿ - z⁻ⁿ = -(zⁿ - 1)²/zⁿ`; the geometric sum gives
    `‖zⁿ - 1‖ ≤ n·2ⁿ·‖ρ‖⁻¹`, hence the pair is `O(n² 8ⁿ ‖ρ‖⁻²)`. -/
theorem norm_liTerm_add_one_sub_le {ρ : ℂ} (h2 : 2 ≤ ‖ρ‖) (n : ℕ) :
    ‖liTerm ρ n + liTerm (1 - ρ) n‖ ≤ (n : ℝ) ^ 2 * 8 ^ n * (‖ρ‖ ^ 2)⁻¹ := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at h2
    norm_num at h2
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at h2
    norm_num at h2
  have hρn0 : (0:ℝ) < ‖ρ‖ := by linarith
  set z : ℂ := 1 - 1 / ρ with hz
  have hz0 : z ≠ 0 := by
    intro h
    have h1 : 1 / ρ = 1 := by
      rw [hz] at h
      linear_combination -h
    have hρ : ρ = 1 := by
      rw [one_div] at h1
      exact inv_eq_one.mp h1
    exact hρ1 hρ
  have hpair : liTerm ρ n + liTerm (1 - ρ) n = 2 - z ^ n - z⁻¹ ^ n := by
    have h1 : 1 - 1 / (1 - ρ) = z⁻¹ := by
      rw [hz]
      field_simp
      ring
    unfold liTerm
    rw [h1, hz]
    ring
  have hinv : ‖1 / ρ‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    rw [div_le_div_iff₀ hρn0 (by norm_num : (0:ℝ) < 2)]
    linarith
  have hz_le : ‖z‖ ≤ 2 := by
    have h1 : ‖z‖ ≤ 1 + ‖1 / ρ‖ := by
      rw [hz]
      calc ‖1 - 1 / ρ‖ ≤ ‖(1:ℂ)‖ + ‖1 / ρ‖ := norm_sub_le _ _
        _ = 1 + ‖1 / ρ‖ := by simp
    linarith
  have hz_half : (1/2 : ℝ) ≤ ‖z‖ := by
    have h1 : 1 - ‖1 / ρ‖ ≤ ‖z‖ := by
      have h := norm_sub_norm_le (1:ℂ) (1/ρ)
      rw [hz]
      simp only [norm_one] at h
      linarith
    linarith
  have hz_inv_le : ‖z‖⁻¹ ≤ 2 := by
    have h := (inv_le_inv₀ (by linarith) (by norm_num : (0:ℝ) < 1/2)).mpr hz_half
    norm_num at h
    exact h
  have hgeom : ‖z ^ n - 1‖ ≤ n * 2 ^ n * ‖ρ‖⁻¹ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hfac : z ^ n - 1 = (z - 1) * ∑ k ∈ Finset.range n, z ^ k := by
        have h := geom_sum_mul z n
        calc z ^ n - 1 = (∑ k ∈ Finset.range n, z ^ k) * (z - 1) := h.symm
          _ = (z - 1) * ∑ k ∈ Finset.range n, z ^ k := by ring
      have hsum : ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ n * 2 ^ n := by
        calc ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ∑ k ∈ Finset.range n, ‖z ^ k‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, 2 ^ n := by
              apply Finset.sum_le_sum
              intro k hk
              rw [norm_pow]
              refine le_trans (pow_le_pow_left₀ (norm_nonneg z) hz_le k)
                (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (Finset.mem_range.mp hk)))
          _ = n * 2 ^ n := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hzm1 : ‖z - 1‖ = ‖ρ‖⁻¹ := by
        have h : z - 1 = -(1 / ρ) := by rw [hz]; ring
        rw [h, norm_neg, norm_div, norm_one, one_div]
      rw [hfac, norm_mul, hzm1]
      calc ‖ρ‖⁻¹ * ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ ‖ρ‖⁻¹ * (n * 2 ^ n) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = n * 2 ^ n * ‖ρ‖⁻¹ := by ring_nf
  have hzpow : z ^ n * z⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  have hiden : 2 - z ^ n - z⁻¹ ^ n = -((z ^ n - 1) ^ 2) / z ^ n := by
    rw [eq_div_iff (pow_ne_zero n hz0)]
    calc (2 - z ^ n - z⁻¹ ^ n) * z ^ n = 2 * z ^ n - z ^ n * z ^ n - (z ^ n * z⁻¹ ^ n) := by ring
      _ = 2 * z ^ n - z ^ n * z ^ n - 1 := by rw [hzpow]
      _ = -((z ^ n - 1) ^ 2) := by ring
  have h1 : ‖2 - z ^ n - z⁻¹ ^ n‖ = ‖z‖⁻¹ ^ n * ‖z ^ n - 1‖ ^ 2 := by
    rw [hiden, norm_div, norm_neg, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
    ring
  have h8 : (8:ℝ) ^ n = 2 ^ n * (2 ^ n) ^ 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, ← pow_mul,
      show 3 * n = n + (n + n) by ring, pow_add, pow_add]
    ring
  rw [hpair]
  calc ‖2 - z ^ n - z⁻¹ ^ n‖ = ‖z‖⁻¹ ^ n * ‖z ^ n - 1‖ ^ 2 := h1
    _ ≤ 2 ^ n * (n * 2 ^ n * ‖ρ‖⁻¹) ^ 2 := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) hz_inv_le n
        · exact pow_le_pow_left₀ (norm_nonneg _) hgeom 2
        · positivity
        · positivity
    _ = (n : ℝ) ^ 2 * 8 ^ n * (‖ρ‖ ^ 2)⁻¹ := by
        rw [h8, ← inv_pow]
        ring

/-- **Every Li pair is summable.** The general-`n` bound `O(n² 8ⁿ ‖ρ‖⁻²)` off a
    finite set, plus `Σ ‖ρ‖⁻² < ∞` from the Hadamard order-one product. -/
theorem summable_liTerm_add_one_sub (n : ℕ) :
    Summable fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      (liTerm (divisorZeroIndex₀_val p) n + liTerm (1 - divisorZeroIndex₀_val p) n) := by
  classical
  have hsq : Summable fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2 := by
    have h := summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
    rw [← riemannXi_eq_Complex_riemannXi] at h
    exact h
  set s : Set (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :=
    {p | ‖divisorZeroIndex₀_val p‖ ≤ 2} with hs
  have hfin : s.Finite :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := riemannXi) (U := Set.univ) 2 (by simp)
  rw [← summable_subtype_and_compl (s := s) (f := fun p =>
    liTerm (divisorZeroIndex₀_val p) n + liTerm (1 - divisorZeroIndex₀_val p) n)]
  constructor
  · haveI : Finite s := hfin.to_subtype
    exact Summable.of_finite
  · apply Summable.of_norm_bounded
      (g := fun p : {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) // p ∈ sᶜ} =>
        (n : ℝ) ^ 2 * 8 ^ n * (‖divisorZeroIndex₀_val p.1‖⁻¹ ^ 2))
    · simpa only [Function.comp_apply] using
        (hsq.subtype (fun x => x ∈ sᶜ)).mul_left ((n : ℝ) ^ 2 * 8 ^ n)
    · intro p
      have h2 : 2 ≤ ‖divisorZeroIndex₀_val p.1‖ := by
        have h := p.2
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, hs] at h
        linarith
      simpa only [← inv_pow] using norm_liTerm_add_one_sub_le h2 n


set_option maxHeartbeats 1000000 in
/-- A continuous function is eventually bounded near a point. -/
theorem eventually_norm_le_of_continuousAt {g : ℂ → ℂ} {c : ℂ} (hg : ContinuousAt g c) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 c, ‖g z‖ ≤ B := by
  refine ⟨‖g c‖ + 1, ?_⟩
  have hlt := hg.norm.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℂ => ‖g c‖ + 1) c)
    (by linarith)
  filter_upwards [hlt] with z hz
  exact le_of_lt hz

set_option maxHeartbeats 1000000 in
/-- If `f` agrees with an analytic function on a punctured neighbourhood of `c`, then
    `f` is bounded there. -/
theorem eventually_bound_of_eventuallyEq_analyticAt {f g : ℂ → ℂ} {c : ℂ}
    (hg : AnalyticAt ℂ g c) (heq : f =ᶠ[𝓝[≠] c] g) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 c, z ≠ c → ‖f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := eventually_norm_le_of_continuousAt hg.continuousAt
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_nhdsWithin_iff.mp heq] with z hBz heqz hzc
  rw [heqz hzc]
  exact hBz

set_option maxHeartbeats 1000000 in
private theorem analyticAt_finset_sum_of_analyticAt {ι : Type*}
    (S : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ}
    (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) c) :
    AnalyticAt ℂ (fun u : ℂ => ∑ i ∈ S, f i u) c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) c := analyticAt_const
      simpa using h
  | insert a S ha ih =>
      have h1 : AnalyticAt ℂ (f a) c := hf a (Finset.mem_insert_self a S)
      have h2 : AnalyticAt ℂ (fun u : ℂ => ∑ i ∈ S, f i u) c :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum := h1.add h2
      refine hsum.congr (Filter.EventuallyEq.of_eq ?_)
      funext u
      simp [Finset.sum_insert ha]

set_option maxHeartbeats 1000000 in
private theorem analyticAt_const_div_sub (a x : ℂ) {s : ℂ} (hs : s ≠ x) :
    AnalyticAt ℂ (fun u : ℂ => a / (u - x)) s := by
  have h : AnalyticAt ℂ (fun u : ℂ => u - x) s := analyticAt_id.sub analyticAt_const
  exact analyticAt_const.div h (sub_ne_zero.mpr hs)

set_option maxHeartbeats 1000000 in
private theorem analyticAt_const_div_id (a : ℂ) {s : ℂ} (hs : s ≠ 0) :
    AnalyticAt ℂ (fun u : ℂ => a / u) s := by
  exact analyticAt_const.div analyticAt_id hs

set_option maxHeartbeats 1000000 in
private theorem analyticOrderNatAt_riemannXi_eq_riemannZeta_of_nontrivialZero
    {ρ : ℂ} (hρ : FortyTwoI.Analytic.NontrivialZero ρ) :
    analyticOrderNatAt riemannXi ρ = analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨hζ, hρ1, hre1, hre2⟩ := hρ
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hre1
    simp at hre1
  let F : ℂ → ℂ := fun s => (1 / 2 : ℂ) * s * (s - 1) * Complex.Gammaℝ s
  have hFdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro s hs
    have hgamma : DifferentiableAt ℂ Complex.Gammaℝ s := by
      rw [show Complex.Gammaℝ = fun z : ℂ =>
          (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
        funext Complex.Gammaℝ_def]
      refine DifferentiableAt.mul ?_ ?_
      · exact DifferentiableAt.cpow (differentiableAt_const _) (by fun_prop)
          (Or.inl (by simpa using Real.pi_pos))
      · refine DifferentiableAt.comp s (Complex.differentiableAt_Gamma (s / 2) (fun m hm => ?_))
          (differentiableAt_id.div_const 2)
        have hre := congrArg Complex.re hm
        simp at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hs' : 0 < s.re := hs
        linarith
    have hpoly : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * z * (z - 1)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).mul
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (hpoly.mul hgamma).differentiableWithinAt
  have hF : AnalyticAt ℂ F ρ :=
    hFdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre1)
  have hFne : F ρ ≠ 0 := by
    have hρsub : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hρ0) hρsub)
      (Complex.Gammaℝ_ne_zero_of_re_pos hre1)
  have hζan : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hxi_eq : riemannXi =ᶠ[𝓝 ρ] (fun s => F s * riemannZeta s) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [isOpen_ne.mem_nhds hρ0, isOpen_ne.mem_nhds hρ1,
      hopen.mem_nhds hre1] with s hs0 hs1 hres
    rw [riemannXi_eq hs0 hs1]
    have hdef := riemannZeta_def_of_ne_zero hs0
    have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hres
    change (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s = F s * riemannZeta s
    rw [hdef]
    unfold F
    field_simp
  have hord0 : analyticOrderAt F ρ = 0 := by
    rw [analyticOrderAt_eq_zero]
    exact Or.inr hFne
  have hord : analyticOrderAt riemannXi ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hxi_eq]
    have hprod : analyticOrderAt (F * riemannZeta) ρ =
        analyticOrderAt F ρ + analyticOrderAt riemannZeta ρ :=
      analyticOrderAt_mul hF hζan
    rw [show (fun s => F s * riemannZeta s) = F * riemannZeta from rfl, hprod, hord0, zero_add]
  unfold analyticOrderNatAt
  rw [hord]

set_option maxHeartbeats 1000000 in
/-- Away from the exceptional set, `perronPhiRaw S` is analytic. -/
theorem analyticAt_perronPhiRaw_of_ne
    {S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))} {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsS : ∀ p ∈ S, s ≠ divisorZeroIndex₀_val p)
    (hζ : riemannZeta s ≠ 0) :
    AnalyticAt ℂ (perronPhiRaw S) s := by
  classical
  have hfun : perronPhiRaw S = fun u =>
      -logDeriv riemannZeta u / u -
        (∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
          (u - divisorZeroIndex₀_val p)) -
        (u - 1)⁻¹ - (-logDeriv riemannZeta 0) / u := by
    funext u
    unfold perronPhiRaw
    rw [perronZ_sum_terms]
    ring
  rw [hfun]
  have hana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have hld : AnalyticAt ℂ (fun u => logDeriv riemannZeta u) s := by
    have h := hana.deriv.div hana hζ
    change AnalyticAt ℂ (deriv riemannZeta / riemannZeta) s
    exact h
  refine AnalyticAt.sub (AnalyticAt.sub (AnalyticAt.sub ?_ ?_) ?_) ?_
  · exact hld.neg.div analyticAt_id (by simpa using hs0)
  · exact analyticAt_finset_sum_of_analyticAt (S := S)
      (f := fun p => fun u : ℂ => perronCoeff (divisorZeroIndex₀_val p) /
        (u - divisorZeroIndex₀_val p))
      (fun p hp => analyticAt_const_div_sub _ _ (hsS p hp))
  · exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs1)
  · exact analyticAt_const.div analyticAt_id (by simpa using hs0)

set_option maxHeartbeats 1000000 in
/-- The raw remainder is locally analytic (away from its own pole) at `0` after
    subtracting the Perron pole. -/
theorem perronPhiRaw_eventuallyEq_analyticAt_zero
    (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ perronPhiRaw S =ᶠ[𝓝[≠] 0] g := by
  classical
  set f : ℂ → ℂ := fun u => logDeriv riemannZeta u with hf
  have hana : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 (by simp)
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hld : AnalyticAt ℂ f 0 := by
    have h := hana.deriv.div hana hζ0
    change AnalyticAt ℂ (deriv riemannZeta / riemannZeta) 0
    exact h
  let g : ℂ → ℂ := fun s =>
    - dslope f 0 s -
      (∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
        (s - divisorZeroIndex₀_val p)) -
      1 / (s - 1)
  have hsum : AnalyticAt ℂ (fun s : ℂ =>
      ∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
        (s - divisorZeroIndex₀_val p)) 0 := by
    exact analyticAt_finset_sum_of_analyticAt (S := S)
      (f := fun p => fun u : ℂ => perronCoeff (divisorZeroIndex₀_val p) /
        (u - divisorZeroIndex₀_val p))
      (fun p _ => analyticAt_const_div_sub _ _
        (by simpa using (divisorZeroIndex₀_val_ne_zero p).symm))
  have hg : AnalyticAt ℂ g 0 := by
    have hterm : AnalyticAt ℂ (fun s : ℂ => 1 / (s - 1)) 0 :=
      analyticAt_const_div_sub 1 1 (by norm_num)
    exact AnalyticAt.sub (AnalyticAt.sub (AnalyticAt.neg (hld.dslope 0)) hsum) hterm
  refine ⟨g, hg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs0
  have hds : dslope f 0 s = (f s - f 0) / s := by
    have h := sub_smul_dslope f 0 s
    rw [sub_zero, smul_eq_mul] at h
    rw [eq_div_iff hs0]
    simpa [mul_comm] using h
  change perronPhiRaw S s = g s
  unfold perronPhiRaw
  rw [perronZ_sum_terms]
  change -f s / s - ((∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
      (s - divisorZeroIndex₀_val p)) + (-logDeriv riemannZeta 0) / s +
      1 / (s - 1)) = g s
  unfold g
  have hf0 : f 0 = logDeriv riemannZeta 0 := rfl
  rw [hds, hf0]
  field_simp [hs0]
  ring

set_option maxHeartbeats 1000000 in
/-- The raw remainder is locally analytic at `1` after subtracting the Perron pole
    `1/(s-1)`, using the Euler-Mascheroni Laurent expansion of `ζ'/ζ`. -/
theorem perronPhiRaw_eventuallyEq_analyticAt_one
    (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ perronPhiRaw S =ᶠ[𝓝[≠] 1] g := by
  classical
  obtain ⟨G, hG, -, hGl⟩ := exists_analyticAt_logDeriv_add_inv_sub
  let g : ℂ → ℂ := fun s =>
    - (G s + 1) / s -
      (∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
        (s - divisorZeroIndex₀_val p)) -
      (-logDeriv riemannZeta 0) / s
  have hsum : AnalyticAt ℂ (fun s : ℂ =>
      ∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
        (s - divisorZeroIndex₀_val p)) 1 := by
    exact analyticAt_finset_sum_of_analyticAt (S := S)
      (f := fun p => fun u : ℂ => perronCoeff (divisorZeroIndex₀_val p) /
        (u - divisorZeroIndex₀_val p))
      (fun p _ => analyticAt_const_div_sub _ _
        (fun h => divisorZeroIndex₀_riemannXi_val_ne_one p h.symm))
  have hg : AnalyticAt ℂ g 1 := by
    have hterm : AnalyticAt ℂ (fun s : ℂ => - (G s + 1) / s) 1 := by
      exact (hG.add analyticAt_const).neg.div analyticAt_id (by norm_num)
    have hterm2 : AnalyticAt ℂ (fun s : ℂ => (-logDeriv riemannZeta 0) / s) 1 :=
      analyticAt_const_div_id _ (by norm_num)
    exact AnalyticAt.sub (AnalyticAt.sub hterm hsum) hterm2
  refine ⟨g, hg, ?_⟩
  have hnear0 : ∀ᶠ s : ℂ in 𝓝[≠] 1, s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ∈ {y : ℂ | y ≠ 0}))
  filter_upwards [hGl, self_mem_nhdsWithin, hnear0] with s hGs hs1 hs0
  have hld : logDeriv riemannZeta s = G s - (s - 1)⁻¹ := by
    rw [hGs]
    ring
  change perronPhiRaw S s = g s
  unfold perronPhiRaw
  rw [perronZ_sum_terms]
  change -logDeriv riemannZeta s / s - ((∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) /
      (s - divisorZeroIndex₀_val p)) + (-logDeriv riemannZeta 0) / s +
      1 / (s - 1)) = g s
  rw [hld]
  unfold g
  field_simp [hs0, sub_ne_zero.mpr hs1]
  ring

set_option maxHeartbeats 1000000 in
/-- At a zero `c` of `ζ` whose entire multiplicity fiber is included in `S`, the
    raw remainder extends analytically across `c`: the `m/(s-c)` pole of `ζ'/ζ`
    cancels against the `m` copies of the zero index in `S`. -/
theorem perronPhiRaw_eventuallyEq_analyticAt_zero_point
    {S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ))}
    {z w : ℂ} {p0 : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)}
    (hp0 : p0 ∈ S)
    (hSall : ∀ q : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      divisorZeroIndex₀_val q ∈ Complex.Rectangle z w → q ∈ S)
    (hrect : divisorZeroIndex₀_val p0 ∈ Complex.Rectangle z w) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (divisorZeroIndex₀_val p0) ∧
      perronPhiRaw S =ᶠ[𝓝[≠] divisorZeroIndex₀_val p0] g := by
  classical
  set c : ℂ := divisorZeroIndex₀_val p0 with hcdef
  have hc0 : c ≠ 0 := divisorZeroIndex₀_val_ne_zero p0
  have hc1 : c ≠ 1 := divisorZeroIndex₀_riemannXi_val_ne_one p0
  have hζc : riemannZeta c = 0 :=
    (divisorZeroIndex₀_riemannXi_val_nontrivialZero p0).1
  set m : ℕ := analyticOrderNatAt riemannZeta c with hm
  obtain ⟨h, hhan, hprinc⟩ := exists_analyticAt_logDeriv_sub hζc hc1
  let FC : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :=
    S.filter (fun q => divisorZeroIndex₀_val q = c)
  let Rest : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :=
    S.filter (fun q => divisorZeroIndex₀_val q ≠ c)
  have hFC : FC = divisorZeroIndex₀_fiberFinset (f := riemannXi) c := by
    ext q
    rw [Finset.mem_filter, mem_divisorZeroIndex₀_fiberFinset]
    constructor
    · rintro ⟨-, hq⟩; exact hq
    · intro hq
      exact ⟨hSall q (by rw [hq]; exact hrect), hq⟩
  have hcard : FC.card = m := by
    rw [hFC]
    have hξ := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
      (f := riemannXi) differentiable_riemannXi hc0
    exact hξ.trans (by
      simpa [hcdef, hm] using
        analyticOrderNatAt_riemannXi_eq_riemannZeta_of_nontrivialZero
          (divisorZeroIndex₀_riemannXi_val_nontrivialZero p0))
  have hcoeffc : perronCoeff c = -(1 / c) := by
    simp [perronCoeff, hc0, hc1]
  let g : ℂ → ℂ := fun s =>
    (m : ℂ) / (c * s) - h s / s -
      (∑ q ∈ Rest, perronCoeff (divisorZeroIndex₀_val q) /
        (s - divisorZeroIndex₀_val q)) -
      (-logDeriv riemannZeta 0) / s - 1 / (s - 1)
  have hRest : AnalyticAt ℂ (fun s : ℂ =>
      ∑ q ∈ Rest, perronCoeff (divisorZeroIndex₀_val q) /
        (s - divisorZeroIndex₀_val q)) c := by
    exact analyticAt_finset_sum_of_analyticAt (S := Rest)
      (f := fun q => fun u : ℂ => perronCoeff (divisorZeroIndex₀_val q) /
        (u - divisorZeroIndex₀_val q))
      (fun q hq => by
        have hqc : divisorZeroIndex₀_val q ≠ c := (Finset.mem_filter.mp hq).2
        exact analyticAt_const_div_sub _ _ (Ne.symm hqc))
  have hg : AnalyticAt ℂ g c := by
    have hterm1 : AnalyticAt ℂ (fun s : ℂ => (m : ℂ) / (c * s)) c := by
      have hden : AnalyticAt ℂ (fun s : ℂ => c * s) c := analyticAt_const.mul analyticAt_id
      exact analyticAt_const.div hden (by simpa using mul_ne_zero hc0 hc0)
    have hterm2 : AnalyticAt ℂ (fun s : ℂ => h s / s) c := hhan.div analyticAt_id hc0
    have hterm3 : AnalyticAt ℂ (fun s : ℂ => (-logDeriv riemannZeta 0) / s) c :=
      analyticAt_const_div_id _ hc0
    have hterm4 : AnalyticAt ℂ (fun s : ℂ => 1 / (s - 1)) c :=
      analyticAt_const_div_sub 1 1 (by intro h; exact hc1 h)
    exact (((hterm1.sub hterm2).sub hRest).sub hterm3).sub hterm4
  refine ⟨g, hg, ?_⟩
  have hnear0 : ∀ᶠ s in 𝓝[≠] c, s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hc0)
  have hnear1 : ∀ᶠ s in 𝓝[≠] c, s ≠ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hc1)
  filter_upwards [hprinc, self_mem_nhdsWithin, hnear0, hnear1] with s hpr hsne hs0 hs1
  have hld : logDeriv riemannZeta s = h s + (m : ℂ) / (s - c) := by
    rw [← sub_eq_iff_eq_add]
    exact hpr
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := S) (p := fun q : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      divisorZeroIndex₀_val q = c)
    (f := fun q : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      perronCoeff (divisorZeroIndex₀_val q) * (s - divisorZeroIndex₀_val q)⁻¹)
  have hfib : (∑ q ∈ FC, perronCoeff (divisorZeroIndex₀_val q) *
      (s - divisorZeroIndex₀_val q)⁻¹) =
      (m : ℂ) * ((-(1 / c)) * (s - c)⁻¹) := by
    calc (∑ q ∈ FC, perronCoeff (divisorZeroIndex₀_val q) *
          (s - divisorZeroIndex₀_val q)⁻¹)
        = ∑ q ∈ FC, (-(1 / c)) * (s - c)⁻¹ := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqval : divisorZeroIndex₀_val q = c := (Finset.mem_filter.mp hq).2
          rw [hqval, hcoeffc]
      _ = (FC.card : ℂ) * ((-(1 / c)) * (s - c)⁻¹) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (m : ℂ) * ((-(1 / c)) * (s - c)⁻¹) := by rw [hcard]
  change perronPhiRaw S s = g s
  unfold perronPhiRaw
  rw [perronZ_sum_terms]
  change -logDeriv riemannZeta s / s -
      ((∑ q ∈ S, perronCoeff (divisorZeroIndex₀_val q) *
        (s - divisorZeroIndex₀_val q)⁻¹) +
        (-logDeriv riemannZeta 0) / s + 1 / (s - 1)) = g s
  rw [← hsplit]
  change -logDeriv riemannZeta s / s -
      (((∑ q ∈ FC, perronCoeff (divisorZeroIndex₀_val q) *
        (s - divisorZeroIndex₀_val q)⁻¹) +
        (∑ q ∈ Rest, perronCoeff (divisorZeroIndex₀_val q) *
        (s - divisorZeroIndex₀_val q)⁻¹)) +
        (-logDeriv riemannZeta 0) / s + 1 / (s - 1)) = g s
  rw [hfib, hld]
  unfold g Rest
  field_simp [hs0, hs1, hc0, sub_ne_zero.mpr hsne]
  ring

set_option maxHeartbeats 1000000 in
/-- A zero of `ξ` at a nonzero point is the value of some zero index of `ξ`. -/
private theorem exists_divisorZeroIndex₀_val_eq_of_riemannXi_eq_zero
    {x : ℂ} (hx0 : x ≠ 0) (hξ : riemannXi x = 0) :
    ∃ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      divisorZeroIndex₀_val p = x := by
  have hnot_top : analyticOrderAt riemannXi x ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    exact false_of_frequently_zero_xi (h.filter_mono nhdsWithin_le_nhds).frequently
  have hcast : (analyticOrderNatAt riemannXi x : ℕ∞) = analyticOrderAt riemannXi x :=
    Nat.cast_analyticOrderNatAt hnot_top
  have hordAt : analyticOrderAt riemannXi x ≠ 0 := by
    intro h0
    rcases analyticOrderAt_eq_zero.mp h0 with hnotan | hxne
    · exact hnotan (differentiable_riemannXi.analyticAt x)
    · exact hxne hξ
  have hnat : analyticOrderNatAt riemannXi x ≠ 0 := by
    intro h0
    apply hordAt
    rw [← hcast, h0]
    rfl
  have hcard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    (f := riemannXi) differentiable_riemannXi hx0
  have hpos : 0 < (divisorZeroIndex₀_fiberFinset (f := riemannXi) x).card := by
    rw [hcard]
    exact Nat.pos_of_ne_zero hnat
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  refine ⟨p, ?_⟩
  exact (mem_divisorZeroIndex₀_fiberFinset (f := riemannXi) x p).1 hp

set_option maxHeartbeats 1000000 in
/-- In the closed left half-plane but to the right of `-2`, a zero of `ζ` is a
    zero of `ξ`. -/
private theorem riemannXi_eq_zero_of_riemannZeta_eq_zero
    {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hre : -1 ≤ x.re)
    (hζ : riemannZeta x = 0) : riemannXi x = 0 := by
  by_cases hpos : 0 < x.re
  · have hΛ : completedRiemannZeta x = 0 := by
      have hdef := riemannZeta_def_of_ne_zero hx0
      rw [hζ] at hdef
      have hG : Complex.Gammaℝ x ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
      exact (div_eq_zero_iff.mp hdef.symm).resolve_right hG
    rw [riemannXi_eq hx0 hx1, hΛ, mul_zero]
  · have hle : x.re ≤ 0 := le_of_not_gt hpos
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζ
    rw [hn] at hre
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp
    rw [hre'] at hre
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

set_option maxHeartbeats 1000000 in
/-- Patch a function at finitely many points where it has analytic local
    extensions: on a set where it is analytic off those points, it agrees off
    them with a holomorphic function. -/
theorem exists_holomorphicOn_of_finite_analytic_extensions
    {s : Set ℂ} {f : ℂ → ℂ} (E : Finset ℂ)
    (hE : ∀ c ∈ E, ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ f =ᶠ[𝓝[≠] c] g)
    (haway : ∀ x ∈ s \ (E : Set ℂ), AnalyticAt ℂ f x) :
    ∃ g : ℂ → ℂ, HolomorphicOn g s ∧ Set.EqOn f g (s \ (E : Set ℂ)) := by
  classical
  let gext : ∀ c ∈ E, ℂ → ℂ := fun c hc => Classical.choose (hE c hc)
  have hgext_an : ∀ c hc, AnalyticAt ℂ (gext c hc) c := fun c hc =>
    (Classical.choose_spec (hE c hc)).1
  have hgext_eq : ∀ c hc, f =ᶠ[𝓝[≠] c] gext c hc := fun c hc =>
    (Classical.choose_spec (hE c hc)).2
  let G : ℂ → ℂ := fun z => if hz : z ∈ E then gext z hz z else f z
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    have hGan : AnalyticAt ℂ G x := by
      by_cases hxE : x ∈ E
      · have hlocal : G =ᶠ[𝓝 x] gext x hxE := by
          have hclosed : IsClosed ((E.erase x : Finset ℂ) : Set ℂ) :=
            (Finset.finite_toSet _).isClosed
          have havoid : ∀ᶠ z in 𝓝 x, z ∉ ((E.erase x : Finset ℂ) : Set ℂ) :=
            hclosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [havoid, eventually_nhdsWithin_iff.mp (hgext_eq x hxE)] with z hzavoid hzeq
          by_cases hzx : z = x
          · subst hzx
            simp [G, hxE]
          · have hzE : z ∉ E := by
              intro hz
              exact hzavoid (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hz⟩))
            simp [G, hzE, hzeq hzx]
        exact (hgext_an x hxE).congr hlocal.symm
      · have hxset : x ∈ s \ (E : Set ℂ) := ⟨hx, hxE⟩
        have hclosed : IsClosed ((E : Finset ℂ) : Set ℂ) := (Finset.finite_toSet _).isClosed
        have hG_eq : G =ᶠ[𝓝 x] f := by
          filter_upwards [hclosed.isOpen_compl.mem_nhds (by simpa using hxE)] with z hz
          have hzE : z ∉ E := by simpa using hz
          simp [G, hzE]
        exact (haway x hxset).congr hG_eq.symm
    exact hGan.differentiableAt.differentiableWithinAt
  · intro z hz
    have hzE : z ∉ E := hz.2
    simp [G, hzE]

set_option maxHeartbeats 1000000 in
/-- The finitely many zero indices of `ξ` lying in the closed rectangle. -/
noncomputable def rectanglePerronZ (z w : ℂ) :
    Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) := by
  classical
  exact (finite_riemannXi_zeroIndex₀_mem_rectangle z w).toFinset

theorem mem_rectanglePerronZ {z w : ℂ}
    {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)} :
    p ∈ rectanglePerronZ z w ↔ divisorZeroIndex₀_val p ∈ Complex.Rectangle z w := by
  classical
  rw [rectanglePerronZ, Set.Finite.mem_toFinset]
  rfl

/-- The exceptional points of the Perron remainder in a rectangle: the two
    explicit poles `0`, `1` and the zero values in the rectangle. -/
noncomputable def perronExceptionSet (z w : ℂ) : Finset ℂ :=
  insert 0 (insert 1 ((rectanglePerronZ z w).image divisorZeroIndex₀_val))

set_option maxHeartbeats 1000000 in
/-- At every exceptional point, the raw Perron remainder agrees off the point
    with an analytic function. -/
theorem eventuallyEq_analyticAt_perronPhiRaw_on_exceptionSet (z w : ℂ) :
    ∀ c ∈ perronExceptionSet z w,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧
        perronPhiRaw (rectanglePerronZ z w) =ᶠ[𝓝[≠] c] g := by
  classical
  intro c hc
  simp only [perronExceptionSet, Finset.mem_insert, Finset.mem_image] at hc
  rcases hc with rfl | rfl | ⟨p, hp, rfl⟩
  · exact perronPhiRaw_eventuallyEq_analyticAt_zero _
  · exact perronPhiRaw_eventuallyEq_analyticAt_one _
  · refine perronPhiRaw_eventuallyEq_analyticAt_zero_point
      (S := rectanglePerronZ z w) (z := z) (w := w) hp ?_ ?_
    · intro q hq
      exact (mem_rectanglePerronZ).mpr hq
    · exact (mem_rectanglePerronZ).mp hp

set_option maxHeartbeats 1000000 in
/-- **Holomorphy of the stitched Perron remainder.** For a rectangle whose left
    side is `re = -1` and right side is `re = 2`, the raw remainder extends
    holomorphically over all its exceptional points. -/
theorem exists_perronPhi_holomorphic {z w : ℂ} (hzre : z.re = -1) (hwre : w.re = 2)
    (him : z.im ≤ w.im) :
    ∃ φ : ℂ → ℂ, HolomorphicOn φ (Complex.Rectangle z w) ∧
      Set.EqOn (perronPhiRaw (rectanglePerronZ z w)) φ
        (Complex.Rectangle z w \ (perronExceptionSet z w : Set ℂ)) := by
  classical
  let S := rectanglePerronZ z w
  have hSall : ∀ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      divisorZeroIndex₀_val p ∈ Complex.Rectangle z w → p ∈ S := by
    intro p hp
    exact (mem_rectanglePerronZ).mpr hp
  have haway : ∀ x ∈ (Complex.Rectangle z w) \ (perronExceptionSet z w : Set ℂ),
      AnalyticAt ℂ (perronPhiRaw S) x := by
    intro x hx
    have hxrect := hx.1
    have hxnotE : x ∉ perronExceptionSet z w := hx.2
    have hx0 : x ≠ 0 := by
      intro h
      apply hxnotE
      subst h
      simp [perronExceptionSet]
    have hx1 : x ≠ 1 := by
      intro h
      apply hxnotE
      subst h
      simp [perronExceptionSet]
    have hxS : ∀ p ∈ S, x ≠ divisorZeroIndex₀_val p := by
      intro p hp hxp
      apply hxnotE
      have hmem : x ∈ (insert 0 (insert 1 (S.image divisorZeroIndex₀_val)) : Finset ℂ) := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨p, hp, hxp.symm⟩
      simpa [perronExceptionSet] using hmem
    have hζ : riemannZeta x ≠ 0 := by
      intro hζ
      have hmem := (mem_Rect (by rw [hzre, hwre]; norm_num) him x).mp hxrect
      have hxre : -1 ≤ x.re := by
        have hzle : z.re ≤ x.re := hmem.1
        rwa [hzre] at hzle
      have hxi : riemannXi x = 0 :=
        riemannXi_eq_zero_of_riemannZeta_eq_zero hx0 hx1 hxre hζ
      obtain ⟨p, hpval⟩ := exists_divisorZeroIndex₀_val_eq_of_riemannXi_eq_zero hx0 hxi
      have hpS : p ∈ S := hSall p (by rw [hpval]; exact hxrect)
      apply hxnotE
      have hmemE : x ∈ (insert 0 (insert 1 (S.image divisorZeroIndex₀_val)) : Finset ℂ) := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨p, hpS, hpval⟩
      simpa [perronExceptionSet] using hmemE
    exact analyticAt_perronPhiRaw_of_ne (S := S) hx0 hx1 hxS hζ
  exact exists_holomorphicOn_of_finite_analytic_extensions (perronExceptionSet z w)
    (eventuallyEq_analyticAt_perronPhiRaw_on_exceptionSet z w) haway

set_option maxHeartbeats 1000000 in
/-- On the rectangle with corners `-1 - t i` and `2 + t i`, a border point has
    imaginary part `±t` or real part `-1`, `2`. -/
private theorem mem_rectangleBorder_neg_one_two (t : ℝ) {c : ℂ}
    (hb : c ∈ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I)) :
    c.im = -t ∨ c.im = t ∨ c.re = -1 ∨ c.re = 2 := by
  by_contra hcon
  push Not at hcon
  rw [RectangleBorder] at hb
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff] at hb
  have h1 : c.im ≠ -t := hcon.1
  have h2 : c.im ≠ t := hcon.2.1
  have h3 : c.re ≠ -1 := hcon.2.2.1
  have h4 : c.re ≠ 2 := hcon.2.2.2
  simp [h1, h2, h3, h4] at hb

set_option maxHeartbeats 1000000 in
/-- The values of zero indices of `ξ` in the band
    `|Im ρ| ∈ [T - 1/2, T + 3/2]` inside the comparison rectangle
    `[-1 - (T+1)i, 2 + (T+1)i]`. -/
noncomputable def perronBandZ (T : ℝ) : Finset ℂ := by
  classical
  exact ((rectanglePerronZ (-1 - (T + 1) * Complex.I) (2 + (T + 1) * Complex.I)).filter
    (fun p => |(divisorZeroIndex₀_val p).im| ∈ Set.Icc (T - 1/2) (T + 3/2))).image
    divisorZeroIndex₀_val

set_option maxHeartbeats 1000000 in
/-- A zero index of `ξ` whose value lies on the border of a Perron rectangle
    belongs to the comparison band set. -/
theorem mem_perronBandZ_of_mem_rectangleBorder {T t : ℝ} (hT : 5 ≤ T)
    (ht1 : T ≤ t) (ht2 : t ≤ T + 1)
    {p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)}
    (hrect : divisorZeroIndex₀_val p ∈
      Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I))
    (hborder : divisorZeroIndex₀_val p ∈
      RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I)) :
    divisorZeroIndex₀_val p ∈ perronBandZ T := by
  classical
  set ρ : ℂ := divisorZeroIndex₀_val p with hρdef
  have hnt : FortyTwoI.Analytic.NontrivialZero ρ :=
    divisorZeroIndex₀_riemannXi_val_nontrivialZero p
  obtain ⟨-, -, hre0, hre1⟩ := hnt
  have ht0 : 0 < t := by linarith
  have him : ρ.im = -t ∨ ρ.im = t := by
    have h := mem_rectangleBorder_neg_one_two t hborder
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
    · exfalso; linarith
  have hband : |ρ.im| ∈ Set.Icc (T - 1/2) (T + 3/2) := by
    rcases him with h | h
    · rw [h, abs_neg, abs_of_pos ht0]
      exact ⟨by linarith, by linarith⟩
    · rw [h, abs_of_pos ht0]
      exact ⟨by linarith, by linarith⟩
  have hcomp : ρ ∈ Complex.Rectangle (-1 - (T + 1) * Complex.I)
      (2 + (T + 1) * Complex.I) := by
    have hsub : Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I) ⊆
        Complex.Rectangle (-1 - (T + 1) * Complex.I) (2 + (T + 1) * Complex.I) := by
      refine RectSubRect' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> linarith
    exact hsub hrect
  have hpS : p ∈ rectanglePerronZ (-1 - (T + 1) * Complex.I) (2 + (T + 1) * Complex.I) :=
    (mem_rectanglePerronZ).mpr hcomp
  rw [perronBandZ, Finset.mem_image]
  refine ⟨p, Finset.mem_filter.mpr ⟨hpS, ?_⟩, hρdef.symm⟩
  simpa [hρdef] using hband

set_option maxHeartbeats 1000000 in
/-- **A height avoiding the Perron border.** For every `T ≥ 5`, there is
    `t ∈ [T, T+1]` such that the rectangle `[-1 - it, 2 + it]` avoids every
    zero of `ξ` in the comparison band, and hence avoids the exceptional set
    `perronExceptionSet` of the Perron stitching. -/
theorem exists_height_avoiding_perron_border {T : ℝ} (hT : 5 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ c ∈ perronExceptionSet (-1 - t * Complex.I) (2 + t * Complex.I),
        c ∉ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I) := by
  classical
  have hZ : ∀ ρ ∈ perronBandZ T, FortyTwoI.Analytic.NontrivialZero ρ := by
    intro ρ hρ
    simp only [perronBandZ, Finset.mem_image, Finset.mem_filter] at hρ
    obtain ⟨p, ⟨-, _⟩, rfl⟩ := hρ
    exact divisorZeroIndex₀_riemannXi_val_nontrivialZero p
  have hwin : ∀ ρ ∈ perronBandZ T,
      |ρ.im| ∈ Set.Icc (T - 1/2) (T + 3/2) := by
    intro ρ hρ
    simp only [perronBandZ, Finset.mem_image, Finset.mem_filter] at hρ
    obtain ⟨p, ⟨-, hpband⟩, rfl⟩ := hρ
    exact hpband
  obtain ⟨t, ht1, ht2, hgood⟩ :=
    exists_height_avoiding_border hT (perronBandZ T) hZ hwin
  refine ⟨t, ht1, ht2, ?_⟩
  have ht0 : 0 < t := by linarith
  intro c hc hborder
  simp only [perronExceptionSet, Finset.mem_insert, Finset.mem_image] at hc
  rcases hc with rfl | rfl | ⟨p, hp, rfl⟩
  · have h := mem_rectangleBorder_neg_one_two t hborder
    rcases h with h | h | h | h
    · simp at h; linarith
    · simp at h; linarith
    · norm_num at h
    · norm_num at h
  · have h := mem_rectangleBorder_neg_one_two t hborder
    rcases h with h | h | h | h
    · simp at h; linarith
    · simp at h; linarith
    · norm_num at h
    · norm_num at h
  · have hrect : divisorZeroIndex₀_val p ∈
        Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I) :=
      (mem_rectanglePerronZ).mp hp
    have hband := mem_perronBandZ_of_mem_rectangleBorder hT ht1 ht2 hrect hborder
    exact hgood (divisorZeroIndex₀_val p) hband hborder

set_option maxHeartbeats 1000000 in
/-- The coefficient residue theorem at a height already known to avoid the
    Perron border: the exact principal-part expansion of the rectangle integral
    of `-ζ'/ζ(s) · x^s / s`. -/
theorem perron_rectangle_residue_at {T t : ℝ} (hT : 5 ≤ T) (ht1 : T ≤ t)
    (ht2 : t ≤ T + 1)
    (hborder : ∀ c ∈ perronExceptionSet (-1 - t * Complex.I) (2 + t * Complex.I),
      c ∉ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I))
    {x : ℂ} (hx : x ≠ 0) :
    RectangleIntegral
      (fun s : ℂ => -logDeriv riemannZeta s * x ^ s / s)
      (-1 - t * Complex.I) (2 + t * Complex.I) =
    2 * Real.pi * Complex.I *
      (((perronZ (rectanglePerronZ (-1 - t * Complex.I) (2 + t * Complex.I))).filter
          (· ∈ Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I))).map
        (fun ρ => perronCoeff ρ * x ^ ρ)).sum := by
  classical
  set z : ℂ := -1 - t * Complex.I with hz
  set w : ℂ := 2 + t * Complex.I with hw
  have ht0 : 0 < t := by linarith
  have hre : z.re ≤ w.re := by simp [z, w]; norm_num
  have him : z.im ≤ w.im := by simp [z, w]; linarith
  have hzre : z.re = -1 := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  set S := rectanglePerronZ z w with hS
  have hE : ∀ c ∈ perronExceptionSet z w, c ∉ RectangleBorder z w := by
    simpa [z, w] using hborder
  obtain ⟨φ, hφholo, hφeq⟩ :=
    exists_perronPhi_holomorphic (z := z) (w := w) hzre hwre him
  have hh : HolomorphicOn (fun s : ℂ => x ^ s) (Complex.Rectangle z w) := by
    intro s hs
    exact ((differentiableAt_id (x := s)).const_cpow (Or.inl hx)).differentiableWithinAt
  have hZmult : ∀ ρ ∈ perronZ S, ρ ∉ RectangleBorder z w := by
    intro ρ hρ
    have hmem := hρ
    unfold perronZ at hmem
    rw [Multiset.mem_add, Multiset.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩ | h01
    · have hpS : p ∈ S := Finset.mem_val.mp hp
      have hrect : divisorZeroIndex₀_val p ∈ Complex.Rectangle z w :=
        (mem_rectanglePerronZ).mp hpS
      intro hborderρ
      have hband : divisorZeroIndex₀_val p ∈ perronBandZ T :=
        mem_perronBandZ_of_mem_rectangleBorder hT ht1 ht2 hrect hborderρ
      have hmemE : divisorZeroIndex₀_val p ∈ perronExceptionSet z w := by
        simp only [perronExceptionSet, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨p, hpS, rfl⟩)
      exact hE (divisorZeroIndex₀_val p) hmemE hborderρ
    · intro hb
      have h0or1 : ρ = 0 ∨ ρ = 1 := by
        simpa using h01
      rcases h0or1 with rfl | rfl
      · exact hE 0 (by simp [perronExceptionSet]) hb
      · exact hE 1 (by simp [perronExceptionSet]) hb
  have hint := rectangleIntegral_multiset_sum_smul_inv_sub_add_mul
    (z := z) (w := w) hre him hφholo hh (perronZ S) perronCoeff hZmult
  have hcongr : Set.EqOn
      (fun s : ℂ => -logDeriv riemannZeta s * x ^ s / s)
      (fun s : ℂ =>
        (((perronZ S).map fun ρ => perronCoeff ρ * (s - ρ)⁻¹).sum + φ s) * x ^ s)
      (RectangleBorder z w) := by
    intro s hsborder
    have hsnotE : s ∉ perronExceptionSet z w := fun h => hE s h hsborder
    have hsrect : s ∈ Complex.Rectangle z w :=
      rectangleBorder_subset_rectangle z w hsborder
    have hφs : φ s = perronPhiRaw S s :=
      (hφeq ⟨hsrect, hsnotE⟩).symm
    change -logDeriv riemannZeta s * x ^ s / s =
      (((perronZ S).map fun ρ => perronCoeff ρ * (s - ρ)⁻¹).sum + φ s) * x ^ s
    rw [perron_residue_identity S s x, hφs]
  exact (RectangleIntegral_congr hcongr).trans hint

set_option maxHeartbeats 1000000 in
/-- **The Perron rectangle residue theorem.** For `T ≥ 5` and `x ≠ 0`, choose
    `t ∈ [T, T+1]` avoiding the border zeros. Then the coefficient residue
    theorem applied to the stitched Perron remainder gives the exact
    principal-part expansion of the rectangle integral of
    `-ζ'/ζ(s) · x^s / s`. -/
theorem perron_rectangle_residue {T : ℝ} (hT : 5 ≤ T) {x : ℂ} (hx : x ≠ 0) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      RectangleIntegral
        (fun s : ℂ => -logDeriv riemannZeta s * x ^ s / s)
        (-1 - t * Complex.I) (2 + t * Complex.I) =
      2 * Real.pi * Complex.I *
        (((perronZ (rectanglePerronZ (-1 - t * Complex.I) (2 + t * Complex.I))).filter
            (· ∈ Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I))).map
          (fun ρ => perronCoeff ρ * x ^ ρ)).sum := by
  obtain ⟨t, ht1, ht2, hborder⟩ := exists_height_avoiding_perron_border hT
  exact ⟨t, ht1, ht2, perron_rectangle_residue_at hT ht1 ht2 hborder hx⟩

end PerronStitching

section ExplicitFormulaAssembly

open Classical Complex.Hadamard
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
/-- **A Perron good height with both the border and the segment bound.** For
    `T ≥ 20` there is `t ∈ [T, T+1]` separated from every zero of `ζ` within `4`
    of the height, so the rectangle border avoids all exceptional points and
    `ζ'/ζ` is bounded by `C (log T + 1)^2` on the segment `im s = t`,
    `-1 ≤ re s ≤ 2`. -/
theorem exists_perron_good_height :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      (∀ c ∈ perronExceptionSet (-1 - t * Complex.I) (2 + t * Complex.I),
        c ∉ RectangleBorder (-1 - t * Complex.I) (2 + t * Complex.I)) ∧
      (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = t →
        ‖logDeriv riemannZeta s‖ ≤ C * (Real.log T + 1) ^ 2) ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - t| ≤ 4 → ρ.im ≠ t) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count_six
  obtain ⟨Cseg, hCsegpos, hCseg⟩ := exists_norm_logDeriv_le_of_sep
  refine ⟨Cseg * (16 * K + 9) * 2, by positivity, fun T hT => ?_⟩
  set c : ℂ := 2 + T * Complex.I with hc
  set R : ℝ := 6 with hR
  have hR0 : (0:ℝ) < R := by rw [hR]; norm_num
  have hT10 : (10:ℝ) ≤ T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hcne : (1:ℂ) ∉ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have him : (1 - c).im = -T := by simp [hc]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (6:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (6:ℝ) = Real.sqrt (6^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R) := by
    intro z hz
    have hzne : z ≠ 1 := fun hh => hcne (hh ▸ hz)
    exact analyticOn_riemannZeta z (by simpa using hzne)
  have hmero : MeromorphicOn riemannZeta (Metric.closedBall c R) := hana.meromorphicOn
  set D : Function.locallyFinsuppWithin (Metric.closedBall c R) ℤ :=
    MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) with hD
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  let Z : Finset ℂ := hfin.toFinset
  have hDnn : ∀ u, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall c R
    · rw [hD]
      beta_reduce
      rw [MeromorphicOn.divisor_apply hmero hu, WithTop.untop₀_nonneg]
      exact (hana u hu).meromorphicOrderAt_nonneg
    · rw [hD]
      beta_reduce
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hcardZ : (Z.card : ℝ) ≤ K * (Real.log T + 1) := by
    have h1 : (Z.card : ℝ) = ∑ u ∈ Z, (1:ℝ) := by simp
    rw [h1]
    refine (Finset.sum_le_sum (f := fun _ => (1:ℝ)) (g := fun u => (D u : ℝ))
      (fun u hu => ?_)).trans ?_
    · have huSupp : u ∈ D.support := by
        rw [← hfin.coe_toFinset]
        exact hu
      have hDne : D u ≠ 0 := Function.mem_support.mp huSupp
      have hDpos : (1:ℤ) ≤ D u := by
        have := hDnn u
        omega
      exact_mod_cast hDpos
    · have hcast : (∑ u ∈ Z, (D u : ℝ)) = ((∑ u ∈ Z, D u : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      have hsumEq : ∑ u ∈ Z, D u = ∑ᶠ u, D u := by
        exact (finsum_eq_sum_of_support_subset (f := D) (by rw [hfin.coe_toFinset])).symm
      rw [hsumEq]
      simpa [hD, hR] using hK' T hT10
  have hlogTlogleft : Real.log T ≤ Real.log (T + 1/2) :=
    Real.log_le_log hT0 (by linarith)
  have hcardZh : (Z.card : ℝ) ≤ K * (Real.log (T + 1/2) + 1) :=
    hcardZ.trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
  set δ : ℝ := 1 / (8 * (K * (Real.log (T + 1/2) + 1) + 1)) with hδ
  have hδ0 : (0:ℝ) < δ := by
    rw [hδ]
    apply one_div_pos.mpr
    have hlogpos : (0:ℝ) ≤ Real.log (T + 1/2) :=
      Real.log_nonneg (by linarith)
    positivity
  obtain ⟨t, ht1, ht2, hsepZ⟩ := exists_good_height_of_card hK T (by linarith) Z hcardZh
  have hsepAll : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - t| ≤ 4 →
      δ ≤ |ρ.im - t| := by
    intro ρ hzero him
    have hmemZ : ρ ∈ Z := by
      have hneim : ρ.im ≠ 0 := by
        have hb := abs_le.mp him
        linarith
      obtain ⟨hζ, hne, hre1, hre2⟩ := nontrivialZero_of_zero_im_ne hzero hneim
      have hball : ρ ∈ Metric.closedBall c R := by
        rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
        have hre : (ρ - c).re = ρ.re - 2 := by simp [hc]
        have himc : (ρ - c).im = ρ.im - T := by simp [hc]
        rw [hre, himc, hR, Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
        have h2 : (ρ.im - T) ^ 2 ≤ 25 := by
          have htT : |ρ.im - t| + |t - T| ≤ 5 := by
            have := abs_le.mp him
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - T)]
            linarith
          have hdist : |ρ.im - T| ≤ 5 := by
            calc |ρ.im - T| = |(ρ.im - t) + (t - T)| := by ring_nf
              _ ≤ |ρ.im - t| + |t - T| := abs_add_le _ _
              _ ≤ 5 := htT
          have := abs_le.mp hdist
          nlinarith
        nlinarith
      have hone : (1:ℤ) ≤ MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) ρ :=
        one_le_divisor_closedBall hR0 hcne hball hzero
      have hsupp : ρ ∈ D.support := by
        rw [hD]
        exact Function.mem_support.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hone))
      show ρ ∈ hfin.toFinset
      rw [Set.Finite.mem_toFinset]
      exact hsupp
    have h := hsepZ ρ hmemZ
    simpa [hδ, abs_sub_comm] using h
  refine ⟨t, ht1, ht2, ?_, ?_, ?_⟩
  · intro c' hc' hb
    simp only [perronExceptionSet, Finset.mem_insert, Finset.mem_image] at hc'
    rcases hc' with rfl | rfl | ⟨p, hp, rfl⟩
    · have h := mem_rectangleBorder_neg_one_two t hb
      rcases h with h | h | h | h
      · simp at h; linarith
      · simp at h; linarith
      · norm_num at h
      · norm_num at h
    · have h := mem_rectangleBorder_neg_one_two t hb
      rcases h with h | h | h | h
      · simp at h; linarith
      · simp at h; linarith
      · norm_num at h
      · norm_num at h
    · set ρ : ℂ := divisorZeroIndex₀_val p with hρ
      have hnt : FortyTwoI.Analytic.NontrivialZero ρ :=
        divisorZeroIndex₀_riemannXi_val_nontrivialZero p
      obtain ⟨hζ, -, hre1, hre2⟩ := hnt
      have h := mem_rectangleBorder_neg_one_two t hb
      rcases h with h | h | h | h
      · -- `ρ.im = -t`; conjugate to `t`
        have hconjζ : riemannZeta (starRingEnd ℂ ρ) = 0 := by
          rw [riemannZeta_conj, hζ, map_zero]
        have hconjim : ((starRingEnd ℂ) ρ).im = t := by
          rw [Complex.conj_im, h]
          ring
        have him0 : |((starRingEnd ℂ) ρ).im - t| ≤ 4 := by
          rw [hconjim]; norm_num
        have hsep := hsepAll (starRingEnd ℂ ρ) hconjζ him0
        rw [hconjim, sub_self, abs_zero] at hsep
        linarith
      · have him0 : |ρ.im - t| ≤ 4 := by rw [h]; norm_num
        have hsep := hsepAll ρ hζ him0
        rw [h, sub_self, abs_zero] at hsep
        linarith
      · linarith
      · linarith
  · intro s hs1 hs2 hsim
    have hseg := hCseg t (by linarith) δ hδ0
      (fun ρ hzero him => by
        simpa [abs_sub_comm] using hsepAll ρ hzero (by simpa [abs_sub_comm] using him))
      s hs1 hs2 hsim
    have hloghalf : Real.log (T + 1/2) ≤ Real.log T + 1 := by
      calc Real.log (T + 1/2) ≤ Real.log (2 * T) :=
            Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Real.log T := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
            linarith
        _ = Real.log T + 1 := by ring
    have hlogT0 : (0:ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlogT1 : (0:ℝ) ≤ Real.log T + 1 := by linarith
    have hinv : 1 / δ = 8 * (K * (Real.log (T + 1/2) + 1) + 1) := by
      rw [hδ]
      field_simp
    have htwo : 1 + 1 / δ ≤ (16 * K + 9) * (Real.log T + 1) := by
      rw [hinv]
      have hKhalf : K * (Real.log (T + 1/2) + 1) ≤ 2 * K * (Real.log T + 1) := by
        have := mul_le_mul_of_nonneg_left (by linarith : Real.log (T + 1/2) + 1 ≤ 2 * (Real.log T + 1)) hK.le
        linarith
      have h1le : (1:ℝ) ≤ Real.log T + 1 := by linarith
      have : (0:ℝ) ≤ K := hK.le
      nlinarith [hlogT1, hKhalf, h1le]
    have htlog : Real.log t + 1 ≤ 2 * (Real.log T + 1) := by
      have ht2T : t ≤ 2 * T := by nlinarith
      have hlogt : Real.log t ≤ Real.log T + 1 := by
        calc Real.log t ≤ Real.log (2 * T) := Real.log_le_log (by linarith) ht2T
          _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + Real.log T := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
              linarith
          _ = Real.log T + 1 := by ring
      linarith
    calc ‖logDeriv riemannZeta s‖
        ≤ Cseg * (Real.log t + 1) * (1 + 1 / δ) := hseg
      _ ≤ Cseg * (2 * (Real.log T + 1)) * ((16 * K + 9) * (Real.log T + 1)) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left htlog hCsegpos.le
          · exact htwo
          · positivity
          · positivity
      _ = Cseg * (16 * K + 9) * 2 * (Real.log T + 1) ^ 2 := by ring
  · intro ρ hzero him hρim
    have hsep := hsepAll ρ hzero him
    rw [hρim, sub_self, abs_zero] at hsep
    linarith

noncomputable def perronGoodHeight (T : ℝ) : ℝ :=
  if hT : 20 ≤ T then
    Classical.choose ((Classical.choose_spec exists_perron_good_height).2 T hT)
  else 0

theorem perronGoodHeight_spec {T : ℝ} (hT : 20 ≤ T) :
    T ≤ perronGoodHeight T ∧ perronGoodHeight T ≤ T + 1 ∧
      (∀ c ∈ perronExceptionSet (-1 - perronGoodHeight T * Complex.I)
          (2 + perronGoodHeight T * Complex.I),
        c ∉ RectangleBorder (-1 - perronGoodHeight T * Complex.I)
          (2 + perronGoodHeight T * Complex.I)) ∧
      (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = perronGoodHeight T →
        ‖logDeriv riemannZeta s‖ ≤
          Classical.choose exists_perron_good_height * (Real.log T + 1) ^ 2) ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im - perronGoodHeight T| ≤ 4 →
        ρ.im ≠ perronGoodHeight T) := by
  unfold perronGoodHeight
  rw [dif_pos hT]
  exact Classical.choose_spec ((Classical.choose_spec exists_perron_good_height).2 T hT)

theorem perronGoodHeight_segment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im = perronGoodHeight T →
        ‖logDeriv riemannZeta s‖ ≤ C * (Real.log T + 1) ^ 2 := by
  refine ⟨Classical.choose exists_perron_good_height,
    (Classical.choose_spec exists_perron_good_height).1, fun T hT s hs1 hs2 hsim =>
      (perronGoodHeight_spec hT).2.2.2.1 s hs1 hs2 hsim⟩

/-- The truncated Perron zero sum at the good height: the real part of
    `Σ_{ρ in [-1-it, 2+it]} x^ρ/ρ - (-ζ'/ζ(0))`. For `T < 20` it is defined to be
    zero (the small-height Perron error is absorbed separately). -/
noncomputable def perronZeroSum (x T : ℝ) : ℝ :=
  if hT : 20 ≤ T then
    let t := perronGoodHeight T
    let z : ℂ := -1 - t * Complex.I
    let w : ℂ := 2 + t * Complex.I
    (∑ p ∈ rectanglePerronZ z w,
        (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)).re -
      (perronCoeff 0).re
  else 0

set_option maxHeartbeats 1000000 in
theorem perron_rectangle_residue_sum_eq {t x : ℝ} (ht : 0 < t) :
    let z : ℂ := -1 - t * Complex.I
    let w : ℂ := 2 + t * Complex.I
    (((perronZ (rectanglePerronZ z w)).filter (· ∈ Complex.Rectangle z w)).map
        (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum =
      (x : ℂ) + perronCoeff 0 -
        ∑ p ∈ rectanglePerronZ z w,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p) := by
  intro z w
  set S := rectanglePerronZ z w with hS
  have hrect : ∀ ρ ∈ perronZ S, ρ ∈ Complex.Rectangle z w := by
    intro ρ hρ
    unfold perronZ at hρ
    rw [Multiset.mem_add, Multiset.mem_map] at hρ
    rcases hρ with ⟨p, hp, rfl⟩ | h01
    · exact (mem_rectanglePerronZ).mp (Finset.mem_val.mp hp)
    · have h0or1 : ρ = 0 ∨ ρ = 1 := by simpa using h01
      rcases h0or1 with rfl | rfl
      · rw [Complex.Rectangle, Complex.mem_reProdIm]
        simp [z, w, Set.mem_uIcc, Set.mem_Icc, ht.le]
      · rw [Complex.Rectangle, Complex.mem_reProdIm]
        simp [z, w, Set.mem_uIcc, Set.mem_Icc, ht.le]
  have hfilter : (perronZ S).filter (· ∈ Complex.Rectangle z w) = perronZ S :=
    Multiset.filter_eq_self.mpr hrect
  rw [hfilter]
  have hsum : ((perronZ S).map (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum =
      (∑ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) *
          (x : ℂ) ^ (divisorZeroIndex₀_val p)) +
        perronCoeff 0 + perronCoeff 1 * (x : ℂ) := by
    unfold perronZ
    rw [Multiset.map_add, Multiset.sum_add]
    have hmult : (S.val.map divisorZeroIndex₀_val).map
        (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ) =
        S.val.map (fun p => perronCoeff (divisorZeroIndex₀_val p) *
          (x : ℂ) ^ (divisorZeroIndex₀_val p)) := by
      rw [Multiset.map_map]
      rfl
    rw [hmult, ← Finset.sum_eq_multiset_sum]
    have h01 : (Multiset.map (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ) ({0,1} : Multiset ℂ)).sum =
        perronCoeff 0 + perronCoeff 1 * (x : ℂ) := by simp
    rw [h01]
    ring
  rw [hsum]
  have hzero : ∀ p ∈ S, perronCoeff (divisorZeroIndex₀_val p) *
      (x : ℂ) ^ (divisorZeroIndex₀_val p) =
      -((x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)) := by
    intro p hp
    set ρ := divisorZeroIndex₀_val p
    have hnt : FortyTwoI.Analytic.NontrivialZero ρ :=
      divisorZeroIndex₀_riemannXi_val_nontrivialZero p
    obtain ⟨-, hne1, hre1, hre2⟩ := hnt
    have hρ0 : ρ ≠ 0 := by
      intro h0
      rw [h0] at hre1
      simp at hre1
    have hρ1 : ρ ≠ 1 := hne1
    simp only [perronCoeff, if_neg hρ0, if_neg hρ1]
    ring
  rw [Finset.sum_congr rfl hzero]
  have hc1 : perronCoeff 1 = 1 := by simp [perronCoeff]
  rw [hc1, Finset.sum_neg_distrib]
  ring

theorem perronZeroSum_eq_residue {x T : ℝ} (hx : (x : ℂ) ≠ 0) (hT : 20 ≤ T) :
    let t := perronGoodHeight T
    let z : ℂ := -1 - t * Complex.I
    let w : ℂ := 2 + t * Complex.I
    perronZeroSum x T =
      x - ((((perronZ (rectanglePerronZ z w)).filter (· ∈ Complex.Rectangle z w)).map
        (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum).re := by
  intro t z w
  have hspec := perronGoodHeight_spec hT
  have ht0 : 0 < t := by linarith [hspec.1]
  have hsumeq := perron_rectangle_residue_sum_eq (t := t) (x := x) ht0
  dsimp only at hsumeq ⊢
  have hRe : ((((perronZ (rectanglePerronZ z w)).filter
        (· ∈ Complex.Rectangle z w)).map
        (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum).re =
      x + (perronCoeff 0).re -
        (∑ p ∈ rectanglePerronZ z w,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) /
            (divisorZeroIndex₀_val p)).re := by
    rw [show ((((perronZ (rectanglePerronZ z w)).filter
        (· ∈ Complex.Rectangle z w)).map
        (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum) =
      (x : ℂ) + perronCoeff 0 -
        ∑ p ∈ rectanglePerronZ z w,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) /
            (divisorZeroIndex₀_val p) from hsumeq]
    simp [Complex.add_re, Complex.sub_re]
  unfold perronZeroSum
  rw [dif_pos hT]
  dsimp only
  linarith

set_option maxHeartbeats 2000000 in
/-- **Moving the Perron right edge from `2` to `c = 1 + 1/log x`.** For `x ≥ e`
    and a good height `t`, `ζ'/ζ` is holomorphic in the strip `c ≤ re s ≤ 2`, so
    the rectangle integral is unchanged when the right edge is moved to `c`. -/
theorem perron_rectangle_deform {T x : ℝ} (hT : 20 ≤ T) (hx : Real.exp 1 ≤ x) :
    let t := perronGoodHeight T
    let c := 1 + 1 / Real.log x
    RectangleIntegral
        (fun s : ℂ => -logDeriv riemannZeta s * (x : ℂ) ^ s / s)
        (-1 - t * Complex.I) (2 + t * Complex.I) =
      RectangleIntegral
        (fun s : ℂ => -logDeriv riemannZeta s * (x : ℂ) ^ s / s)
        (-1 - t * Complex.I) (c + t * Complex.I) := by
  intro t c
  have ht_eq : t = perronGoodHeight T := rfl
  have hspec := perronGoodHeight_spec hT
  obtain ⟨ht1, ht2, hborder, hseg, hsep⟩ := hspec
  have he1 : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : (1:ℝ) < x := lt_of_lt_of_le he1 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hx0ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogx0 : (0:ℝ) < Real.log x := by linarith
  have hc1 : (1:ℝ) < c := by
    have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx0
    linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx0]
      exact hlogx
    linarith
  have ht0 : (0:ℝ) < t := by linarith
  have hs1 : (10:ℝ) ≤ t := by linarith
  set z : ℂ := -1 - t * Complex.I with hz
  set w : ℂ := 2 + t * Complex.I with hw
  set u : ℂ := c + t * Complex.I with hu
  set v : ℂ := c - t * Complex.I with hv
  set f : ℂ → ℂ := fun s => -logDeriv riemannZeta s * (x : ℂ) ^ s / s with hfdef
  -- continuity on the outer border of the big rectangle
  have hcontBorder : ContinuousOn f (RectangleBorder z w) := by
    intro s hs
    have hb := mem_rectangleBorder_neg_one_two t hs
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hb
      rcases hb with h | h | h | h <;> simp at h <;> linarith
    have hs1c : s ≠ 1 := by
      intro h1
      rw [h1] at hb
      rcases hb with h | h | h | h <;> simp at h <;> linarith
    have hz_ne : riemannZeta s ≠ 0 := by
      intro hzero
      rcases hb with him | him | hre | hre
      · have hconjζ : riemannZeta (starRingEnd ℂ s) = 0 := by
          rw [riemannZeta_conj, hzero, map_zero]
        have hconjim : ((starRingEnd ℂ) s).im = t := by
          rw [Complex.conj_im, him]
          ring
        have him0 : |((starRingEnd ℂ) s).im - perronGoodHeight T| ≤ 4 := by
          rw [hconjim, ht_eq]
          norm_num
        exact hsep (starRingEnd ℂ s) hconjζ him0 (by simpa [ht_eq] using hconjim)
      · have him0 : |s.im - perronGoodHeight T| ≤ 4 := by
          rw [him, ht_eq]
          norm_num
        exact hsep s hzero him0 (by simpa [ht_eq] using him)
      · obtain ⟨n, hn⟩ :=
          (riemannZeta_eq_zero_iff_of_re_nonpos (by rw [hre]; norm_num)).mp hzero
        have hre' := congrArg Complex.re hn
        simp at hre'
        rw [hre] at hre'
        have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      · exact riemannZeta_ne_zero_of_one_le_re (by rw [hre]; norm_num) hzero
    have hana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1c)
    have hcontLog : ContinuousAt (logDeriv riemannZeta) s :=
      (hana.deriv.continuousAt).div hana.continuousAt hz_ne
    have hpowDiff : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      (differentiableAt_id (x := s)).const_cpow (Or.inl hx0ne)
    have hcontPow : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) s := hpowDiff.continuousAt
    exact ((hcontLog.neg.mul hcontPow).div continuousAt_id hs0).continuousWithinAt
  have hfInt : RectangleBorderIntegrable f z w :=
    hcontBorder.rectangleBorder_integrable
  have ha : c ∈ Set.uIcc (-1 : ℝ) 2 := by
    rw [Set.mem_uIcc]
    exact Or.inl ⟨by linarith, hc2⟩
  have hsplit : RectangleIntegral f z w = RectangleIntegral f z u + RectangleIntegral f v w := by
    have h := RectangleIntegralHSplit'
      (f := f) (a := c) (x₀ := (-1 : ℝ)) (x₁ := (2 : ℝ))
      (y₀ := -t) (y₁ := t) ha (by simpa [z, w, sub_eq_add_neg] using hfInt)
    simpa [z, w, u, v, sub_eq_add_neg] using h
  have hholo : HolomorphicOn f (Complex.Rectangle v w) := by
    intro s hs
    have hsre : 1 < s.re := by
      have hmem := hs
      rw [Complex.Rectangle, Complex.mem_reProdIm] at hmem
      have hvr : v.re = c := by simp [v]
      have hwr : w.re = 2 := by simp [w]
      have h1 : s.re ∈ Set.uIcc c 2 := by simpa [hvr, hwr] using hmem.1
      rw [Set.mem_uIcc] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    have hs1c : s ≠ 1 := by
      intro h1
      rw [h1] at hsre
      norm_num at hsre
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hsre
      norm_num at hsre
    have hana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1c)
    have hz_ne : riemannZeta s ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by linarith) 
    have hlogDiff : DifferentiableAt ℂ (logDeriv riemannZeta) s := by
      simpa [logDeriv, Pi.div_apply] using (hana.deriv.div hana hz_ne).differentiableAt
    have hpowDiff : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      (differentiableAt_id (x := s)).const_cpow (Or.inl hx0ne)
    exact (((hlogDiff.neg).mul hpowDiff).div (differentiableAt_id) hs0).differentiableWithinAt
  have hzero : RectangleIntegral f v w = 0 :=
    HolomorphicOn.vanishesOnRectangle (U := Complex.Rectangle v w) hholo subset_rfl
  rw [hsplit, hzero, add_zero]

set_option maxHeartbeats 1000000 in
/-- The same horizontal-segment bound at the lower height `-t`: conjugation
    symmetry of `‖ζ'/ζ‖` gives the same estimate. -/
theorem norm_intervalIntegral_logDeriv_mul_cpow_div_le_lower
    {x B t c : ℝ} (hx : 1 < x) (ht : 0 < t) (hB0 : 0 ≤ B)
    (hc1 : -1 ≤ c)
    (hB : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta (σ + t * Complex.I)‖ ≤ B) :
    ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ - t * Complex.I)) *
        (x : ℂ) ^ (σ - t * Complex.I) / (σ - t * Complex.I)‖ ≤
      B * x ^ c * (c + 1) / t := by
  have hx0 : (0:ℝ) < x := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * x ^ c / t) ?_).trans_eq ?_
  · intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    obtain ⟨hσ1, hσ2⟩ := hσ
    have hσ2le : σ ≤ c := by rcases hσ2 with h | h <;> linarith
    have h1 : ‖logDeriv riemannZeta (σ - t * Complex.I)‖ ≤ B := by
      have hconj : (σ : ℂ) - t * Complex.I = starRingEnd ℂ ((σ : ℂ) + t * Complex.I) := by
        apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
      rw [hconj, norm_logDeriv_riemannZeta_conj]
      exact hB σ (by linarith) hσ2le
    have h2 : ‖(x : ℂ) ^ (σ - t * Complex.I)‖ = x ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    have h3 : t ≤ ‖(σ : ℂ) - t * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((σ : ℂ) - t * Complex.I)
      simpa [abs_of_pos ht, abs_neg] using this
    have h4 : x ^ σ ≤ x ^ c := (Real.rpow_le_rpow_left_iff hx).mpr hσ2le
    calc ‖(-logDeriv riemannZeta (σ - t * Complex.I)) *
          (x : ℂ) ^ (σ - t * Complex.I) / ((σ : ℂ) - t * Complex.I)‖
        = ‖logDeriv riemannZeta (σ - t * Complex.I)‖ *
            ‖(x : ℂ) ^ (σ - t * Complex.I)‖ / ‖(σ : ℂ) - t * Complex.I‖ := by
          rw [norm_div, norm_mul, norm_neg]
      _ = ‖logDeriv riemannZeta (σ - t * Complex.I)‖ * x ^ σ /
            ‖(σ : ℂ) - t * Complex.I‖ := by rw [h2]
      _ ≤ B * x ^ c / t := by
          have hnum : ‖logDeriv riemannZeta (σ - t * Complex.I)‖ * x ^ σ ≤ B * x ^ c :=
            mul_le_mul h1 h4 (by positivity) (by positivity)
          have hN : 0 ≤ B * x ^ c := mul_nonneg hB0 (by positivity)
          have hNt : 0 ≤ B * x ^ c / t := div_nonneg hN ht.le
          have hkey : (B * x ^ c / t) * t ≤ (B * x ^ c / t) * ‖(σ : ℂ) - t * Complex.I‖ :=
            mul_le_mul_of_nonneg_left h3 hNt
          have hid : (B * x ^ c / t) * t = B * x ^ c := by field_simp
          have hne : (σ : ℂ) - t * Complex.I ≠ 0 := by
            intro h
            have him := congrArg Complex.im h
            simp at him
            linarith
          rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
          rw [← hid] at hnum
          exact hnum.trans hkey
  · rw [show c - (-1) = c + 1 by ring, abs_of_nonneg (by linarith : (0:ℝ) ≤ c + 1)]
    ring

set_option maxHeartbeats 2000000 in
/-- **The two horizontal-segment contributions at a chosen Perron good height.**
    For `T ≥ 20` and `x ≥ e`, both the upper and lower horizontal edges from
    `re = -1` to `c = 1 + 1/log x` are `O(x (log T + 1)² / T)`. -/
theorem perron_horizontal_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∀ x : ℝ, Real.exp 1 ≤ x →
      let t := perronGoodHeight T
      let c := 1 + 1 / Real.log x
      ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ + t * Complex.I)) *
          (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I)‖ ≤
        C * x * (Real.log T + 1) ^ 2 / T ∧
      ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ - t * Complex.I)) *
          (x : ℂ) ^ (σ - t * Complex.I) / (σ - t * Complex.I)‖ ≤
        C * x * (Real.log T + 1) ^ 2 / T := by
  set C₁ : ℝ := Classical.choose exists_perron_good_height with hC₁
  have hC₁pos : (0:ℝ) < C₁ := (Classical.choose_spec exists_perron_good_height).1
  refine ⟨C₁ * 3 * Real.exp 1, by positivity, fun T hT x hx => ?_⟩
  intro t c
  have ht_eq : t = perronGoodHeight T := rfl
  have he1 : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : (1:ℝ) < x := lt_of_lt_of_le he1 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogx0 : (0:ℝ) < Real.log x := by linarith
  have hc1 : -1 ≤ c := by
    have : 0 ≤ 1 / Real.log x := one_div_nonneg.mpr (le_of_lt hlogx0)
    linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx0]; exact hlogx
    linarith
  have hc3 : c + 1 ≤ 3 := by linarith
  have hspec := perronGoodHeight_spec hT
  obtain ⟨ht1, ht2, -, hseg, -⟩ := hspec
  have ht0 : (0:ℝ) < t := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hB0 : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 := by positivity
  have hB : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c →
      ‖logDeriv riemannZeta (σ + t * Complex.I)‖ ≤ C₁ * (Real.log T + 1) ^ 2 := by
    intro σ hσ1 hσ2
    exact hseg ((σ : ℂ) + t * Complex.I) (by simpa using hσ1)
      (by simpa using (by linarith : σ ≤ 2)) (by simp [ht_eq])
  have hxc : x ^ c = x * Real.exp 1 := by
    rw [show c = 1 + 1 / Real.log x from rfl, Real.rpow_add hx0, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos hx0, one_div, mul_inv_cancel₀ hlogx0.ne']
  have hstepUpper : ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ + t * Complex.I)) *
        (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I)‖ ≤
      C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by
    have h := norm_intervalIntegral_logDeriv_mul_cpow_div_le hx1 ht0 hB0 hc1 hB
    rw [hxc] at h
    refine h.trans ?_
    have hA : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) := by positivity
    have hN : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) :=
      mul_nonneg hA (by linarith)
    have hstep1 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) / t ≤
        C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      nlinarith [hA, hc3]
    have hstep2 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t ≤
        C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by
      have hN3 : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 := by positivity
      have h12 : (1:ℝ) / t ≤ 1 / T := one_div_le_one_div_of_le hT0 ht1
      calc C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t
          = (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / t) := by ring
        _ ≤ (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / T) :=
            mul_le_mul_of_nonneg_left h12 hN3
        _ = C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by ring
    exact hstep1.trans hstep2
  have hstepLower : ‖∫ σ in (-1)..c, (-logDeriv riemannZeta (σ - t * Complex.I)) *
        (x : ℂ) ^ (σ - t * Complex.I) / (σ - t * Complex.I)‖ ≤
      C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by
    have h := norm_intervalIntegral_logDeriv_mul_cpow_div_le_lower hx1 ht0 hB0 hc1 hB
    rw [hxc] at h
    refine h.trans ?_
    have hA : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) := by positivity
    have hN : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) :=
      mul_nonneg hA (by linarith)
    have hstep1 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * (c + 1) / t ≤
        C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      nlinarith [hA, hc3]
    have hstep2 : C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t ≤
        C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by
      have hN3 : (0:ℝ) ≤ C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 := by positivity
      have h12 : (1:ℝ) / t ≤ 1 / T := one_div_le_one_div_of_le hT0 ht1
      calc C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3 / t
          = (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / t) := by ring
        _ ≤ (C₁ * (Real.log T + 1) ^ 2 * (x * Real.exp 1) * 3) * (1 / T) :=
            mul_le_mul_of_nonneg_left h12 hN3
        _ = C₁ * 3 * Real.exp 1 * x * (Real.log T + 1) ^ 2 / T := by ring
    exact hstep1.trans hstep2
  exact ⟨hstepUpper, hstepLower⟩

lemma halfInteger_eq_floor_add_half {x : ℝ} (hx : 0 ≤ x)
    (hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) :
    x = (⌊x⌋₊ : ℝ) + 1 / 2 := by
  set N : ℕ := ⌊x⌋₊ with hN
  have hle : (N : ℝ) ≤ x := Nat.floor_le hx
  have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have h1 : (1 / 2 : ℝ) ≤ x - (N : ℝ) := by
    have := hhalf N
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
  have h2 : (1 / 2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) - x := by
    have := hhalf (N + 1)
    have hnonpos : x - ((N + 1 : ℕ) : ℝ) ≤ 0 := by
      push_cast
      linarith
    rwa [abs_of_nonpos hnonpos, neg_sub] at this
  push_cast at h2
  linarith

lemma harmonic_cast_eq_sum_Icc (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / (i : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_eq_sum_Icc (n := N))
  simpa [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

lemma sum_inv_dist_half_integer_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 (2 * N + 1),
        (1 : ℝ) / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  set x : ℝ := (N : ℝ) + 1 / 2 with hx
  set S : Finset ℕ := Finset.Icc 1 (2 * N + 1) with hS
  have hunion : S = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
    ext n
    simp only [hS, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha2
    simp only [Finset.mem_Icc] at ha ha2
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hleft : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)|) ≤
      2 * ((harmonic N : ℚ) : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)|)
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) / ((N : ℝ) + 1 - (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
          have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn2
          have hden1 : 0 < x - (n : ℝ) := by rw [hx]; linarith
          rw [abs_of_pos hden1]
          have hden2 : 0 < (N : ℝ) + 1 - (n : ℝ) := by linarith
          rw [div_le_div_iff₀ hden1 hden2]
          rw [hx]
          linarith
      _ = 2 * ((harmonic N : ℚ) : ℝ) := by
          have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N : ℝ) + 1 - (n : ℝ))) =
              ((harmonic N : ℚ) : ℝ) := by
            rw [harmonic_cast_eq_sum_Icc]
            refine Finset.sum_bij (fun n _ => N + 1 - n) ?_ ?_ ?_ ?_
            · intro n hn
              obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
              simp only [Finset.mem_Icc]
              omega
            · intro a ha b hb h
              obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
              obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
              omega
            · intro i hi
              obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
              refine ⟨N + 1 - i, ?_, ?_⟩
              · simp only [Finset.mem_Icc]
                omega
              · omega
            · intro n hn
              obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
              have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
                rw [Nat.cast_sub (by omega : n ≤ N + 1)]
                push_cast
                ring
              rw [hcast]
          rw [← hsum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          field_simp
  have hright : (∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)|) ≤
      2 * ((harmonic (N + 1) : ℚ) : ℝ) := by
    calc (∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)|)
        ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
            (2 : ℝ) / ((n : ℝ) - (N : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
          have hnge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
          have hden1 : 0 < (n : ℝ) - x := by rw [hx]; linarith
          have hden2 : 0 < (n : ℝ) - (N : ℝ) := by linarith
          rw [abs_sub_comm, abs_of_pos hden1]
          rw [div_le_div_iff₀ hden1 hden2]
          rw [hx]
          linarith
      _ = 2 * ((harmonic (N + 1) : ℚ) : ℝ) := by
          have hsum : (∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
              (1 : ℝ) / ((n : ℝ) - (N : ℝ))) =
              ((harmonic (N + 1) : ℚ) : ℝ) := by
            rw [harmonic_cast_eq_sum_Icc]
            refine Finset.sum_bij (fun n _ => n - N) ?_ ?_ ?_ ?_
            · intro n hn
              obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
              simp only [Finset.mem_Icc]
              omega
            · intro a ha b hb h
              obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
              obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
              omega
            · intro i hi
              obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
              refine ⟨i + N, ?_, ?_⟩
              · simp only [Finset.mem_Icc]
                omega
              · omega
            · intro n hn
              obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
              have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by
                rw [Nat.cast_sub (by omega : N ≤ n)]
              rw [hcast]
          rw [← hsum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          field_simp
  have hlogle : Real.log ((N : ℝ)) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log hNpos
    push_cast
    linarith
  have hH1 := harmonic_le_one_add_log N
  have hH2 := harmonic_le_one_add_log (N + 1)
  linarith

lemma half_abs_sub_one_le_abs_log {u : ℝ} (hlo : (1 / 2 : ℝ) ≤ u) (hhi : u ≤ 2) :
    |u - 1| / 2 ≤ |Real.log u| := by
  have hu0 : 0 < u := by linarith
  by_cases h1 : 1 ≤ u
  · have hinv : (1 : ℝ) / 2 ≤ 1 / u := one_div_le_one_div_of_le hu0 hhi
    have hlog_ge : 1 - 1 / u ≤ Real.log u := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu0)
      rw [one_div, Real.log_inv] at h
      rw [one_div]
      linarith
    have hfrac : (u - 1) / 2 ≤ (u - 1) / u := by
      have := mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr h1)
      field_simp at this ⊢
      linarith
    have hfrac2 : (u - 1) / u = 1 - 1 / u := by
      field_simp
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (Real.log_nonneg h1)]
    linarith
  · have hlt : u < 1 := lt_of_not_ge h1
    have hle1 : u ≤ 1 := le_of_lt hlt
    have hlog_ge : 1 - u ≤ -Real.log u := by
      have h := Real.log_le_sub_one_of_pos hu0
      linarith
    have hstep : (1 - u) / 2 ≤ 1 - u := by linarith
    have hnu : u - 1 = -(1 - u) := by ring
    have hlogneg : Real.log u ≤ 0 := Real.log_nonpos hu0.le hle1
    rw [hnu, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle1), abs_of_nonpos hlogneg]
    linarith

set_option maxHeartbeats 4000000 in
/-- **The near/far split of the TauCeti Perron error series.** For `x ≥ e`, at
    distance at least `1/2` from the integers, and any `T > 0`, the full Perron
    error series at `c = 1 + 1/log x` is `O(x log²x / T)`. -/
theorem perron_near_error_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
      (∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) → ∀ T : ℝ, 0 < T →
        let c := 1 + 1 / Real.log x
        (∑ n ∈ Finset.Icc 1 ⌈2 * x⌉₊,
          (ArithmeticFunction.vonMangoldt n : ℝ) *
            ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)))
          ≤ C * x * (Real.log x) ^ 2 / T := by
  obtain ⟨Cζ, hCζ, hCζ'⟩ := exists_norm_logDeriv_le_on_Ioc_one_two_real
  set C_A : ℝ := 2 * Cζ * Real.exp 1 / (Real.pi * Real.log 2) with hCA
  set C_B : ℝ := 384 / Real.pi with hCB
  have hCA0 : 0 < C_A := by positivity
  have hCB0 : 0 < C_B := by positivity
  refine ⟨C_A + C_B, by positivity, fun x hx hhalf T hT => ?_⟩
  dsimp only
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := lt_of_lt_of_le he1 hx
  have hx0 : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogx0 : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by
    have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx0
    rw [hcdef]; linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx0]; exact hlogx
    rw [hcdef]; linarith
  have hcpos : 0 < c := by linarith
  have hxN : x = (⌊x⌋₊ : ℝ) + 1 / 2 := halfInteger_eq_floor_add_half hx0.le hhalf
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := by
    apply Nat.le_floor
    exact le_of_lt hx1
  have hM : ⌈2 * x⌉₊ = 2 * N + 1 := by
    have h2x : 2 * x = ((2 * N + 1 : ℕ) : ℝ) := by
      rw [hxN]
      push_cast
      ring
    rw [h2x, Nat.ceil_natCast]
  have hMval : ((⌈2 * x⌉₊ : ℕ) : ℝ) = 2 * x := by
    rw [hM]
    rw [hxN]
    push_cast
    ring
  let S : Finset ℕ := Finset.Icc 1 ⌈2 * x⌉₊
  let term : ℕ → ℝ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℝ) *
      ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
  let A : Finset ℕ := S.filter (fun n => (n : ℝ) ≤ x / 2)
  let B : Finset ℕ := S.filter (fun n => ¬ (n : ℝ) ≤ x / 2)
  have hsplit : (∑ n ∈ A, term n) + (∑ n ∈ B, term n) = ∑ n ∈ S, term n :=
    Finset.sum_filter_add_sum_filter_not S (fun n => (n : ℝ) ≤ x / 2) term
  -- the analytic bounds on the logarithm derivative
  have hsummReal : Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
    have hc' : (1 : ℝ) < ((c : ℂ)).re := by simpa using hc1
    exact ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) hc').norm).congr
      (fun n => norm_term_vonMangoldt hc' n)
  have htsumEq : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) =
      ‖logDeriv riemannZeta (c : ℂ)‖ := vonMangoldt_sum_eq_norm_logDeriv hc1
  have hzetaBound : ‖logDeriv riemannZeta (c : ℂ)‖ ≤ 2 * Cζ * Real.log x := by
    have h := hCζ' c hc1 hc2
    have hsub : c - 1 = 1 / Real.log x := by
      rw [hcdef]; ring
    rw [hsub] at h
    have hdiv : Cζ / (1 / Real.log x) = Cζ * Real.log x := by
      field_simp
    rw [hdiv] at h
    have hmul : Cζ ≤ Cζ * Real.log x := by
      have := mul_le_mul_of_nonneg_left hlogx hCζ.le
      simpa using this
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    rw [hcdef, Real.rpow_add hx0, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos hx0, one_div, mul_inv_cancel₀ hlogx0.ne']
  have hxpow_nonneg : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le c
  -- region A: `n ≤ x/2`, where `x/n ≥ 2` and the logarithmic denominator is ≥ log 2
  have hA_bound : (∑ n ∈ A, term n) ≤ C_A * x * (Real.log x) ^ 2 / T := by
    have hA_each : ∀ n ∈ A, term n ≤
        (x ^ c / (Real.pi * T * Real.log 2)) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
      intro n hn
      obtain ⟨hnS, hnA⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnS
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnle2x : (n : ℝ) ≤ 2 * x := by
        have := hn2
        have hcast : (n : ℝ) ≤ ((⌈2 * x⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
        rwa [hMval] at hcast
      have hratio2 : (2 : ℝ) ≤ x / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        linarith
      have hlogu_ge : Real.log 2 ≤ Real.log (x / (n : ℝ)) :=
        Real.log_le_log (by norm_num) hratio2
      have hlogu_pos : 0 < Real.log (x / (n : ℝ)) :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogu_ge
      have hlogu_abs : |Real.log (x / (n : ℝ))| = Real.log (x / (n : ℝ)) :=
        abs_of_pos hlogu_pos
      have hpow_eq : (x / (n : ℝ)) ^ c = x ^ c / (n : ℝ) ^ c :=
        Real.div_rpow hx0.le hnpos.le c
      have hnum_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) *
          (x ^ c / (n : ℝ) ^ c) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (div_nonneg hxpow_nonneg (Real.rpow_nonneg hnpos.le c))
      have hden2 : 0 < Real.pi * T * Real.log 2 := by positivity
      have hden_le : Real.pi * T * Real.log 2 ≤ Real.pi * T * Real.log (x / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogu_ge (by positivity)
      have h1 : term n ≤
          ((ArithmeticFunction.vonMangoldt n : ℝ) * (x ^ c / (n : ℝ) ^ c)) /
            (Real.pi * T * Real.log 2) := by
        have heq : term n =
            ((ArithmeticFunction.vonMangoldt n : ℝ) * (x ^ c / (n : ℝ) ^ c)) /
              (Real.pi * T * Real.log (x / (n : ℝ))) := by
          simp only [term, hpow_eq]
          rw [hlogu_abs]
          ring
        rw [heq]
        exact div_le_div_of_nonneg_left hnum_nonneg hden2 hden_le
      refine h1.trans_eq ?_
      ring
    calc (∑ n ∈ A, term n)
        ≤ ∑ n ∈ A, (x ^ c / (Real.pi * T * Real.log 2)) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) :=
          Finset.sum_le_sum hA_each
      _ = (x ^ c / (Real.pi * T * Real.log 2)) *
            (∑ n ∈ A, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
          rw [Finset.mul_sum]
      _ ≤ (x ^ c / (Real.pi * T * Real.log 2)) * ‖logDeriv riemannZeta (c : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← htsumEq]
          refine Summable.sum_le_tsum A (fun n hn => ?_) hsummReal
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg n) c)
      _ ≤ (x ^ c / (Real.pi * T * Real.log 2)) * (2 * Cζ * Real.log x) := by
          exact mul_le_mul_of_nonneg_left hzetaBound (by positivity)
      _ = C_A * x * Real.log x / T := by
          rw [hxc]
          simp only [C_A]
          field_simp
      _ ≤ C_A * x * (Real.log x) ^ 2 / T := by
          have hCAx : 0 ≤ C_A * x / T := by positivity
          have hsq : Real.log x ≤ (Real.log x) ^ 2 := by
            have := hlogx
            nlinarith
          have hdenpos : 0 < T := hT
          calc C_A * x * Real.log x / T
              = (C_A * x / T) * Real.log x := by ring
            _ ≤ (C_A * x / T) * (Real.log x) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hCAx
            _ = C_A * x * (Real.log x) ^ 2 / T := by ring
  -- region B: `n > x/2`, where `1 ≤ x/n ≤ 2`, so half-distance gives the harmonic bound
  have hB_bound : (∑ n ∈ B, term n) ≤ C_B * x * (Real.log x) ^ 2 / T := by
    have hB_each : ∀ n ∈ B, term n ≤
        ((32 / Real.pi) * x * Real.log x / T) * (1 / |(x : ℝ) - (n : ℝ)|) := by
      intro n hn
      obtain ⟨hnS, hnB⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnS
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnle2x : (n : ℝ) ≤ 2 * x := by
        have := hn2
        have hcast : (n : ℝ) ≤ ((⌈2 * x⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
        rwa [hMval] at hcast
      have hnB' : x / 2 < (n : ℝ) := lt_of_not_ge hnB
      have hratio_lo : (1 / 2 : ℝ) ≤ x / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        linarith
      have hratio_hi : x / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnpos]
        linarith
      have hrat_ne : x / (n : ℝ) ≠ 1 := by
        intro heq
        have hxeq : x = (n : ℝ) := by
          field_simp at heq
          linarith
        have hdist := hhalf n
        rw [← hxeq, sub_self, abs_zero] at hdist
        norm_num at hdist
      set u : ℝ := x / (n : ℝ) with hu
      have hlog_lower := half_abs_sub_one_le_abs_log hratio_lo hratio_hi
      have hu_ne1 : u - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [hu] using hrat_ne)
      have habs_u_pos : 0 < |u - 1| := abs_pos.mpr hu_ne1
      have hlog_abs_pos : 0 < |Real.log u| := by
        have hpos : 0 < |u - 1| / 2 := by positivity
        linarith
      have hu_sub : |u - 1| = |x - (n : ℝ)| / (n : ℝ) := by
        have hrew : u - 1 = (x - (n : ℝ)) / (n : ℝ) := by
          simp only [hu]
          field_simp
        rw [hrew, abs_div, abs_of_pos hnpos]
      have hinvlog1 : (1 : ℝ) / |Real.log u| ≤ (2 * (n : ℝ)) / |x - (n : ℝ)| := by
        have hposhalf : 0 < |u - 1| / 2 := by positivity
        have h := one_div_le_one_div_of_le hposhalf hlog_lower
        have heq : 1 / (|u - 1| / 2) = (2 * (n : ℝ)) / |x - (n : ℝ)| := by
          rw [hu_sub]
          field_simp
        linarith
      have hdist_pos : 0 < |x - (n : ℝ)| := by
        have := hhalf n
        linarith
      have hinvlog2 : (1 : ℝ) / |Real.log u| ≤ (4 * x) / |x - (n : ℝ)| := by
        refine hinvlog1.trans ?_
        apply div_le_div_of_nonneg_right _ (le_of_lt hdist_pos)
        linarith
      have hpow_le4 : u ^ c ≤ 4 := by
        have h1 : u ^ c ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow (by linarith) hratio_hi hcpos.le
        have h2 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
        have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith
      have hΛ_le : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 2 * Real.log x := by
        have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h3 : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
          Real.log_le_log hnpos hnle2x
        have h4 : Real.log (2 * x) = Real.log 2 + Real.log x :=
          Real.log_mul (by norm_num) hx0.ne'
        have h5 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          linarith
        linarith
      have hdenpos : 0 < Real.pi * T * |Real.log (x / (n : ℝ))| := by
        have hu_eq : x / (n : ℝ) = u := rfl
        rw [hu_eq]
        positivity
      have hstepA : term n ≤
          (((2 * Real.log x) * 4) / (Real.pi * T)) * (1 / |Real.log u|) := by
        have hnum_le : (ArithmeticFunction.vonMangoldt n : ℝ) * u ^ c ≤
            (2 * Real.log x) * 4 :=
          mul_le_mul hΛ_le hpow_le4 (Real.rpow_nonneg (by linarith) c) (by positivity)
        calc term n
            = ((ArithmeticFunction.vonMangoldt n : ℝ) * u ^ c) /
                (Real.pi * T * |Real.log u|) := by
              simp only [term, hu]
              ring
          _ ≤ ((2 * Real.log x) * 4) / (Real.pi * T * |Real.log u|) :=
              div_le_div_of_nonneg_right hnum_le hdenpos.le
          _ = (((2 * Real.log x) * 4) / (Real.pi * T)) * (1 / |Real.log u|) := by
              field_simp
      have hstepB : (((2 * Real.log x) * 4) / (Real.pi * T)) * (1 / |Real.log u|) ≤
          ((32 / Real.pi) * x * Real.log x / T) * (1 / |(x : ℝ) - (n : ℝ)|) := by
        have h1 : (((2 * Real.log x) * 4) / (Real.pi * T)) * (1 / |Real.log u|) ≤
            (((2 * Real.log x) * 4) / (Real.pi * T)) * ((4 * x) / |x - (n : ℝ)|) := by
          apply mul_le_mul_of_nonneg_left hinvlog2 (by positivity)
        have h2 : (((2 * Real.log x) * 4) / (Real.pi * T)) * ((4 * x) / |x - (n : ℝ)|) =
            ((32 / Real.pi) * x * Real.log x / T) * (1 / |(x : ℝ) - (n : ℝ)|) := by
          field_simp
          ring
        exact h1.trans_eq h2
      exact hstepA.trans hstepB
    calc (∑ n ∈ B, term n)
        ≤ ∑ n ∈ B, ((32 / Real.pi) * x * Real.log x / T) * (1 / |(x : ℝ) - (n : ℝ)|) :=
          Finset.sum_le_sum hB_each
      _ = ((32 / Real.pi) * x * Real.log x / T) *
            (∑ n ∈ B, 1 / |(x : ℝ) - (n : ℝ)|) := by
          rw [Finset.mul_sum]
      _ ≤ ((32 / Real.pi) * x * Real.log x / T) *
            (∑ n ∈ S, 1 / |(x : ℝ) - (n : ℝ)|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n hn hnot => div_nonneg zero_le_one (abs_nonneg _))
      _ ≤ ((32 / Real.pi) * x * Real.log x / T) * (12 * Real.log x) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hceilN : ⌈2 * ((N : ℝ) + 1 / 2)⌉₊ = 2 * N + 1 := by
            have h2 : 2 * ((N : ℝ) + 1 / 2) = ((2 * N + 1 : ℕ) : ℝ) := by
              push_cast
              ring
            rw [h2, Nat.ceil_natCast]
          have hSsum : (∑ n ∈ S, (1 : ℝ) / |(x : ℝ) - (n : ℝ)|) =
              ∑ n ∈ Finset.Icc 1 (2 * N + 1),
                (1 : ℝ) / |((N : ℝ) + 1 / 2) - (n : ℝ)| := by
            have hxval : x = (N : ℝ) + 1 / 2 := by
              simpa [hNdef] using hxN
            simp only [S, hxval, hceilN]
          rw [hSsum]
          have hbase := sum_inv_dist_half_integer_le hN1
          have hNle : ((N : ℝ) + 1) ≤ 2 * x := by
            rw [hxN]; linarith
          have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hlogN : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log x + 1 := by
            have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * x) :=
                  Real.log_le_log hNpos hNle
              _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
              _ ≤ 1 + Real.log x := by
                  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
                  linarith
              _ = Real.log x + 1 := by ring
          linarith [hbase, hlogN, hlogx]
      _ = C_B * x * (Real.log x) ^ 2 / T := by
          simp only [C_B]
          field_simp
          ring
  change (∑ n ∈ S, term n) ≤ (C_A + C_B) * x * (Real.log x) ^ 2 / T
  rw [← hsplit]
  calc (∑ n ∈ A, term n) + (∑ n ∈ B, term n)
      ≤ C_A * x * (Real.log x) ^ 2 / T + C_B * x * (Real.log x) ^ 2 / T :=
        add_le_add hA_bound hB_bound
    _ = (C_A + C_B) * x * (Real.log x) ^ 2 / T := by ring

set_option maxHeartbeats 2000000 in
/-- **The full Perron truncation error series.** Combining `perron_error_sum_le`
    with the near/far estimate gives the classical `O(x log²x / T)` uniform
    explicit-formula truncation error for `x ≥ e` away from the integers. -/
theorem perron_error_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
      (∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) → ∀ T : ℝ, 1 ≤ T →
        let c := 1 + 1 / Real.log x
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)))
          ≤ C * x * (Real.log x) ^ 2 / T := by
  obtain ⟨Cζ, hCζ, hCζ'⟩ := exists_norm_logDeriv_le_on_Ioc_one_two_real
  obtain ⟨Cnear, hCnearpos, hNear⟩ := perron_near_error_sum_le
  set CA : ℝ := 2 * Cζ * Real.exp 1 / (Real.pi * Real.log 2) with hCA
  have hCA0 : 0 < CA := by positivity
  refine ⟨CA + Cnear, by positivity, fun x hx hhalf T hT1 => ?_⟩
  dsimp only
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := lt_of_lt_of_le he1 hx
  have hx0 : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogx0 : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by
    have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx0
    rw [hcdef]; linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx0]; exact hlogx
    rw [hcdef]; linarith
  have hT0 : 0 < T := by linarith
  have herr := perron_error_sum_le (x := x) (T := T) (c := c) hx1 hc1 hT0
  have hxc : x ^ c = x * Real.exp 1 := by
    rw [hcdef, Real.rpow_add hx0, Real.rpow_one]
    congr 1
    rw [Real.rpow_def_of_pos hx0, one_div, mul_inv_cancel₀ hlogx0.ne']
  have hzetaBound : ‖logDeriv riemannZeta (c : ℂ)‖ ≤ 2 * Cζ * Real.log x := by
    have h := hCζ' c hc1 hc2
    have hsub : c - 1 = 1 / Real.log x := by
      rw [hcdef]; ring
    rw [hsub] at h
    have hdiv : Cζ / (1 / Real.log x) = Cζ * Real.log x := by
      field_simp
    rw [hdiv] at h
    have hmul : Cζ ≤ Cζ * Real.log x := by
      have := mul_le_mul_of_nonneg_left hlogx hCζ.le
      simpa using this
    linarith
  have hfar : x ^ c / (Real.pi * T * Real.log 2) *
        ‖logDeriv riemannZeta (c : ℂ)‖ ≤
      CA * x * (Real.log x) ^ 2 / T := by
    have hnonneg : 0 ≤ x ^ c / (Real.pi * T * Real.log 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hzetaBound hnonneg
    have h2 : x ^ c / (Real.pi * T * Real.log 2) * (2 * Cζ * Real.log x) =
        CA * x * Real.log x / T := by
      rw [hxc]
      simp only [CA]
      field_simp
    have h3 : CA * x * Real.log x / T ≤ CA * x * (Real.log x) ^ 2 / T := by
      have hCAx : 0 ≤ CA * x / T := by positivity
      have hsq : Real.log x ≤ (Real.log x) ^ 2 := by
        have := hlogx; nlinarith
      calc CA * x * Real.log x / T
          = (CA * x / T) * Real.log x := by ring
        _ ≤ (CA * x / T) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hCAx
        _ = CA * x * (Real.log x) ^ 2 / T := by ring
    exact h1.trans (h2.le.trans h3)
  have hnear : (∑ n ∈ Finset.Icc 1 ⌈2 * x⌉₊,
        (ArithmeticFunction.vonMangoldt n : ℝ) *
          ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))) ≤
      Cnear * x * (Real.log x) ^ 2 / T := by
    have := hNear x hx hhalf T hT0
    simpa [hcdef] using this
  calc (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)))
      ≤ x ^ c / (Real.pi * T * Real.log 2) * ‖logDeriv riemannZeta (c : ℂ)‖ +
          ∑ n ∈ Finset.Icc 1 ⌈2 * x⌉₊,
            (ArithmeticFunction.vonMangoldt n : ℝ) *
              ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := herr
    _ ≤ CA * x * (Real.log x) ^ 2 / T +
          Cnear * x * (Real.log x) ^ 2 / T := add_le_add hfar hnear
    _ = (CA + Cnear) * x * (Real.log x) ^ 2 / T := by ring

private lemma hasDerivAt_conj_conj_local {f : ℂ → ℂ} {f' z₀ : ℂ}
    (hf : HasDerivAt f f' ((starRingEnd ℂ) z₀)) :
    HasDerivAt (fun w ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) w)))
      ((starRingEnd ℂ) f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hconj_tendsto : Filter.Tendsto (starRingEnd ℂ)
      (nhdsWithin z₀ {z₀}ᶜ)
      (nhdsWithin ((starRingEnd ℂ) z₀) {(starRingEnd ℂ) z₀}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_conj.tendsto z₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      apply hw
      have := congrArg (starRingEnd ℂ) h
      simpa [Complex.conj_conj] using this
  have hcomp := (Complex.continuous_conj.tendsto f').comp (hf.comp hconj_tendsto)
  refine Filter.Tendsto.congr (fun u ↦ ?_) hcomp
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

private lemma analyticAt_conj_conj_local {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f ((starRingEnd ℂ) z₀)) :
    AnalyticAt ℂ (fun w ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have hc : Filter.Tendsto (starRingEnd ℂ) (nhds z₀) (nhds ((starRingEnd ℂ) z₀)) :=
    Complex.continuous_conj.tendsto z₀
  filter_upwards [hc.eventually hf] with w hw
  exact (hasDerivAt_conj_conj_local hw.hasDerivAt).differentiableAt

private lemma analyticOrderAt_conj_conj_local {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f ((starRingEnd ℂ) z₀)) :
    analyticOrderAt (fun w ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z₀ =
      analyticOrderAt f ((starRingEnd ℂ) z₀) := by
  have hcfc := analyticAt_conj_conj_local hf
  have hc : Filter.Tendsto (starRingEnd ℂ) (nhds z₀) (nhds ((starRingEnd ℂ) z₀)) :=
    Complex.continuous_conj.tendsto z₀
  cases h : analyticOrderAt f ((starRingEnd ℂ) z₀) with
  | top =>
      rw [analyticOrderAt_eq_top] at h ⊢
      filter_upwards [hc.eventually h] with w hw
      rw [hw, map_zero]
  | coe n =>
      rw [hf.analyticOrderAt_eq_natCast] at h
      obtain ⟨g, hg, hg0, hfg⟩ := h
      rw [hcfc.analyticOrderAt_eq_natCast]
      refine ⟨fun w ↦ (starRingEnd ℂ) (g ((starRingEnd ℂ) w)),
        analyticAt_conj_conj_local hg, ?_, ?_⟩
      · intro h0
        apply hg0
        have := congrArg (starRingEnd ℂ) h0
        simpa [Complex.conj_conj] using this
      · filter_upwards [hc.eventually hfg] with w hw
        rw [hw]
        simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

private theorem analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) =
      analyticOrderNatAt riemannZeta ρ := by
  have hρ' : (starRingEnd ℂ) ρ ≠ 1 := by
    intro h
    apply hρ
    have := congrArg (starRingEnd ℂ) h
    simpa [Complex.conj_conj] using this
  have han : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (by simpa using hρ)
  have han' : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) :=
    analyticOn_riemannZeta _ (by simpa using hρ')
  have hfun : (fun w ↦ (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) w))) = riemannZeta := by
    funext w
    rw [riemannZeta_conj, Complex.conj_conj]
  have hkey := analyticOrderAt_conj_conj_local (f := riemannZeta)
    (z₀ := (starRingEnd ℂ) ρ) (by simpa [Complex.conj_conj] using han)
  rw [hfun, Complex.conj_conj] at hkey
  have hnat := congrArg ENat.toNat hkey
  simpa [analyticOrderNatAt] using hnat

private lemma analyticOrderAt_riemannZeta_conj_eq {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderAt riemannZeta ρ := by
  have hρ' : (starRingEnd ℂ) ρ ≠ 1 := by
    intro h
    apply hρ
    have := congrArg (starRingEnd ℂ) h
    simpa [Complex.conj_conj] using this
  have han : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ)
  have hfun : (fun w ↦ (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) w))) = riemannZeta := by
    funext w
    rw [riemannZeta_conj, Complex.conj_conj]
  have hkey := analyticOrderAt_conj_conj_local (f := riemannZeta)
    (z₀ := (starRingEnd ℂ) ρ) (by simpa [Complex.conj_conj] using han)
  rw [hfun, Complex.conj_conj] at hkey
  exact hkey

set_option maxHeartbeats 2000000 in
/-- The local zero count at a negative height: conjugation takes the disc at
    `2 - T i` to the disc at `2 + T i`, preserving zero orders. -/
theorem exists_local_zero_count_neg :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T →
      (∑ᶠ u, MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 - T * Complex.I) (5/2)) u) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count
  refine ⟨K, hK, fun T hT => ?_⟩
  set cpos : ℂ := 2 + T * Complex.I with hcpos
  set cneg : ℂ := 2 - T * Complex.I with hcneg
  set R : ℝ := 5/2 with hR
  have hR0 : (0:ℝ) < R := by rw [hR]; norm_num
  have hcne_pos : (1:ℂ) ∉ Metric.closedBall cpos R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - cpos‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - cpos).re = -1 := by simp [hcpos]; norm_num
      have him : (1 - cpos).im = -T := by simp [hcpos]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (5/2:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (5/2:ℝ) = Real.sqrt ((5/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hcne_neg : (1:ℂ) ∉ Metric.closedBall cneg R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - cneg‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - cneg).re = -1 := by simp [hcneg]; norm_num
      have him : (1 - cneg).im = T := by simp [hcneg]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (5/2:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (5/2:ℝ) = Real.sqrt ((5/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hana_pos : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall cpos R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hcne_pos
      rwa [← h]
    exact analyticOn_riemannZeta z (by simpa using hz1)
  have hana_neg : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall cneg R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hcne_neg
      rwa [← h]
    exact analyticOn_riemannZeta z (by simpa using hz1)
  have hmero_pos := hana_pos.meromorphicOn
  have hmero_neg := hana_neg.meromorphicOn
  have hconj_mem : ∀ u : ℂ, u ∈ Metric.closedBall cneg R ↔
      (starRingEnd ℂ) u ∈ Metric.closedBall cpos R := by
    intro u
    have hnorm : ‖(starRingEnd ℂ) u - cpos‖ = ‖u - cneg‖ := by
      have hcconj : starRingEnd ℂ cneg = cpos := by
        apply Complex.ext <;> simp [hcpos, hcneg]
      have hconj : starRingEnd ℂ (u - cneg) = (starRingEnd ℂ) u - cpos := by
        rw [map_sub, hcconj]
      calc ‖(starRingEnd ℂ) u - cpos‖ = ‖starRingEnd ℂ (u - cneg)‖ := by rw [hconj]
        _ = ‖u - cneg‖ := norm_star _
    simp only [Metric.mem_closedBall, dist_eq_norm]
    rw [← hnorm]
  have hcneg_im : cneg = starRingEnd ℂ cpos := by
    apply Complex.ext <;> simp [hcpos, hcneg]
  have hpoint : ∀ u : ℂ,
      MeromorphicOn.divisor riemannZeta (Metric.closedBall cneg R) u =
        MeromorphicOn.divisor riemannZeta (Metric.closedBall cpos R)
          (starRingEnd ℂ u) := by
    intro u
    by_cases hu : u ∈ Metric.closedBall cneg R
    · have hcu : starRingEnd ℂ u ∈ Metric.closedBall cpos R := (hconj_mem u).mp hu
      have hune : u ≠ 1 := fun h => hcne_neg (h ▸ hu)
      have hcne : (starRingEnd ℂ) u ≠ 1 := by
        intro h
        apply hune
        have := congrArg (starRingEnd ℂ) h
        simpa [Complex.conj_conj] using this
      rw [MeromorphicOn.divisor_apply hmero_neg hu,
        MeromorphicOn.divisor_apply hmero_pos hcu,
        (hana_neg u hu).meromorphicOrderAt_eq,
        (hana_pos (starRingEnd ℂ u) hcu).meromorphicOrderAt_eq,
        analyticOrderAt_riemannZeta_conj_eq hune]
    · have hcu : starRingEnd ℂ u ∉ Metric.closedBall cpos R := by
        intro h; exact hu ((hconj_mem u).mpr h)
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcu]
  have hsumEq : (∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall cneg R) u) =
      ∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall cpos R) u := by
    rw [finsum_congr hpoint]
    exact finsum_comp (starRingEnd ℂ)
      (Function.Involutive.bijective (fun u => by simp))
  rw [hsumEq]
  simpa [hcpos, hR] using hK' T hT

set_option maxHeartbeats 2000000 in
/-- Zero indices (with multiplicity) whose values lie in an analytic disc are
    bounded by the divisor sum of `ζ` over that disc. -/
private theorem card_zeroIndex_le_divisor_sum {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hc1 : (1 : ℂ) ∉ Metric.closedBall c R)
    (hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R))
    (S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)))
    (hS : ∀ p ∈ S, divisorZeroIndex₀_val p ∈ Metric.closedBall c R) :
    (S.card : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) u : ℤ) : ℝ) := by
  have hmero : MeromorphicOn riemannZeta (Metric.closedBall c R) := hana.meromorphicOn
  set D : Function.locallyFinsuppWithin (Metric.closedBall c R) ℤ :=
    MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) with hD
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  have hDnn : ∀ u, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall c R
    · rw [hD]
      beta_reduce
      rw [MeromorphicOn.divisor_apply hmero hu, WithTop.untop₀_nonneg]
      exact (hana u hu).meromorphicOrderAt_nonneg
    · rw [hD]
      beta_reduce
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  let T : Finset ℂ := S.image divisorZeroIndex₀_val
  have hmaps : Set.MapsTo divisorZeroIndex₀_val ↑S ↑T :=
    fun p hp => Finset.mem_image_of_mem _ hp
  have hcard_fib : S.card = ∑ ρ ∈ T, (S.filter (fun p => divisorZeroIndex₀_val p = ρ)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hterm_le : ∀ ρ ∈ T,
      ((S.filter (fun p => divisorZeroIndex₀_val p = ρ)).card : ℝ) ≤ (D ρ : ℝ) := by
    intro ρ hρT
    obtain ⟨p0, hp0S, hp0val⟩ := Finset.mem_image.mp hρT
    have hρball : ρ ∈ Metric.closedBall c R := by
      rw [← hp0val]
      exact hS p0 hp0S
    have hnt : FortyTwoI.Analytic.NontrivialZero ρ := by
      rw [← hp0val]
      exact divisorZeroIndex₀_riemannXi_val_nontrivialZero p0
    have hordXi := analyticOrderNatAt_riemannXi_eq_riemannZeta_of_nontrivialZero hnt
    obtain ⟨hζ, hne1, hre1, hre2⟩ := hnt
    have hρ0 : ρ ≠ 0 := by
      intro h0
      rw [h0] at hre1
      simp at hre1
    -- the full fiber over ρ has cardinal equal to the analytic order
    have hfiber_card : (divisorZeroIndex₀_fiberFinset (f := riemannXi) ρ).card =
        analyticOrderNatAt riemannXi ρ :=
      divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt differentiable_riemannXi hρ0
    have hsubset_fib : S.filter (fun p => divisorZeroIndex₀_val p = ρ) ⊆
        divisorZeroIndex₀_fiberFinset (f := riemannXi) ρ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [mem_divisorZeroIndex₀_fiberFinset]
      exact hp.2
    have hleNat : (S.filter (fun p => divisorZeroIndex₀_val p = ρ)).card ≤
        analyticOrderNatAt riemannZeta ρ := by
      calc (S.filter (fun p => divisorZeroIndex₀_val p = ρ)).card
          ≤ (divisorZeroIndex₀_fiberFinset (f := riemannXi) ρ).card :=
            Finset.card_le_card hsubset_fib
        _ = analyticOrderNatAt riemannXi ρ := hfiber_card
        _ = analyticOrderNatAt riemannZeta ρ := hordXi
    have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      exact false_of_frequently_zero hne1 (h.filter_mono nhdsWithin_le_nhds).frequently
    have hDord : D ρ = (analyticOrderNatAt riemannZeta ρ : ℤ) := by
      rw [hD]
      beta_reduce
      rw [MeromorphicOn.divisor_apply hmero hρball]
      rw [(hana ρ hρball).meromorphicOrderAt_eq]
      rw [← Nat.cast_analyticOrderNatAt htop]
      simp [ENat.map_natCast]
    rw [hDord]
    exact_mod_cast hleNat
  have hcardR : (S.card : ℝ) = ∑ ρ ∈ T, ((S.filter
      (fun p => divisorZeroIndex₀_val p = ρ)).card : ℝ) := by
    rw [hcard_fib]
    push_cast
    rfl
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [hcardR]
  have hTsub : T ⊆ hfin.toFinset := by
    intro ρ hρT
    rw [Set.Finite.mem_toFinset]
    obtain ⟨p0, hp0S, hp0val⟩ := Finset.mem_image.mp hρT
    have hρball : ρ ∈ Metric.closedBall c R := by
      rw [← hp0val]
      exact hS p0 hp0S
    have hζ0 : riemannZeta ρ = 0 := by
      rw [← hp0val]
      exact (divisorZeroIndex₀_riemannXi_val_nontrivialZero p0).1
    have hone : (1:ℤ) ≤ D ρ := by
      rw [hD]
      beta_reduce
      exact one_le_divisor_closedBall hR hc1 hρball hζ0
    exact Function.mem_support.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hone))
  have hsum_support : ∑ ρ ∈ T, (D ρ : ℝ) ≤ ∑ ρ ∈ hfin.toFinset, (D ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun u _ _ => by
      exact_mod_cast hDnn u)
  calc (∑ ρ ∈ T, ((S.filter
        (fun p => divisorZeroIndex₀_val p = ρ)).card : ℝ))
      ≤ ∑ ρ ∈ T, (D ρ : ℝ) := hsum_le
    _ ≤ ∑ ρ ∈ hfin.toFinset, (D ρ : ℝ) := hsum_support
    _ = ((∑ ρ ∈ hfin.toFinset, D ρ : ℤ) : ℝ) := by
        push_cast
        ring
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := by
        rw [finsum_eq_sum_of_support_subset (f := D) (by rw [hfin.coe_toFinset])]
    _ = ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (Metric.closedBall c R) u : ℤ) : ℝ) := by
        simp [hD]

set_option maxHeartbeats 2000000 in
/-- A finite set of zero indices lying in the radius-`5/2` disc at `2 + T i`
    has `O(log T)` elements, counted with multiplicity. -/
private theorem zeroIndex_card_le_of_ball_pos :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T →
      ∀ S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)),
        (∀ p ∈ S, divisorZeroIndex₀_val p ∈
          Metric.closedBall (2 + T * Complex.I) (5/2)) →
        (S.card : ℝ) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count
  refine ⟨K, hK, fun T hT S hS => ?_⟩
  set c : ℂ := 2 + T * Complex.I with hc
  set R : ℝ := 5/2 with hR
  have hR0 : (0:ℝ) < R := by rw [hR]; norm_num
  have hc1 : (1:ℂ) ∉ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have him : (1 - c).im = -T := by simp [hc]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (5/2:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (5/2:ℝ) = Real.sqrt ((5/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hc1
      rwa [← h]
    exact analyticOn_riemannZeta z (by simpa using hz1)
  refine (card_zeroIndex_le_divisor_sum hR0 hc1 hana S (by simpa [hc, hR] using hS)).trans ?_
  have := hK' T hT
  simpa [hc, hR] using this

set_option maxHeartbeats 2000000 in
/-- The local zero-index count at a negative height `2 - T i`. -/
private theorem zeroIndex_card_le_of_ball_neg :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 5 ≤ T →
      ∀ S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)),
        (∀ p ∈ S, divisorZeroIndex₀_val p ∈
          Metric.closedBall (2 - T * Complex.I) (5/2)) →
        (S.card : ℝ) ≤ K * (Real.log T + 1) := by
  obtain ⟨K, hK, hK'⟩ := exists_local_zero_count_neg
  refine ⟨K, hK, fun T hT S hS => ?_⟩
  set c : ℂ := 2 - T * Complex.I with hc
  set R : ℝ := 5/2 with hR
  have hR0 : (0:ℝ) < R := by rw [hR]; norm_num
  have hc1 : (1:ℂ) ∉ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hcon
    have hnorm : ‖(1:ℂ) - c‖ = Real.sqrt (1 + T ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (1 - c).re = -1 := by simp [hc]; norm_num
      have him : (1 - c).im = T := by simp [hc]
      rw [hre, him]
      ring_nf
    rw [hnorm] at hcon
    have h2 : (5/2:ℝ) < Real.sqrt (1 + T ^ 2) := by
      rw [show (5/2:ℝ) = Real.sqrt ((5/2)^2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    rw [hR] at hcon
    linarith
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hc1
      rwa [← h]
    exact analyticOn_riemannZeta z (by simpa using hz1)
  refine (card_zeroIndex_le_divisor_sum hR0 hc1 hana S (by simpa [hc, hR] using hS)).trans ?_
  have := hK' T hT
  simpa [hc, hR] using this

set_option maxHeartbeats 4000000 in
/-- **The zero-index oscillator bound under zero wobble.** For zero indices with
    `5 ≤ |Im ρ| ≤ R`, the sum `Σ x^ρ/ρ` is `O(√x (log R)²)` when every zero has
    zero wobble. Multiplicities are counted through the local divisor bound. -/
private theorem norm_sum_zeroIndex_oscillator_le_of_abs_im_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ (R x : ℝ), 5 ≤ R → 1 ≤ x →
      (∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → Wobble s = 0) →
      ∀ S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)),
        (∀ p ∈ S, 5 ≤ |(divisorZeroIndex₀_val p).im| ∧
          |(divisorZeroIndex₀_val p).im| ≤ R) →
        ‖∑ p ∈ S,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
          K * Real.sqrt x * (Real.log R + 1) ^ 2 := by
  obtain ⟨Kp, hKp, hKp'⟩ := zeroIndex_card_le_of_ball_pos
  obtain ⟨Kn, hKn, hKn'⟩ := zeroIndex_card_le_of_ball_neg
  set Kc : ℝ := max Kp Kn with hKc
  have hKc0 : 0 < Kc := lt_max_of_lt_left hKp
  refine ⟨4 * Kc, by positivity, fun R x hR hx hzero S hS => ?_⟩
  have hx0 : (0:ℝ) < x := by linarith
  have hR0 : (0:ℝ) < R := by linarith
  let g : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊|(divisorZeroIndex₀_val p).im|⌋₊
  -- block estimate at height k
  have hblock : ∀ k ∈ S.image g,
      ‖∑ p ∈ S.filter (fun p => g p = k),
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
        2 * Kc * (Real.log (k : ℝ) + 1) * Real.sqrt x / (k : ℝ) := by
    intro k hk
    obtain ⟨p₀, hp₀S, hp₀k⟩ := Finset.mem_image.mp hk
    have hk5 : 5 ≤ k := by
      rw [← hp₀k]
      have h5 := (hS p₀ hp₀S).1
      exact Nat.le_floor (by exact_mod_cast h5)
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk5R : (5:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk5
    let Sk := S.filter (fun p => g p = k)
    let Skp := Sk.filter (fun p => 0 ≤ (divisorZeroIndex₀_val p).im)
    let Skn := Sk.filter (fun p => ¬ 0 ≤ (divisorZeroIndex₀_val p).im)
    have hSkcard : Sk = Skp ∪ Skn := by
      ext p
      simp only [Skp, Skn, Finset.mem_union, Finset.mem_filter]
      tauto
    have hSkdisj : Disjoint Skp Skn := by
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      linarith [hp1.2, hp2.2]
    have hcard_split : (Sk.card : ℝ) = (Skp.card : ℝ) + (Skn.card : ℝ) := by
      rw [hSkcard, Finset.card_union_of_disjoint hSkdisj]
      norm_num
    -- count the upper half of the block in the ball at `2 + k i`
    have hSkp_ball : ∀ p ∈ Skp, divisorZeroIndex₀_val p ∈
        Metric.closedBall (2 + (k : ℝ) * Complex.I) (5/2) := by
      intro p hp
      simp only [Skp, Sk, Finset.mem_filter] at hp
      obtain ⟨⟨hpS, hpk⟩, hpim⟩ := hp
      have hnt := divisorZeroIndex₀_riemannXi_val_nontrivialZero p
      obtain ⟨-, -, hre1, hre2⟩ := hnt
      have him_ge : (k:ℝ) ≤ (divisorZeroIndex₀_val p).im := by
        rw [← hpk]
        have hpos : |(divisorZeroIndex₀_val p).im| = (divisorZeroIndex₀_val p).im :=
          abs_of_nonneg hpim
        rw [← hpos]
        exact Nat.floor_le (abs_nonneg _)
      have him_lt : (divisorZeroIndex₀_val p).im < (k:ℝ) + 1 := by
        rw [← hpk]
        have hpos : |(divisorZeroIndex₀_val p).im| = (divisorZeroIndex₀_val p).im :=
          abs_of_nonneg hpim
        rw [← hpos]
        exact Nat.lt_floor_add_one _
      rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hre : ((divisorZeroIndex₀_val p) - (2 + (k:ℝ)*Complex.I)).re =
          (divisorZeroIndex₀_val p).re - 2 := by simp
      have him : ((divisorZeroIndex₀_val p) - (2 + (k:ℝ)*Complex.I)).im =
          (divisorZeroIndex₀_val p).im - (k:ℝ) := by simp
      rw [hre, him]
      have hre_sq : ((divisorZeroIndex₀_val p).re - 2) ^ 2 ≤ 4 := by nlinarith
      have him_sq : ((divisorZeroIndex₀_val p).im - (k:ℝ)) ^ 2 ≤ 1 := by
        have hd0 : 0 ≤ (divisorZeroIndex₀_val p).im - (k:ℝ) := by linarith
        have hd1 : (divisorZeroIndex₀_val p).im - (k:ℝ) ≤ 1 := by linarith
        have hmul : ((divisorZeroIndex₀_val p).im - (k:ℝ)) *
            ((divisorZeroIndex₀_val p).im - (k:ℝ)) ≤
            1 * ((divisorZeroIndex₀_val p).im - (k:ℝ)) :=
          mul_le_mul_of_nonneg_right hd1 hd0
        nlinarith [hmul]

      nlinarith
    have hcardp : (Skp.card : ℝ) ≤ Kc * (Real.log (k:ℝ) + 1) := by
      have h1 := hKp' (k:ℝ) hk5R Skp hSkp_ball
      have h2 : Kp ≤ Kc := le_max_left _ _
      have hlogk : (0:ℝ) ≤ Real.log (k:ℝ) + 1 := by
        have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith [Real.log_nonneg this]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogk)
    -- count the lower half in the ball at `2 - k i`
    have hSkn_ball : ∀ p ∈ Skn, divisorZeroIndex₀_val p ∈
        Metric.closedBall (2 - (k : ℝ) * Complex.I) (5/2) := by
      intro p hp
      simp only [Skn, Sk, Finset.mem_filter] at hp
      obtain ⟨⟨hpS, hpk⟩, hpim⟩ := hp
      have hpimneg : (divisorZeroIndex₀_val p).im < 0 := lt_of_not_ge hpim
      have hnt := divisorZeroIndex₀_riemannXi_val_nontrivialZero p
      obtain ⟨-, -, hre1, hre2⟩ := hnt
      have habs_pos : |(divisorZeroIndex₀_val p).im| = -(divisorZeroIndex₀_val p).im :=
        abs_of_neg hpimneg
      have hfloor_le : ((g p : ℕ) : ℝ) ≤ |(divisorZeroIndex₀_val p).im| := by
        have := Nat.floor_le (abs_nonneg (divisorZeroIndex₀_val p).im)
        simpa [g] using this
      have hfloor_lt : |(divisorZeroIndex₀_val p).im| < ((g p : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one |(divisorZeroIndex₀_val p).im|
        simpa [g] using this
      have him_ge : (k:ℝ) ≤ -(divisorZeroIndex₀_val p).im := by
        have hk_le_abs : (k:ℝ) ≤ |(divisorZeroIndex₀_val p).im| := by
          simpa [hpk] using hfloor_le
        linarith [habs_pos]
      have him_lt : -(divisorZeroIndex₀_val p).im < (k:ℝ) + 1 := by
        have hk_lt_abs : |(divisorZeroIndex₀_val p).im| < (k:ℝ) + 1 := by
          simpa [hpk] using hfloor_lt
        linarith [habs_pos]
      rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hre : ((divisorZeroIndex₀_val p) - (2 - (k:ℝ)*Complex.I)).re =
          (divisorZeroIndex₀_val p).re - 2 := by simp
      have him : ((divisorZeroIndex₀_val p) - (2 - (k:ℝ)*Complex.I)).im =
          (divisorZeroIndex₀_val p).im + (k:ℝ) := by simp
      rw [hre, him]
      have hre_sq : ((divisorZeroIndex₀_val p).re - 2) ^ 2 ≤ 4 := by nlinarith
      have him_sq : ((divisorZeroIndex₀_val p).im + (k:ℝ)) ^ 2 ≤ 1 := by
        have hd0 : 0 ≤ -((divisorZeroIndex₀_val p).im + (k:ℝ)) := by linarith
        have hd1 : -((divisorZeroIndex₀_val p).im + (k:ℝ)) ≤ 1 := by linarith
        have hmul : (-((divisorZeroIndex₀_val p).im + (k:ℝ))) *
            (-((divisorZeroIndex₀_val p).im + (k:ℝ))) ≤
            1 * (-((divisorZeroIndex₀_val p).im + (k:ℝ))) :=
          mul_le_mul_of_nonneg_right hd1 hd0
        nlinarith [hmul]
      nlinarith
    have hcardn : (Skn.card : ℝ) ≤ Kc * (Real.log (k:ℝ) + 1) := by
      have h1 := hKn' (k:ℝ) hk5R Skn hSkn_ball
      have h2 : Kn ≤ Kc := le_max_right _ _
      have hlogk : (0:ℝ) ≤ Real.log (k:ℝ) + 1 := by
        have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith [Real.log_nonneg this]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogk)
    have hSkcard_le : (Sk.card : ℝ) ≤ 2 * Kc * (Real.log (k:ℝ) + 1) := by
      rw [hcard_split]
      linarith
    -- each term in the block is at most `√x / k`
    have hterm : ∀ p ∈ Sk,
        ‖(x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
          Real.sqrt x / (k:ℝ) := by
      intro p hp
      simp only [Sk, Finset.mem_filter] at hp
      obtain ⟨hpS, hpk⟩ := hp
      have hnt := divisorZeroIndex₀_riemannXi_val_nontrivialZero p
      have hre : (divisorZeroIndex₀_val p).re = 1/2 :=
        (FortyTwoI.ConjugateWaveClosure.wobble_eq_zero_iff _).mp (hzero _ hnt)
      have hnormρ : (k:ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
        have habs_im : |(divisorZeroIndex₀_val p).im| ≤
            ‖divisorZeroIndex₀_val p‖ := Complex.abs_im_le_norm _
        have him_ge : (k:ℝ) ≤ |(divisorZeroIndex₀_val p).im| := by
          rw [← hpk]
          exact Nat.floor_le (abs_nonneg _)
        linarith
      have hnormρ0 : 0 < ‖divisorZeroIndex₀_val p‖ := by linarith
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
      have hsqrt : x ^ (1/2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      rw [hsqrt]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hk0 hnormρ
    calc ‖∑ p ∈ Sk, (x : ℂ) ^ (divisorZeroIndex₀_val p) /
            (divisorZeroIndex₀_val p)‖
        ≤ ∑ p ∈ Sk, ‖(x : ℂ) ^ (divisorZeroIndex₀_val p) /
            (divisorZeroIndex₀_val p)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Sk, Real.sqrt x / (k:ℝ) := Finset.sum_le_sum hterm
      _ = (Sk.card : ℝ) * (Real.sqrt x / (k:ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Kc * (Real.log (k:ℝ) + 1)) * (Real.sqrt x / (k:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hSkcard_le
          positivity
      _ = 2 * Kc * (Real.log (k:ℝ) + 1) * Real.sqrt x / (k:ℝ) := by ring
  have hsplit : (∑ p ∈ S,
      (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)) =
      ∑ k ∈ S.image g,
        ∑ p ∈ S.filter (fun p => g p = k),
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem g hp) _).symm
  have hk_le : ∀ k ∈ S.image g, k ≤ ⌊R⌋₊ := by
    intro k hk
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hk
    have := (hS p hpS).2
    exact Nat.floor_mono this
  have hk_ge : ∀ k ∈ S.image g, 1 ≤ k := by
    intro k hk
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hk
    have h5 := (hS p hpS).1
    exact le_trans (by norm_num : 1 ≤ 5) (Nat.le_floor (by exact_mod_cast h5))
  have hharm : ∑ k ∈ S.image g, ((k:ℝ))⁻¹ ≤ ((harmonic ⌊R⌋₊ : ℚ) : ℝ) := by
    rw [show ((harmonic ⌊R⌋₊ : ℚ) : ℝ) =
        ∑ i ∈ Finset.Icc 1 ⌊R⌋₊, ((i:ℝ))⁻¹ by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
    intro k hk
    rw [Finset.mem_Icc]
    exact ⟨hk_ge k hk, hk_le k hk⟩
  have hharm_le : ((harmonic ⌊R⌋₊ : ℚ) : ℝ) ≤ 1 + Real.log R :=
    harmonic_floor_le_one_add_log R (by linarith)
  have hlog_le : ∀ k ∈ S.image g, Real.log (k:ℝ) + 1 ≤ Real.log R + 1 := by
    intro k hk
    have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk_ge k hk
    have hkR : (k:ℝ) ≤ R := by
      have h1 : (k:ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hk_le k hk
      exact h1.trans (Nat.floor_le (by linarith))
    have hlogk := Real.log_le_log (by linarith) hkR
    linarith
  calc ‖∑ p ∈ S,
        (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖
      = ‖∑ k ∈ S.image g,
          ∑ p ∈ S.filter (fun p => g p = k),
            (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ := by
        rw [hsplit]
    _ ≤ ∑ k ∈ S.image g,
          ‖∑ p ∈ S.filter (fun p => g p = k),
            (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ S.image g,
          2 * Kc * (Real.log (k:ℝ) + 1) * Real.sqrt x / (k:ℝ) :=
        Finset.sum_le_sum hblock
    _ = ∑ k ∈ S.image g,
          (2 * Kc * Real.sqrt x) * ((Real.log (k:ℝ) + 1) * ((k:ℝ))⁻¹) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [div_eq_mul_inv]
        ring
    _ ≤ ∑ k ∈ S.image g,
          (2 * Kc * Real.sqrt x) * ((Real.log R + 1) * ((k:ℝ))⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hlog_le k hk) (by positivity))
          (by positivity)
    _ = 2 * Kc * Real.sqrt x * (Real.log R + 1) *
          ∑ k ∈ S.image g, ((k:ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ 2 * Kc * Real.sqrt x * (Real.log R + 1) * (1 + Real.log R) := by
        have hlogR : (0:ℝ) ≤ Real.log R := Real.log_nonneg (by linarith)
        have hsqrt : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
        apply mul_le_mul_of_nonneg_left (hharm.trans hharm_le)
        positivity
    _ = 2 * Kc * Real.sqrt x * (Real.log R + 1) * (Real.log R + 1) := by ring
    _ ≤ 4 * Kc * Real.sqrt x * (Real.log R + 1) ^ 2 := by
        have hlogR : (0:ℝ) ≤ Real.log R := Real.log_nonneg (by linarith)
        have hsqrt : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
        have hmono : (0:ℝ) ≤ 2 * Kc * Real.sqrt x * (Real.log R + 1) ^ 2 := by
          positivity
        nlinarith [hmono]

set_option maxHeartbeats 2000000 in
/-- Finite low-height contribution under zero wobble: all zero indices with
    `|Im ρ| < 5` lie in one fixed finite set, so their contribution is
    `O(√x)` with an absolute constant. -/
private theorem norm_sum_zeroIndex_low_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      (∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → Wobble s = 0) →
      ∀ S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)),
        (∀ p ∈ S, |(divisorZeroIndex₀_val p).im| < 5) →
        ‖∑ p ∈ S,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
          C * Real.sqrt x := by
  set z : ℂ := -1 - 5 * Complex.I with hz
  set w : ℂ := 2 + 5 * Complex.I with hw
  let Slow := rectanglePerronZ z w
  let Clow : ℝ := ∑ p ∈ Slow, (1:ℝ) / ‖divisorZeroIndex₀_val p‖
  have hClow : 0 ≤ Clow := Finset.sum_nonneg (fun p hp => by positivity)
  refine ⟨Clow, hClow, fun x hx hzero S hS => ?_⟩
  have hx0 : (0:ℝ) < x := by linarith
  have hSsub : S ⊆ Slow := by
    intro p hp
    have hnt := divisorZeroIndex₀_riemannXi_val_nontrivialZero p
    obtain ⟨-, -, hre1, hre2⟩ := hnt
    have him := hS p hp
    have hmem : divisorZeroIndex₀_val p ∈ Complex.Rectangle z w := by
      have hre : (divisorZeroIndex₀_val p).re ∈ Set.Icc (-1 : ℝ) 2 := by
        constructor <;> linarith
      have him' : (divisorZeroIndex₀_val p).im ∈ Set.Icc (-5 : ℝ) 5 := by
        have := abs_lt.mp him
        constructor <;> linarith
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      constructor
      · have hzre : z.re = -1 := by simp [z]
        have hwre : w.re = 2 := by simp [w]
        rw [hzre, hwre, Set.uIcc_of_le (by norm_num)]
        exact hre
      · have hzim : z.im = -5 := by simp [z]
        have hwim : w.im = 5 := by simp [w]
        rw [hzim, hwim, Set.uIcc_of_le (by norm_num)]
        exact him'

    exact (mem_rectanglePerronZ).mpr hmem
  have hterm : ∀ p ∈ S,
      ‖(x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ =
        Real.sqrt x * (1 / ‖divisorZeroIndex₀_val p‖) := by
    intro p hp
    have hnt := divisorZeroIndex₀_riemannXi_val_nontrivialZero p
    have hre : (divisorZeroIndex₀_val p).re = 1/2 :=
      (FortyTwoI.ConjugateWaveClosure.wobble_eq_zero_iff _).mp (hzero _ hnt)
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
    have hsqrt : x ^ (1/2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    rw [hsqrt, div_eq_mul_inv, one_div]
  calc ‖∑ p ∈ S,
        (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖
      ≤ ∑ p ∈ S,
          ‖(x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ :=
        norm_sum_le _ _
    _ = ∑ p ∈ S, Real.sqrt x * (1 / ‖divisorZeroIndex₀_val p‖) :=
        Finset.sum_congr rfl hterm
    _ ≤ ∑ p ∈ Slow, Real.sqrt x * (1 / ‖divisorZeroIndex₀_val p‖) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
        intro p hp hnot
        have hsqrt : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
        positivity
    _ = Real.sqrt x * Clow := by
        rw [Finset.mul_sum]
    _ = Clow * Real.sqrt x := by ring

set_option maxHeartbeats 3000000 in
/-- **The truncated zero sum is von Koch sized under zero wobble.** Splitting
    the zero-index sum at `|Im ρ| < 5`, the low part is an absolute multiple of
    `√x`, and the high part is controlled by the zero-index oscillator bound
    summed over unit windows (`O(√x log²T)`). The constant term contributes at
    most the same order. -/
theorem perronZeroSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 1 ≤ x → 1 ≤ T → T ≤ x →
      (∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → Wobble s = 0) →
      |perronZeroSum x T| ≤ C * Real.sqrt x * (Real.log T) ^ 2 := by
  obtain ⟨Khi, hKhi, hKhi'⟩ := norm_sum_zeroIndex_oscillator_le_of_abs_im_bounds
  obtain ⟨Clo, hClo, hClo'⟩ := norm_sum_zeroIndex_low_le
  set C : ℝ := 9 * Khi + Clo + |(perronCoeff 0).re| with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun x T hx1 hT1 hTx hzero => ?_⟩
  by_cases h20 : 20 ≤ T
  · have hx20 : (20:ℝ) ≤ x := le_trans h20 hTx
    have hx0 : (0:ℝ) < x := by linarith
    have hT0 : (0:ℝ) < T := by linarith
    have hlogT1 : 1 ≤ Real.log T := by
      have heT : Real.exp 1 ≤ T := by
        calc Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
          _ ≤ T := by norm_num; linarith
      have := Real.log_le_log (Real.exp_pos 1) heT
      rwa [Real.log_exp] at this
    have hlogT_nonneg : 0 ≤ Real.log T := by linarith
    set t := perronGoodHeight T with htdef
    obtain ⟨ht1, ht2, -, hseg, hsep⟩ := perronGoodHeight_spec h20
    have ht0 : (0:ℝ) < t := by linarith
    set z : ℂ := -1 - t * Complex.I with hz
    set w : ℂ := 2 + t * Complex.I with hw
    set S := rectanglePerronZ z w with hS
    set SumZ : ℂ := ∑ p ∈ S,
      (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)
    have hzeroSumEq : perronZeroSum x T = SumZ.re - (perronCoeff 0).re := by
      unfold perronZeroSum
      rw [dif_pos h20]
    have hSrect : ∀ p ∈ S, divisorZeroIndex₀_val p ∈ Complex.Rectangle z w :=
      fun p hp => (mem_rectanglePerronZ).mp hp
    let Shigh := S.filter (fun p => 5 ≤ |(divisorZeroIndex₀_val p).im|)
    let Slow := S.filter (fun p => ¬ 5 ≤ |(divisorZeroIndex₀_val p).im|)
    have hsplitSum : SumZ =
        (∑ p ∈ Shigh,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)) +
        (∑ p ∈ Slow,
          (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := S)
        (p := fun p => 5 ≤ |(divisorZeroIndex₀_val p).im|)
        (f := fun p => (x : ℂ) ^ (divisorZeroIndex₀_val p) /
          (divisorZeroIndex₀_val p))
      simpa [SumZ, Shigh, Slow] using h.symm
    have hhigh_cond : ∀ p ∈ Shigh, 5 ≤ |(divisorZeroIndex₀_val p).im| ∧
        |(divisorZeroIndex₀_val p).im| ≤ T + 1 := by
      intro p hp
      obtain ⟨hpS, hp5⟩ := Finset.mem_filter.mp hp
      refine ⟨hp5, ?_⟩
      have hmem := hSrect p hpS
      rw [Complex.Rectangle, Complex.mem_reProdIm] at hmem
      have hzim : z.im = -t := by simp [z]
      have hwim : w.im = t := by simp [w]
      rw [hzim, hwim] at hmem
      have him_mem : (divisorZeroIndex₀_val p).im ∈ Set.uIcc (-t) t := hmem.2
      rw [Set.uIcc_of_le (by linarith : (-t:ℝ) ≤ t)] at him_mem
      have habs_le : |(divisorZeroIndex₀_val p).im| ≤ t :=
        abs_le.mpr ⟨by linarith [him_mem.1], by linarith [him_mem.2]⟩
      linarith
    have hlow_cond : ∀ p ∈ Slow, |(divisorZeroIndex₀_val p).im| < 5 := by
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      exact lt_of_not_ge this
    have hHigh_norm : ‖∑ p ∈ Shigh,
        (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
        Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 := by
      exact hKhi' (T + 1) x (by linarith) hx1 hzero Shigh hhigh_cond
    have hLow_norm : ‖∑ p ∈ Slow,
        (x : ℂ) ^ (divisorZeroIndex₀_val p) / (divisorZeroIndex₀_val p)‖ ≤
        Clo * Real.sqrt x := hClo' x hx1 hzero Slow hlow_cond
    have hSum_norm : ‖SumZ‖ ≤
        Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 + Clo * Real.sqrt x := by
      rw [hsplitSum]
      calc ‖(∑ p ∈ Shigh, _) + (∑ p ∈ Slow, _)‖
          ≤ ‖∑ p ∈ Shigh, (x : ℂ) ^ (divisorZeroIndex₀_val p) /
              (divisorZeroIndex₀_val p)‖ +
            ‖∑ p ∈ Slow, (x : ℂ) ^ (divisorZeroIndex₀_val p) /
              (divisorZeroIndex₀_val p)‖ := norm_add_le _ _
        _ ≤ Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 + Clo * Real.sqrt x :=
            add_le_add hHigh_norm hLow_norm
    have hlog_ratio : Real.log (T + 1) + 1 ≤ 3 * Real.log T := by
      have h1 : Real.log (T + 1) ≤ Real.log (2 * T) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hT0.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
      linarith
    have hlog_sq : (Real.log (T + 1) + 1) ^ 2 ≤ 9 * (Real.log T) ^ 2 := by
      have hLpos : 0 ≤ Real.log (T + 1) + 1 := by
        linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T + 1)]
      have hsq := mul_le_mul hlog_ratio hlog_ratio hLpos
        (mul_nonneg (by norm_num) hlogT_nonneg)
      nlinarith [hsq]
    have hre_le : |SumZ.re - (perronCoeff 0).re| ≤
        Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 + Clo * Real.sqrt x +
          |(perronCoeff 0).re| := by
      calc |SumZ.re - (perronCoeff 0).re|
          ≤ |SumZ.re| + |(perronCoeff 0).re| := abs_sub _ _
        _ ≤ ‖SumZ‖ + |(perronCoeff 0).re| := by
            have := Complex.abs_re_le_norm SumZ
            linarith
        _ ≤ Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 +
              Clo * Real.sqrt x + |(perronCoeff 0).re| := by
            linarith [hSum_norm]
    have hsqrt_ge1 : (1:ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
    have hlogSq_ge1 : (1:ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
    have hbase_ge1 : (1:ℝ) ≤ Real.sqrt x * (Real.log T) ^ 2 := by
      have hm := mul_le_mul hsqrt_ge1 hlogSq_ge1 (by norm_num) (by positivity)
      simpa using hm
    have hhighB : Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 ≤
        9 * Khi * Real.sqrt x * (Real.log T) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog_sq
        (mul_nonneg hKhi.le (Real.sqrt_nonneg x))
      calc Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2
          ≤ Khi * Real.sqrt x * (9 * (Real.log T) ^ 2) := hm
        _ = 9 * Khi * Real.sqrt x * (Real.log T) ^ 2 := by ring
    have hlowB : Clo * Real.sqrt x ≤
        Clo * Real.sqrt x * (Real.log T) ^ 2 := by
      have hnonneg : 0 ≤ Clo * Real.sqrt x :=
        mul_nonneg hClo (Real.sqrt_nonneg x)
      have hm := mul_le_mul_of_nonneg_left hlogSq_ge1 hnonneg
      simpa using hm
    have hconstB : |(perronCoeff 0).re| ≤
        |(perronCoeff 0).re| * (Real.sqrt x * (Real.log T) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hbase_ge1 (abs_nonneg (perronCoeff 0).re)
      simpa using hm
    rw [hzeroSumEq]
    calc |SumZ.re - (perronCoeff 0).re|
        ≤ Khi * Real.sqrt x * (Real.log (T + 1) + 1) ^ 2 + Clo * Real.sqrt x +
            |(perronCoeff 0).re| := hre_le
      _ ≤ 9 * Khi * Real.sqrt x * (Real.log T) ^ 2 +
            Clo * Real.sqrt x * (Real.log T) ^ 2 +
            |(perronCoeff 0).re| * (Real.sqrt x * (Real.log T) ^ 2) := by
          linarith [hhighB, hlowB, hconstB]
      _ = C * Real.sqrt x * (Real.log T) ^ 2 := by
          rw [hC]
          ring
  · have hzeroZero : perronZeroSum x T = 0 := by
      unfold perronZeroSum
      rw [dif_neg h20]
    rw [hzeroZero, abs_zero]
    positivity

set_option maxHeartbeats 2000000 in
/-- **The left-edge contribution.** On `re s = -1`, `ζ'/ζ` is `O(log t)` and
    `|x^s| = x⁻¹`, so the vertical integral is `O(x⁻¹ t log t) = O(log²x)`,
    comfortably inside `O(x log²x / T)` since `T ≤ x`. -/
theorem perron_left_edge_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T → ∀ x : ℝ, Real.exp 1 ≤ x → T ≤ x →
      let t := perronGoodHeight T
      ‖∫ y in (-t)..t, (-logDeriv riemannZeta (-1 + y * Complex.I)) *
          (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I)‖ ≤
        C * x * (Real.log x) ^ 2 / T := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_norm_logDeriv_le_on_re_neg_one
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_norm_logDeriv_le_on_re_neg_one_of_abs_im_le
  set Cmax : ℝ := max C₁ C₀ with hCmax
  have hCmax0 : 0 < Cmax := lt_max_of_lt_left hC₁
  refine ⟨12 * Cmax, by positivity, fun T hT x hx hTx => ?_⟩
  intro t
  have ht_eq : t = perronGoodHeight T := rfl
  have hspec := perronGoodHeight_spec hT
  obtain ⟨ht1, ht2, -, -, -⟩ := hspec
  have ht0 : (0:ℝ) < t := by linarith
  have he1 : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : (1:ℝ) < x := lt_of_lt_of_le he1 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  -- pointwise bound on the integrand
  have hpoint : ∀ y ∈ Set.uIoc (-t) t,
      ‖(-logDeriv riemannZeta (-1 + y * Complex.I)) *
          (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I)‖ ≤
        Cmax * (Real.log t + 1) / x := by
    intro y hy
    have hyabs : |y| ≤ t := by
      rw [Set.uIoc_of_le (by linarith : (-t) ≤ t)] at hy
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlogy_bound : ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ ≤
        Cmax * (Real.log t + 1) := by
      by_cases hsmall : |y| ≤ 10
      · have h0 := hC₀' (-1 + y * Complex.I) (by simp) (by simpa using hsmall)
        have hle : C₀ ≤ Cmax := le_max_right _ _
        have h1 : C₀ ≤ Cmax * (Real.log t + 1) := by
          have : (1:ℝ) ≤ Real.log t + 1 := by linarith
          nlinarith [hCmax0]
        linarith
      · have hygt : 10 < |y| := lt_of_not_ge hsmall
        have hposabs : 0 < |y| := by linarith
        have hlogabs : Real.log |y| ≤ Real.log t :=
          Real.log_le_log hposabs hyabs
        by_cases hy0 : 0 ≤ y
        · have hy10 : 10 ≤ y := by rw [abs_of_nonneg hy0] at hygt; linarith
          have h := hC₁' y hy10 (-1 + y * Complex.I) (by simp) (by simp)
          have hlogy : Real.log y ≤ Real.log t := by
            have habs_eq : |y| = y := abs_of_nonneg hy0
            rwa [habs_eq] at hlogabs
          have h1 : Real.log y + 1 ≤ Real.log t + 1 := by linarith
          have hC1le : C₁ ≤ Cmax := le_max_left _ _
          calc ‖logDeriv riemannZeta (-1 + y * Complex.I)‖
              ≤ C₁ * (Real.log y + 1) := h
            _ ≤ Cmax * (Real.log t + 1) := by
                apply mul_le_mul hC1le h1 ?_ hCmax0.le
                have := Real.log_nonneg (show (1:ℝ) ≤ y by linarith)
                linarith
        · have hyneg : y < 0 := lt_of_not_ge hy0
          have hny10 : 10 ≤ -y := by
            rw [abs_of_neg hyneg] at hygt
            linarith
          have h := hC₁' (-y) hny10 (-1 + (-y) * Complex.I) (by simp) (by simp)
          have hconj : (-1 : ℂ) + (-y) * Complex.I =
              starRingEnd ℂ (-1 + y * Complex.I) := by
            apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
          have hnorm : ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ =
              ‖logDeriv riemannZeta (-1 + (-y) * Complex.I)‖ := by
            rw [hconj, norm_logDeriv_riemannZeta_conj]
          have h1 : ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ ≤
              C₁ * (Real.log (-y) + 1) := by
            rw [hnorm]; exact h
          have hlogeq : Real.log (-y) = Real.log |y| := by
            rw [abs_of_neg hyneg]
          have h2 : Real.log (-y) + 1 ≤ Real.log t + 1 := by
            rw [hlogeq]; linarith [hlogabs]
          have hC1le : C₁ ≤ Cmax := le_max_left _ _
          refine h1.trans (mul_le_mul hC1le h2 ?_ hCmax0.le)
          have := Real.log_nonneg (show (1:ℝ) ≤ -y by linarith)
          linarith
    have hpow : ‖(x : ℂ) ^ (-1 + y * Complex.I)‖ = x⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
      rw [Real.rpow_neg_one]
    have hden : (1:ℝ) ≤ ‖(-1 : ℂ) + y * Complex.I‖ := by
      have hre : ((-1 : ℂ) + y * Complex.I).re = -1 := by simp
      have := Complex.abs_re_le_norm ((-1 : ℂ) + y * Complex.I)
      rw [hre] at this
      simpa using this
    calc ‖(-logDeriv riemannZeta (-1 + y * Complex.I)) *
          (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I)‖
        = ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ *
            ‖(x : ℂ) ^ (-1 + y * Complex.I)‖ /
              ‖(-1 : ℂ) + y * Complex.I‖ := by
          rw [norm_div, norm_mul, norm_neg]
      _ = ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ * x⁻¹ /
              ‖(-1 : ℂ) + y * Complex.I‖ := by rw [hpow]
      _ ≤ Cmax * (Real.log t + 1) / x := by
          have hdenpos : 0 < ‖(-1 : ℂ) + y * Complex.I‖ := by linarith
          have hnonneg : 0 ≤ ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ * x⁻¹ := by
            positivity
          have hdiv_le : ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ * x⁻¹ /
              ‖(-1 : ℂ) + y * Complex.I‖ ≤
              ‖logDeriv riemannZeta (-1 + y * Complex.I)‖ * x⁻¹ := by
            rw [div_le_iff₀ hdenpos]
            have hm := mul_le_mul_of_nonneg_left hden hnonneg
            nlinarith [hm]
          have hmul := mul_le_mul_of_nonneg_right hlogy_bound (by positivity : (0:ℝ) ≤ x⁻¹)
          have heq : Cmax * (Real.log t + 1) * x⁻¹ = Cmax * (Real.log t + 1) / x := by
            rw [div_eq_mul_inv]
          linarith
  have hint_le : ‖∫ y in (-t)..t, (-logDeriv riemannZeta (-1 + y * Complex.I)) *
        (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I)‖ ≤
      (Cmax * (Real.log t + 1) / x) * |t - (-t)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Cmax * (Real.log t + 1) / x) hpoint
  have ht2x : t ≤ 2 * x := by linarith
  have htlog : Real.log t + 1 ≤ 3 * Real.log x := by
    have hlogt_le : Real.log t ≤ Real.log x + 1 := by
      have ht_x2 : t ≤ 2 * x := ht2x
      calc Real.log t ≤ Real.log (2 * x) := Real.log_le_log ht0 ht_x2
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
        _ ≤ 1 + Real.log x := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
            linarith
        _ = Real.log x + 1 := by ring
    linarith
  have hstep : ‖∫ y in (-t)..t, (-logDeriv riemannZeta (-1 + y * Complex.I)) *
        (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I)‖ ≤
      12 * Cmax * Real.log x := by
    change _ ≤ (Cmax * (Real.log t + 1) / x) * |t - (-t)| at hint_le
    have habs : |t - (-t)| = 2 * t := by
      rw [show t - (-t) = 2 * t by ring, abs_of_nonneg (by positivity)]
    rw [habs] at hint_le
    have hcoef : (Cmax * (Real.log t + 1) / x) * (2 * t) =
        (2 * t / x) * (Cmax * (Real.log t + 1)) := by ring
    rw [hcoef] at hint_le
    have hratio : 2 * t / x ≤ 4 := by
      rw [div_le_iff₀ hx0]
      linarith
    have hCmaxlog_nonneg : 0 ≤ Cmax * (Real.log t + 1) := by positivity
    have h1 : (2 * t / x) * (Cmax * (Real.log t + 1)) ≤
        4 * (Cmax * (Real.log t + 1)) :=
      mul_le_mul_of_nonneg_right hratio hCmaxlog_nonneg
    have h2 : Cmax * (Real.log t + 1) ≤ Cmax * (3 * Real.log x) :=
      mul_le_mul_of_nonneg_left htlog hCmax0.le
    calc _ ≤ (2 * t / x) * (Cmax * (Real.log t + 1)) := hint_le
      _ ≤ 4 * (Cmax * (Real.log t + 1)) := h1
      _ ≤ 4 * (Cmax * (3 * Real.log x)) := by linarith
      _ = 12 * Cmax * Real.log x := by ring
  have hxT : (1:ℝ) ≤ x / T := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < T)]
    linarith
  have hstep2 : 12 * Cmax * Real.log x ≤
      12 * Cmax * x * (Real.log x) ^ 2 / T := by
    have hnonneg : 0 ≤ 12 * Cmax * Real.log x := by positivity
    calc 12 * Cmax * Real.log x = (12 * Cmax * Real.log x) * 1 := by ring
      _ ≤ (12 * Cmax * Real.log x) * (x / T) :=
          mul_le_mul_of_nonneg_left hxT hnonneg
      _ ≤ (12 * Cmax * Real.log x) * (x * Real.log x / T) := by
          apply mul_le_mul_of_nonneg_left _ hnonneg
          have hxt : 0 ≤ x / T := by positivity
          calc x / T = (x / T) * 1 := by ring
            _ ≤ (x / T) * Real.log x :=
                mul_le_mul_of_nonneg_left hlogx hxt
            _ = x * Real.log x / T := by ring
      _ = 12 * Cmax * x * (Real.log x) ^ 2 / T := by ring
  exact hstep.trans hstep2

lemma chebyshev_psi_eq_sum_Ico_ceil_of_halfInteger {x : ℝ} (hx0 : 0 ≤ x)
    (hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ≤ |x - (n : ℝ)|) :
    Chebyshev.psi x = ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ArithmeticFunction.vonMangoldt n := by
  set N : ℕ := ⌊x⌋₊ with hN
  have hxN : x = (N : ℝ) + 1 / 2 := by
    simpa [hN] using halfInteger_eq_floor_add_half hx0 hhalf
  have hceil : ⌈x⌉₊ = N + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N), hxN]
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    push_cast
    constructor <;> linarith
  rw [Chebyshev.psi_eq_sum_Icc, hceil, hN]
  have hIcc : Finset.Icc 0 N = Finset.Ico 0 (N + 1) := by
    ext n; simp
  rw [hIcc]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  simp only [zero_add]
  rw [show N + 1 - 0 = N + 1 by omega]
  rw [Finset.sum_range_succ' (fun k => ArithmeticFunction.vonMangoldt k) N]
  have hzero : ArithmeticFunction.vonMangoldt 0 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
  have hshift : (∑ k ∈ Finset.range N, ArithmeticFunction.vonMangoldt (k + 1)) +
      ArithmeticFunction.vonMangoldt 0 =
      ∑ k ∈ Finset.range N, ArithmeticFunction.vonMangoldt (1 + k) := by
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [add_comm]
  exact hshift

set_option maxHeartbeats 3000000 in
/-- **The exact contour identity for the Perron rectangle.** The residue theorem,
    contour deformation to the line `c = 1 + 1/log x`, and the definition of the
    rectangle integral give

    `(2π)⁻¹ ∫_{-t}^{t} f(c+iy) dy - Rsum = (i(H_lower - H_upper) + L)/(2π)`,

    where `Rsum` is the residue sum, `H_upper/Lower` are the horizontal edges,
    and `L` is the left edge at `re = -1`. -/
theorem perron_rectangle_relation {T x : ℝ} (hT : 20 ≤ T) (hx : Real.exp 1 ≤ x) :
    let t := perronGoodHeight T
    let c := 1 + 1 / Real.log x
    let f : ℂ → ℂ := fun s => -logDeriv riemannZeta s * (x : ℂ) ^ s / s
    let Rsum : ℂ :=
      (((perronZ (rectanglePerronZ (-1 - t * Complex.I) (2 + t * Complex.I))).filter
        (· ∈ Complex.Rectangle (-1 - t * Complex.I) (2 + t * Complex.I))).map
          (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum
    let Iint : ℂ := ∫ y in (-t)..t,
      (-logDeriv riemannZeta ((c : ℂ) + y * Complex.I)) *
        TauCeti.perronIntegrand x c y
    let Hdown : ℂ := HIntegral f (-1) c (-t)
    let Hup : ℂ := HIntegral f (-1) c t
    let L : ℂ := ∫ y in (-t)..t, f (-1 + y * Complex.I)
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum =
      (Complex.I * (Hdown - Hup) + L) / (2 * Real.pi : ℂ) := by
  intro t c f Rsum Iint Hdown Hup L
  have hspec := perronGoodHeight_spec hT
  obtain ⟨ht1, ht2, hborder, hseg, hsep⟩ := hspec
  have ht0 : (0:ℝ) < t := by linarith
  have he1 : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : (1:ℝ) < x := lt_of_lt_of_le he1 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hx0ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hlogx0 : 0 < Real.log x := by linarith
  have hcdef : c = 1 + 1 / Real.log x := rfl
  have hc1 : 1 < c := by
    have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx0
    rw [hcdef]; linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hlogx0]; exact hlogx
    rw [hcdef]; linarith
  set z : ℂ := -1 - t * Complex.I with hz
  set w : ℂ := 2 + t * Complex.I with hw
  have hres : RectangleIntegral f z w = 2 * Real.pi * Complex.I * Rsum := by
    simpa [f, z, w, Rsum] using
      perron_rectangle_residue_at (by linarith : 5 ≤ T) ht1 ht2 hborder hx0ne
  have hdeform := perron_rectangle_deform hT hx
  have hrel : RectangleIntegral f z (c + t * Complex.I) =
      2 * Real.pi * Complex.I * Rsum := by
    rw [← hdeform]
    exact hres
  have hVc : VIntegral f c (-t) t = Complex.I * Iint := by
    rw [VIntegral]
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [f, TauCeti.perronIntegrand]
    ring
  have hVl : VIntegral f (-1) (-t) t = Complex.I * L := by
    rw [VIntegral]
    change Complex.I • ∫ y in (-t)..t, f (-1 + y * Complex.I) =
      Complex.I * ∫ y in (-t)..t, f (-1 + y * Complex.I)
    rw [smul_eq_mul]
  have hdecomp : RectangleIntegral f z (c + t * Complex.I) =
      Hdown - Hup + Complex.I * Iint - Complex.I * L := by
    have hzre : z.re = -1 := by simp [z]
    have hzim : z.im = -t := by simp [z]
    have hure : (c + t * Complex.I).re = c := by simp
    have huim : (c + t * Complex.I).im = t := by simp
    unfold RectangleIntegral
    rw [hzre, hzim, hure, huim]
    change HIntegral f (-1) c (-t) - HIntegral f (-1) c t +
      VIntegral f c (-t) t - VIntegral f (-1) (-t) t = _
    rw [hVc, hVl]
  have heq : Hdown - Hup + Complex.I * Iint - Complex.I * L =
      2 * Real.pi * Complex.I * Rsum := by
    rw [← hdecomp]
    exact hrel
  have hIint_eq : Iint =
      2 * Real.pi * Rsum + Complex.I * (Hdown - Hup) + L := by
    have hmul := congrArg (fun z : ℂ => (-Complex.I) * z) heq
    have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    have hsimp : Iint - Complex.I * (Hdown - Hup) - L =
        2 * Real.pi * Rsum := by
      have hleft : Iint - Complex.I * (Hdown - Hup) - L =
          (-Complex.I) * (Hdown - Hup + Complex.I * Iint - Complex.I * L) := by
        ring_nf
        rw [hI2]
        ring
      have hright : (-Complex.I) * (2 * Real.pi * Complex.I * Rsum) =
          2 * Real.pi * Rsum := by
        ring_nf
        rw [hI2]
        ring
      rw [hleft, hmul, hright]
    linear_combination hsimp
  have hπne : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  rw [hIint_eq]
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [hcast]
  field_simp [hπne]
  ring

/-- The Chebyshev prime-side model: the error is `ψ(x) - x`, and the resonant
    zeros are the nontrivial zeros of `ζ`. -/
noncomputable def chebyshevPrimeResonanceModel :
    FortyTwoI.WobbleWavePipeline.PrimeResonanceModel where
  psiError x := Chebyshev.psi x - x
  isNontrivialZero s := FortyTwoI.Analytic.NontrivialZero s

set_option maxHeartbeats 4000000 in
/-- **The explicit formula with error.** The Perron rectangle residue theorem,
    contour deformation to `c = 1 + 1/log x`, the TauCeti truncation estimate
    (`O(x log²x / T)`), and the zero-index oscillator bound (`O(√x log²T)`
    under zero wobble) assemble the `ExplicitFormulaWithError` interface for
    `chebyshevPrimeResonanceModel`. -/
noncomputable def chebyshevPrimeResonanceModel_explicitFormulaWithError :
    FortyTwoI.WobbleWavePipeline.ExplicitFormulaWithError
      chebyshevPrimeResonanceModel := by
  refine ⟨perronZeroSum, ?_, ?_⟩
  · obtain ⟨Cser, hCser, hCser'⟩ := perron_error_sum_bound
    obtain ⟨Ch, hCh, hCh'⟩ := perron_horizontal_bounds
    obtain ⟨Cl, hCl, hCl'⟩ := perron_left_edge_bound
    set Csmall : ℝ := 20 * (Real.log 4 + 4 + 1) / (Real.log 2) ^ 2 with hCsmalldef
    have hCsmall0 : 0 < Csmall := by positivity
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCsmall_nonneg : 0 ≤ Csmall := hCsmall0.le
    set Clarge : ℝ := Cser + (8 * Ch + Cl) / (2 * Real.pi) with hClargedef
    have hClarge0 : 0 < Clarge := by
      have : 0 ≤ (8 * Ch + Cl) / (2 * Real.pi) := by positivity
      rw [hClargedef]; positivity
    set Cbig : ℝ := Csmall + Clarge with hCbigdef
    have hCbig0 : 0 < Cbig := by positivity
    refine ⟨Cbig, hCbig0, fun x hx2 T hT1 hTx hhalf => ?_⟩
    have hx0 : (0:ℝ) < x := by linarith
    -- split at `T = 20`
    by_cases h20 : 20 ≤ T
    · have hxexp : Real.exp 1 ≤ x := by
        have h21 : (20:ℝ) ≤ x := le_trans h20 hTx
        calc Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
          _ ≤ x := by norm_num; linarith
      have hx20 : (20:ℝ) ≤ x := le_trans h20 hTx
      have hlogx : 1 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 1) hxexp
        rwa [Real.log_exp] at this
      have hlogx0 : 0 < Real.log x := by linarith
      have hTxpos : (0:ℝ) < T := by linarith
      set t : ℝ := perronGoodHeight T with htdef
      set c : ℝ := 1 + 1 / Real.log x with hcdef
      have hspec := perronGoodHeight_spec h20
      obtain ⟨ht1, ht2, hborder, hseg, hsep⟩ := hspec
      have ht0 : (0:ℝ) < t := by linarith
      have ht1pos : (1:ℝ) ≤ t := by linarith
      have hc1 : 1 < c := by
        have : 0 < 1 / Real.log x := one_div_pos.mpr hlogx0
        rw [hcdef]; linarith
      have hc2 : c ≤ 2 := by
        have : 1 / Real.log x ≤ 1 := by
          rw [div_le_one hlogx0]; exact hlogx
        rw [hcdef]; linarith
      have hx0ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
      set z : ℂ := -1 - t * Complex.I with hz
      set w : ℂ := 2 + t * Complex.I with hw
      set f : ℂ → ℂ := fun s => -logDeriv riemannZeta s * (x : ℂ) ^ s / s with hf
      set S : Finset (divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :=
        rectanglePerronZ z w with hS
      set Rsum : ℂ :=
        (((perronZ S).filter (· ∈ Complex.Rectangle z w)).map
          (fun ρ => perronCoeff ρ * (x : ℂ) ^ ρ)).sum with hRsum
      set Iint : ℂ := ∫ y in (-t)..t,
        (-logDeriv riemannZeta ((c : ℂ) + y * Complex.I)) *
          TauCeti.perronIntegrand x c y with hIint
      set Hdown : ℂ := HIntegral f (-1) c (-t) with hHdown
      set Hup : ℂ := HIntegral f (-1) c t with hHup
      set L : ℂ := ∫ y in (-t)..t, f (-1 + y * Complex.I) with hL
      -- zeroSum is `x - Re Rsum`
      have hzeroEq : perronZeroSum x T = x - Rsum.re := by
        have h := perronZeroSum_eq_residue hx0ne h20
        simpa [t, z, w, S, Rsum] using h
      -- the exact contour identity
      have hrel : (((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum =
          (Complex.I * (Hdown - Hup) + L) / (2 * Real.pi : ℂ) := by
        have h := perron_rectangle_relation h20 hxexp
        simpa [t, c, f, S, Rsum, Iint, Hdown, Hup, L, z, w] using h
      -- TauCeti truncation bound
      have hoff : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n ≠ 0 → x ≠ (n : ℝ) := by
        intro n hn hxeq
        have hdist := hhalf n
        rw [hxeq, sub_self, abs_zero] at hdist
        norm_num at hdist
      have hTau0 := norm_perronIntegral_vonMangoldt_sub_sum_le
        (x := x) (T := t) (c := c) hx0 hc1 ht0 hoff
      have hsumpsi : (∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
          (ArithmeticFunction.vonMangoldt n : ℂ)) = (Chebyshev.psi x : ℂ) := by
        have hpsi := chebyshev_psi_eq_sum_Ico_ceil_of_halfInteger hx0.le hhalf
        have hcast := congrArg (fun r : ℝ => (r : ℂ)) hpsi
        simpa using hcast.symm
      have hser := hCser' x hxexp hhalf t (by linarith)
      have hTau_bound : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) -
          (Chebyshev.psi x : ℂ)‖ ≤ Cser * x * (Real.log x) ^ 2 / T := by
        have hTau1 : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) -
            (Chebyshev.psi x : ℂ)‖ ≤
            Cser * x * (Real.log x) ^ 2 / t := by
          have hleft : (((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) =
              (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in (-t)..t,
                (-logDeriv riemannZeta ((c : ℂ) + y * Complex.I)) *
                  TauCeti.perronIntegrand x c y) := by
            simp [Iint]
          have hTau0' := hTau0
          rw [hsumpsi] at hTau0'
          rw [hleft]
          exact hTau0'.trans (by simpa [c] using hser)
        have hdivle : Cser * x * (Real.log x) ^ 2 / t ≤
            Cser * x * (Real.log x) ^ 2 / T := by
          have hnum_nonneg : 0 ≤ Cser * x * (Real.log x) ^ 2 := by positivity
          exact div_le_div_of_nonneg_left hnum_nonneg hTxpos ht1
        exact hTau1.trans hdivle
      -- horizontal edge bounds
      have hHor := hCh' T h20 x hxexp
      have hlogT_le_x : Real.log T ≤ Real.log x :=
        Real.log_le_log hTxpos hTx
      have hlogT_factor : (Real.log T + 1) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have hl : Real.log T + 1 ≤ 2 * Real.log x := by
          have := Real.log_nonneg (show (1:ℝ) ≤ T by linarith)
          linarith
        have hlpos : 0 ≤ Real.log T + 1 := by
          linarith [Real.log_nonneg (show (1:ℝ) ≤ T by linarith)]
        have hmul := mul_le_mul hl hl hlpos (by positivity)
        nlinarith [hmul]
      have hHup_raw : ‖∫ σ in (-1)..c,
          (-logDeriv riemannZeta (σ + t * Complex.I)) *
            (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I)‖ ≤
          Ch * x * (Real.log T + 1) ^ 2 / T := by
        simpa [t, c] using hHor.1
      have hHdown_raw : ‖∫ σ in (-1)..c,
          (-logDeriv riemannZeta (σ - t * Complex.I)) *
            (x : ℂ) ^ (σ - t * Complex.I) / (σ - t * Complex.I)‖ ≤
          Ch * x * (Real.log T + 1) ^ 2 / T := by
        simpa [t, c] using hHor.2
      have hHup_eq : Hup = ∫ σ in (-1)..c,
          (-logDeriv riemannZeta (σ + t * Complex.I)) *
            (x : ℂ) ^ (σ + t * Complex.I) / (σ + t * Complex.I) := by
        simp [Hup, HIntegral, f, add_assoc]
      have hHdown_eq : Hdown = ∫ σ in (-1)..c,
          (-logDeriv riemannZeta (σ - t * Complex.I)) *
            (x : ℂ) ^ (σ - t * Complex.I) / (σ - t * Complex.I) := by
        simp [Hdown, HIntegral, f, sub_eq_add_neg]
      have hscale_h : Ch * x * (Real.log T + 1) ^ 2 / T ≤
          4 * Ch * x * (Real.log x) ^ 2 / T := by
        have hnonneg : 0 ≤ Ch * x / T := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlogT_factor hnonneg
        calc Ch * x * (Real.log T + 1) ^ 2 / T
            = (Ch * x / T) * (Real.log T + 1) ^ 2 := by ring
          _ ≤ (Ch * x / T) * (4 * (Real.log x) ^ 2) := hmul
          _ = 4 * Ch * x * (Real.log x) ^ 2 / T := by ring
      have hHup_bound : ‖Hup‖ ≤ 4 * Ch * x * (Real.log x) ^ 2 / T := by
        rw [hHup_eq]
        exact hHup_raw.trans hscale_h
      have hHdown_bound : ‖Hdown‖ ≤ 4 * Ch * x * (Real.log x) ^ 2 / T := by
        rw [hHdown_eq]
        exact hHdown_raw.trans hscale_h
      -- left edge bound
      have hL_bound : ‖L‖ ≤ Cl * x * (Real.log x) ^ 2 / T := by
        have hL_eq : L = ∫ y in (-t)..t,
            (-logDeriv riemannZeta (-1 + y * Complex.I)) *
              (x : ℂ) ^ (-1 + y * Complex.I) / (-1 + y * Complex.I) := by
          simp [L, f]
        rw [hL_eq]
        simpa [t] using hCl' T h20 x hxexp hTx
      -- combine the edge contributions
      have hEdge_bound : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum‖ ≤
          (8 * Ch + Cl) / (2 * Real.pi) * x * (Real.log x) ^ 2 / T := by
        have hnum : ‖Complex.I * (Hdown - Hup) + L‖ ≤
            (8 * Ch + Cl) * x * (Real.log x) ^ 2 / T := by
          have h1 : ‖Complex.I * (Hdown - Hup) + L‖ ≤
              ‖Complex.I * (Hdown - Hup)‖ + ‖L‖ := norm_add_le _ _
          have h2 : ‖Complex.I * (Hdown - Hup)‖ = ‖Hdown - Hup‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
          have h3 : ‖Hdown - Hup‖ ≤ ‖Hdown‖ + ‖Hup‖ := norm_sub_le _ _
          have h4 : ‖Complex.I * (Hdown - Hup) + L‖ ≤
              ‖Hdown‖ + ‖Hup‖ + ‖L‖ := by
            linarith [h1, h2, h3]
          have h5 : ‖Hdown‖ + ‖Hup‖ + ‖L‖ ≤
              (8 * Ch + Cl) * x * (Real.log x) ^ 2 / T := by
            calc ‖Hdown‖ + ‖Hup‖ + ‖L‖
                ≤ 4 * Ch * x * (Real.log x) ^ 2 / T +
                    4 * Ch * x * (Real.log x) ^ 2 / T +
                    Cl * x * (Real.log x) ^ 2 / T := by
                  linarith [hHdown_bound, hHup_bound, hL_bound]
              _ = (8 * Ch + Cl) * x * (Real.log x) ^ 2 / T := by ring
          exact h4.trans h5
        have hden : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
          have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hrel]
        rw [norm_div, hden]
        have hden_nonneg : 0 ≤ 2 * Real.pi := by positivity
        calc ‖Complex.I * (Hdown - Hup) + L‖ / (2 * Real.pi)
            ≤ ((8 * Ch + Cl) * x * (Real.log x) ^ 2 / T) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right hnum hden_nonneg
            _ = (8 * Ch + Cl) / (2 * Real.pi) * x * (Real.log x) ^ 2 / T := by ring
      -- combine with TauCeti
      have hpsi_Rsum : ‖(Chebyshev.psi x : ℂ) - Rsum‖ ≤
          Clarge * x * (Real.log x) ^ 2 / T := by
        have htri : (Chebyshev.psi x : ℂ) - Rsum =
            ((Chebyshev.psi x : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) +
              ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum) := by ring
        rw [htri]
        have h1 : ‖(Chebyshev.psi x : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint‖ ≤
            Cser * x * (Real.log x) ^ 2 / T := by
          have hneg := hTau_bound
          have hsubeq : (Chebyshev.psi x : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint =
              -(((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint - (Chebyshev.psi x : ℂ)) := by ring
          rw [hsubeq, norm_neg]
          exact hneg
        have h2 := hEdge_bound
        calc ‖(Chebyshev.psi x : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint +
              ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum)‖
            ≤ ‖(Chebyshev.psi x : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint‖ +
              ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * Iint) - Rsum‖ := norm_add_le _ _
          _ ≤ Cser * x * (Real.log x) ^ 2 / T +
              (8 * Ch + Cl) / (2 * Real.pi) * x * (Real.log x) ^ 2 / T :=
              add_le_add h1 h2
          _ = Clarge * x * (Real.log x) ^ 2 / T := by
              rw [hClargedef]; ring
      -- conclude the large-T error
      rw [show chebyshevPrimeResonanceModel.psiError x = Chebyshev.psi x - x from rfl]
      rw [hzeroEq]
      have habs_eq : |Chebyshev.psi x - x + (x - Rsum.re)| =
          |Chebyshev.psi x - Rsum.re| := by ring_nf
      rw [habs_eq]
      have hre_bound : |Chebyshev.psi x - Rsum.re| ≤
          ‖(Chebyshev.psi x : ℂ) - Rsum‖ := by
        have h := Complex.abs_re_le_norm ((Chebyshev.psi x : ℂ) - Rsum)
        rw [Complex.sub_re, Complex.ofReal_re] at h
        exact h
      have hlarge_le : Clarge * x * (Real.log x) ^ 2 / T ≤
          Cbig * x * (Real.log x) ^ 2 / T := by
        have hxlog : 0 ≤ x * (Real.log x) ^ 2 / T := by positivity
        have hle : Clarge ≤ Cbig := by rw [hCbigdef]; linarith [hCsmall_nonneg]
        have hm := mul_le_mul_of_nonneg_right hle hxlog
        calc Clarge * x * (Real.log x) ^ 2 / T
            = Clarge * (x * (Real.log x) ^ 2 / T) := by ring
          _ ≤ Cbig * (x * (Real.log x) ^ 2 / T) := hm
          _ = Cbig * x * (Real.log x) ^ 2 / T := by ring
      exact (hre_bound.trans hpsi_Rsum).trans hlarge_le
    · -- small T: trivial Chebyshev bound
      have hTlt : T < 20 := lt_of_not_ge h20
      have hTpos : (0:ℝ) < T := by linarith
      have hzeroZero : perronZeroSum x T = 0 := by
        unfold perronZeroSum
        rw [dif_neg h20]
      rw [show chebyshevPrimeResonanceModel.psiError x = Chebyshev.psi x - x from rfl]
      rw [hzeroZero, add_zero]
      have hpsi0 := Chebyshev.psi_nonneg x
      have hpsi_le := Chebyshev.psi_le_const_mul_self (by linarith : (0:ℝ) ≤ x)
      have h_abs : |Chebyshev.psi x - x| ≤ (Real.log 4 + 4 + 1) * x := by
        rw [abs_le]
        constructor <;> nlinarith [hpsi0, hpsi_le]
      have hlogx_ge2 : Real.log 2 ≤ Real.log x :=
        Real.log_le_log (by norm_num) hx2
      have hsq_ge : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlog2pos.le hlogx_ge2 2
      have hratio : (1:ℝ) ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 := by
        rw [one_le_div (pow_pos hlog2pos 2)]
        exact hsq_ge
      have hbase_nonneg : 0 ≤ (Real.log 4 + 4 + 1) * x := by
        have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
      have h2 : (Real.log 4 + 4 + 1) * x ≤
          (Real.log 4 + 4 + 1) * x * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) := by
        calc (Real.log 4 + 4 + 1) * x = ((Real.log 4 + 4 + 1) * x) * 1 := by ring
          _ ≤ ((Real.log 4 + 4 + 1) * x) *
              ((Real.log x) ^ 2 / (Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hratio hbase_nonneg
      have hTfactor : (1:ℝ) ≤ 20 / T := by
        rw [one_le_div hTpos]
        linarith
      have hbaseExpr_nonneg : 0 ≤
          (Real.log 4 + 4 + 1) * x * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) := by
        positivity
      have h3 : (Real.log 4 + 4 + 1) * x * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) ≤
          Csmall * x * (Real.log x) ^ 2 / T := by
        have h3a : (Real.log 4 + 4 + 1) * x * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) =
            ((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x * (Real.log x) ^ 2 := by
          field_simp
        have h3b : ((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x * (Real.log x) ^ 2 ≤
            (((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x * (Real.log x) ^ 2) *
              (20 / T) := by
          calc ((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x * (Real.log x) ^ 2
              = (((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x *
                  (Real.log x) ^ 2) * 1 := by ring
            _ ≤ (((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x *
                  (Real.log x) ^ 2) * (20 / T) :=
                mul_le_mul_of_nonneg_left hTfactor ?_
          · -- positivity of the base expression
            have hcoeff : 0 ≤ (Real.log 4 + 4 + 1) / (Real.log 2) ^ 2 := by positivity
            have hlogx_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
            exact mul_nonneg (mul_nonneg hcoeff (by linarith)) hlogx_nn
        have h3c : (((Real.log 4 + 4 + 1) / (Real.log 2) ^ 2) * x *
              (Real.log x) ^ 2) * (20 / T) =
            Csmall * x * (Real.log x) ^ 2 / T := by
          simp only [Csmall]
          field_simp
        exact (h3a.le.trans h3b).trans_eq h3c
      have hCbig_ge : Csmall ≤ Cbig := by
        rw [hCbigdef]; linarith [hClarge0.le]
      have h4 : Csmall * x * (Real.log x) ^ 2 / T ≤
          Cbig * x * (Real.log x) ^ 2 / T := by
        have hfac : 0 ≤ x * (Real.log x) ^ 2 / T := by
          have hlogx_nn : 0 ≤ Real.log x := by linarith [hlogx_ge2, hlog2pos]
          positivity
        have hm := mul_le_mul_of_nonneg_right hCbig_ge hfac
        calc Csmall * x * (Real.log x) ^ 2 / T
            = Csmall * (x * (Real.log x) ^ 2 / T) := by ring
          _ ≤ Cbig * (x * (Real.log x) ^ 2 / T) := hm
          _ = Cbig * x * (Real.log x) ^ 2 / T := by ring
      exact (h_abs.trans (h2.trans h3)).trans h4
  · intro hw
    have hb := perronZeroSum_bound
    obtain ⟨Cz, hCz, hbound⟩ := hb
    refine ⟨Cz, hCz, fun x hx1 T hT1 hTx => ?_⟩
    exact hbound x T hx1 hT1 hTx (fun s hs => hw s hs)

/-- The Chebyshev model's prime-counting side is `ψ`, hence monotone. -/
theorem chebyshev_psi_monotone :
    Monotone fun x : ℝ => chebyshevPrimeResonanceModel.psiError x + x := by
  have h : (fun x : ℝ => chebyshevPrimeResonanceModel.psiError x + x) = Chebyshev.psi := by
    funext x
    simp [chebyshevPrimeResonanceModel]
  rw [h]
  exact Chebyshev.psi_mono

/-- The Chebyshev model's prime-counting side is `ψ`, hence nonnegative. -/
theorem chebyshev_psi_nonneg (x : ℝ) :
    0 ≤ chebyshevPrimeResonanceModel.psiError x + x := by
  have h : chebyshevPrimeResonanceModel.psiError x + x = Chebyshev.psi x := by
    simp [chebyshevPrimeResonanceModel]
  rw [h]
  exact Chebyshev.psi_nonneg x

/-- Under zero wobble, the explicit formula with error yields the **unrestricted**
    prime-side von Koch bound for the Chebyshev model, through the monotonicity
    bridge: the pinned Perron kernel bound gives only the half-integer form. -/
theorem primeSideVonKochBound_chebyshev_of_wobble
    (hw : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s → FortyTwoI.Analytic.Wobble s = 0) :
    FortyTwoI.WobbleWavePipeline.PrimeSideVonKochBound chebyshevPrimeResonanceModel :=
  FortyTwoI.WobbleWavePipeline.primeSideVonKochBound_of_onHalfIntegers
    chebyshev_psi_monotone chebyshev_psi_nonneg
    (FortyTwoI.WobbleWavePipeline.primeSideVonKochBound_of_explicitFormulaWithError
      chebyshevPrimeResonanceModel_explicitFormulaWithError hw)

end ExplicitFormulaAssembly

end FortyTwoI.WobbleBridge
