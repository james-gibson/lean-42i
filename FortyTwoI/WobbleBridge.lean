import FortyTwoI.Analytic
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
    this is the quotient map `ℂ / Klein four-group ≅ quadrant`. -/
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

end FortyTwoI.WobbleBridge
