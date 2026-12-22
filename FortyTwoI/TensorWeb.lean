import FortyTwoI.Plane
import Mathlib

/-!
# The tensor web of the wobble

The Klein group `V₄ = C₂ × C₂` acting on the plane by the reflection
`s ↦ 1 - s` and by conjugation. A function on the plane is contracted by a
two-stage network - even/odd under `c`, then even/odd under `r` - into four
character components. This one construction is at once:

- the **isotypic decomposition** of the regular representation
  (`comp_sum` recomposes `f`, `comp_of_invariant` kills the nontrivial
  components of an invariant);
- a **tensor product of two `C₂` frames**: the character formula
  `comp_apply` carries `χ_εr ⊗ χ_εc`;
- the **relation web** `r² = c² = 1`, `rc = cr` (the `KleinWeb` fields);
- the **network**: `comp` is the composition of the two contractions, and the
  components are projectors (`comp_comp`).

The 42i instance is `planeWeb`, and `wobble_comp` says the wobble is exactly
the invariant tensor of the web.

No `sorry`, no custom `axiom`.
-/

open Complex

namespace FortyTwoI.TensorWeb

/-- The Klein web: two commuting involutions of the plane. The fields are the
    presentation relations `r² = c² = 1`, `rc = cr` - the web's edge rules. -/
structure KleinWeb where
  /-- The additive-frame generator (reflection). -/
  r : ℂ → ℂ
  /-- The multiplicative-frame generator (conjugation). -/
  c : ℂ → ℂ
  r_invol : ∀ s, r (r s) = s
  c_invol : ∀ s, c (c s) = s
  commute : ∀ s, r (c s) = c (r s)

/-- The sign assigned to one bit of a character. -/
def chi (ε : Bool) : ℂ := if ε then 1 else -1

@[simp] theorem chi_true : chi true = 1 := rfl
@[simp] theorem chi_false : chi false = -1 := rfl

theorem chi_mul_self (ε : Bool) : chi ε * chi ε = 1 := by cases ε <;> simp

/-- The `c`-even contraction. -/
noncomputable def evenC (W : KleinWeb) (f : ℂ → ℂ) : ℂ → ℂ := fun s => (f s + f (W.c s)) / 2

/-- The `c`-odd contraction. -/
noncomputable def oddC (W : KleinWeb) (f : ℂ → ℂ) : ℂ → ℂ := fun s => (f s - f (W.c s)) / 2

/-- The `r`-even contraction. -/
noncomputable def evenR (W : KleinWeb) (f : ℂ → ℂ) : ℂ → ℂ := fun s => (f s + f (W.r s)) / 2

/-- The `r`-odd contraction. -/
noncomputable def oddR (W : KleinWeb) (f : ℂ → ℂ) : ℂ → ℂ := fun s => (f s - f (W.r s)) / 2

/-- One of the four character components: contract by `c`, then by `r`. -/
noncomputable def comp (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) : ℂ → ℂ :=
  (if εr then evenR W else oddR W) ((if εc then evenC W else oddC W) f)

/-- The character formula: the network output is the Fourier transform on the
    Klein group, with character `χ_εr ⊗ χ_εc`. -/
theorem comp_apply (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) (s : ℂ) :
    comp W εr εc f s = (f s + chi εc * f (W.c s) + chi εr * f (W.r s) +
      chi εr * chi εc * f (W.r (W.c s))) / 4 := by
  cases εr <;> cases εc <;> simp [comp, evenR, oddR, evenC, oddC, chi, W.commute s] <;> ring

/-- Inversion: the four components recompose `f`. This is the isotypic
    decomposition `ℂ[V₄] ≅ ⊕_χ` read as functions. -/
theorem comp_sum (W : KleinWeb) (f : ℂ → ℂ) :
    comp W true true f + comp W true false f + comp W false true f +
      comp W false false f = f := by
  funext s
  simp only [Pi.add_apply]
  rw [comp_apply, comp_apply, comp_apply, comp_apply]
  simp [chi]
  ring

/-- An invariant function has only its trivial component: it is the
    `V₄`-invariant tensor. -/
theorem comp_of_invariant (W : KleinWeb) {f : ℂ → ℂ}
    (hr : ∀ s, f (W.r s) = f s) (hc : ∀ s, f (W.c s) = f s) (εr εc : Bool) (s : ℂ) :
    comp W εr εc f s = (if εr ∧ εc then f s else 0) := by
  rw [comp_apply, hr (W.c s), hc s, hr s]
  cases εr <;> cases εc <;> simp [chi] <;> ring

/-- The components are projectors indexed by the character group: composing two
    gives the first one when the characters agree and zero otherwise. This is
    `ℂ[V₄] ≅ ⊕_χ ℂ` - the web closes on itself. -/
theorem comp_comp (W : KleinWeb) (εr εc εr' εc' : Bool) (f : ℂ → ℂ) :
    comp W εr εc (comp W εr' εc' f) =
      (if εr = εr' ∧ εc = εc' then comp W εr εc f else 0) := by
  funext s
  cases W with
  | mk r c hr hc hcom =>
  cases εr <;> cases εc <;> cases εr' <;> cases εc' <;>
    simp [comp, evenR, oddR, evenC, oddC, hr, hc, hcom] <;> ring

/-- One boolean inversion: precomposing with the reflection multiplies the
    component by the `r`-sign, leaving the `c`-bit alone. -/
theorem comp_precomp_r (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) :
    comp W εr εc (fun s => f (W.r s)) = chi εr • comp W εr εc f := by
  funext s
  rw [comp_apply, Pi.smul_apply, comp_apply]
  cases εr <;> cases εc <;>
    simp [chi, Pi.smul_apply, smul_eq_mul, W.r_invol, W.c_invol, ← W.commute] <;> ring

/-- The other boolean inversion: precomposition by conjugation multiplies by the
    `c`-sign. -/
theorem comp_precomp_c (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) :
    comp W εr εc (fun s => f (W.c s)) = chi εc • comp W εr εc f := by
  funext s
  rw [comp_apply, Pi.smul_apply, comp_apply]
  cases εr <;> cases εc <;>
    simp [chi, smul_eq_mul, W.r_invol, W.c_invol, ← W.commute] <;> ring

/-- Two inversions at once multiply by the product sign: the character of `r · c`
    is `χ_εr · χ_εc`. -/
theorem comp_precomp_r_c (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) :
    comp W εr εc (fun s => f (W.r (W.c s))) = (chi εr * chi εc) • comp W εr εc f := by
  calc comp W εr εc (fun s => f (W.r (W.c s)))
      = comp W εr εc (fun s => (fun t => f (W.r t)) (W.c s)) := rfl
    _ = chi εc • comp W εr εc (fun t => f (W.r t)) := comp_precomp_c W εr εc (fun t => f (W.r t))
    _ = chi εc • (chi εr • comp W εr εc f) := by rw [comp_precomp_r]
    _ = (chi εr * chi εc) • comp W εr εc f := by rw [smul_smul, mul_comm]

/-- The inversions commute - the web relation `rc = cr` read on the components. -/
theorem comp_precomp_c_r (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) :
    comp W εr εc (fun s => f (W.c (W.r s))) = (chi εr * chi εc) • comp W εr εc f := by
  rw [show (fun s => f (W.c (W.r s))) = fun s => f (W.r (W.c s)) by
    funext s
    rw [W.commute s]]
  exact comp_precomp_r_c W εr εc f

/-- Inverting twice returns the component: the sign squares to one. -/
theorem comp_precomp_r_r (W : KleinWeb) (εr εc : Bool) (f : ℂ → ℂ) :
    comp W εr εc (fun s => (fun t => f (W.r t)) (W.r s)) = comp W εr εc f := by
  calc comp W εr εc (fun s => (fun t => f (W.r t)) (W.r s))
      = chi εr • comp W εr εc (fun t => f (W.r t)) := comp_precomp_r W εr εc (fun t => f (W.r t))
    _ = chi εr • (chi εr • comp W εr εc f) := by rw [comp_precomp_r]
    _ = comp W εr εc f := by rw [smul_smul, chi_mul_self, one_smul]

/-- The 42i Klein web: reflection `s ↦ 1 - s` and conjugation. -/
def planeWeb : KleinWeb where
  r := fun s => 1 - s
  c := fun s => starRingEnd ℂ s
  r_invol := by intro s; ring
  c_invol := by intro s; simp
  commute := by intro s; simp [sub_eq_add_neg, map_add, map_neg]

/-- The wobble as a complex-valued function. -/
noncomputable def wobbleFun (s : ℂ) : ℂ := (FortyTwoI.Plane.Wobble s : ℂ)

/-- The wobble is invariant under the whole Klein web, so its only nonzero
    component is the trivial one: the wobble wave is the invariant tensor. -/
theorem wobble_comp (εr εc : Bool) :
    comp planeWeb εr εc wobbleFun =
      (if εr ∧ εc then wobbleFun else 0) := by
  funext s
  rw [comp_of_invariant]
  · split <;> rfl
  · intro x
    unfold wobbleFun
    rw [show planeWeb.r x = FortyTwoI.Plane.reflect x from rfl, FortyTwoI.Plane.wobble_reflect]
  · intro x
    unfold wobbleFun
    rw [show planeWeb.c x = starRingEnd ℂ x from rfl]
    simp [FortyTwoI.Plane.Wobble, FortyTwoI.Plane.signedDeparture]

/-- The multiplicative Klein web: inversion and conjugation on `ℂ` - the same
    group as `planeWeb`, with `z ↦ z⁻¹` in place of `s ↦ 1 - s`. -/
noncomputable def mulWeb : KleinWeb where
  r := fun z => z⁻¹
  c := fun z => starRingEnd ℂ z
  r_invol := fun z => inv_inv z
  c_invol := fun z => star_star z
  commute := fun z => (map_inv₀ (starRingEnd ℂ) z).symm

/-- On the unit circle the two generators coincide: inversion is conjugation. -/
theorem inv_eq_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z := by
  rw [inv_def, ← Complex.sq_norm z, hz]
  norm_num

/-- The log coordinate is odd under inversion and even under conjugation: it
    lives in the `(odd, even)` character component of the web. -/
theorem comp_mulWeb_log (εr εc : Bool) :
    comp mulWeb εr εc (fun z : ℂ => (Real.log ‖z‖ : ℂ)) =
      (if εr = false ∧ εc = true then (fun z : ℂ => (Real.log ‖z‖ : ℂ)) else 0) := by
  funext z
  have h1 : (Real.log ‖mulWeb.c z‖ : ℂ) = (Real.log ‖z‖ : ℂ) := by
    rw [show mulWeb.c z = starRingEnd ℂ z from rfl, Complex.norm_conj]
  have h2 : (Real.log ‖mulWeb.r z‖ : ℂ) = -(Real.log ‖z‖ : ℂ) := by
    rw [show mulWeb.r z = z⁻¹ from rfl]
    rcases eq_or_ne z 0 with h | h
    · simp [h]
    · rw [norm_inv, Real.log_inv]
      push_cast
      ring
  have h3 : (Real.log ‖mulWeb.r (mulWeb.c z)‖ : ℂ) = -(Real.log ‖z‖ : ℂ) := by
    rw [show mulWeb.r (mulWeb.c z) = (starRingEnd ℂ z)⁻¹ from rfl]
    rcases eq_or_ne z 0 with h | h
    · simp [h]
    · rw [norm_inv, Complex.norm_conj, Real.log_inv]
      push_cast
      ring
  rw [comp_apply, h1, h2, h3]
  cases εr <;> cases εc <;> simp [chi] <;> ring

/-- The cosine coordinate is invariant under the whole web: it is the trivial
    character component. -/
theorem comp_mulWeb_cos (εr εc : Bool) :
    comp mulWeb εr εc (fun z : ℂ => (z.re / ‖z‖ : ℂ)) =
      (if εr = true ∧ εc = true then (fun z : ℂ => (z.re / ‖z‖ : ℂ)) else 0) := by
  funext z
  have key : ∀ t : ℂ, ((t⁻¹).re / ‖t⁻¹‖ : ℝ) = t.re / ‖t‖ := by
    intro t
    rcases eq_or_ne t 0 with h | h
    · simp [h]
    · rw [norm_inv, inv_re, ← Complex.sq_norm t]
      have ht : (0:ℝ) < ‖t‖ := norm_pos_iff.mpr h
      field_simp
  have h1 : ((mulWeb.c z).re / ‖mulWeb.c z‖ : ℂ) = (z.re / ‖z‖ : ℂ) := by
    rw [show mulWeb.c z = starRingEnd ℂ z from rfl, conj_re, Complex.norm_conj]
  have h2 : ((mulWeb.r z).re / ‖mulWeb.r z‖ : ℂ) = (z.re / ‖z‖ : ℂ) := by
    rw [show mulWeb.r z = z⁻¹ from rfl, ← Complex.ofReal_div, ← Complex.ofReal_div, key z]
  have h3 : ((mulWeb.r (mulWeb.c z)).re / ‖mulWeb.r (mulWeb.c z)‖ : ℂ) = (z.re / ‖z‖ : ℂ) := by
    rw [show mulWeb.r (mulWeb.c z) = (starRingEnd ℂ z)⁻¹ from rfl, ← Complex.ofReal_div,
      ← Complex.ofReal_div, key, conj_re, Complex.norm_conj]
  rw [comp_apply, h1, h2, h3]
  cases εr <;> cases εc <;> simp [chi] <;> ring


/-- When the two generators agree at a point, the two mixed character components
    vanish there: the web degenerates to the diagonal. -/
theorem comp_eq_zero_of_r_eq_c (W : KleinWeb) {u : ℂ} (hu : W.r u = W.c u) (f : ℂ → ℂ) :
    comp W true false f u = 0 ∧ comp W false true f u = 0 := by
  rw [comp_apply, comp_apply, W.commute u, hu, W.c_invol]
  constructor <;> simp [chi] <;> ring

/-- At the axis point `1/2` the additive web degenerates - the mirror and the
    conjugation agree there - so both mixed components vanish for every `f`. -/
theorem comp_planeWeb_eq_zero_at_half (f : ℂ → ℂ) :
    comp planeWeb true false f (1 / 2) = 0 ∧ comp planeWeb false true f (1 / 2) = 0 :=
  comp_eq_zero_of_r_eq_c planeWeb (by apply Complex.ext <;> simp [planeWeb] <;> norm_num) f

/-- On the unit circle the multiplicative web degenerates - inversion is
    conjugation there - so both mixed components vanish for every `f`. -/
theorem comp_mulWeb_eq_zero_on_circle {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℂ) :
    comp mulWeb true false f u = 0 ∧ comp mulWeb false true f u = 0 :=
  comp_eq_zero_of_r_eq_c mulWeb (by
    rw [show mulWeb.r u = u⁻¹ from rfl, show mulWeb.c u = starRingEnd ℂ u from rfl]
    exact inv_eq_star_of_norm_one hu) f

/-- A function is invariant under `r` exactly when its two `r`-odd character
    components vanish. This is the bridge from the web to the `42i` balance
    condition, whose mirror closure is `Is42iBalanced.reflect_closed`. -/
theorem r_even_iff_comp_odd_eq_zero (W : KleinWeb) (f : ℂ → ℂ) :
    (∀ s, f (W.r s) = f s) ↔ comp W false true f = 0 ∧ comp W false false f = 0 := by
  constructor
  · intro h
    constructor
    · funext s
      rw [comp_apply, h s, h (W.c s)]
      simp [chi]
    · funext s
      rw [comp_apply, h s, h (W.c s)]
      simp [chi]
  · rintro ⟨h1, h2⟩ s
    have hf : f = evenC W f + oddC W f := by
      funext x
      simp only [evenC, oddC, Pi.add_apply]
      ring
    have hadd : oddR W (evenC W f + oddC W f) =
        oddR W (evenC W f) + oddR W (oddC W f) := by
      funext x
      simp only [oddR, Pi.add_apply]
      ring
    have hodd : oddR W f = 0 := by
      rw [hf, hadd, show oddR W (evenC W f) = comp W false true f from rfl,
        show oddR W (oddC W f) = comp W false false f from rfl, h1, h2, add_zero]
    have h := congrFun hodd s
    unfold oddR at h
    have hsub : f s - f (W.r s) = 0 := (div_eq_zero_iff.mp h).resolve_right two_ne_zero
    exact (sub_eq_zero.mp hsub).symm


/-- The cube root of unity, two sixth-clock steps. -/
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_pow_three : omega ^ 3 = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  rw [show (3:ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem omega_im_pos : 0 < omega.im := by
  unfold omega
  rw [show 2 * Real.pi * Complex.I / 3 = (2 * Real.pi / 3) * Complex.I by ring]
  rw [Complex.exp_im]
  rw [show (2 * ↑Real.pi / 3 * Complex.I : ℂ) = (↑(2 * Real.pi / 3) : ℂ) * Complex.I by
    push_cast; ring]
  have hre : (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  have him : (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi / 3 := by simp
  rw [hre, him, Real.exp_zero, one_mul]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have := omega_im_pos
  rw [h] at this
  simp at this

theorem one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  have h : (omega - 1) * (1 + omega + omega ^ 2) = 0 := by
    have h3 := omega_pow_three
    linear_combination h3
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) omega_ne_one
  · exact h1

/-- The cubic web: one element of order three. -/
structure CubicWeb where
  t : ℂ → ℂ
  t_order : ∀ s, t (t (t s)) = s

/-- The `k`-th character component, `k = 0, 1, 2`. -/
noncomputable def comp3 (W : CubicWeb) (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun s => (f s + omega ^ (2 * k) * f (W.t s) + omega ^ k * f (W.t (W.t s))) / 3

theorem comp3_sum (W : CubicWeb) (f : ℂ → ℂ) :
    comp3 W 0 f + comp3 W 1 f + comp3 W 2 f = f := by
  funext s
  have h0 : 1 + omega + omega ^ 2 = 0 := one_add_omega_add_omega_sq
  have hw : omega ^ 4 = omega := by
    rw [show (4:ℕ) = 3 + 1 from rfl, pow_succ, omega_pow_three, one_mul]
  simp only [comp3, Pi.add_apply]
  rw [show omega ^ (2 * 0) = 1 from by norm_num,
    show omega ^ (2 * 1) = omega ^ 2 from by norm_num,
    show omega ^ 1 = omega from pow_one omega,
    show omega ^ (2 * 2) = omega from by norm_num [hw]]
  linear_combination h0 * (f (W.t s) + f (W.t (W.t s))) / 3

theorem comp3_of_invariant (W : CubicWeb) {f : ℂ → ℂ} (hf : ∀ s, f (W.t s) = f s) :
    comp3 W 0 f = f ∧ comp3 W 1 f = 0 ∧ comp3 W 2 f = 0 := by
  have h0 : 1 + omega + omega ^ 2 = 0 := one_add_omega_add_omega_sq
  have hw : omega ^ 4 = omega := by
    rw [show (4:ℕ) = 3 + 1 from rfl, pow_succ, omega_pow_three, one_mul]
  have key : ∀ s, f (W.t (W.t s)) = f s := fun s => by rw [hf (W.t s), hf s]
  refine ⟨?_, ?_, ?_⟩ <;> funext s
  · simp only [comp3]
    rw [hf s, key s, show omega ^ (2 * 0) = 1 from by norm_num]
    ring_nf
  · simp only [comp3]
    rw [hf s, key s, show omega ^ (2 * 1) = omega ^ 2 from by norm_num, pow_one omega]
    rw [show f s + omega ^ 2 * f s + omega * f s = (1 + omega + omega ^ 2) * f s by ring, h0]
    simp
  · simp only [comp3]
    rw [hf s, key s, show omega ^ (2 * 2) = omega from by norm_num [hw]]
    rw [show f s + omega * f s + omega ^ 2 * f s = (1 + omega + omega ^ 2) * f s by ring, h0]
    simp


/-- The second reflection: conjugation followed by the cube-root rotation. -/
noncomputable def reflOmega (z : ℂ) : ℂ := omega * starRingEnd ℂ z

theorem norm_omega : ‖omega‖ = 1 := by
  unfold omega
  rw [Complex.norm_exp]
  simp

theorem omega_mul_star_omega : omega * starRingEnd ℂ omega = 1 := by
  have h1 : omega⁻¹ = starRingEnd ℂ omega := inv_eq_star_of_norm_one norm_omega
  have h0 : omega ≠ 0 := by
    intro h
    have hn := norm_omega
    rw [h] at hn
    simp at hn
  rw [show starRingEnd ℂ omega = omega⁻¹ from h1.symm]
  exact mul_inv_cancel₀ h0

/-- It is an involution. -/
theorem reflOmega_invol (z : ℂ) : reflOmega (reflOmega z) = z := by
  unfold reflOmega
  rw [map_mul, ← mul_assoc, omega_mul_star_omega, one_mul]
  exact star_star z

/-- The two reflections do **not** commute: the group they generate is the
    dihedral `S₃`, not the Klein `V₄` (which needs commuting involutions). -/
theorem omega_reflections_not_commute :
    ∃ z : ℂ, starRingEnd ℂ (reflOmega z) ≠ reflOmega (starRingEnd ℂ z) := by
  refine ⟨1, ?_⟩
  have hl : starRingEnd ℂ (reflOmega 1) = starRingEnd ℂ omega := by
    unfold reflOmega
    simp
  have hr : reflOmega (starRingEnd ℂ 1) = omega := by
    unfold reflOmega
    simp
  rw [hl, hr]
  intro h
  have h2 : (starRingEnd ℂ omega).im = omega.im := by rw [h]
  rw [Complex.conj_im] at h2
  have := omega_im_pos
  linarith

/-- Their product is the cube-root rotation, of order three. -/
theorem omega_reflections_product_three (z : ℂ) :
    reflOmega (starRingEnd ℂ (reflOmega (starRingEnd ℂ (reflOmega (starRingEnd ℂ z))))) = z := by
  have h : ∀ w : ℂ, reflOmega (starRingEnd ℂ w) = omega * w := by
    intro w
    exact congrArg (fun t : ℂ => omega * t) (star_star w)
  rw [h, h, h]
  rw [← mul_assoc, ← mul_assoc]
  have h3 : omega * omega * omega = 1 := by linear_combination omega_pow_three
  rw [h3, one_mul]


/-- Commuting involutions multiply to an involution: `(r c)² = 1`. -/
theorem invol_mul_invol_of_commute {r c : ℂ → ℂ} (hr : ∀ z, r (r z) = z) (hc : ∀ z, c (c z) = z)
    (hcomm : ∀ z, r (c z) = c (r z)) (z : ℂ) : r (c (r (c z))) = z := by
  calc r (c (r (c z))) = c (r (r (c z))) := hcomm (r (c z))
    _ = c (c z) := by rw [hr (c z)]
    _ = z := hc z

/-- So the cube-root rotation can never be a product of commuting involutions - no
    change of frame makes the pair commute, since conjugation preserves both
    involution and commutation. -/
theorem omega_not_product_of_commuting {r c : ℂ → ℂ} (hr : ∀ z, r (r z) = z)
    (hc : ∀ z, c (c z) = z) (hprod : ∀ z, r (c z) = omega * z) :
    ¬ ∀ z, r (c z) = c (r z) := by
  intro hcomm
  have h2 := invol_mul_invol_of_commute hr hc hcomm 1
  have h1 : r (c 1) = omega := by
    rw [hprod]
    ring
  rw [h1, hprod] at h2
  have h3 : omega ^ 2 = 1 := by
    rw [pow_two]
    exact h2
  have h4 : (1 : ℂ) = omega := by
    have h5 : omega ^ 3 = omega := by
      rw [pow_succ', h3, mul_one]
    rw [omega_pow_three] at h5
    exact h5
  exact omega_ne_one h4.symm


/-- The 3-cycle `0 → 1 → 2 → 0`, as `(0 1)(1 2)`. -/
def threeCycle : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- In `S₄` the 3-cycle is conjugate to its inverse. -/
theorem exists_conj_threeCycle_inv :
    ∃ g : Equiv.Perm (Fin 4), g * threeCycle * g⁻¹ = threeCycle⁻¹ := by
  decide

/-- In `A₄` (the even permutations) it never is: the two opposing 3-cycles are
    separate conjugacy classes, which is why the cubic characters take `ω` and
    `ω²` on them. -/
theorem not_conj_threeCycle_inv_in_even :
    ∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
      g * threeCycle * g⁻¹ ≠ threeCycle⁻¹ := by
  decide

end FortyTwoI.TensorWeb
