import Mathlib.NumberTheory.LSeries.RiemannZeta
import FortyTwoI.Analytic
import FortyTwoI.WobbleBridge

/-!
# The theta bridge: a spectral carrier for the theta-lift guest

The host/guest pattern of `docs/plans/research-tasks.md`: a guest supplies a
zero set plus its symmetries, and the host serves it by proving mirror closure
and instantiating. Here the guest is a theta-lift chain, abstracted as
`ThetaChainCarrier`:

- self-duality and conjugation symmetry give `H_zero_symmetry` in the host's
  exact form (`1 - s`, not `1 - conj s`);
- the spectral dichotomy (cuspidal vs residual) plus temperedness/Rallis
  positivity and residual cancellation give zero wobble from `H_pos_sign`;
- `h_bridge_of_theta` then reads the line, and
  `riemann_invariance_42i_via_theta` feeds it into the ledger target
  `FortyTwoI.Analytic.riemann_invariance_42i`.

`H_pos_sign` is a hypothesis here, exactly as in `FortyTwoI.Analytic`: nothing
below proves it. And the carrier's two symmetry fields are not assumptions at
all for ζ: self-duality is `Analytic.h_zero_symmetry` (the functional equation)
and conjugation is `WobbleBridge.nontrivialZero_conj`. `ThetaSpectralData` is
what remains for a guest to supply - the spectral split alone. `re_eq_half_of_wobble_eq_zero` is a local specialization of
`FortyTwoI.WobbleBridge.wobble_eq_zero_iff`, kept because this module imports
`Analytic` only.

No `sorry`, no custom `axiom`.
-/

namespace FortyTwoI.ThetaBridge

open FortyTwoI.Analytic

structure ThetaChainCarrier where
  self_dual : ∀ s : ℂ, NontrivialZero s → NontrivialZero (1 - s)
  conj_symm : ∀ s : ℂ, NontrivialZero s → NontrivialZero (starRingEnd ℂ s)
  is_cuspidal : ℂ → Prop
  is_residual : ℂ → Prop
  spectral_dichotomy :
    ∀ s : ℂ, NontrivialZero s → is_cuspidal s ∨ is_residual s
  cuspidal_tempered_forces_zero_wobble :
    H_pos_sign → ∀ s : ℂ, NontrivialZero s → is_cuspidal s → Wobble s = 0
  no_offline_residual_spectrum :
    H_pos_sign → ∀ s : ℂ, NontrivialZero s → is_residual s → Wobble s = 0

lemma zero_wobble_of_split (C : ThetaChainCarrier) (hpos : H_pos_sign) :
    ∀ s : ℂ, NontrivialZero s → Wobble s = 0 := by
  intro s hs
  rcases C.spectral_dichotomy s hs with hcusp | hres
  · exact C.cuspidal_tempered_forces_zero_wobble hpos s hs hcusp
  · exact C.no_offline_residual_spectrum hpos s hs hres

theorem h_zero_symmetry_of_theta (C : ThetaChainCarrier) :
    H_zero_symmetry := by
  intro s hs
  have h := C.conj_symm _ (C.self_dual _ (C.conj_symm s hs))
  simpa using h

lemma re_eq_half_of_wobble_eq_zero {s : ℂ} (h : Wobble s = 0) :
    s.re = 1 / 2 := by
  dsimp [Wobble] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp h)

theorem h_bridge_of_theta (C : ThetaChainCarrier) (hpos : H_pos_sign) :
    ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  intro s hs
  exact re_eq_half_of_wobble_eq_zero (zero_wobble_of_split C hpos s hs)

theorem riemann_invariance_42i_of_theta
    (C : ThetaChainCarrier) (hpos : H_pos_sign) :
    H_zero_symmetry ∧ (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) :=
  ⟨h_zero_symmetry_of_theta C, h_bridge_of_theta C hpos⟩

/-- The bridge from a full zero-line statement: on the line the departure is zero. -/
theorem h_bridge_of_zeros_on_line (h : ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) :
    H_bridge := by
  intro s hs
  unfold Departure
  rw [h s hs]
  norm_num

/-- Drop-in wrapper into `FortyTwoI.Analytic.riemann_invariance_42i`. -/
theorem riemann_invariance_42i_via_theta
    (C : ThetaChainCarrier) (hpos : H_pos_sign) :
    ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  obtain ⟨-, hbridge⟩ := riemann_invariance_42i_of_theta C hpos
  have hb : H_bridge := h_bridge_of_zeros_on_line hbridge
  intro s hs
  exact FortyTwoI.Analytic.riemann_invariance_42i hb s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

/-- The spectral half of a theta carrier: what a guest still has to supply once
    the symmetry half is taken from the host. -/
structure ThetaSpectralData where
  /-- Predicate marking zeros from the cuspidal spectrum. -/
  is_cuspidal : ℂ → Prop
  /-- Predicate marking zeros from the residual/Eisenstein spectrum. -/
  is_residual : ℂ → Prop
  /-- Every nontrivial zero lands in one of the two spectra. -/
  spectral_dichotomy : ∀ s : ℂ, NontrivialZero s → is_cuspidal s ∨ is_residual s
  /-- Cuspidal temperedness + Rallis positivity: zero wobble. -/
  cuspidal_tempered_forces_zero_wobble :
    H_pos_sign → ∀ s : ℂ, NontrivialZero s → is_cuspidal s → Wobble s = 0
  /-- Residual-spectrum cancellation: no off-line residual pole. -/
  no_offline_residual_spectrum :
    H_pos_sign → ∀ s : ℂ, NontrivialZero s → is_residual s → Wobble s = 0

/-- A spectral-only guest is a full theta carrier: the symmetry fields are the
    host's own theorems, not hypotheses. -/
def ThetaChainCarrier.ofSpectral (D : ThetaSpectralData) : ThetaChainCarrier where
  self_dual := fun s hs => FortyTwoI.Analytic.h_zero_symmetry s hs
  conj_symm := fun s hs => FortyTwoI.WobbleBridge.nontrivialZero_conj hs
  is_cuspidal := D.is_cuspidal
  is_residual := D.is_residual
  spectral_dichotomy := D.spectral_dichotomy
  cuspidal_tempered_forces_zero_wobble := D.cuspidal_tempered_forces_zero_wobble
  no_offline_residual_spectrum := D.no_offline_residual_spectrum

/-- The connector for a spectral-only guest. -/
theorem riemann_invariance_42i_of_spectral (D : ThetaSpectralData) (hpos : H_pos_sign) :
    H_zero_symmetry ∧ (∀ s : ℂ, NontrivialZero s → s.re = 1 / 2) :=
  riemann_invariance_42i_of_theta (ThetaChainCarrier.ofSpectral D) hpos

/-- **The cover lemma.** If a spectral predicate `P` covers every nontrivial zero,
    `H_pos_sign` is exactly the statement that the wobble vanishes on `P` - no
    more, no less. The forward direction is `h_pos`; the converse reads zero
    wobble as `Re s = 1/2`. -/
theorem h_pos_sign_iff_of_cover {P : ℂ → Prop}
    (hcover : ∀ s : ℂ, NontrivialZero s → P s) :
    H_pos_sign ↔ ∀ s : ℂ, NontrivialZero s → P s → Wobble s = 0 := by
  constructor
  · intro hpos s hs _
    exact h_pos_of_parts hpos h_zero_symmetry s hs
  · intro h s hs
    have hw : Wobble s = 0 := h s hs (hcover s hs)
    have hre : s.re = 1 / 2 := re_eq_half_of_wobble_eq_zero hw
    linarith

/-- **The spectral form of `H_pos_sign`.** Given a carrier's dichotomy, `H_pos_sign`
    is equivalent to the conjunction of the two spectral line-statements - which
    are exactly the carrier's two wobble fields with the `H_pos_sign` hypothesis
    removed. So the theta guest's obligation *is* the bridge: assuming it is
    assuming `H_pos_sign`, hence RH. -/
theorem h_pos_sign_iff_spectral (D : ThetaSpectralData) :
    H_pos_sign ↔ (∀ s : ℂ, NontrivialZero s → D.is_cuspidal s → Wobble s = 0) ∧
      (∀ s : ℂ, NontrivialZero s → D.is_residual s → Wobble s = 0) := by
  constructor
  · intro hpos
    exact ⟨fun s hs _ => h_pos_of_parts hpos h_zero_symmetry s hs,
      fun s hs _ => h_pos_of_parts hpos h_zero_symmetry s hs⟩
  · rintro ⟨hc, hr⟩
    refine (h_pos_sign_iff_of_cover (P := fun s => D.is_cuspidal s ∨ D.is_residual s)
      (fun s hs => D.spectral_dichotomy s hs)).mpr ?_
    rintro s hs (h | h)
    · exact hc s hs h
    · exact hr s hs h

/-- Discharging the residual half leaves the cuspidal half: if residual zeros are
    on the line, `H_pos_sign` is exactly the cuspidal line-statement. -/
theorem h_pos_sign_iff_cuspidal_of_residual (D : ThetaSpectralData)
    (hres : ∀ s : ℂ, NontrivialZero s → D.is_residual s → Wobble s = 0) :
    H_pos_sign ↔ ∀ s : ℂ, NontrivialZero s → D.is_cuspidal s → Wobble s = 0 := by
  rw [h_pos_sign_iff_spectral D]
  exact ⟨fun h => h.1, fun h => ⟨h, hres⟩⟩

/-- Discharging the cuspidal half leaves the residual half. -/
theorem h_pos_sign_iff_residual_of_cuspidal (D : ThetaSpectralData)
    (hcus : ∀ s : ℂ, NontrivialZero s → D.is_cuspidal s → Wobble s = 0) :
    H_pos_sign ↔ ∀ s : ℂ, NontrivialZero s → D.is_residual s → Wobble s = 0 := by
  rw [h_pos_sign_iff_spectral D]
  exact ⟨fun h => h.2, fun h => ⟨hcus, h⟩⟩

/-- `H_bridge` and `H_pos_sign` are the same statement: the one-sided sign gives
    the two-sided wobble through the functional-equation symmetry, and the
    wobble at zero gives the departure's sign. -/
theorem h_bridge_iff_h_pos_sign : H_bridge ↔ H_pos_sign := by
  constructor
  · exact h_pos_sign_of_bridge
  · intro hps s hs
    have hw : Wobble s = 0 := h_pos_of_parts hps h_zero_symmetry s hs
    have hre : s.re = 1 / 2 := re_eq_half_of_wobble_eq_zero hw
    unfold Departure
    linarith

/-- **The spectral form of the 42i balance.** `Is42iBalanced NontrivialZero` - the
    42i framework's condition, whose instance for the zeros is `H_bridge` - is
    exactly the conjunction of the cuspidal and residual line-statements. So a
    theta guest that proves those two has proved the framework's balance
    condition, and nothing more is asked of it. -/
theorem is42iBalanced_iff_spectral (D : ThetaSpectralData) :
    FortyTwoI.Plane.Is42iBalanced NontrivialZero ↔
      (∀ s : ℂ, NontrivialZero s → D.is_cuspidal s → Wobble s = 0) ∧
      (∀ s : ℂ, NontrivialZero s → D.is_residual s → Wobble s = 0) := by
  rw [FortyTwoI.WobbleBridge.is42iBalanced_nontrivialZero_iff, h_bridge_iff_h_pos_sign]
  exact h_pos_sign_iff_spectral D

/-- The zero predicate of the theta guest: a nontrivial zero lying in one of its
    two spectra. -/
def ThetaChainCarrier.guestZero (C : ThetaChainCarrier) (s : ℂ) : Prop :=
  NontrivialZero s ∧ (C.is_cuspidal s ∨ C.is_residual s)

/-- By the dichotomy the guest's zero set is the host's: the spectra cover
    exactly the nontrivial zeros. -/
theorem guestZero_iff (C : ThetaChainCarrier) (s : ℂ) :
    C.guestZero s ↔ NontrivialZero s :=
  ⟨fun h => h.1, fun h => ⟨h, C.spectral_dichotomy s h⟩⟩

/-- Two guests have the same zero set, so a theorem proved for one applies to the
    other. -/
theorem guestZero_congr (C₁ C₂ : ThetaChainCarrier) (s : ℂ) :
    C₁.guestZero s ↔ C₂.guestZero s :=
  (guestZero_iff C₁ s).trans (guestZero_iff C₂ s).symm

/-- Balance transports between guests: their zero sets agree. -/
theorem is42iBalanced_guestZero_iff_guestZero (C₁ C₂ : ThetaChainCarrier) :
    FortyTwoI.Plane.Is42iBalanced C₁.guestZero ↔
      FortyTwoI.Plane.Is42iBalanced C₂.guestZero :=
  (FortyTwoI.Plane.is42iBalanced_congr (guestZero_congr C₁ C₂))

/-- Balance of the guest's zero set is the host's: `Is42iBalanced` for the guest
    is `Is42iBalanced` for `NontrivialZero`. -/
theorem is42iBalanced_guestZero_iff (C : ThetaChainCarrier) :
    FortyTwoI.Plane.Is42iBalanced C.guestZero ↔
      FortyTwoI.Plane.Is42iBalanced NontrivialZero :=
  FortyTwoI.Plane.is42iBalanced_congr (guestZero_iff C)

/-- And that is the bridge, so any guest theorem on the spectra lands on the
    framework's own condition. -/
theorem is42iBalanced_guestZero_iff_h_bridge (C : ThetaChainCarrier) :
    FortyTwoI.Plane.Is42iBalanced C.guestZero ↔ H_bridge :=
  (is42iBalanced_guestZero_iff C).trans
    FortyTwoI.WobbleBridge.is42iBalanced_nontrivialZero_iff

end FortyTwoI.ThetaBridge
