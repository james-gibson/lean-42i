import Mathlib.NumberTheory.LSeries.RiemannZeta
import FortyTwoI.Analytic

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
below proves it. `re_eq_half_of_wobble_eq_zero` is a local specialization of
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

end FortyTwoI.ThetaBridge
