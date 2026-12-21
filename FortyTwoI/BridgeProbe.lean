import FortyTwoI.Partition
import FortyTwoI.CarrierBridge

/-!
# Bridge probe (`0.41.0` diagnostic)

Instantiate `CarrierBridge.FoldedCarrier` with the completed zeta:

- `totalCharge s = ‖Λ s‖`, where `Λ = completedRiemannZeta`;
- `charge = (d + T)/2`, `dualCharge = (−d + T)/2` with `d = signedDeparture`.

`Λ` is fold-symmetric (`completedRiemannZeta_one_sub`), so `reflect_swaps` holds;
`charge − dualCharge = d`, so `calibrated` holds.

The probe proves the *general* barrier (`CarrierZero → Re = 1/2`, inherited from
`CarrierBridge`) and then the diagnostic: the missing half
`NontrivialZero → CarrierZero` is **equivalent to RH**. So this carrier is a
re-expression of RH, not a smaller proof — the analytic content is exactly the
hypothesis it was supposed to discharge.

No target, no `sorry`, no external import.
-/

namespace FortyTwoI.BridgeProbe

open FortyTwoI.Analytic FortyTwoI.Plane FortyTwoI.CarrierBridge FortyTwoI.Partition

/-- The total folded charge: the modulus of the completed zeta. -/
noncomputable def totalCharge (s : ℂ) : ℝ := ‖completedRiemannZeta s‖

/-- `Λ` is fold-symmetric, so the total charge is. -/
theorem totalCharge_reflect (s : ℂ) : totalCharge (reflect s) = totalCharge s := by
  unfold totalCharge reflect
  rw [completedRiemannZeta_one_sub]

/-- The carrier: split the departure into a symmetric nonnegative total. -/
noncomputable def zetaCarrier : FoldedCarrier where
  charge := fun s => (signedDeparture s + totalCharge s) / 2
  dualCharge := fun s => (-signedDeparture s + totalCharge s) / 2
  calibrated := by
    intro s
    show signedDeparture s =
      (signedDeparture s + totalCharge s) / 2 - (-signedDeparture s + totalCharge s) / 2
    ring
  reflect_swaps := by
    intro s
    have hT : totalCharge (reflect s) = totalCharge s := totalCharge_reflect s
    constructor
    · show (signedDeparture (reflect s) + totalCharge (reflect s)) / 2 =
        (-signedDeparture s + totalCharge s) / 2
      rw [signedDeparture_reflect, hT]
    · show (-signedDeparture (reflect s) + totalCharge (reflect s)) / 2 =
        (signedDeparture s + totalCharge s) / 2
      rw [signedDeparture_reflect, hT]
      ring

/-- At a non-trivial zero the total charge vanishes (`Λ = Γℝ · ζ`, `Γℝ ≠ 0`). -/
theorem totalCharge_zero_of_nontrivial {s : ℂ} (hz : NontrivialZero s) :
    totalCharge s = 0 := by
  rcases hz with ⟨hζ, hne, hpos, hlt⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have hC : completedRiemannZeta s = 0 := by
    by_contra hC
    rw [riemannZeta_def_of_ne_zero hs0] at hζ
    exact (div_ne_zero hC hG) hζ
  show ‖completedRiemannZeta s‖ = 0
  rw [hC, norm_zero]

/-- On a non-trivial zero, `CarrierZero ↔ Re s = 1/2`. -/
theorem carrierZero_iff_re {s : ℂ} (hz : NontrivialZero s) :
    CarrierZero zetaCarrier s ↔ s.re = 1 / 2 := by
  constructor
  · intro hcz
    exact carrierZero_on_nominal_plane zetaCarrier hcz
  · intro hre
    have hd : signedDeparture s = 0 := by
      unfold signedDeparture
      linarith
    have hT : totalCharge s = 0 := totalCharge_zero_of_nontrivial hz
    constructor
    · show (signedDeparture s + totalCharge s) / 2 = 0
      rw [hd, hT]
      ring
    · show (-signedDeparture s + totalCharge s) / 2 = 0
      rw [hd, hT]
      ring

/--
The carrier's zeros are honest: `CarrierZero → NontrivialZero` is free. `CarrierZero`
forces `Re = 1/2` and `Λ = 0`; on the line `Γℝ ≠ 0`, so `Λ = 0` turns into `ζ = 0`.
-/
theorem carrierZero_imp_nontrivial {s : ℂ} (hcz : CarrierZero zetaCarrier s) :
    NontrivialZero s := by
  have h1 : (signedDeparture s + totalCharge s) / 2 = 0 := hcz.1
  have h2 : (-signedDeparture s + totalCharge s) / 2 = 0 := hcz.2
  have hT : totalCharge s = 0 := by linarith
  have hd : signedDeparture s = 0 := by linarith
  have hre : s.re = 1 / 2 := by
    unfold signedDeparture at hd
    linarith
  have hpos : 0 < s.re := by linarith
  have hlt : s.re < 1 := by linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hT0 : completedRiemannZeta s = 0 := by
    rw [totalCharge] at hT
    exact norm_eq_zero.mp hT
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hpos
    simp at hpos
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have hζ : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, hT0, zero_div]
  exact ⟨hζ, hne, hpos, hlt⟩

/--
The clean statement: the carrier's zero set **is** the non-trivial zero set exactly
when RH holds. The forward half is free (`carrierZero_imp_nontrivial`); the gap is
`NontrivialZero → CarrierZero`, which is RH.
-/
theorem carrierZero_iff_nontrivial :
    (∀ s : ℂ, CarrierZero zetaCarrier s ↔ NontrivialZero s) ↔ RhStatement := by
  constructor
  · intro h s hz
    exact carrierZero_on_nominal_plane zetaCarrier ((h s).mpr hz)
  · intro hrh s
    exact ⟨carrierZero_imp_nontrivial, fun hz => (carrierZero_iff_re hz).mpr (hrh s hz)⟩

/--
The diagnostic: the missing half of the bridge map —
"every non-trivial zero is a carrier zero" — is **equivalent to RH**.
-/
theorem bridge_iff_rh :
    (∀ s : ℂ, NontrivialZero s → CarrierZero zetaCarrier s) ↔ RhStatement := by
  constructor
  · intro h s hz
    exact carrierZero_on_nominal_plane zetaCarrier (h s hz)
  · intro hrh s hz
    exact (carrierZero_iff_re hz).mpr (hrh s hz)

end FortyTwoI.BridgeProbe
