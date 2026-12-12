import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Corrected core of the v2 idea, in the carrier the repo actually uses (ℂ/ℝ):
the operational zero is `1/2`, the π-turn about it is `z ↦ 1 - z`, and the
invariant is the *orbit* invariant (wobble preserved), not the fixed point.
-/

namespace Prep

noncomputable def Wobble (z : ℂ) : ℝ := |z.re - 1 / 2|

noncomputable def rotPi (z : ℂ) : ℂ := 1 - z

theorem center_fixed : rotPi ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
  simp [rotPi, Complex.ext_iff]
  norm_num

theorem wobble_preserved (z : ℂ) : Wobble (rotPi z) = Wobble z := by
  unfold Wobble rotPi
  simp only [Complex.sub_re, Complex.one_re]
  rw [show (1 - z.re - 1 / 2) = -(z.re - 1 / 2) by ring]
  exact abs_neg _

theorem rotPi_involutive (z : ℂ) : rotPi (rotPi z) = z := by
  simp [rotPi]

end Prep
