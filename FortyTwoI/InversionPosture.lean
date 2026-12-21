import FortyTwoI.TickRotation
import FortyTwoI.TruthStatus
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-!
# Inversion posture (`0.21.0`)

A security check for the dual-plane architecture. It takes the upstream known
answer `s.re = 1/2` as a hypothesis and checks the inversion algebra:

- `mirror s = -s`; three inversions give `-1/2` (decry), four return `1/2` (match);
- three tick rotations send `R0` to `R3` (the complement), four return `R0`;
- three status complements send `verifiedTrue` to `verifiedFalse`, four return
  `verifiedTrue`.

If a model's inversion does not produce these, the posture decries. This does
not prove RH and does not use the upstream proof; it only checks that the
declared inversions agree with the known answer. No analytic bridge is
discharged; the repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.InversionPosture

open FortyTwoI.TickRotation
open FortyTwoI.TruthStatus

noncomputable def mirror (s : ℂ) : ℂ := -s

theorem mirror_involutive (s : ℂ) : mirror (mirror s) = s := by
  simp [mirror]

noncomputable def invert3 (s : ℂ) : ℂ := mirror (mirror (mirror s))
noncomputable def invert4 (s : ℂ) : ℂ := mirror (mirror (mirror (mirror s)))

theorem invert3_re (s : ℂ) : (invert3 s).re = -s.re := by
  simp [invert3, mirror]

theorem invert4_re (s : ℂ) : (invert4 s).re = s.re := by
  simp [invert4, mirror]

def Matches (x : ℝ) : Prop := x = 1 / 2
def Decries (x : ℝ) : Prop := x = -1 / 2

theorem invert3_decries (s : ℂ) (h : Matches s.re) :
    Decries (invert3 s).re := by
  unfold Matches at h
  unfold Decries
  rw [invert3_re]
  linarith

theorem invert4_matches (s : ℂ) (h : Matches s.re) :
    Matches (invert4 s).re := by
  unfold Matches at h ⊢
  rw [invert4_re]
  exact h

def rotate3 : FortyTwoI.Rotation.Register → FortyTwoI.Rotation.Register :=
  fun r => FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate r))

def rotate4 : FortyTwoI.Rotation.Register → FortyTwoI.Rotation.Register :=
  fun r => FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate r)))

theorem rotate3_R0 :
    rotate3 FortyTwoI.Rotation.Register.R0 = FortyTwoI.Rotation.Register.R3 := by
  simp [rotate3, FortyTwoI.TickRotation.rotate]

theorem rotate4_R0 :
    rotate4 FortyTwoI.Rotation.Register.R0 = FortyTwoI.Rotation.Register.R0 := by
  simp [rotate4, FortyTwoI.TickRotation.rotate]

def complement3 : FortyTwoI.TruthStatus.Status → FortyTwoI.TruthStatus.Status :=
  fun s => FortyTwoI.TickRotation.complement (FortyTwoI.TickRotation.complement (FortyTwoI.TickRotation.complement s))

def complement4 : FortyTwoI.TruthStatus.Status → FortyTwoI.TruthStatus.Status :=
  fun s => FortyTwoI.TickRotation.complement (FortyTwoI.TickRotation.complement (FortyTwoI.TickRotation.complement (FortyTwoI.TickRotation.complement s)))

theorem complement3_verifiedTrue :
    complement3 FortyTwoI.TruthStatus.Status.verifiedTrue = FortyTwoI.TruthStatus.Status.verifiedFalse := by
  simp [complement3, FortyTwoI.TickRotation.complement]

theorem complement4_verifiedTrue :
    complement4 FortyTwoI.TruthStatus.Status.verifiedTrue = FortyTwoI.TruthStatus.Status.verifiedTrue := by
  simp [complement4, FortyTwoI.TickRotation.complement]

structure PostureLayer : Prop where
  mirror_involutive : ∀ s : ℂ, mirror (mirror s) = s
  invert3_re : ∀ s : ℂ, (invert3 s).re = -s.re
  invert4_re : ∀ s : ℂ, (invert4 s).re = s.re
  invert3_decries : ∀ s : ℂ, Matches s.re → Decries (invert3 s).re
  invert4_matches : ∀ s : ℂ, Matches s.re → Matches (invert4 s).re
  rotate3_R0 : rotate3 FortyTwoI.Rotation.Register.R0 = FortyTwoI.Rotation.Register.R3
  rotate4_R0 : rotate4 FortyTwoI.Rotation.Register.R0 = FortyTwoI.Rotation.Register.R0
  complement3_verifiedTrue : complement3 FortyTwoI.TruthStatus.Status.verifiedTrue = FortyTwoI.TruthStatus.Status.verifiedFalse
  complement4_verifiedTrue : complement4 FortyTwoI.TruthStatus.Status.verifiedTrue = FortyTwoI.TruthStatus.Status.verifiedTrue

theorem inversion_posture : PostureLayer where
  mirror_involutive := mirror_involutive
  invert3_re := invert3_re
  invert4_re := invert4_re
  invert3_decries := invert3_decries
  invert4_matches := invert4_matches
  rotate3_R0 := rotate3_R0
  rotate4_R0 := rotate4_R0
  complement3_verifiedTrue := complement3_verifiedTrue
  complement4_verifiedTrue := complement4_verifiedTrue

end FortyTwoI.InversionPosture
