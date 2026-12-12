import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# 42i trust zones on `ℂ`

Asymmetric trust classification with hard barriers at `0`, `1/2`, `42`, not a
whole-plane `1 - s` mirror. The matching `Plane.reflect` remains separate and
must not be restricted or applied across trust zones. No rendered / verified /
RH claims.
-/

namespace FortyTwoI.TrustZone

/-- The 42i security trust classification on the complex plane. -/
inductive TrustLevel : Type where
  | falseZone             -- s.re < 0
  | unverifiedNegIm       -- 0 ≤ s.re ∧ s.im < 0
  | unverifiedReZeroPosIm -- s.re = 0 ∧ s.im > 0
  | nullGround            -- s = 0
  | assumedTrue           -- 0 < s.re < 42 ∧ s.im ≥ 0
  | verifiedPrivate       -- s.re ≥ 42 ∧ s.im ≥ 0
  deriving DecidableEq, Repr

/-- Negative real part: rejected / invalid, cannot be any valid trust zone. -/
def IsFalseZone (s : ℂ) : Prop := s.re < 0

/-- Irreducible `null` ground; nothing precedes it. -/
def IsNullGround (s : ℂ) : Prop := s.re = 0 ∧ s.im = 0

/-- Non-negative real part but negative imaginary phase; audit / witness required. -/
def IsUnverifiedNegIm (s : ℂ) : Prop := 0 ≤ s.re ∧ s.im < 0

/-- Real-part-zero positive imaginary phase, excluding `null`. -/
def IsUnverifiedReZeroPosIm (s : ℂ) : Prop := s.re = 0 ∧ 0 < s.im

/-- Provisional / conditional corridor `0 < Re(s) < 42`, non-negative phase. -/
def IsAssumedTrue (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 42 ∧ 0 ≤ s.im

/-- Private verified floor `42 ≤ Re(s)`, non-negative phase. -/
def IsVerifiedPrivate (s : ℂ) : Prop :=
  42 ≤ s.re ∧ 0 ≤ s.im

/-- Nominal line inside `IsAssumedTrue`, separate from `IsVerifiedPrivate`. -/
def IsNominalLineInsideAssumedTrue (s : ℂ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ s = (1 / 2 : ℝ) + (t : ℂ) * Complex.I ∧ IsAssumedTrue s

/-- Nothing in `IsFalseZone` can be any valid trust state. -/
theorem falseZone_disjoint_valid (s : ℂ) (hf : IsFalseZone s) :
    ¬ IsNullGround s ∧ ¬ IsUnverifiedNegIm s ∧ ¬ IsUnverifiedReZeroPosIm s ∧
      ¬ IsAssumedTrue s ∧ ¬ IsVerifiedPrivate s := by
  unfold IsFalseZone IsNullGround IsUnverifiedNegIm IsUnverifiedReZeroPosIm IsAssumedTrue IsVerifiedPrivate at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- Strictly positive real + non-negative phase splits `0..42` vs `42+`. -/
theorem positive_quadrant_dichotomy (s : ℂ)
    (hre : 0 < s.re) (him : 0 ≤ s.im) :
    IsAssumedTrue s ∨ IsVerifiedPrivate s := by
  by_cases h42 : s.re < 42
  · left
    exact ⟨hre, h42, him⟩
  · right
    have h42' : 42 ≤ s.re := by linarith
    exact ⟨h42', him⟩

/-- `1/2 + i t`, `t ≥ 0`, lies strictly inside `AssumedTrue`, not `VerifiedPrivate`. -/
theorem nominal_line_is_assumedTrue (t : ℝ) (ht : 0 ≤ t) :
    IsAssumedTrue ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
    norm_num
  · simpa using ht

/-- The `1/2` nominal line does not cross `42`. -/
theorem nominal_line_not_verifiedPrivate (t : ℝ) (ht : 0 ≤ t) :
    ¬ IsVerifiedPrivate ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) :=
  verifiedPrivate_not_assumedTrue _ (nominal_line_is_assumedTrue t ht)
where
  verifiedPrivate_not_assumedTrue (s : ℂ) (ha : IsAssumedTrue s) : ¬ IsVerifiedPrivate s := by
    unfold IsAssumedTrue IsVerifiedPrivate at *
    intro hv
    linarith

/-- `VerifiedPrivate` excludes `AssumedTrue`. -/
theorem verifiedPrivate_not_assumedTrue (s : ℂ) (hv : IsVerifiedPrivate s) :
    ¬ IsAssumedTrue s := by
  unfold IsVerifiedPrivate IsAssumedTrue at *
  intro ha
  linarith

/-- `VerifiedPrivate` is monotonic above `42`; it does not include reflection `1 - s`. -/
theorem verifiedPrivate_no_reflection_to_falseZone (s : ℂ) (hv : IsVerifiedPrivate s) :
    IsFalseZone (1 - s) := by
  unfold IsVerifiedPrivate IsFalseZone at *
  have hre : 1 - s.re < 0 := by linarith
  simpa using hre

/-- If `s.re=42`, then `(1-s).re=-41`; `1-s` is not a `VerifiedPrivate` symmetry. -/
theorem reflect_verifiedPrivate_lands_falseZone (s : ℂ)
    (hre : s.re = 42) (him : 0 ≤ s.im) :
    IsFalseZone (1 - s) ∧ ¬ IsVerifiedPrivate (1 - s) := by
  have hv : IsVerifiedPrivate s := ⟨by linarith, him⟩
  have hf : IsFalseZone (1 - s) := verifiedPrivate_no_reflection_to_falseZone s hv
  exact ⟨hf, (falseZone_disjoint_valid (1 - s) hf).2.2.2.2⟩

end FortyTwoI.TrustZone
