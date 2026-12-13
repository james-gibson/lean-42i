import FortyTwoI.Analytic

/-!
# The modified grand Riemann hypothesis in 42i notation (`0.38.0`)

Sarnak's **modified grand Riemann hypothesis** (mGRH) asserts that the non-trivial
zeros of all automorphic L-functions lie on the critical line `Re(s) = 1/2` or on
the real line `Im(s) = 0`. 42i does not claim it and does not reduce it: it only
**notates** the statement, in the primitives the ledger already owns — the `line`
and the `zero/seed` — and the disjunction already fixed by `truth-value` (0.11.0).

In 42i notation the two allowed loci are the two loci left simple by the
functional-equation involution `s ↦ 1 - s` (the **fold**):

- the **critical line** `CriticalLine s := Wobble s = 0` — the line on which wobble
  (departure magnitude) vanishes. By 0.37.0 (`departure_odd_unique`,
  `wobble_isometry_unique`) this is the unique null phase `c = 1/2`: it is where the
  fold preserves wobble and flips departure, and it is invariant under the fold.
- the **real line** `RealLine s := s.im = 0` — also invariant under the fold, on
  which the fold acts as the reflection `x ↦ 1 - x`.

The two lines meet exactly at the seed `s = 1/2 = 0_42`
(`critical_and_real_is_seed`).

The `ModifiedGrandRiemann` proposition is stated over an abstract zero-predicate
`IsZero : ℂ → Prop` (a **declared correspondence** to "non-trivial zero of the
automorphic L-function of π"; automorphic L-functions are not in Mathlib). The
self-dual / abelian case (Dirichlet L-functions `L(s, χ)`) lives under the same
notation with the real-line disjunct collapsed — nothing new is claimed there.

No target, no `sorry`, no reduction claimed.
-/

namespace FortyTwoI.ModifiedGRH

open FortyTwoI.Analytic

/-- The critical line: real part equals the unique null phase `1/2` (wobble vanishes). -/
def CriticalLine (s : ℂ) : Prop := Wobble s = 0

/-- The real line: imaginary part vanishes. -/
def RealLine (s : ℂ) : Prop := s.im = 0

/--
Sarnak's modified grand Riemann hypothesis as a 42i statement: every non-trivial
zero of (the automorphic L-function abstracted by) `IsZero` lies on the critical
line or the real line. Attribution: P. Sarnak; 42i only notates, never asserts.
-/
def ModifiedGrandRiemann (IsZero : ℂ → Prop) : Prop :=
  ∀ s : ℂ, IsZero s → CriticalLine s ∨ RealLine s

/-- The critical line as the zero-departure locus: wobble vanishes iff signed departure vanishes. -/
theorem critical_line_iff_departure_zero (s : ℂ) :
    CriticalLine s ↔ Departure s = 0 := by
  unfold CriticalLine
  rw [Wobble, Departure]
  exact abs_eq_zero

/-- The critical line is invariant under the fold `s ↦ 1 - s`. -/
theorem critical_line_invariant (s : ℂ) :
    CriticalLine (1 - s) ↔ CriticalLine s := by
  simp [CriticalLine, wobble_one_sub s]

/-- The real line is invariant under the fold `s ↦ 1 - s`. -/
theorem real_line_invariant (s : ℂ) :
    RealLine (1 - s) ↔ RealLine s := by
  simp [RealLine, Complex.sub_im]

/-- The critical line and the real line meet exactly at the seed `0_42 = 1/2`. -/
theorem critical_and_real_is_seed (s : ℂ) :
    CriticalLine s → RealLine s → s = 1 / 2 := by
  intro hc hr
  unfold CriticalLine at hc
  unfold RealLine at hr
  have hre : s.re = 1 / 2 := by
    have hw : |s.re - 1 / 2| = 0 := by simpa [Wobble] using hc
    linarith [abs_eq_zero.mp hw]
  apply Complex.ext
  · simpa using hre
  · simpa using hr

structure ModifiedGRHLayer : Prop where
  critical_line_invariant : ∀ s : ℂ, CriticalLine (1 - s) ↔ CriticalLine s
  real_line_invariant : ∀ s : ℂ, RealLine (1 - s) ↔ RealLine s
  critical_and_real_is_seed : ∀ s : ℂ, CriticalLine s → RealLine s → s = 1 / 2

theorem modified_grh_layer : ModifiedGRHLayer where
  critical_line_invariant := critical_line_invariant
  real_line_invariant := real_line_invariant
  critical_and_real_is_seed := critical_and_real_is_seed

end FortyTwoI.ModifiedGRH
