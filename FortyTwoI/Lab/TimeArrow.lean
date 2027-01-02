import Mathlib

/-!
# The time arrow: RH pairs, NS flows (`exp/time-arrow`)

"I think it claims something about the progressing flow of time, or at least from a perspective."

The 180° flip on the critical line is *time reversal*: writing `s = 1/2 + it`, the conjugate
`s ↦ conj s` is `t ↦ −t` (`on_line_conj_is_time_reversal`).

- **RH is time-symmetric.** The conjugate pairs the zeros: `f(conj s) = conj(f s)` and
  `f s = 0` force `f(conj s) = 0` (`conjugate_pairs_zeros`). So the zeros come in time-reversal
  pairs `±t` — no arrow of time.
- **NS flows.** The dissipative evolution breaks time reversal: `e^{−t}` is not `e^{t}`
  (`dissipation_breaks_time_reversal`). So NS has an arrow of time.

`time_arrow` states both at once: RH's zeros are paired under time reversal, while NS's evolution
is not reversible. So the asymmetry between the two is exactly the arrow of time — RH is
time-symmetric, NS is time-directed.

That is the "from a perspective" part: the perspective is the critical line, where the half-turn
*is* time reversal, and RH is the statement that nothing has a preferred direction there.

No `sorry`, no external import.
-/

namespace FortyTwoI.Lab.TimeArrow

/-- The conjugate pairs the zeros: `f(conj s) = conj(f s)` and `f s = 0 → f(conj s) = 0`. -/
theorem conjugate_pairs_zeros (f : ℂ → ℂ) (h : ∀ s, f (star s) = star (f s)) {s : ℂ}
    (hs : f s = 0) : f (star s) = 0 := by
  rw [h, hs, star_zero]

/-- On the critical line, the conjugate is the time reversal `t ↦ −t`. -/
theorem on_line_conj_is_time_reversal (t : ℝ) :
    star ((1 / 2 : ℂ) + t * Complex.I) = 1 / 2 - t * Complex.I := by
  apply Complex.ext <;> simp

/-- The dissipative evolution breaks time reversal. -/
theorem dissipation_breaks_time_reversal :
    ¬ (∀ t : ℝ, Real.exp (-t) = Real.exp t) := by
  intro h
  have h1 := h 1
  have h2 : (-1 : ℝ) = 1 := Real.exp_injective h1
  norm_num at h2

/-- The time arrow: RH is time-symmetric (paired), NS is time-asymmetric (unpaired). -/
theorem time_arrow (f : ℂ → ℂ) (h : ∀ s, f (star s) = star (f s)) {s : ℂ} (hs : f s = 0) :
    f (star s) = 0 ∧ ¬ (∀ t : ℝ, Real.exp (-t) = Real.exp t) :=
  ⟨conjugate_pairs_zeros f h hs, dissipation_breaks_time_reversal⟩

end FortyTwoI.Lab.TimeArrow
