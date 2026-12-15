import FortyTwoI.ModifiedGRH

/-!
# The trivial seeds (`0.39.0`)

The trivial zeros of `ζ` are the integers `-2, -4, -6, …`. They are exactly the
zeros in the closed left half-plane `Re s ≤ 0` — a theorem, not a conjecture
(Stoll–Loeffler–Tao, `riemannZeta_eq_zero_iff_of_re_nonpos`). In 42i notation
they are the seeds that sit on the **real line** (`RealLine s := s.im = 0`) and
carry a negative departure (`Departure s = Re s - 1/2 < 0`).

So a "negative value" cannot disrupt the theorem: a nontrivial zero with `Re ≤ 0`
is impossible — it would contradict the theorem, not merely surprise it. The
only open region is the critical strip `0 < Re s < 1`.

The link from these integers to primes is the Bernoulli story (von Staudt–Clausen;
Kummer), which is *declared* here and not formalized: Mathlib does not carry
von Staudt–Clausen. What *is* formalized is the integer location, and — for
Dirichlet characters — the parity: an even character vanishes at the even
negative integers, an odd character at the odd negative integers. That parity is
42i's `± parity`: the character's value at `-1`.

Attribution: Stoll, Loeffler, Tao (`riemannZeta_eq_zero_iff_of_re_nonpos`).
No target, no `sorry`.
-/

namespace FortyTwoI.TrivialSeeds

open FortyTwoI.Analytic FortyTwoI.ModifiedGRH

/-- Every trivial zero lies on the real line. -/
theorem trivial_zero_on_real_line (n : ℕ) : RealLine (-2 * (n + 1)) := by
  unfold RealLine
  simp

/-- Every zero in the closed left half-plane is trivial (Stoll–Loeffler–Tao). -/
theorem zero_of_nonpos_re_is_trivial {s : ℂ} (hs : s.re ≤ 0) (hz : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * (n + 1) :=
  (riemannZeta_eq_zero_iff_of_re_nonpos hs).mp hz

/-- No nontrivial zero has real part at most `0`: a "negative value" is impossible. -/
theorem nontrivial_zero_has_pos_re {s : ℂ} (hz : riemannZeta s = 0)
    (htrivial : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re := by
  by_contra h
  exact htrivial (zero_of_nonpos_re_is_trivial (not_lt.mp h) hz)

/-- A zero with departure at most `-1/2` (real part at most `0`) is a trivial seed. -/
theorem zero_of_departure_le_neg_half {s : ℂ} (hz : riemannZeta s = 0)
    (h : Departure s ≤ -1 / 2) : ∃ n : ℕ, s = -2 * (n + 1) := by
  unfold Departure at h
  exact zero_of_nonpos_re_is_trivial (by linarith) hz

/-- Every trivial zero has negative departure. -/
theorem trivial_zero_departure_negative (n : ℕ) : Departure (-2 * (n + 1)) < 0 := by
  unfold Departure
  have h : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
  simp
  linarith

/-! ## Dirichlet parity: the trivial zeros follow the character's sign at `-1` -/

/-- An even character (value `1` at `-1`) vanishes at the even negative integers. -/
theorem even_character_trivial_zero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : DirichletCharacter.Even χ) (n : ℕ) [NeZero n] :
    DirichletCharacter.LFunction χ (-(2 * n)) = 0 :=
  hχ.LFunction_neg_two_mul_nat n

/-- An odd character (value `-1` at `-1`) vanishes at the odd negative integers. -/
theorem odd_character_trivial_zero (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : DirichletCharacter.Odd χ) (n : ℕ) :
    DirichletCharacter.LFunction χ (-(2 * n) - 1) = 0 :=
  hχ.LFunction_neg_two_mul_nat_sub_one n

structure TrivialSeedsLayer : Prop where
  trivial_zero_on_real_line : ∀ n : ℕ, RealLine (-2 * (n + 1))
  zero_of_nonpos_re_is_trivial :
    ∀ s : ℂ, s.re ≤ 0 → riemannZeta s = 0 → ∃ n : ℕ, s = -2 * (n + 1)
  trivial_zero_departure_negative : ∀ n : ℕ, Departure (-2 * (n + 1)) < 0

theorem trivial_seeds_layer : TrivialSeedsLayer where
  trivial_zero_on_real_line := trivial_zero_on_real_line
  zero_of_nonpos_re_is_trivial := fun _ hs hz => zero_of_nonpos_re_is_trivial hs hz
  trivial_zero_departure_negative := trivial_zero_departure_negative

end FortyTwoI.TrivialSeeds
