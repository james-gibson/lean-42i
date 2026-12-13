import FortyTwoI.Analytic

/-!
# The unique null phase (`0.37.0`)

Generalize the null from the hard-coded `1/2` to an arbitrary real `c`:

- `Departure_c c s = s.re − c`
- `Wobble_c c s = |s.re − c|`

and ask where the functional-equation involution `s ↦ 1 − s` still behaves:

- `departure_odd_unique`: departure is *odd* under `1 − s` exactly when `c = 1/2`.
- `wobble_isometry_unique`: wobble is *isometric* under `1 − s` exactly when `c = 1/2`.

So `1/2` is the **unique** null phase at which the involution preserves wobble and
flips departure. The charge involution `q_a + q_b = 0` requires it, and the twin
pairing — `1 − s` carrying the opposite departure — decoheres at any other null.
The operational zero `0_42 = 1/2` is not a convention; it is **forced** by the
involution. This pins the anchor, not the Riemann Hypothesis. No target claimed;
the repository carries no `sorry`.
-/

namespace FortyTwoI.UniqueNull

open FortyTwoI.Analytic

/-- Departure anchored at an arbitrary null phase `c`. -/
noncomputable def Departure_c (c : ℝ) (s : ℂ) : ℝ := s.re - c

/-- Wobble anchored at an arbitrary null phase `c`. -/
noncomputable def Wobble_c (c : ℝ) (s : ℂ) : ℝ := |s.re - c|

/-- Departure is odd under `s ↦ 1 − s` exactly when the null is `1/2`. -/
theorem departure_odd_unique (c : ℝ) :
    (∀ s : ℂ, Departure_c c (1 - s) = -Departure_c c s) ↔ c = 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0
    unfold Departure_c at h0
    simp at h0
    linarith
  · rintro rfl
    intro s
    simpa [Departure_c, Departure] using departure_one_sub s

/-- Wobble is isometric under `s ↦ 1 − s` exactly when the null is `1/2`. -/
theorem wobble_isometry_unique (c : ℝ) :
    (∀ s : ℂ, Wobble_c c (1 - s) = Wobble_c c s) ↔ c = 1 / 2 := by
  constructor
  · intro h
    have hc := h (c : ℂ)
    unfold Wobble_c at hc
    have hz : |(1 - (c : ℂ)).re - c| = 0 := by
      simpa using hc
    have h0 : (1 - (c : ℂ)).re - c = 0 := abs_eq_zero.mp hz
    have h1 : 1 - c - c = 0 := by
      simpa using h0
    linarith
  · rintro rfl
    intro s
    simpa [Wobble_c, Wobble] using wobble_one_sub s

structure UniqueNullLayer : Prop where
  departure_odd_unique : ∀ c : ℝ,
    (∀ s : ℂ, Departure_c c (1 - s) = -Departure_c c s) ↔ c = 1 / 2
  wobble_isometry_unique : ∀ c : ℝ,
    (∀ s : ℂ, Wobble_c c (1 - s) = Wobble_c c s) ↔ c = 1 / 2

theorem unique_null_layer : UniqueNullLayer where
  departure_odd_unique := departure_odd_unique
  wobble_isometry_unique := wobble_isometry_unique

end FortyTwoI.UniqueNull
