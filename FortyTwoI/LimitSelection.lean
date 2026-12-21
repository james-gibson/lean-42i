import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Limit selection (`0.14.0`)

If a sequence approaches `1` and another approaches `2`, two different limits
exist:

- the ratio `aₙ / bₙ` tends to `1/2`;
- the additive midpoint `(aₙ + bₙ) / 2` tends to `3/2`.

Both are genuine limits. They are limits of different functionals, not a
failure of either. This module records the distinction and the two centers.
42i uses the ratio/normalization functional by definition; the limit reading
does not force that choice.

This is a checked limit component, not a bridge to ζ or BSD. It does not
formalize L-functions, ranks, BSD, or Faltings, and it discharges no analytic
bridge. The repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.LimitSelection

open Filter Topology

/-- The ratio of two convergent sequences tends to the ratio of the limits. -/
theorem tendsto_ratio {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B))
    (hB : B ≠ 0) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (A / B)) :=
  ha.div hb hB

/-- The additive midpoint of two convergent sequences tends to the midpoint of
    the limits. -/
theorem tendsto_midpoint {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => (a n + b n) / 2) atTop (𝓝 ((A + B) / 2)) :=
  (ha.add hb).div_const 2

/-- The two functionals compared on the limits `1` and `2`. -/
inductive WindowFunctional where
  | ratio
  | midpoint
  deriving DecidableEq, Repr

/-- The center selected by each functional. -/
noncomputable def centerOf : WindowFunctional → ℝ
  | .ratio => (1 : ℝ) / 2
  | .midpoint => ((1 : ℝ) + 2) / 2

/-- The ratio functional selects `1/2`. -/
theorem ratio_center : centerOf .ratio = 1 / 2 := by
  unfold centerOf
  norm_num

/-- The additive-midpoint functional selects `3/2`. -/
theorem midpoint_center : centerOf .midpoint = 3 / 2 := by
  unfold centerOf
  norm_num

/-- The two functionals select different centers. -/
theorem centers_differ : centerOf .ratio ≠ centerOf .midpoint := by
  unfold centerOf
  norm_num

/-- For any sequences approaching `1` and `2`, the ratio limit is `1/2` and the
    additive-midpoint limit is `3/2`. -/
theorem limit_pair_distinct {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 2)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => (a n + b n) / 2) atTop (𝓝 (3 / 2)) := by
  constructor
  · simpa using tendsto_ratio ha hb (by norm_num : (2 : ℝ) ≠ 0)
  · simpa [show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num] using tendsto_midpoint ha hb

/-- The checked limit-selection layer. -/
structure LimitSelectionLayer : Prop where
  ratio_limit : ∀ {a b : ℕ → ℝ} {A B : ℝ},
    Tendsto a atTop (𝓝 A) → Tendsto b atTop (𝓝 B) → B ≠ 0 →
    Tendsto (fun n => a n / b n) atTop (𝓝 (A / B))
  midpoint_limit : ∀ {a b : ℕ → ℝ} {A B : ℝ},
    Tendsto a atTop (𝓝 A) → Tendsto b atTop (𝓝 B) →
    Tendsto (fun n => (a n + b n) / 2) atTop (𝓝 ((A + B) / 2))
  limit_pair_distinct : ∀ {a b : ℕ → ℝ},
    Tendsto a atTop (𝓝 1) → Tendsto b atTop (𝓝 2) →
    Tendsto (fun n => a n / b n) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => (a n + b n) / 2) atTop (𝓝 (3 / 2))
  ratio_center : centerOf .ratio = 1 / 2
  midpoint_center : centerOf .midpoint = 3 / 2
  centers_differ : centerOf .ratio ≠ centerOf .midpoint

/-- Checked `0.14.0` limit-selection layer. -/
theorem limit_selection_layer : LimitSelectionLayer where
  ratio_limit := tendsto_ratio
  midpoint_limit := tendsto_midpoint
  limit_pair_distinct := limit_pair_distinct
  ratio_center := ratio_center
  midpoint_center := midpoint_center
  centers_differ := centers_differ

end FortyTwoI.LimitSelection
