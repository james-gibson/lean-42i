import FortyTwoI.Lab.LevelRepulsion

/-!
# Statement bridge: hexagon:2612.00212v1 (oscillating convolution ratios)

Source: Peiwei Wu and Qian Peng, `hexagon:2612.00212v1`, paper.tex
sha256:ed01acb912cb92c67a731260b21a8879c37c2de9be39a122b66e6004cfdd8529,
CC BY 4.0, Lean 4.33.1 formalization at Zenodo 10.5281/zenodo.24746416.

Purpose: use the externally observed [-1,1] cluster-set result to try to break
42i's `no_uniform_gap` and `bands` readings. This module states an abstract
sequence-level bridge in 42i notation; it is NOT a proof of the group-algebra
theorem.
-/

open scoped Topology

namespace FortyTwoI.Bridge

/-- Abstract statement of the external oscillation property: signed normalized
ratios have every point of [-1,1] as a subsequential limit. -/
def RatioOscillationFull (r : ℕ → ℝ) : Prop :=
  ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ φ : ℕ → ℕ,
    StrictMono φ ∧ Filter.Tendsto (fun k => r (φ k)) Filter.atTop (𝓝 y)

/-- 42i-notation no-uniform-gap slot on the same ratio sequence. -/
def NoUniformGapSlot (r : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n, |r n| < ε

/-- Statement bridge: full oscillation implies the 42i no-uniform-gap slot. -/
theorem oscillation_bridge (r : ℕ → ℝ) :
    RatioOscillationFull r → NoUniformGapSlot r := by
  intro h ε hε
  rcases h 0 (by constructor <;> norm_num) with ⟨φ, hmono, htend⟩
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  refine ⟨φ N, ?_⟩
  have hd := hN N (le_rfl)
  simpa [Real.dist_eq, abs_of_nonneg] using hd

end FortyTwoI.Bridge
