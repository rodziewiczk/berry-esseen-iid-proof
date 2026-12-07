module

public import BerryEsseen.Probability.OptimalPositivity
public import Mathlib.Topology.Order.IsLUB

/-!
# An actual-law maximizing sequence

The positive-score supremum is nonempty, bounded and strictly positive.
Choose laws and thresholds representing a monotone sequence of its elements,
then discard a finite prefix so that every score is at least half the optimum.
No compactness or existence of a maximizing law is assumed in this construction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter BerryEsseen.Mixture
open scoped Topology

namespace BerryEsseen

/-- A monotone maximizing sequence of actual standardized laws and normalized
thresholds, with the positive lower bound needed for moment and threshold
confinement. This statement does not assert attainment. -/
theorem exists_positiveCdfScore_maximizing_sequence (n : ℕ) (hn : 0 < n) :
    ∃ (Ps : ℕ → ProbabilityMeasure ℝ) (xs : ℕ → ℝ),
      (∀ j, StandardizedLaw (Ps j)) ∧
      (∀ j, optimalConstant n / 2 ≤ positiveCdfScore (Ps j) n (xs j)) ∧
      Monotone (fun j => positiveCdfScore (Ps j) n (xs j)) ∧
      Tendsto (fun j => positiveCdfScore (Ps j) n (xs j)) atTop
        (𝓝 (optimalConstant n)) := by
  classical
  obtain ⟨u, hu_mono, hu_lim, hu_mem⟩ :=
    exists_seq_tendsto_sSup (positiveScoreSet_nonempty n) (positiveScoreSet_bddAbove n)
  rw [← optimalConstant_eq_sSup_positiveScoreSet n hn] at hu_lim
  have hrep : ∀ j, ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧
      ∃ x : ℝ, u j = positiveCdfScore P n x := hu_mem
  choose Ps hPs xs hxs using hrep
  have hhalf : optimalConstant n / 2 < optimalConstant n := by
    linarith [optimalConstant_pos n hn]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim.eventually_const_lt hhalf)
  refine ⟨fun j => Ps (j + N), fun j => xs (j + N), fun j => hPs (j + N), ?_, ?_, ?_⟩
  · intro j
    rw [← hxs]
    exact (hN (j + N) (Nat.le_add_left N j)).le
  · intro i j hij
    simpa only [hxs] using hu_mono (Nat.add_le_add_right hij N)
  · simpa only [Function.comp_def, hxs] using hu_lim.comp (tendsto_add_atTop_nat N)

end BerryEsseen
