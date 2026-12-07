module

public import BerryEsseen.Probability.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open BerryEsseen
namespace Sharp

/-- Evaluate the defining expression for Esseen's constant between two
rational bounds by monotonicity of the square root. -/
theorem esseen_enclosure : 40972/100000 ≤ esseenConstant ∧ esseenConstant ≤ 40974/100000 := by
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have norm := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have r₀ : 316227/100000 ≤ Real.sqrt 10 := by nlinarith only [root,Real.sqrt_nonneg 10]
  have r₁ : Real.sqrt 10 ≤ 316228/100000 := by nlinarith only [root]
  have n₀ : 250662/100000 ≤ Real.sqrt (2*Real.pi) := by
    nlinarith only [norm,Real.sqrt_nonneg (2*Real.pi),Real.pi_gt_d20]
  have n₁ : Real.sqrt (2*Real.pi) ≤ 250663/100000 := by nlinarith only [norm,Real.pi_lt_d20]
  have pos : 0 < 6*Real.sqrt (2*Real.pi) := by positivity
  unfold esseenConstant
  exact ⟨(le_div_iff₀ pos).mpr (by linarith only [r₀,n₁]),
    (div_le_iff₀ pos).mpr (by linarith only [r₁,n₀])⟩

end Sharp
