module

public import UniformTail.QuietProbability

/-! The exact numerator of the two-point defect is at least 12.32.
The Bernoulli standard deviation is at most one half, so 24.64 is
a uniform quadratic price throughout the probability interval. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ClusterSide
namespace Sharp.UniformTail

theorem quiet_refined_squared_distance {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0) :
    (616/25:ℝ)*((P (Ioi 0):ℝ)-pstar)^2 ≤ supportGapDefect P := by
  let p : ℝ := P (Ioi 0)
  have hp := law.real_positive_weight_mem_Ioo
  have ref : P = standardizedBernoulli p hp := binary_of_nonpositive_noise hn law quiet
  rw [(congrArg supportGapDefect ref).trans (supportGapDefect_standardizedBernoulli hp)]
  change (616/25:ℝ)*(p-pstar)^2 ≤ (6+2*Real.sqrt 10)*(p-pstar)^2/Real.sqrt (p*(1-p))
  have pos : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have vmax : p*(1-p) ≤ (1/2)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have scale := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/2)).mpr vmax
  have root : (79/25:ℝ) ≤ Real.sqrt 10 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr pos)).mpr
  calc
    _ ≤ (616/25:ℝ)*(p-pstar)^2*(1/2) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = (308/25:ℝ)*(p-pstar)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [root]) (sq_nonneg _)

end Sharp.UniformTail
