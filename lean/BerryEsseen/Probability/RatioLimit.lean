module

public import BerryEsseen.Probability.MovingThreshold
public import BerryEsseen.Probability.WeakMoments
public import BerryEsseen.Probability.OptimalPositivity

/-!
# Passing a maximizing ratio to the limit

The third moments may lose mass at infinity under weak convergence. We use
only `rho(P) ≤ b` at first. For a maximizing sequence, the closed-event upper
bound and maximality force both attainment and `rho(P) = b`. Thus equality of
third moments is a conclusion of optimality, not an assumed uniform
integrability statement. This module assumes convergent laws, thresholds,
third moments and scores; extraction of such sequences is separate.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter BerryEsseen.Mixture
open scoped Topology

namespace BerryEsseen

/-- If the ratio and third moment converge, the CDF values converge as real
numbers, by the score identity and continuity of the Gaussian CDF. -/
theorem tendsto_closedCDF_of_score_and_moment_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {xs : ℕ → ℝ} {x b c : ℝ}
    (hPs : ∀ j, StandardizedLaw (Ps j)) {n : ℕ} (hn : 0 < n)
    (hx : Tendsto xs atTop (𝓝 x))
    (hrho : Tendsto (fun j => thirdAbsoluteMoment (Ps j)) atTop (𝓝 b))
    (hc : Tendsto (fun j => positiveCdfScore (Ps j) n (xs j)) atTop (𝓝 c)) :
    Tendsto (fun j => closedCDF (normalizedSumLaw (Ps j) n) (xs j)) atTop
      (𝓝 (c * b / Real.sqrt (n : ℝ) + gaussianCDF x)) := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  have hg := (hasDerivAt_gaussianCDF x).continuousAt.tendsto.comp hx
  have ht := ((hc.mul hrho).div_const (Real.sqrt (n : ℝ))).add hg
  convert ht using 1
  ext j
  have hr := (hPs j).thirdAbsoluteMoment_pos.ne'
  unfold positiveCdfScore
  dsimp only [Function.comp_apply]
  field_simp [hs, hr]
  ring

/-- The closed-event upper bound and a lower-semicontinuous denominator
preserve a nonnegative limiting score. -/
theorem le_positiveCdfScore_of_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {xs : ℕ → ℝ} {x b c : ℝ} (hPs : ∀ j, StandardizedLaw (Ps j))
    {n : ℕ} (hn : 0 < n) (hweak : Tendsto Ps atTop (𝓝 P))
    (hx : Tendsto xs atTop (𝓝 x))
    (hrho : Tendsto (fun j => thirdAbsoluteMoment (Ps j)) atTop (𝓝 b))
    (hc : Tendsto (fun j => positiveCdfScore (Ps j) n (xs j)) atTop (𝓝 c))
    (hc_nonneg : 0 ≤ c) :
    StandardizedLaw P ∧ c ≤ positiveCdfScore P n x := by
  obtain ⟨hP, hr⟩ :=
    standardizedLaw_and_thirdAbsoluteMoment_le_of_weak_tendsto_of_moment_tendsto
      hweak hPs hrho
  refine ⟨hP, ?_⟩
  have hcdf := limsup_closedCDF_normalizedSum_moving_le hweak hx n
  rw [(tendsto_closedCDF_of_score_and_moment_tendsto hPs hn hx hrho hc).limsup_eq] at hcdf
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hmul : c * b ≤ Real.sqrt (n : ℝ) *
      (closedCDF (normalizedSumLaw P n) x - gaussianCDF x) := by
    rw [mul_comm (Real.sqrt (n : ℝ))]
    apply (div_le_iff₀ hs).mp
    linarith
  have hcr := mul_le_mul_of_nonneg_left hr hc_nonneg
  unfold positiveCdfScore
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hP.thirdAbsoluteMoment_pos).mpr
  exact hcr.trans hmul

/-- Along a maximizing sequence with convergent parameters, the limit is a
ratio maximizer and its third moment equals the limit of the third moments. -/
theorem maximizing_limit_attains_and_preserves_thirdMoment
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {xs : ℕ → ℝ} {x b : ℝ} (hPs : ∀ j, StandardizedLaw (Ps j))
    {n : ℕ} (hn : 0 < n) (hweak : Tendsto Ps atTop (𝓝 P))
    (hx : Tendsto xs atTop (𝓝 x))
    (hrho : Tendsto (fun j => thirdAbsoluteMoment (Ps j)) atTop (𝓝 b))
    (hc : Tendsto (fun j => positiveCdfScore (Ps j) n (xs j)) atTop
      (𝓝 (optimalConstant n))) :
    StandardizedLaw P ∧ positiveCdfScore P n x = optimalConstant n ∧
      thirdAbsoluteMoment P = b := by
  obtain ⟨hP, hlo⟩ := le_positiveCdfScore_of_tendsto hPs hn hweak hx hrho hc
    (optimalConstant_pos n hn).le
  have hhi := (positiveCdfScore_le_normalizedScore P hP n x).trans
    (normalizedScore_le_optimalConstant hP n)
  have heq := le_antisymm hhi hlo
  refine ⟨hP, heq, ?_⟩
  have hcdf := limsup_closedCDF_normalizedSum_moving_le hweak hx n
  rw [(tendsto_closedCDF_of_score_and_moment_tendsto hPs hn hx hrho hc).limsup_eq] at hcdf
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hmul : optimalConstant n * b ≤ Real.sqrt (n : ℝ) *
      (closedCDF (normalizedSumLaw P n) x - gaussianCDF x) := by
    rw [mul_comm (Real.sqrt (n : ℝ))]
    apply (div_le_iff₀ hs).mp
    linarith
  have hscore : Real.sqrt (n : ℝ) *
      (closedCDF (normalizedSumLaw P n) x - gaussianCDF x) =
      optimalConstant n * thirdAbsoluteMoment P := by
    unfold positiveCdfScore at heq
    rw [div_mul_eq_mul_div] at heq
    exact (div_eq_iff hP.thirdAbsoluteMoment_pos.ne').mp heq
  rw [hscore] at hmul
  have hr :=
    (standardizedLaw_and_thirdAbsoluteMoment_le_of_weak_tendsto_of_moment_tendsto
      hweak hPs hrho).2
  exact le_antisymm hr ((mul_le_mul_iff_right₀ (optimalConstant_pos n hn)).mp hmul)

end BerryEsseen
