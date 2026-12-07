module

public import BerryEsseen.Probability.SmallRatioPrawitzLow
public import BerryEsseen.Probability.SmallRatioPrawitzHigh

/-!
# An unconditional all-index small-ratio exclusion

For every standardized law with rho>=1.85 and n>=40, the actual normalized
Kolmogorov score is below .409 whenever rho/sqrt(n)<=.01. This is a complete
analytic proof: all four Prawitz terms are bounded, and no numerical provider,
finite-support reduction, extra moment or external Berry--Esseen inequality is
an input. The remaining middle range is a separate compact certificate task.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

theorem StandardizedLaw.normalizedScore_lt_409_div_1000_of_small_ratio
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    (ha1 : normalizedThirdMoment P n ≤ 1/100) :
    normalizedScore P n < 409/1000 := by
  have hn0 : 0 < n := by omega
  have ha := hP.normalizedThirdMoment_pos hn0
  have hc : 0 < 4/thirdAbsoluteMoment P := div_pos (by norm_num) hP.thirdAbsoluteMoment_pos
  have hτ : (1/20 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  have hb := div_le_div_of_nonneg_right
    (hP.kolmogorovDistance_le_prawitzExplicit hn0 hc hτ) ha.le
  rw [← hP.normalizedScore_eq_distance_div_normalizedThirdMoment] at hb
  refine hb.trans_lt ?_
  have hl := hP.smallRatio_prawitz_low_integrals_lt hn hr ha1
  have hh := hP.smallRatio_normalized_high_integral hn0 hr ha1
  have ht := hP.smallRatio_normalized_tail hn0 ha1
  unfold prawitzExplicitBound
  dsimp only
  simp only [add_div] at hl ⊢
  have he : -((n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2) =
      -(n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2 := by ring
  rw [he]
  linarith only [hl, hh, ht]

theorem StandardizedLaw.normalizedScore_lt_esseen_of_small_ratio
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    (ha1 : normalizedThirdMoment P n ≤ 1/100) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_lt_409_div_1000_of_small_ratio hn hr ha1).trans
    (by linarith [fourierConstants_esseenConstant_bounds.1])

/-- Only a compact middle ratio interval can contain a high-rho law with
score at least C_E. Both excluded boundary points are handled strictly. -/
theorem StandardizedLaw.middle_ratio_of_high_moment_and_esseen_le_score
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    (hs : esseenConstant ≤ normalizedScore P n) :
    normalizedThirdMoment P n ∈ Set.Ioo (1/100 : ℝ) (4/3) := by
  refine ⟨?_, (hP.normalizedThirdMoment_mem_of_esseen_le_score (by omega) hs).2⟩
  by_contra h
  exact (not_lt_of_ge hs) (hP.normalizedScore_lt_esseen_of_small_ratio hn hr (le_of_not_gt h))

end BerryEsseen
