module

public import BerryEsseen.Analysis.AcquisitionFourierCells
public import BerryEsseen.Probability.AcquisitionSignedGap

/-! # The central support gap throughout weak induction

The Fourier intercept three leaves one full unit of reserve in the signed
grid comparison. The price of the defect at index n is at least its price at
43. What remains is a positive excess of the support-gap moment J over ρ.
A marginal whose closed support contains zero has J ≤ ρ. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

theorem initialOptimizer_gap_excess
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    5000/42871 < supportGapJ P - thirdAbsoluteMoment P := by
  obtain ⟨hr,_,_,hm,_,_,hc,_⟩ := initial_optimizer_bounds hP n hn H hmax hpred hC
  have hS := (initial_ae_abs_lt_of_pred_sharp hP n hn H hmax hr.le hpred hC).mono fun _ hx => hx.le
  have hF := hP.acquisition_fourier_le_three hn H (hS.mono fun _ hx => hx.trans (by norm_num))
    (hm.trans (by norm_num)) hr.le
  have hu := (hP.acquisition_signed_remainder_bounds n H _ hS hr ⟨certConstCE_lower.le.trans hC,hc.le⟩
    (hF.trans (add_le_add (le_refl (3:ℝ)) (mul_le_mul_of_nonneg_right (by norm_num : (2/9:ℝ) ≤ 1/4)
      (abs_nonneg H))))).2
  have hprice := initialOptimizer_defect_price_le_remainder hP n hn H hmax hpred hC
  have h43 : (43:ℝ)*supportGapDefect P ≤ n*supportGapDefect P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hP.supportGapDefect_nonneg
  have hs : (3162/1000:ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  have hσ := mul_le_mul_of_nonneg_right hs hP.thirdAbsoluteMoment_pos.le
  have hid : supportGapDefect P = (3+Real.sqrt 10)*thirdAbsoluteMoment P-thirdSignedMoment P-3*supportGapJ P := rfl
  linarith only [hu,hprice,h43,hσ,hid]

theorem initialOptimizer_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  have hex := initialOptimizer_gap_excess hP n hn H hmax hpred hC
  exact hP.existsUnique_boundedSupportGap_at_zero fun hzero => by
    linarith only [hex,(hP.supportGapDefect_ge_of_zero_mem_support hzero).1]

/-- The gap, tail charge and width estimates all refer to the same marginal
and the same complementary interval. The square-root bound can be trivial
when the defect exceeds two. -/
theorem exists_optimizer_with_initial_central_gap (n : ℕ) (hn : 43 ≤ n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ ∃ H : ℝ,
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n ∧
      5000/42871 < supportGapJ P - thirdAbsoluteMoment P ∧ OptimizerGapBounds P (supportGapDefect P) := by
  obtain ⟨P,hP,H,hmax⟩ := exists_rawRatio_eq_optimalConstant n (by omega)
  obtain ⟨g,hg,hu⟩ := initialOptimizer_central_gap hP n hn H hmax hpred hC
  obtain ⟨ht,hw⟩ := hP.central_support_gap_defect_bounds g hg.1 hg.2
  have hwidth : Real.sqrt (2-supportGapDefect P) ≤ g.right-g.left := by
    rcases le_total (supportGapDefect P) 2 with h | h
    · exact hw h
    · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
      exact (sub_pos.mpr g.left_lt_right).le
  exact ⟨P,hP,H,hmax,initialOptimizer_gap_excess hP n hn H hmax hpred hC,
    g,⟨hg.1,hg.2,hwidth,ht⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

end BerryEsseen
