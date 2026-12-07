module

public import BerryEsseen.Probability.AcquisitionSignedGrid
public import BerryEsseen.Probability.EventualOptimizerGap

/-!
# The central support gap at every non-base induction index

A non-crossing gap family has total charge at most ρ. The signed price
bounds the defect strictly below √10 ρ − γ. By its defining identity,
the total charge must therefore exceed ρ, which forces the unique
bounded complementary gap that contains zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- The sign licensed by the first relative estimate allows the actual
remainder to pay for the defect at the full Gaussian peak. -/
theorem initialOptimizer_defect_price_le_remainder
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    (n:ℝ)*(997/2500)*supportGapDefect P/6 ≤ conservationRemainder P n H (optimalConstant n) := by
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have h43 : 43 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := certConstCE_lower.le.trans hC
  have hbase : (88/5:ℝ) ≤ (n:ℝ)*optimalConstant n :=
    (by linarith : (88/5:ℝ) ≤ (n:ℝ)*(4097/10000)).trans (mul_le_mul_of_nonneg_left hc hn')
  have hrel := initialOptimizer_remainder_lt_relative hP n hn H hmax hpred hC
  have hprice := conservation_phase_price_of_attains hP n (by omega) H hmax
    (hrel.trans_le (mul_le_mul_of_nonneg_right hbase hP.thirdAbsoluteMoment_pos.le))
  have hphi : (997/2500:ℝ) ≤ gaussianPDFReal 0 1 0 := by linarith only [certConstPhi0_lower]
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hn') hP.supportGapDefect_nonneg
  have hx : 0 ≤ (n:ℝ)*(optimalConstant n-esseenConstant)*thirdAbsoluteMoment P := by
    positivity [sub_nonneg.mpr hC,hP.thirdAbsoluteMoment_pos]
  have hL : 0 ≤ (n:ℝ)*Real.sqrt (n:ℝ)*contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  linarith only [hprice,hD,hx,hL]

/-- Every index in weak induction has a central gap once the first-box
Fourier affine estimate has intercept four and slope one quarter. -/
theorem initialOptimizer_strict_gap_of_fourier
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n)
    (hF : |fourierRemainderE P n H| ≤ 4+(1/4)*|H|) :
    thirdAbsoluteMoment P < supportGapJ P ∧
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  obtain ⟨hr,_,_,_,_,_,hc,_⟩ := initial_optimizer_bounds hP n hn H hmax hpred hC
  have hS := (initial_ae_abs_lt_of_pred_sharp hP n hn H hmax hr.le hpred hC).mono
    (fun _ hx => hx.le)
  have hbound := (hP.acquisition_signed_remainder_bounds n H _ hS hr
    ⟨certConstCE_lower.le.trans hC,hc.le⟩ hF).2
  have hprice := initialOptimizer_defect_price_le_remainder hP n hn H hmax hpred hC
  have h43 : 43 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right h43 hP.supportGapDefect_nonneg
  have hdef : supportGapDefect P < (3162/1000)*thirdAbsoluteMoment P-thirdSignedMoment P := by
    linarith only [hprice,hbound,h]
  have hroot : (3162/1000:ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs := mul_le_mul_of_nonneg_right hroot.le hP.thirdAbsoluteMoment_pos.le
  change (3+Real.sqrt 10)*thirdAbsoluteMoment P-thirdSignedMoment P-3*supportGapJ P < _ at hdef
  have hJ : thirdAbsoluteMoment P < supportGapJ P := by linarith only [hdef,hs]
  exact ⟨hJ,hP.existsUnique_boundedSupportGap_at_zero fun hzero =>
    (not_le_of_gt hJ) (hP.supportGapDefect_ge_of_zero_mem_support hzero).1⟩

end BerryEsseen
