module

public import BerryEsseen.Probability.UnlicensedCellFeedback
public import BerryEsseen.Probability.InitialRelativeRemainder

/-!
# Central gaps of weak-induction optimizers throughout weak induction

The conservation remainder is less than `88/5` times the third absolute
moment. Already at n = 43 this is smaller than the comparison quantity
`n Cₙ ρ` at the attaining pair. This licenses removing the Gaussian phase from the
defect price. A relative defect estimate first gives a central gap at
n = 123; a uniform estimate then controls its width and tail charges.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- A central support gap with its signed tail charges and width controlled
by the actual defect. -/
def OptimizerGapBounds (P : ProbabilityMeasure ℝ) (D : ℝ) : Prop :=
  ∃! g : BoundedSupportGap P,
    g.left < 0 ∧ 0 < g.right ∧ Real.sqrt (2-D) ≤ g.right-g.left ∧
      centralTPos P g.right + centralTNeg P (-g.left) ≤ D/2

private theorem optimizerGapBounds_of_defect_le_two {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (hD : supportGapDefect P ≤ 2) :
    OptimizerGapBounds P (supportGapDefect P) := by
  have hs : 3 < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr := hP.thirdAbsoluteMoment_ge_one
  have hsmall : supportGapDefect P < (Real.sqrt 10 - 1)*thirdAbsoluteMoment P := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs.le)]
  obtain ⟨g,hg,huniq⟩ := hP.existsUnique_central_gap_of_small_supportGapDefect hsmall
  have hb := hP.central_support_gap_defect_bounds g hg.1 hg.2
  exact ⟨g, ⟨hg.1,hg.2,hb.2 (by linarith),hb.1⟩, fun y hy => huniq y ⟨hy.1,hy.2.1⟩⟩

/-- The absolute ceiling follows by substituting the optimizer's third-moment cap. -/
theorem initialOptimizer_remainder_bounds {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) < 33 ∧
      conservationRemainder P n H (optimalConstant n) < (88/5)*thirdAbsoluteMoment P := by
  have h := initialOptimizer_remainder_lt_relative hP n hn H hmax hpred hC
  have hr := initial_thirdMoment_lt hP n (by omega) H hmax hC
  exact ⟨by linarith only [h,hr],h⟩

theorem initialOptimizer_remainder_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) < 33 :=
  (initialOptimizer_remainder_bounds hP n hn H hmax hpred hC).1

/-- At every non-base induction index the gap charge has positive sign.
The normalized Gaussian phase has an explicit strictly positive lower bound,
and the same remainder prices the defect and the contact loss jointly. -/
theorem initialOptimizer_sign_and_phase {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    0 < thirdSignedMoment P + 3*supportGapJ P ∧
    (n : ℝ)*(optimalConstant n - esseenConstant)*thirdAbsoluteMoment P +
      (n : ℝ)*gaussianPDFReal 0 1 0*supportGapDefect P/6 +
      (n : ℝ)*Real.sqrt (n : ℝ)*contactGapL P n H < min 33 ((88/5)*thirdAbsoluteMoment P) ∧
    (997/2500)*(1-(176000/4097)/(n : ℝ)) ∈
      Set.Ioo 0 (gaussianPDFReal 0 1 (H/Real.sqrt (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h43 : 43 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR := initialOptimizer_remainder_bounds hP n hn H hmax hpred hC
  have hc : (4097/10000 : ℝ) ≤ optimalConstant n := certConstCE_lower.le.trans hC
  have hnr : (88/5 : ℝ) ≤ (n : ℝ)*optimalConstant n :=
    (by linarith : (88/5 : ℝ) ≤ (n : ℝ)*(4097/10000)).trans (mul_le_mul_of_nonneg_left hc hn'.le)
  have hfirst := hR.2.trans_le (mul_le_mul_of_nonneg_right hnr hP.thirdAbsoluteMoment_pos.le)
  have hprice := conservation_phase_price_of_attains hP n hn0 H hmax hfirst
  refine ⟨conservation_sign_license_of_attains hP n hn0 H hmax hfirst,
    hprice.trans_lt (lt_min hR.1 hR.2), ?_, ?_⟩
  · have had : (176000/4097)/(n : ℝ) < 1 := (div_lt_one hn').mpr (by linarith)
    positivity [sub_pos.mpr had]
  · let e := Real.exp (-(H^2/(2*(n : ℝ))))
    have he : 0 < e := Real.exp_pos _
    have hx : 0 ≤ (n : ℝ)*(optimalConstant n - esseenConstant)*thirdAbsoluteMoment P := by
      positivity [sub_nonneg.mpr hC,hP.thirdAbsoluteMoment_pos]
    have hD : 0 ≤ (n : ℝ)*gaussianPDFReal 0 1 0*e*supportGapDefect P/6 := by
      positivity [gaussianPDFReal_nonneg 0 1 0,hP.supportGapDefect_nonneg]
    have hL : 0 ≤ (n : ℝ)*Real.sqrt (n : ℝ)*contactGapL P n H := by
      positivity [hP.contactGapL_nonneg n H]
    have hphase : ((n : ℝ)*esseenConstant*(1-e))*thirdAbsoluteMoment P < (88/5)*thirdAbsoluteMoment P := by
      have h := hR.2
      rw [conservation_positive_identity_of_attains hP n hn0 H hmax] at h
      change _ + (n : ℝ)*esseenConstant*thirdAbsoluteMoment P*(1-e) +
        (n : ℝ)*gaussianPDFReal 0 1 0*e*supportGapDefect P/6 + _ < _ at h
      linarith only [h,hD,hL,hx]
    have hk := lt_of_mul_lt_mul_right hphase hP.thirdAbsoluteMoment_pos.le
    have hcoef : (88/5)/esseenConstant ≤ 176000/4097 :=
      (div_le_iff₀ esseenConstant_pos).mpr (by linarith only [certConstCE_lower])
    have hdecay : (n : ℝ)*(1-e) < 176000/4097 :=
      ((lt_div_iff₀ esseenConstant_pos).mpr (by linarith only [hk])).trans_le hcoef
    have hsub : 1-e < (176000/4097)/(n : ℝ) :=
      (lt_div_iff₀ hn').mpr (by linarith only [hdecay])
    have hphi : (997/2500 : ℝ) ≤ gaussianPDFReal 0 1 0 := by linarith only [certConstPhi0_lower]
    rw [gaussianPDFReal_normalized_threshold n hn0 H]
    exact (mul_lt_mul_of_pos_left (by linarith only [hsub] : 1-(176000/4097)/(n : ℝ) < e)
      (by norm_num : (0:ℝ) < 997/2500)).trans_le (mul_le_mul_of_nonneg_right hphi he.le)

/-- The relative price retains the third moment. Substituting `ρ < 37/20`
gives a uniform defect below `490/n`. -/
theorem initialOptimizer_defect_bounds {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    supportGapDefect P < 264000 * thirdAbsoluteMoment P / (997 * (n : ℝ)) ∧
      supportGapDefect P < 490/(n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPrice := (initialOptimizer_sign_and_phase hP n hn H hmax hpred hC).2.1.trans_le (min_le_right _ _)
  have hphi : (997/2500 : ℝ) ≤ gaussianPDFReal 0 1 0 := by linarith only [certConstPhi0_lower]
  have hx : 0 ≤ (n : ℝ)*(optimalConstant n - esseenConstant)*thirdAbsoluteMoment P := by
    positivity [sub_nonneg.mpr hC,hP.thirdAbsoluteMoment_pos]
  have hL : 0 ≤ (n : ℝ)*Real.sqrt (n : ℝ)*contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hn'.le) hP.supportGapDefect_nonneg
  have hRelative : supportGapDefect P * (997*(n : ℝ)) < 264000*thirdAbsoluteMoment P := by
    linarith only [hPrice,hx,hL,hD,mul_comm (n : ℝ) (supportGapDefect P)]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr hRelative,(lt_div_iff₀ hn').mpr ?_⟩
  have hr := initial_thirdMoment_lt hP n (by omega) H hmax hC
  linarith only [hRelative,hr]

/-- The relative defect crosses `(√10-1)ρ` at n = 123. This already produces
an actual central support gap before the uniform bound falls below two. -/
theorem initialOptimizer_early_central_gap {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 123 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    supportGapDefect P < (54/25)*thirdAbsoluteMoment P ∧
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  have hnR : 123 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hr := hP.thirdAbsoluteMoment_pos.le
  have hh := (initialOptimizer_defect_bounds hP n (by omega) H hmax hpred hC).1
  have ht : (264000:ℝ)/(997*n) ≤ 54/25 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hd : supportGapDefect P < (54/25)*thirdAbsoluteMoment P := by
    apply hh.trans_le
    convert mul_le_mul_of_nonneg_right ht hr using 1
    ring
  have hroot : (79/25 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨hd,hP.existsUnique_central_gap_of_small_supportGapDefect
    (hd.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hroot]) hr))⟩

/-- Every positive closed-CDF attaining pair under weak induction at n ≥ 245
has defect below two and an actual central gap. The defect is below one
from n = 490. -/
theorem initialOptimizer_gap_of_ge {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 245 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    supportGapDefect P < 490/(n : ℝ) ∧ supportGapDefect P < 2 ∧
      (490 ≤ n → supportGapDefect P < 1) ∧ OptimizerGapBounds P (supportGapDefect P) := by
  have h245 : 245 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd := (initialOptimizer_defect_bounds hP n (by omega) H hmax hpred hC).2
  have htwo := hd.trans_le ((div_le_iff₀ hn').mpr (by linarith : (490:ℝ) ≤ 2*n))
  exact ⟨hd,htwo,fun hm => hd.trans_le ((div_le_one hn').mpr (by exact_mod_cast hm)),
    optimizerGapBounds_of_defect_le_two hP htwo.le⟩

/-- Attainment realizes the gap, width and defect estimates by a single marginal. -/
theorem exists_optimizer_with_eventual_central_gap
    (n : ℕ) (hn : 245 ≤ n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ ∃ H : ℝ,
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n ∧
      supportGapDefect P < 490/(n : ℝ) ∧ OptimizerGapBounds P (supportGapDefect P) := by
  obtain ⟨P,hP,H,hmax⟩ := exists_rawRatio_eq_optimalConstant n (by omega)
  have hg := initialOptimizer_gap_of_ge hP n hn H hmax hpred hC
  exact ⟨P,hP,H,hmax,hg.1,hg.2.2.2⟩

end BerryEsseen
