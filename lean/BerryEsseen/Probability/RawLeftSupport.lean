module

public import BerryEsseen.Analysis.GaussianBandBounds
public import BerryEsseen.Probability.CappedSupportExclusion
public import BerryEsseen.Certificates.RawLeftSupportCerts
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-!
# Complete support contraction under the raw-left parameter caps

For every n >= 47, an actual positive-score optimizer with rho <= 1.39,
|beta| <= .43, C_n >= .4095 and predecessor loss <= .19 has closed support
inside (-3,3). One exact Bernstein cell covers 3 <= |t| <= 4.5, and a cubic
ray argument covers |t| >= 4.5. The raw threshold H is arbitrary and both
signs of t are covered. The rho/beta caps are inputs, not acquired here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The scalar certificate's Gaussian part bounds the actual Gaussian term
on the entire closed middle interval, for every n >= 47. -/
theorem rawLeftGaussian_bound (n : ℕ) (hn : 47 ≤ n) (H t : ℝ)
    (ht : |t| ∈ Set.Icc (3 : ℝ) (9/2)) :
    predecessorGaussianTerm n H t ≤
      (253/250 : ℝ)^3*((2/5)*rawLeftT |t|+rawLeftError |t|) := by
  have hW : 0 < gaussianFifthA |t| - 15*gaussianFifthD ((47 : ℝ)-1) |t|/2 := by
    convert rawLeftW_pos ht using 1; norm_num [rawLeftW, rawLeftD, gaussianFifthD]
  have hT : gaussianFifthA |t|/2 + 2*gaussianBandB (339/50) |t| +
      3*gaussianFifthD ((47 : ℝ)-1) |t| ≤
      gaussianBandTarget ((47 : ℝ)-1) (339/50) 0 |t| := by
    convert rawLeft_guard ht using 1 <;>
      norm_num [gaussianBandB, gaussianBandTarget, gaussianFrozenT, gaussianFifthD,
        rawLeftB, rawLeftD, rawLeftT, rawLeftW]
  have hg := predecessorGaussianTerm_le_unbounded_band 47 n (by omega) hn H t
    (339/50) (253/250) ht.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hW hT
  convert hg using 1;
    norm_num [gaussianBandBound, gaussianBandTarget, gaussianFrozenT, gaussianBandB,
      gaussianBandError, gaussianFifthD, rawLeftT, rawLeftW, rawLeftD, rawLeftB, rawLeftError]

/-- Conditional support radius for one actual maximizing law. Every analytic
and scalar certificate input is proved; the displayed numerical moment and
predecessor caps remain assumptions on that same law and its actual C_n. -/
theorem rawLeft_support_abs_lt_three_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 47 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 139/100) (hb : |signedSecondMoment P| ≤ 43/100)
    (hC : (819/2000 : ℝ) ≤ optimalConstant n)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n+(19/100)/(n : ℝ))
    (t : ℝ) (ht : t ∈ (P : Measure ℝ).support) : |t| < 3 := by
  by_contra hnot
  have hu : 3 ≤ |t| := le_of_not_gt hnot
  have hs : supportScale (n : ℝ) ≤ (253/250 : ℝ) :=
    supportScale_le_of_band_sq (N := 47) (by norm_num)
      (by exact_mod_cast hn) (by norm_num) (by norm_num)
  by_cases htop : |t| ≤ 9/2
  · have hcell : |t| ∈ Set.Icc (3 : ℝ) (9/2) := ⟨hu, htop⟩
    have hQ : supportCapQ 47 (139/100) (43/100) |t| ≤ 0 := by
      convert (rawLeftQ_neg_on_interval hcell).le using 1;
        norm_num [supportCapQ, rawLeftQ]
    have hnonneg := cappedSupport_nonneg_of_attains hP n 47 (by omega) hn H
      (139/100) (43/100) (819/2000) (253/250) (19/100)
      ((253/250 : ℝ)^3*((2/5)*rawLeftT |t|+rawLeftError |t|)) t
      hprev hmax hr hb (by norm_num) hC (by norm_num) hs hQ
      (rawLeftGaussian_bound n hn H t hcell) ht
    have he : rawLeftFifthEnvelope |t| < 0 := rawLeft_fifthEnvelope_neg hcell
    have hidentity : rawLeftFifthEnvelope |t| =
        (253/250 : ℝ)^3*((2/5)*rawLeftT |t|+rawLeftError |t|) +
        (819/2000)*supportCapQ 47 (139/100) (43/100) |t| +
        (139/100)*(253/250)*(19/100) := by
      norm_num [rawLeftFifthEnvelope, rawLeftQ, supportCapQ]
    rw [hidentity] at he
    linarith only [he, hnonneg]
  · have hray : 9/2 ≤ |t| := (lt_of_not_ge htop).le
    have hQ : supportCapQ 47 (139/100) (43/100) |t| ≤ 0 := by
      convert (rawLeftQ_neg_on_ray hray).le using 1;
        norm_num [supportCapQ, rawLeftQ]
    have hpos := cappedSupportPolynomial_pos_of_attains hP n 47 (by omega) hn H
      (139/100) (43/100) (819/2000) (253/250) (19/100) t
      hprev hmax hr hb (by norm_num) hC (by norm_num) hs hQ ht
    have hneg : cappedSupportPolynomial 47 (139/100) (43/100)
        (819/2000) (253/250) (19/100) |t| < 0 := by
      convert rawLeft_coarseEnvelope_neg hray using 1;
        norm_num [cappedSupportPolynomial, rawLeftCoarseEnvelope, supportCapQ, rawLeftQ]
    linarith only [hpos, hneg]

/-- Closed support lies in the open interval (-3,3); in particular the two
boundary points are excluded. The positive-part predecessor hypothesis is
the manuscript's loss budget, not a monotonicity assumption. -/
theorem rawLeft_support_subset_Ioo_of_positivePart_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 47 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 139/100) (hb : |signedSecondMoment P| ≤ 43/100)
    (hC : (819/2000 : ℝ) ≤ optimalConstant n)
    (hgap : (n : ℝ)*max (optimalConstant (n-1)-optimalConstant n) 0 ≤ 19/100) :
    (P : Measure ℝ).support ⊆ Set.Ioo (-3) 3 := by
  intro t ht
  exact abs_lt.mp (rawLeft_support_abs_lt_three_of_attains hP n hn H hmax hr hb hC
    (predecessor_le_of_positivePart_gap (by omega) (19/100) hgap) t ht)

/-- The same result with the manuscript's C_n >= C_E hypothesis. The lower
rational score cap is discharged using the proved enclosure of C_E. -/
theorem rawLeft_support_subset_Ioo_of_esseen_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 47 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 139/100) (hb : |signedSecondMoment P| ≤ 43/100)
    (hC : esseenConstant ≤ optimalConstant n)
    (hgap : (n : ℝ)*max (optimalConstant (n-1)-optimalConstant n) 0 ≤ 19/100) :
    (P : Measure ℝ).support ⊆ Set.Ioo (-3) 3 :=
  rawLeft_support_subset_Ioo_of_positivePart_gap hP n hn H hmax hr hb
    (fourierConstants_esseenConstant_bounds.1.le.trans hC) hgap

/-- Almost-everywhere form for subsequent moment and radial-pricing arguments.
The closed support containment above is stronger and excludes boundary atoms. -/
theorem rawLeft_ae_abs_lt_three_of_esseen_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 47 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 139/100) (hb : |signedSecondMoment P| ≤ 43/100)
    (hC : esseenConstant ≤ optimalConstant n)
    (hgap : (n : ℝ)*max (optimalConstant (n-1)-optimalConstant n) 0 ≤ 19/100) :
    ∀ᵐ t ∂(P : Measure ℝ), |t| < 3 := by
  have hs := rawLeft_support_subset_Ioo_of_esseen_le hP n hn H hmax hr hb hC hgap
  filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with t ht
  exact abs_lt.mpr (hs ht)

end BerryEsseen
