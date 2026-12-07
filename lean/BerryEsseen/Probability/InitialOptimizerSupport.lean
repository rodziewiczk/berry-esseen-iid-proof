module

public import BerryEsseen.Certificates.InitialSupportCerts
public import BerryEsseen.Probability.CappedSupportExclusion
public import BerryEsseen.Probability.SmoothingRecurrence
public import BerryEsseen.Analysis.BetaMomentCap
public import BerryEsseen.Analysis.RadialFourthMoment

/-!
# Initial support contraction at every weak-induction index

For an actual positive-score optimizer at n >= 43, the incoming third-moment
ceiling rho <= 1.85 and a sharp predecessor imply closed support in (-3.84,3.84).
The beta ceiling is derived from rho, and the predecessor loss is zero by the
weak-induction hypotheses. One unbounded index band replaces six frozen bands.

This proves the entire support contraction, including both signs, both boundary
points and the infinite outer rays. It does not prove the incoming rho ceiling.
The global high-rho exclusion is a separate remaining obligation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- All closed-support points are strictly inside the certified radius. The
signed-second-moment cap is a consequence, not an additional assumption. -/
theorem initial_support_abs_lt_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hC : (819/2000 : ℝ) ≤ optimalConstant n)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n)
    (t : ℝ) (ht : t ∈ (P : Measure ℝ).support) : |t| < 96/25 := by
  have hb := (hP.abs_signedSecondMoment_lt_thirteen_twentieths hr).le
  have hprev' : optimalConstant (n-1) ≤ optimalConstant n + 0/(n : ℝ) := by
    simpa only [zero_div, add_zero] using hprev
  by_contra hnot
  have hu : 96/25 ≤ |t| := le_of_not_gt hnot
  have hs : supportScale (n : ℝ) ≤ (3162/3125 : ℝ) :=
    supportScale_le_of_band_sq (N := 43) (by norm_num)
      (by exact_mod_cast hn) (by norm_num) (by norm_num)
  by_cases htop : |t| ≤ 9/2
  · have hcell : |t| ∈ Set.Icc (96/25 : ℝ) (9/2) := ⟨hu, htop⟩
    have hQ : supportCapQ 43 (37/20) (13/20) |t| ≤ 0 := by
      convert (initialSupportQ_neg_on_interval hcell).le using 1
      norm_num [supportCapQ, initialSupportQ]
    have hnonneg := cappedSupport_nonneg_of_attains hP n 43 (by omega) hn H
      (37/20) (13/20) (819/2000) (3162/3125) 0
      ((3162/3125 : ℝ)^3*((2/5)*initialSupportT |t|+initialSupportError |t|)) t
      hprev' hmax hr hb (by norm_num) hC (by norm_num) hs hQ
      (initialSupportGaussian_bound n hn H t hcell) ht
    have he := initialSupport_fifthEnvelope_neg hcell
    have hid : initialSupportFifthEnvelope |t| =
        (3162/3125 : ℝ)^3*((2/5)*initialSupportT |t|+initialSupportError |t|) +
        (819/2000)*supportCapQ 43 (37/20) (13/20) |t| := by
      norm_num [initialSupportFifthEnvelope, initialSupportQ, supportCapQ]
    rw [hid] at he
    linarith only [he, hnonneg]
  · have hray : 9/2 ≤ |t| := (lt_of_not_ge htop).le
    have hQ : supportCapQ 43 (37/20) (13/20) |t| ≤ 0 := by
      convert (initialSupportQ_neg_on_ray hray).le using 1
      norm_num [supportCapQ, initialSupportQ]
    have hpos := cappedSupportPolynomial_pos_of_attains hP n 43 (by omega) hn H
      (37/20) (13/20) (819/2000) (3162/3125) 0 t
      hprev' hmax hr hb (by norm_num) hC (by norm_num) hs hQ ht
    have hneg : cappedSupportPolynomial 43 (37/20) (13/20)
        (819/2000) (3162/3125) 0 |t| < 0 := by
      convert initialSupport_coarseEnvelope_neg hray using 1
      norm_num [cappedSupportPolynomial, initialSupportCoarseEnvelope,
        supportCapQ, initialSupportQ]
    linarith only [hpos, hneg]

/-- Weak induction discharges every predecessor and score hypothesis of the
support certificate. No monotonicity assertion for the sequence C_n is needed. -/
theorem initial_support_subset_Ioo_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    (P : Measure ℝ).support ⊆ Set.Ioo (-(96/25)) (96/25) := by
  intro t ht
  exact abs_lt.mp (initial_support_abs_lt_of_attains hP n hn H hmax hr
    (fourierConstants_esseenConstant_bounds.1.le.trans hC) (hpred.trans hC) t ht)

/-- The same acquired bound in the form used by radial pricing and Fourier
moment estimates. Boundary atoms are excluded by the stronger support result. -/
theorem initial_ae_abs_lt_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    ∀ᵐ t ∂(P : Measure ℝ), |t| < 96/25 := by
  have hs := initial_support_subset_Ioo_of_pred_sharp hP n hn H hmax hr hpred hC
  filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with t ht
  exact abs_lt.mpr (hs ht)

/-- Radial fourth-moment pricing now applies to the actual optimizer without
an extra support or fourth-integrability input. The defect-sensitive bound is
retained rather than immediately replacing rho by its upper endpoint. -/
theorem initial_fourthMoment_le_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    fourthMoment P ≤ 1 + (29282/5425)*(thirdAbsoluteMoment P-1) := by
  have hR := (initial_ae_abs_lt_of_pred_sharp hP n hn H hmax hr hpred hC).mono
    fun _ hx => hx.le
  convert hP.fourthMoment_le_radial hR using 1; norm_num

/-- A uniform numerical fourth-moment ceiling, derived after support acquisition. -/
theorem initial_fourthMoment_le_rational_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    fourthMoment P ≤ 303147/54250 := by
  have h := initial_fourthMoment_le_of_pred_sharp hP n hn H hmax hr hpred hC
  linarith

/-- The actual weak-step optimizer enters a common support/moment/score box.
Only the third-moment ceiling remains a separate localization hypothesis. -/
theorem initial_optimizer_bounds_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 37/20)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    (P : Measure ℝ).support ⊆ Set.Ioo (-(96/25)) (96/25) ∧
      |signedSecondMoment P| < 13/20 ∧
      fourthMoment P ≤ 303147/54250 ∧
      0 ≤ (n : ℝ)*(optimalConstant n-esseenConstant) ∧
      (n : ℝ)*(optimalConstant n-esseenConstant) < 1433/4875 ∧
      optimalConstant n < 167/400 ∧
      (n : ℝ)*max 0 (optimalConstant (n-1)-optimalConstant n) = 0 := by
  obtain ⟨h0, h1, _, h2, _, h3, _⟩ := smoothing_entry_from_40 (by omega : 40 ≤ n) hpred hC
  exact ⟨initial_support_subset_Ioo_of_pred_sharp hP n hn H hmax hr hpred hC,
    hP.abs_signedSecondMoment_lt_thirteen_twentieths hr,
    initial_fourthMoment_le_rational_of_pred_sharp hP n hn H hmax hr hpred hC,
    h0, h1, h2, h3⟩

end BerryEsseen
