module

public import BerryEsseen.Analysis.UniformPrawitzEnvelope
public import BerryEsseen.Probability.SmallRatioPrawitz
public import BerryEsseen.Probability.InitialOptimizerSupport
public import BerryEsseen.Probability.FiniteSupportFourier

/-!
# Initializing a weak-induction optimizer from a compact scalar bound

The analytic small-ratio exclusion and Cantelli large-ratio exclusion are
already proved. A single explicitly stated scalar estimate on
`a ∈ [1/100,4/3]` suffices to close the intervening range and acquire the
incoming optimizer moment and support box for every `n ≥ 43`.

**The compact scalar bound is still a hypothesis of every theorem below.**
These theorems identify precisely what its eventual certificate would prove;
they do not establish that numerical bound or the main manuscript theorem.
The hypothesis is written directly, without a provider record or instance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Conditional on the displayed compact scalar estimate, all high-third-
moment laws are excluded at every index `n ≥ 40`. Both exterior ranges have
already been discharged analytically. -/
theorem StandardizedLaw.normalizedScore_lt_esseen_of_high_moment_of_compact_cap
    (hcompact : ∀ a ∈ Icc (1 / 100 : ℝ) (4 / 3), uniformPrawitzCap a ≤ 4097 / 10000)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P) :
    normalizedScore P n < esseenConstant := by
  by_contra hnot
  have hs : esseenConstant ≤ normalizedScore P n := le_of_not_gt hnot
  have ha := hP.middle_ratio_of_high_moment_and_esseen_le_score hn hr hs
  have hcap := (hP.normalizedScore_le_uniformPrawitzCap hn hr ha.2.le).trans
    (hcompact _ ⟨ha.1.le, ha.2.le⟩)
  exact (not_lt_of_ge hs) (hcap.trans_lt certConstCE_lower)

/-- An actual positive-ratio optimizer has `rho < 37/20` once the compact
scalar calculation is certified. The strict inequality also excludes the
boundary moment value. -/
theorem initial_thirdMoment_lt_of_compact_cap
    (hcompact : ∀ a ∈ Icc (1 / 100 : ℝ) (4 / 3), uniformPrawitzCap a ≤ 4097 / 10000)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) :
    thirdAbsoluteMoment P < 37 / 20 := by
  by_contra hnot
  have hs := hC.trans (optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax)
  exact (not_lt_of_ge hs)
    (hP.normalizedScore_lt_esseen_of_high_moment_of_compact_cap hcompact hn (le_of_not_gt hnot))

/-- The initial support, signed-second-moment, fourth-moment and recurrence
bounds are consequences of actual attainment and weak induction, conditional
only on the explicitly displayed compact scalar calculation. -/
theorem initial_optimizer_bounds_of_compact_cap
    (hcompact : ∀ a ∈ Icc (1 / 100 : ℝ) (4 / 3), uniformPrawitzCap a ≤ 4097 / 10000)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    thirdAbsoluteMoment P < 37 / 20 ∧
      (P : Measure ℝ).support ⊆ Ioo (-(96 / 25)) (96 / 25) ∧
      |signedSecondMoment P| < 13 / 20 ∧
      fourthMoment P ≤ 303147 / 54250 ∧
      0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 1433 / 4875 ∧
      optimalConstant n < 167 / 400 ∧
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 := by
  have hr := initial_thirdMoment_lt_of_compact_cap hcompact hP n (by omega) H hmax hC
  exact ⟨hr, initial_optimizer_bounds_of_pred_sharp hP n hn H hmax hr.le hpred hC⟩

/-- Attainment supplies an actual optimizer in the initialized box; the
compact numerical estimate remains visible in the theorem's hypotheses. -/
theorem exists_initialized_optimizer_of_compact_cap
    (hcompact : ∀ a ∈ Icc (1 / 100 : ℝ) (4 / 3), uniformPrawitzCap a ≤ 4097 / 10000)
    (n : ℕ) (hn : 43 ≤ n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ ∃ H : ℝ,
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n ∧
      thirdAbsoluteMoment P < 37 / 20 ∧
      (P : Measure ℝ).support ⊆ Ioo (-(96 / 25)) (96 / 25) ∧
      |signedSecondMoment P| < 13 / 20 ∧
      fourthMoment P ≤ 303147 / 54250 ∧
      0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 1433 / 4875 ∧
      optimalConstant n < 167 / 400 ∧
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 := by
  obtain ⟨P, hP, H, hmax⟩ := exists_rawRatio_eq_optimalConstant n (by omega)
  have hmax' : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n := hmax
  exact ⟨P, hP, H, hmax', initial_optimizer_bounds_of_compact_cap hcompact hP n hn H hmax' hpred hC⟩

end BerryEsseen
