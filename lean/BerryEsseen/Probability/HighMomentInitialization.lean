module

public import BerryEsseen.Certificates.CompactPrawitzCover
public import BerryEsseen.Probability.OptimizerInitialization

/-! # Uniform exclusion of high third moments

For every sample size from forty on, laws with third absolute moment at least
37/20 satisfy an explicit Berry–Esseen inequality with coefficient 4097/10000.
This leaves only smaller third moments when proving the sharp upper bound.
In the weak induction the same estimate initializes an actual optimizer. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

theorem StandardizedLaw.normalizedScore_le_4097_of_high_moment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) : normalizedScore P n ≤ 4097/10000 := by
  rcases le_or_gt (normalizedThirdMoment P n) (1/100) with hsmall | hleft
  · exact (hP.normalizedScore_lt_409_div_1000_of_small_ratio hn hr hsmall).le.trans (by norm_num)
  rcases le_or_gt (normalizedThirdMoment P n) (4/3) with hright | hlarge
  · exact (hP.normalizedScore_le_uniformPrawitzCap hn hr hright).trans
      (uniformPrawitzCap_le_on_compact _ ⟨hleft.le,hright⟩)
  · exact (hP.normalizedScore_le_813_div_2000_of_large_ratio (by omega) hlarge.le).trans (by norm_num)

theorem StandardizedLaw.cdfError_le_4097_of_high_moment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) (x : ℝ) :
    cdfError P n x ≤ (4097/10000) * (thirdAbsoluteMoment P / Real.sqrt (n : ℝ)) := by
  have h := hP.normalizedScore_le_4097_of_high_moment hn hr
  rw [hP.normalizedScore_eq_distance_div_normalizedThirdMoment] at h
  exact (cdfError_le_kolmogorovDistance P n x).trans
    ((div_le_iff₀ (hP.normalizedThirdMoment_pos (by omega))).mp h)

theorem optimalConstant_le_iff_low_thirdMoment {n : ℕ} (hn : 40 ≤ n) {C : ℝ}
    (hC : 4097/10000 ≤ C) :
    optimalConstant n ≤ C ↔ ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      thirdAbsoluteMoment P < 37/20 → normalizedScore P n ≤ C := by
  constructor
  · intro h P hP _
    exact (normalizedScore_le_optimalConstant hP n).trans h
  · intro h
    apply csSup_le (scoreSet_nonempty n)
    rintro _ ⟨P,hP,rfl⟩
    rcases lt_or_ge (thirdAbsoluteMoment P) (37/20) with hr | hr
    · exact h P hP hr
    · exact (hP.normalizedScore_le_4097_of_high_moment hn hr).trans hC

/-- Every optimizer attaining a value at least the sharp constant has small third moment. -/
theorem initial_thirdMoment_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 40 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) :
    thirdAbsoluteMoment P < 37 / 20 :=
  initial_thirdMoment_lt_of_compact_cap uniformPrawitzCap_le_on_compact hP n hn H hmax hC

/-- The initialized support and moment box at the actual optimizer. -/
theorem initial_optimizer_bounds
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
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 :=
  initial_optimizer_bounds_of_compact_cap uniformPrawitzCap_le_on_compact hP n hn H hmax hpred hC

/-- Attainment supplies one law and threshold satisfying the entire initial box. -/
theorem exists_initialized_optimizer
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
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 :=
  exists_initialized_optimizer_of_compact_cap uniformPrawitzCap_le_on_compact n hn hpred hC

end BerryEsseen
