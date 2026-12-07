module

public import BerryEsseen.Analysis.ContactCalculus
public import BerryEsseen.Probability.ContaminationEvent
public import BerryEsseen.Probability.ContaminationStandardize
public import BerryEsseen.Probability.Attainment

/-!
# Contact inequality for an actual maximizing law

The scalar derivative is applied to the actual contaminated marginal and its
standardization. Maximality is needed only for positive contamination weights
near zero. The raw sum event stays fixed, so this argument includes atoms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace BerryEsseen

theorem hasDerivAt_contaminationVariance (y : ℝ) :
    HasDerivAt (contaminationVariance y) (y ^ 2 - 1) 0 := by
  convert
    (((hasDerivAt_id (0 : ℝ)).mul_const (y ^ 2 - 1)).const_add 1).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (y ^ 2)) using 1
  · rfl
  · norm_num

/-- The scalar extension agrees with a legal standardized law on the
right-hand interval. Only that interval is used for maximality. -/
theorem normalizedVariationRatio_le_optimalConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H y ε : ℝ) (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    normalizedVariationRatio n H y (contaminationVariance y)
      (contaminationEventPolynomial P y n H) (contaminationThirdMoment P y) ε ≤
      optimalConstant n := by
  have hi : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  have hb := standardizedContaminated_rawScore_le_optimalConstant
    hP y ε hi (contaminationVariance_pos y ε hε) n hn H
  rw [contaminated_closedProbability_eq_polynomial P y n H ε hi] at hb
  simpa only [normalizedVariationRatio, div_div_eq_mul_div] using hb

/-- The full manuscript contact inequality for every real contamination
point. The only special premise is that this actual law/threshold attains
the optimal positive score; no contact or support assumption is supplied. -/
theorem contactExpression_nonpos_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (y : ℝ) :
    contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n - 1) (H - y)) y ≤ 0 := by
  let f := normalizedVariationRatio n H y (contaminationVariance y)
    (contaminationEventPolynomial P y n H) (contaminationThirdMoment P y)
  have hf0 : f 0 = optimalConstant n := by
    dsimp only [f]
    rw [normalizedVariationRatio_zero n H y _ _ _
      (contaminationVariance_zero y) (contaminationEventPolynomial_zero P y n H)
      (contaminationThirdMoment_zero P y)]
    exact hmax
  have hd := hasDerivAt_normalizedVariationRatio n hn H y (optimalConstant n)
    (thirdAbsoluteMoment P) (signedSecondMoment P) (rawSumCDF P n H)
    (rawSumCDF P (n - 1) (H - y))
    (contaminationVariance y) (contaminationEventPolynomial P y n H)
    (contaminationThirdMoment P y) hP.thirdAbsoluteMoment_pos
    (contaminationVariance_zero y) (contaminationEventPolynomial_zero P y n H)
    (contaminationThirdMoment_zero P y) (hasDerivAt_contaminationVariance y)
    (hasDerivAt_contaminationEventPolynomial P y n hn H)
    (hasDerivAt_contaminationThirdMoment hP y) hmax
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ f 0 := by
    have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hu, self_mem_nhdsWithin] with ε he hpos
    rw [hf0]
    exact normalizedVariationRatio_le_optimalConstant hP n hn H y ε ⟨hpos.le, he⟩
  have hi := derivative_nonpos_of_eventually_right_le hd hm
  simpa only [zero_mul] using (div_le_iff₀ hP.thirdAbsoluteMoment_pos).mp hi

/-- Unconditional existence of a maximizing law satisfying the contact
inequality. Compact support is established in the subsequent support module. -/
theorem exists_attaining_contact (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ ∃ H : ℝ,
      (Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) ∧
      ∀ y : ℝ, contactExpression n H (optimalConstant n) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n - 1) (H - y)) y ≤ 0 := by
  obtain ⟨P, hP, H, hmax⟩ := exists_rawRatio_eq_optimalConstant n hn
  exact ⟨P, hP, H, hmax, contactExpression_nonpos_of_attains hP n hn H hmax⟩

end BerryEsseen
