module

public import BerryEsseen.Probability.ContaminationLaw
public import BerryEsseen.Probability.ContaminationMoments
public import BerryEsseen.Probability.AffineSum
public import BerryEsseen.Probability.PositiveReduction

/-!
# Standardizing the actual contaminated marginal

Recenter by its actual mean and divide by its actual standard deviation.
The positive variance assumption is explicit. At the transformed threshold,
the closed sum event is exactly the original fixed raw event, even at atoms.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

def standardizedContaminatedLaw (P : ProbabilityMeasure ℝ) (y ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  (contaminatedLaw P y ε hε).map
    (fun x => (x - ε * y) / Real.sqrt (contaminationVariance y ε))

theorem standardizedContaminatedLaw_coe (P : ProbabilityMeasure ℝ) (y ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (standardizedContaminatedLaw P y ε hε : Measure ℝ) =
      (contaminatedMeasure P y ε).map
        (fun x => (x - ε * y) / Real.sqrt (contaminationVariance y ε)) := rfl

theorem integral_contaminated_centered_abs_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x : ℝ, |x - ε * y| ^ 3 ∂contaminatedMeasure P y ε) =
      contaminationThirdMoment P y ε := by
  rw [integral_contaminatedMeasure (hP.integrable_shift_abs_cube _) y ε hε]
  unfold contaminationThirdMoment
  rw [show y - ε * y = (1 - ε) * y by ring]

/-- Finite cubic integrability is inherited from the original standardized
law; no fourth or higher moment enters standardization. -/
theorem integrable_cube_standardizedContaminatedLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ => |x| ^ 3) (standardizedContaminatedLaw P y ε hε : Measure ℝ) := by
  rw [standardizedContaminatedLaw_coe]
  apply (integrable_map_measure (g := fun x : ℝ => |x| ^ 3) (by fun_prop)
    (show AEMeasurable (fun x : ℝ => (x - ε * y) /
      Real.sqrt (contaminationVariance y ε)) (contaminatedMeasure P y ε) by fun_prop)).2
  simp only [Function.comp_def, abs_div, div_pow]
  exact (integrable_contaminatedMeasure (hP.integrable_shift_abs_cube _) y ε).div_const _

theorem thirdAbsoluteMoment_standardizedContaminatedLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    thirdAbsoluteMoment (standardizedContaminatedLaw P y ε hε) =
      contaminationThirdMoment P y ε / (Real.sqrt (contaminationVariance y ε)) ^ 3 := by
  unfold thirdAbsoluteMoment
  rw [standardizedContaminatedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_div, div_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_div, integral_contaminated_centered_abs_cube hP y ε hε]

theorem standardizedContaminatedLaw_standardized {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 < contaminationVariance y ε) :
    StandardizedLaw (standardizedContaminatedLaw P y ε hε) := by
  have hprob := contaminatedMeasure_isProbability P y ε hε
  constructor
  · exact integrable_cube_standardizedContaminatedLaw hP y ε hε
  · rw [standardizedContaminatedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
    rw [integral_div, integral_sub (integrable_contaminatedMeasure hP.integrable_id y ε)
      (integrable_const _), hP.integral_contaminated_id y ε hε]
    simp
  · rw [standardizedContaminatedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
    simp only [div_pow]
    rw [integral_div, hP.integral_contaminated_centered_sq y ε hε,
      Real.sq_sqrt hv.le, div_self hv.ne']

/-- The transformed threshold corresponds to the fixed raw event. The sign
of H is unrestricted, and every atom remains in the same closed event. -/
theorem closedCDF_standardizedContaminatedLaw (P : ProbabilityMeasure ℝ)
    (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 < contaminationVariance y ε) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    closedCDF (normalizedSumLaw (standardizedContaminatedLaw P y ε hε) n)
      ((H - (n : ℝ) * ε * y) /
        (Real.sqrt (n : ℝ) * Real.sqrt (contaminationVariance y ε))) =
      (Measure.pi (fun _ : Fin n => contaminatedMeasure P y ε)).real
        {sample | (∑ i : Fin n, sample i) ≤ H} := by
  have ht : (H - (n : ℝ) * ε * y) /
      (Real.sqrt (n : ℝ) * Real.sqrt (contaminationVariance y ε)) =
      ((H - (n : ℝ) * (ε * y)) / Real.sqrt (contaminationVariance y ε)) /
        Real.sqrt (n : ℝ) := by ring
  rw [ht, closedCDF_normalizedSumLaw_raw _ n hn]
  simpa only [standardizedContaminatedLaw_coe] using
    (Mixture.raw_sum_closedProbability_affine (contaminatedMeasure P y ε) (ε * y)
      (Real.sqrt (contaminationVariance y ε)) (Real.sqrt_pos.mpr hv) n H).symm

/-- Maximality applies to the constructed standardized law, rather than to a
formal moment perturbation. All normalizing factors are retained. -/
theorem standardizedContaminated_rawScore_le_optimalConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (y ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 < contaminationVariance y ε) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    Real.sqrt (n : ℝ) /
        (contaminationThirdMoment P y ε / (Real.sqrt (contaminationVariance y ε)) ^ 3) *
      ((Measure.pi (fun _ : Fin n => contaminatedMeasure P y ε)).real
        {sample | (∑ i : Fin n, sample i) ≤ H} -
        gaussianCDF ((H - (n : ℝ) * ε * y) /
          (Real.sqrt (n : ℝ) * Real.sqrt (contaminationVariance y ε)))) ≤ optimalConstant n := by
  have hstd := standardizedContaminatedLaw_standardized hP y ε hε hv
  have h := (positiveCdfScore_le_normalizedScore _ hstd n
    ((H - (n : ℝ) * ε * y) /
      (Real.sqrt (n : ℝ) * Real.sqrt (contaminationVariance y ε)))).trans
    (normalizedScore_le_optimalConstant hstd n)
  simpa only [Mixture.positiveCdfScore, thirdAbsoluteMoment_standardizedContaminatedLaw hP,
    closedCDF_standardizedContaminatedLaw P y ε hε hv n hn H] using h

end BerryEsseen
