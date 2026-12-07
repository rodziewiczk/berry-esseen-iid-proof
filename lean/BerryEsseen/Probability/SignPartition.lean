module

public import BerryEsseen.Probability.Basic
public import BerryEsseen.Probability.PartitionMoments

/-!
# Both sign components of a standardized law have positive mass

A centered integrable variable confined to one closed half-line must vanish
almost surely. Unit second moment excludes this possibility. Consequently,
both strict half-lines have positive mass, so the positive/nonpositive
partition used for conditional component measures has no null component.
An atom at zero is allowed throughout and belongs to the nonpositive part.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace BerryEsseen

/-- Unit second moment rules out an almost surely zero standardized variable. -/
theorem StandardizedLaw.not_ae_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : ¬ (∀ᵐ x ∂(P : Measure ℝ), x = 0) := by
  intro hzero
  have hsq : (fun x : ℝ => x ^ 2) =ᵐ[(P : Measure ℝ)] (fun _ => 0) := by
    filter_upwards [hzero] with x hx
    simp only [hx, zero_pow (by decide : 2 ≠ 0)]
  have hi : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 0 := by
    rw [integral_congr_ae hsq, integral_zero]
  rw [hP.second_moment_one] at hi
  norm_num at hi

/-- The strict positive half-line has positive mass. No assumption is made
about the mass at the separating point zero. -/
theorem StandardizedLaw.measure_Ioi_zero_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < (P : Measure ℝ) (Set.Ioi 0) := by
  apply pos_iff_ne_zero.mpr
  intro hnull
  have hnonpos : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 := by
    apply ae_iff.mpr
    have he : {x : ℝ | ¬ x ≤ 0} = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_le]
    rw [he]
    exact hnull
  have hneg_nonneg : 0 ≤ᵐ[(P : Measure ℝ)] (fun x : ℝ => -x) := by
    filter_upwards [hnonpos] with x hx
    exact neg_nonneg.mpr hx
  have hneg_integral : (∫ x : ℝ, -x ∂(P : Measure ℝ)) = 0 := by
    rw [integral_neg, hP.mean_zero, neg_zero]
  have hneg_zero :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_nonneg hP.integrable_id.neg).mp hneg_integral
  apply hP.not_ae_zero
  filter_upwards [hneg_zero] with x hx
  exact neg_eq_zero.mp hx

/-- The strict negative half-line also has positive mass. -/
theorem StandardizedLaw.measure_Iio_zero_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < (P : Measure ℝ) (Set.Iio 0) := by
  apply pos_iff_ne_zero.mpr
  intro hnull
  have hnonneg : ∀ᵐ x ∂(P : Measure ℝ), (0 : ℝ) ≤ x := by
    apply ae_iff.mpr
    have he : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, not_le]
    rw [he]
    exact hnull
  exact hP.not_ae_zero
    ((integral_eq_zero_iff_of_nonneg_ae hnonneg hP.integrable_id).mp hP.mean_zero)

/-- Both pieces of the positive/nonpositive sign partition can be normalized.
Zero belongs to the second piece; its mass need not vanish. -/
theorem StandardizedLaw.sign_partition_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < (P : Measure ℝ) (Set.Ioi 0) ∧ 0 < (P : Measure ℝ) (Set.Ioi 0)ᶜ := by
  refine ⟨hP.measure_Ioi_zero_pos, hP.measure_Iio_zero_pos.trans_le (measure_mono ?_)⟩
  intro x hx
  exact not_lt.mpr (le_of_lt hx)

/-- The real weight of the positive component lies strictly between zero
and one. This is a proved consequence of standardization, not a mixing premise. -/
theorem StandardizedLaw.real_positive_weight_mem_Ioo {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : (P : Measure ℝ).real (Set.Ioi 0) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 0 < (P : Measure ℝ).real (Set.Ioi 0) :=
    ENNReal.toReal_pos (ne_of_gt hP.sign_partition_pos.1) (measure_ne_top _ _)
  have hq : 0 < (P : Measure ℝ).real (Set.Ioi 0)ᶜ :=
    ENNReal.toReal_pos (ne_of_gt hP.sign_partition_pos.2) (measure_ne_top _ _)
  rw [measureReal_compl measurableSet_Ioi, probReal_univ] at hq
  exact ⟨hp, by linarith only [hq]⟩

/-- The positive restriction has a strictly positive first moment. -/
theorem StandardizedLaw.integral_Ioi_zero_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < ∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ) := by
  have he : {x : ℝ | 0 < x} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  have hmass : (P : Measure ℝ) {x : ℝ | 0 < x} ≠ 0 := by
    rw [he]
    exact ne_of_gt hP.measure_Ioi_zero_pos
  have hi := setIntegral_gt_gt (μ := (P : Measure ℝ)) (f := fun x : ℝ => x)
    (R := 0) (le_refl 0) hP.integrable_id.restrict hmass
  rw [he] at hi
  simpa only [mul_zero] using hi

/-- The complementary restriction has a strictly negative first moment,
including when it also carries an atom at zero. -/
theorem StandardizedLaw.integral_compl_Ioi_zero_neg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) < 0 := by
  have hi := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_id
  rw [hP.mean_zero] at hi
  linarith only [hi, hP.integral_Ioi_zero_pos]

/-- Nonzero sign-component weights in the `NNReal` convention used by the
normalized partition components. -/
theorem StandardizedLaw.sign_partition_masses_ne_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : P (Set.Ioi 0) ≠ 0 ∧ P (Set.Ioi 0)ᶜ ≠ 0 := by
  exact ⟨(P.null_iff_toMeasure_null _).not.mpr (ne_of_gt hP.sign_partition_pos.1),
    (P.null_iff_toMeasure_null _).not.mpr (ne_of_gt hP.sign_partition_pos.2)⟩

/-- The mean of the actual normalized positive restriction is positive. -/
theorem StandardizedLaw.positive_component_mean_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < ∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ) := by
  have hmass : 0 < P (Set.Ioi 0) := pos_iff_ne_zero.mpr hP.sign_partition_masses_ne_zero.1
  have hcoef : 0 < (((P (Set.Ioi 0))⁻¹ : ℝ≥0) : ℝ) := by
    exact_mod_cast inv_pos.mpr hmass
  rw [Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0)
    hP.sign_partition_masses_ne_zero.1, integral_smul_nnreal_measure]
  change 0 < (((P (Set.Ioi 0))⁻¹ : ℝ≥0) : ℝ) *
    (∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ))
  exact mul_pos hcoef hP.integral_Ioi_zero_pos

/-- The mean of the actual normalized nonpositive restriction is negative.
The possible mass at zero does not change strictness. -/
theorem StandardizedLaw.nonpositive_component_mean_neg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) < 0 := by
  have hmass : 0 < P (Set.Ioi 0)ᶜ := pos_iff_ne_zero.mpr hP.sign_partition_masses_ne_zero.2
  have hcoef : 0 < (((P (Set.Ioi 0)ᶜ)⁻¹ : ℝ≥0) : ℝ) := by
    exact_mod_cast inv_pos.mpr hmass
  rw [Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0)ᶜ
    hP.sign_partition_masses_ne_zero.2, integral_smul_nnreal_measure]
  change (((P (Set.Ioi 0)ᶜ)⁻¹ : ℝ≥0) : ℝ) *
    (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) < 0
  exact mul_neg_of_pos_of_neg hcoef hP.integral_compl_Ioi_zero_neg

/-- The actual positive and nonpositive conditional means have a strictly
positive gap, so their difference is a valid scale for affine coordinates. -/
theorem StandardizedLaw.sign_component_mean_gap_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) -
      (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) := by
  linarith only [hP.positive_component_mean_pos, hP.nonpositive_component_mean_neg]

end BerryEsseen
