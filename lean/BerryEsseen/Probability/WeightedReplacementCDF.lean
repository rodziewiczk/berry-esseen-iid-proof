module

public import BerryEsseen.Probability.WeightedSumExchangeability
public import BerryEsseen.Probability.RawSumCDFMeasure
public import BerryEsseen.Probability.TruncatedSumMoments

/-!
# Weighted replacement probabilities and closed truncated sum moments

The closed event is retained in every step. Unlike the truncated quadratic
moment, its first-moment weight need not vanish at a threshold atom.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

theorem StandardizedLaw.integrable_id_mul_replacementCDF
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (m : ℕ) (H : ℝ) :
    Integrable (fun x => x * rawSumCDF P m (H - x)) (P : Measure ℝ) := by
  apply hP.integrable_id.mul_bdd
    ((measurable_rawSumCDF P m).comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖rawSumCDF P m (H-x)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (rawSumCDF_nonneg P m (H-x))]
    exact rawSumCDF_le_one P m (H-x)

/-- The first truncated moment of the sum is the sum of its equal iid
coordinate contributions. This includes a possible atom at H. -/
theorem StandardizedLaw.integral_id_mul_replacementCDF_succ
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (m : ℕ) (H : ℝ) :
    (∫ x, x * rawSumCDF P m (H - x) ∂(P : Measure ℝ)) =
      (∫ s in Iic H, s ∂rawSumLaw P (m+1)) / (m+1 : ℝ) := by
  let f : ℝ → ℝ := (Iic H).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  have hS : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ H} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hint : Integrable (fun z : ℝ × ℝ => z.1 * f (z.1+z.2))
      ((P : Measure ℝ).prod (rawSumLaw P m)) := by
    have hi := (hP.integrable_id.comp_fst (rawSumLaw P m)).indicator hS
    apply hi.congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
      split_ifs <;> ring
  have hi := integral_coordinate_payoff_succ P m f hf hint
  have hinner (x : ℝ) :
      (∫ s, x * f (x+s) ∂rawSumLaw P m) = x * rawSumCDF P m (H-x) := by
    rw [integral_const_mul]
    have heq : (fun s => f (x+s)) = (Iic (H-x)).indicator (fun _ => (1 : ℝ)) := by
      funext s
      simp [f, Set.indicator_apply, le_sub_iff_add_le, add_comm]
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      rawSumLaw_real_Iic]
  have houter : (∫ s, s * f s ∂rawSumLaw P (m+1)) =
      ∫ s in Iic H, s ∂rawSumLaw P (m+1) := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      simp only [f, Set.indicator_apply]
      split_ifs <;> ring
  simpa only [hinner, houter] using hi

theorem StandardizedLaw.integral_id_mul_replacementCDF_eq_raw
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ x, x * rawSumCDF P (n-1) (H-x) ∂(P : Measure ℝ)) =
      (∫ s in Iic H, s ∂rawSumLaw P n) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa only [Nat.succ_sub_one, Nat.cast_succ] using
    hP.integral_id_mul_replacementCDF_succ m H

/-- Actual normalized first moment, with its closed event and exact sqrt(n)
scaling. Only the standardized law and a positive sample size are assumed. -/
theorem StandardizedLaw.integral_id_mul_replacementCDF
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ x, x * rawSumCDF P (n-1) (H-x) ∂(P : Measure ℝ)) =
      (∫ z in Iic (H / Real.sqrt (n : ℝ)), z ∂normalizedSumLaw P n) /
        Real.sqrt (n : ℝ) := by
  rw [hP.integral_id_mul_replacementCDF_eq_raw n hn H,
    raw_truncated_first_div_eq_normalized P n hn H]

end BerryEsseen
