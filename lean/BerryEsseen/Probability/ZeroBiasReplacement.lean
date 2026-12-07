module

public import BerryEsseen.Probability.ZeroBiasConditional
public import BerryEsseen.Probability.WeightedSumExchangeability
public import BerryEsseen.Probability.TruncatedSumMoments

/-!
# Zero-bias replacement probabilities as actual truncated sum moments

Conditional integration and symmetry of the actual iid coordinates supply
the expectation bridge used in conservation. All integrability follows from
standardization. No attainment or higher-moment premise is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

theorem StandardizedLaw.integral_zeroBias_mul_replacementCDF_eq_rawMin
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ t, zeroBiasDensity P t * rawSumCDF P (n-1) (H-t)) =
      (∫ s, s * min s H ∂rawSumLaw P n) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  rw [hP.integral_zeroBias_mul_rawSumCDF_eq_iterated_min m H]
  simpa only [Nat.cast_succ] using
    integral_coordinate_payoff_succ P m (fun s => min s H) (by fun_prop)
      (hP.integrable_id_mul_min_prod_rawSum m H)

/-- The manuscript's T, with the threshold atom kept explicitly. Its
quadratic multiplier vanishes at that atom. -/
theorem StandardizedLaw.integral_zeroBias_mul_replacementCDF_eq_truncated
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ t, zeroBiasDensity P t * rawSumCDF P (n-1) (H-t)) =
      ∫ z in Iic (H / Real.sqrt (n : ℝ)),
        z^2 - (H / Real.sqrt (n : ℝ))*z ∂normalizedSumLaw P n := by
  rw [hP.integral_zeroBias_mul_replacementCDF_eq_rawMin n hn H,
    rawMin_div_eq_normalized_truncated hP n hn H]

end BerryEsseen
