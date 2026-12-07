module

public import BerryEsseen.Analysis.ZeroBiasTruncation
public import BerryEsseen.Analysis.EdgeworthPayoff
public import BerryEsseen.Probability.RawSumCDFMeasure

/-!
# Conditional zero-bias integration against an actual predecessor sum

Two justified Fubini steps convert the zero-bias weighted replacement CDF
to an iterated expectation of X min(X+S,H). The second moment of the same
law supplies all integrability; no optimizer or bounded support is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

/-- Product integrability of the truncated payoff needs only first moments
of the second probability law and the standardized first law's second moment. -/
theorem StandardizedLaw.integrable_id_mul_min_prod {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun s : ℝ => s) ν) (H : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * min (z.1+z.2) H) ((P : Measure ℝ).prod ν) := by
  have hdom := ((hP.integrable_sq.comp_fst ν).add
    (hP.integrable_id.norm.mul_prod hν.norm)).add
    ((hP.integrable_id.norm.comp_fst ν).const_mul |H|)
  apply Integrable.mono' hdom (by fun_prop)
  exact Filter.Eventually.of_forall fun z => by
    change |z.1 * min (z.1+z.2) H| ≤ z.1^2 + |z.1| * |z.2| + |H| * |z.1|
    have hm : |min (z.1+z.2) H| ≤ |z.1|+|z.2|+|H| := by
      by_cases hz : z.1+z.2 ≤ H
      · rw [min_eq_left hz]
        linarith [abs_add_le z.1 z.2, abs_nonneg H]
      · rw [min_eq_right (le_of_not_ge hz)]
        linarith [abs_nonneg z.1, abs_nonneg z.2]
    rw [abs_mul]
    calc
      |z.1| * |min (z.1+z.2) H| ≤ |z.1| * (|z.1|+|z.2|+|H|) :=
        mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = z.1^2 + |z.1| * |z.2| + |H| * |z.1| := by nlinarith [sq_abs z.1]

/-- All product integrability for the actual predecessor sum is derived. -/
theorem StandardizedLaw.integrable_id_mul_min_prod_rawSum {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (m : ℕ) (H : ℝ) :
    Integrable (fun z : ℝ × ℝ => z.1 * min (z.1+z.2) H)
      ((P : Measure ℝ).prod (rawSumLaw P m)) :=
  hP.integrable_id_mul_min_prod _ (integrable_id_of_integrable_sq (integrable_sq_rawSumLaw hP m)) H

/-- Conditional zero-bias identity, retaining the actual iid predecessor law.
The empty predecessor sum m=0 is allowed. Exchangeability is a later step. -/
theorem StandardizedLaw.integral_zeroBias_mul_rawSumCDF_eq_iterated_min
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (m : ℕ) (H : ℝ) :
    (∫ t, zeroBiasDensity P t * rawSumCDF P m (H-t)) =
      ∫ x, ∫ s, x * min (x+s) H ∂rawSumLaw P m ∂(P : Measure ℝ) := by
  let ν := rawSumLaw P m
  let S : Set (ℝ × ℝ) := {z | z.2+z.1 ≤ H}
  let K : ℝ × ℝ → ℝ := S.indicator (fun z => zeroBiasDensity P z.1)
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hKi : Integrable K (volume.prod ν) :=
    (hP.integral_zeroBiasDensity.1.comp_fst ν).indicator hS
  have ht (t : ℝ) : (∫ s, K (t,s) ∂ν) =
      zeroBiasDensity P t * rawSumCDF P m (H-t) := by
    have heq : (fun s => K (t,s)) = (Set.Iic (H-t)).indicator (fun _ => zeroBiasDensity P t) := by
      funext s
      dsimp only [K]
      by_cases hs : s+t ≤ H
      · rw [Set.indicator_of_mem (show (t,s) ∈ S from hs),
          Set.indicator_of_mem (show s ∈ Set.Iic (H-t) by change s ≤ H-t; linarith)]
      · rw [Set.indicator_of_notMem (show (t,s) ∉ S from hs),
          Set.indicator_of_notMem (show s ∉ Set.Iic (H-t) by change ¬s ≤ H-t; linarith)]
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
    change (rawSumLaw P m).real (Set.Iic (H-t)) * zeroBiasDensity P t = _
    rw [rawSumLaw_real_Iic, mul_comm]
  have hs (s : ℝ) : (∫ t, K (t,s)) =
      ∫ x, x * min (x+s) H ∂(P : Measure ℝ) := by
    have heq : (fun t => K (t,s)) = (Set.Iic (H-s)).indicator (zeroBiasDensity P) := by
      funext t
      dsimp only [K]
      by_cases ht : s+t ≤ H
      · rw [Set.indicator_of_mem (show (t,s) ∈ S from ht),
          Set.indicator_of_mem (show t ∈ Set.Iic (H-s) by change t ≤ H-s; linarith)]
      · rw [Set.indicator_of_notMem (show (t,s) ∉ S from ht),
          Set.indicator_of_notMem (show t ∉ Set.Iic (H-s) by change ¬t ≤ H-s; linarith)]
    rw [heq, integral_indicator measurableSet_Iic, hP.integral_zeroBiasDensity_Iic_sub]
    simp only [add_comm]
  calc
    (∫ t, zeroBiasDensity P t * rawSumCDF P m (H-t)) = ∫ t, ∫ s, K (t,s) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => (ht t).symm
    _ = ∫ s, (∫ t, K (t,s)) ∂ν := integral_integral_swap hKi
    _ = ∫ s, ∫ x, x * min (x+s) H ∂(P : Measure ℝ) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hs
    _ = _ := (integral_integral_swap (hP.integrable_id_mul_min_prod_rawSum m H)).symm

end BerryEsseen
