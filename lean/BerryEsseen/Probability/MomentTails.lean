module

public import BerryEsseen.Probability.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

/-!
# Moment tails from a third-moment ceiling

The bounds in the compactness argument concern actual marginal measures.
For `K > 0`, a third absolute moment `rho` controls the first- and second-
moment tails by `rho / K²` and `rho / K`. No bound or uniform integrability
of third-moment tails follows here. The strict tail includes every point
outside the closed interval `[-K, K]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

theorem integrable_abs_of_integrable_abs_cube {P : ProbabilityMeasure ℝ}
    (hP : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => |x|) (P : Measure ℝ) := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 3) (P : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hP
  simpa only [Real.norm_eq_abs, pow_one, id_eq] using
    integrable_norm_pow_of_le
      (measurable_id.aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ))
      (by norm_num : 1 ≤ 3) hc

theorem integrable_sq_of_integrable_abs_cube {P : ProbabilityMeasure ℝ}
    (hP : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ) := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 3) (P : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hP
  simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
    integrable_norm_pow_of_le
      (measurable_id.aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ))
      (by norm_num : 2 ≤ 3) hc

/-- The absolute first-moment tail requires no centering or normalization. -/
theorem integral_abs_tail_le_thirdAbsoluteMoment_div_sq (P : ProbabilityMeasure ℝ)
    (hP : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ))
    (K : ℝ) (hK : 0 < K) :
    (∫ x in {x : ℝ | K < |x|}, |x| ∂(P : Measure ℝ)) ≤
      thirdAbsoluteMoment P / K ^ 2 := by
  have h := setIntegral_mono_on (s := {x : ℝ | K < |x|})
    ((integrable_abs_of_integrable_abs_cube hP).const_mul (K ^ 2)).integrableOn
    hP.integrableOn (measurableSet_lt measurable_const continuous_abs.measurable)
    (fun x hx => show K ^ 2 * |x| ≤ |x| ^ 3 from by
      have hs := pow_le_pow_left₀ hK.le (le_of_lt hx) 2
      nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg x)])
  rw [integral_const_mul] at h
  have hc : (∫ x in {x : ℝ | K < |x|}, |x| ^ 3 ∂(P : Measure ℝ)) ≤
      thirdAbsoluteMoment P :=
    setIntegral_le_integral hP (Filter.Eventually.of_forall (fun x => by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos hK)).mpr
  nlinarith [h.trans hc]

/-- The second-moment tail requires no centering or normalization. -/
theorem integral_sq_tail_le_thirdAbsoluteMoment_div (P : ProbabilityMeasure ℝ)
    (hP : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ))
    (K : ℝ) (hK : 0 < K) :
    (∫ x in {x : ℝ | K < |x|}, x ^ 2 ∂(P : Measure ℝ)) ≤
      thirdAbsoluteMoment P / K := by
  have h := setIntegral_mono_on (s := {x : ℝ | K < |x|})
    ((integrable_sq_of_integrable_abs_cube hP).const_mul K).integrableOn
    hP.integrableOn (measurableSet_lt measurable_const continuous_abs.measurable)
    (fun x hx => show K * x ^ 2 ≤ |x| ^ 3 from by
      calc
        K * x ^ 2 = K * |x| ^ 2 := by rw [sq_abs]
        _ ≤ |x| * |x| ^ 2 :=
          mul_le_mul_of_nonneg_right (le_of_lt hx) (sq_nonneg _)
        _ = |x| ^ 3 := by ring)
  rw [integral_const_mul] at h
  have hc : (∫ x in {x : ℝ | K < |x|}, |x| ^ 3 ∂(P : Measure ℝ)) ≤
      thirdAbsoluteMoment P :=
    setIntegral_le_integral hP (Filter.Eventually.of_forall (fun x => by positivity))
  apply (le_div_iff₀ hK).mpr
  nlinarith [h.trans hc]

theorem StandardizedLaw.integral_abs_tail_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {M K : ℝ} (hM : thirdAbsoluteMoment P ≤ M)
    (hK : 0 < K) :
    (∫ x in {x : ℝ | K < |x|}, |x| ∂(P : Measure ℝ)) ≤ M / K ^ 2 :=
  (integral_abs_tail_le_thirdAbsoluteMoment_div_sq P hP.integrable_abs_cube K hK).trans
    (div_le_div_of_nonneg_right hM (sq_nonneg K))

theorem StandardizedLaw.integral_sq_tail_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {M K : ℝ} (hM : thirdAbsoluteMoment P ≤ M)
    (hK : 0 < K) :
    (∫ x in {x : ℝ | K < |x|}, x ^ 2 ∂(P : Measure ℝ)) ≤ M / K :=
  (integral_sq_tail_le_thirdAbsoluteMoment_div P hP.integrable_abs_cube K hK).trans
    (div_le_div_of_nonneg_right hM hK.le)

/-- Cubic Markov bound for the probability of leaving a closed interval. -/
theorem measureReal_abs_tail_le_thirdAbsoluteMoment_div_cube (P : ProbabilityMeasure ℝ)
    (hP : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ))
    (K : ℝ) (hK : 0 < K) :
    (P : Measure ℝ).real {x : ℝ | K < |x|} ≤ thirdAbsoluteMoment P / K ^ 3 := by
  have h := setIntegral_ge_of_const_le_real
    (μ := (P : Measure ℝ)) (s := {x : ℝ | K < |x|})
    (f := fun x : ℝ => |x| ^ 3)
    (measurableSet_lt measurable_const continuous_abs.measurable) (measure_ne_top _ _)
    (fun x hx => pow_le_pow_left₀ hK.le (le_of_lt hx) 3) hP.integrableOn
  have hc : (∫ x in {x : ℝ | K < |x|}, |x| ^ 3 ∂(P : Measure ℝ)) ≤
      thirdAbsoluteMoment P :=
    setIntegral_le_integral hP (Filter.Eventually.of_forall (fun x => by positivity))
  apply (le_div_iff₀ (pow_pos hK 3)).mpr
  nlinarith [h.trans hc]

end BerryEsseen
