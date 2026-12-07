module

public import BerryEsseen.Analysis.GapPotentialAndCentralRect

/-!
# Truncating the actual zero-bias density

The cutoff identity is obtained from the existing signwise tail integrals
with constant kernel one. The distribution may have atoms at the cutoff;
only Lebesgue endpoints are discarded, and the distribution-side tail
integrands vanish at their endpoint.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

theorem StandardizedLaw.integrable_id_mul_min {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    Integrable (fun x : ℝ => x * min x a) (P : Measure ℝ) := by
  apply Integrable.mono'
    (hP.integrable_sq.add (hP.integrable_id.norm.const_mul |a|)) (by fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    change |x * min x a| ≤ x^2 + |a| * |x|
    by_cases hx : x ≤ a
    · rw [min_eq_left hx, abs_mul]
      nlinarith [sq_abs x, mul_nonneg (abs_nonneg a) (abs_nonneg x)]
    · rw [min_eq_right (le_of_not_ge hx), abs_mul]
      nlinarith [sq_nonneg x]

private theorem integrable_id_mul_sub {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    Integrable (fun x : ℝ => x * (x-a)) (P : Measure ℝ) := by
  apply (hP.integrable_sq.sub (hP.integrable_id.mul_const a)).congr
  exact Filter.Eventually.of_forall fun x => by dsimp; ring

/-- The zero-bias CDF is the actual truncated first-moment potential. -/
theorem StandardizedLaw.integral_zeroBiasDensity_Iic {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    (∫ t in Set.Iic a, zeroBiasDensity P t) =
      ∫ x, x * min x a ∂(P : Measure ℝ) := by
  have hp := integrable_id_mul_sub hP a
  by_cases ha : 0 ≤ a
  · have heq (x : ℝ) : x * (∫ _t in a..x, (1 : ℝ)) = x*(x-a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi : IntegrableOn (fun x : ℝ => x * ∫ _t in a..x, (1 : ℝ))
        (Set.Ici a) (P : Measure ℝ) := by
      simp_rw [heq]
      exact hp.integrableOn
    have htail := (hP.pos_tail_tonelli ha continuousOn_const (fun _ _ => zero_le_one) hi).2
    simp only [mul_one, heq] at htail
    have hsplit := integral_add_compl (s := Set.Iic a) measurableSet_Iic
      hP.integral_zeroBiasDensity.1
    rw [compl_Iic, hP.integral_zeroBiasDensity.2.2.2, htail] at hsplit
    have hpoint : (fun x : ℝ => x * min x a) = fun x => x^2 -
        (Set.Ici a).indicator (fun x : ℝ => x*(x-a)) x := by
      funext x
      by_cases hx : a ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici a from hx), min_eq_right hx]
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Set.Ici a from hx), min_eq_left (le_of_not_ge hx)]
        ring
    rw [hpoint, integral_sub hP.integrable_sq (hp.indicator measurableSet_Ici),
      integral_indicator measurableSet_Ici, hP.second_moment_one]
    linarith
  · have hna : 0 ≤ -a := by linarith
    have heq (x : ℝ) : (-x) * (∫ _u in (-a)..(-x), (1 : ℝ)) = x*(x-a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi : IntegrableOn (fun x : ℝ => (-x) * ∫ _u in (-a)..(-x), (1 : ℝ))
        (Set.Iic (-(-a))) (P : Measure ℝ) := by
      simp_rw [heq]
      exact hp.integrableOn
    have htail := (hP.neg_tail_tonelli hna continuousOn_const (fun _ _ => zero_le_one) hi).2
    simp only [mul_one, neg_neg, heq] at htail
    have hpoint : (fun x : ℝ => x * min x a) = fun x => a*x +
        (Set.Iic a).indicator (fun x : ℝ => x*(x-a)) x := by
      funext x
      by_cases hx : x ≤ a
      · rw [Set.indicator_of_mem (show x ∈ Set.Iic a from hx), min_eq_left hx]
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Set.Iic a from hx), min_eq_right (le_of_not_ge hx)]
        ring
    rw [integral_Iic_eq_integral_Iio, hpoint,
      integral_add (hP.integrable_id.const_mul a) (hp.indicator measurableSet_Iic),
      integral_const_mul, hP.mean_zero, mul_zero, zero_add,
      integral_indicator measurableSet_Iic]
    exact htail

private theorem min_shift (s x H : ℝ) : min (s+x) H = s + min x (H-s) := by
  by_cases hx : x ≤ H-s
  · rw [min_eq_left hx, min_eq_left (by linarith)]
  · rw [min_eq_right (le_of_not_ge hx), min_eq_right (by linarith)]
    ring

theorem StandardizedLaw.integrable_id_mul_min_shift {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (s H : ℝ) :
    Integrable (fun x : ℝ => x * min (s+x) H) (P : Measure ℝ) := by
  apply ((hP.integrable_id.mul_const s).add (hP.integrable_id_mul_min (H-s))).congr
  exact Filter.Eventually.of_forall fun x => by dsimp; rw [min_shift]; ring

/-- Conditional truncation at H-s, using centering for the shifted constant. -/
theorem StandardizedLaw.integral_zeroBiasDensity_Iic_sub {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (s H : ℝ) :
    (∫ t in Set.Iic (H-s), zeroBiasDensity P t) =
      ∫ x, x * min (s+x) H ∂(P : Measure ℝ) := by
  have heq : (fun x : ℝ => x * min (s+x) H) =
      fun x => x*s + x*min x (H-s) := by
    funext x; rw [min_shift]; ring
  rw [heq, integral_add (hP.integrable_id.mul_const s) (hP.integrable_id_mul_min (H-s)),
    integral_mul_const, hP.mean_zero, zero_mul, zero_add]
  exact hP.integral_zeroBiasDensity_Iic (H-s)

end BerryEsseen
