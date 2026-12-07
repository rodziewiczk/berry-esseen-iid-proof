module

public import BerryEsseen.Probability.ContaminationEvent
public import BerryEsseen.Probability.ContaminationMoments
public import BerryEsseen.Analysis.ContactCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Regularity and integrability of the contact expression

The fixed closed-event replacement probability is upper semicontinuous,
including at atoms. It need not be continuous. The contact expression adds
continuous moment terms to a nonnegative multiple of that probability.
Its integrability uses only the defining third moment of a standardized law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace BerryEsseen

/-- The raw sum probability is the usual right-continuous CDF of the sum law. -/
theorem rawSumCDF_eq_cdf (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    rawSumCDF P n H = cdf ((Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map
      (fun x : Fin n → ℝ => ∑ i, x i)) H := by
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

/-- A monotone right-continuous CDF is upper semicontinuous. -/
theorem upperSemicontinuous_cdf (μ : Measure ℝ) : UpperSemicontinuous (cdf μ) := by
  intro x b hb
  have hc : ContinuousAt (fun t : ℝ => cdf μ (max t x)) x := by
    have h := (cdf μ).right_continuous x
    have hm : ContinuousWithinAt (fun t : ℝ => max t x) univ x := by fun_prop
    have hp := h.comp_of_eq hm (fun t _ => le_max_right t x) (max_self x)
    simpa only [continuousWithinAt_univ, Function.comp_def] using hp
  have he : ∀ᶠ t in 𝓝 x, cdf μ (max t x) < b := hc (gt_mem_nhds (by simpa using hb))
  filter_upwards [he] with t ht
  exact ((cdf μ).mono (le_max_left t x)).trans_lt ht

theorem upperSemicontinuous_rawSumCDF (P : ProbabilityMeasure ℝ) (n : ℕ) :
    UpperSemicontinuous (rawSumCDF P n) := by
  have hf : rawSumCDF P n = cdf
      ((Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (fun x : Fin n → ℝ => ∑ i, x i)) := by
    funext H
    exact rawSumCDF_eq_cdf P n H
  rw [hf]
  exact upperSemicontinuous_cdf _

theorem upperSemicontinuous_replacementCDF (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    UpperSemicontinuous (fun y : ℝ => rawSumCDF P n (H-y)) :=
  (upperSemicontinuous_rawSumCDF P n).comp (by fun_prop)

/-- Only first, second and third absolute moments are used. -/
theorem StandardizedLaw.integrable_contactExpression {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (H c rho beta F : ℝ)
    {h : ℝ → ℝ} (hh : Integrable h (P : Measure ℝ)) :
    Integrable (fun y => contactExpression n H c rho beta F (h y) y) (P : Measure ℝ) := by
  have he := (hh.sub (integrable_const F)).const_mul ((n : ℝ) * Real.sqrt n)
  have hl := (hP.integrable_id.const_mul (n : ℝ)).mul_const
    (gaussianPDFReal 0 1 (H / Real.sqrt n))
  have hq := (hP.integrable_sq.sub (integrable_const (1 : ℝ))).const_mul
    ((H * gaussianPDFReal 0 1 (H / Real.sqrt n) + 3*c*rho)/2)
  have hr := ((hP.integrable_abs_cube.sub (integrable_const rho)).sub
    ((hP.integrable_id.const_mul 3).mul_const beta)).const_mul c
  exact ((he.add hl).add hq).sub hr

/-- Averaging the contact expression against the original law cancels every
term. The only event input is the exact replacement-probability identity. -/
theorem integral_contactExpression_eq_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (H c F : ℝ)
    {h : ℝ → ℝ} (hh : Integrable h (P : Measure ℝ))
    (hmean : (∫ y : ℝ, h y ∂(P : Measure ℝ)) = F) :
    (∫ y : ℝ, contactExpression n H c (thirdAbsoluteMoment P)
      (signedSecondMoment P) F (h y) y ∂(P : Measure ℝ)) = 0 := by
  have he := (hh.sub (integrable_const F)).const_mul ((n : ℝ) * Real.sqrt n)
  have hl := (hP.integrable_id.const_mul (n : ℝ)).mul_const
    (gaussianPDFReal 0 1 (H / Real.sqrt n))
  have hq := (hP.integrable_sq.sub (integrable_const (1 : ℝ))).const_mul
    ((H * gaussianPDFReal 0 1 (H / Real.sqrt n) + 3*c*thirdAbsoluteMoment P)/2)
  have hr0 := (hP.integrable_abs_cube.sub (integrable_const (thirdAbsoluteMoment P))).sub
    ((hP.integrable_id.const_mul 3).mul_const (signedSecondMoment P))
  simp only [Pi.sub_apply] at he hl hq
  change Integrable (fun y : ℝ => |y|^3-thirdAbsoluteMoment P-
    3*y*signedSecondMoment P) (P : Measure ℝ) at hr0
  have hel : Integrable (fun y : ℝ => (n : ℝ)*Real.sqrt n*(h y-F) +
      (n : ℝ)*y*gaussianPDFReal 0 1 (H / Real.sqrt n)) (P : Measure ℝ) := he.add hl
  have helq : Integrable (fun y : ℝ => (n : ℝ)*Real.sqrt n*(h y-F) +
      (n : ℝ)*y*gaussianPDFReal 0 1 (H / Real.sqrt n) +
      (H * gaussianPDFReal 0 1 (H / Real.sqrt n) + 3*c*thirdAbsoluteMoment P)/2 *
        (y^2-1)) (P : Measure ℝ) := hel.add hq
  have hrbase : Integrable (fun y : ℝ => |y|^3-thirdAbsoluteMoment P) (P : Measure ℝ) :=
    hP.integrable_abs_cube.sub (integrable_const _)
  change (∫ y : ℝ, _ + _ + _ - c *
    (|y|^3-thirdAbsoluteMoment P-3*y*signedSecondMoment P) ∂(P : Measure ℝ)) = 0
  rw [integral_sub helq (hr0.const_mul c),
    integral_add hel hq, integral_add he hl,
    integral_const_mul, integral_const_mul, integral_mul_const, integral_const_mul,
    integral_const_mul,
    integral_sub hh (integrable_const F),
    integral_sub hP.integrable_sq (integrable_const (1 : ℝ)),
    integral_sub hrbase
      ((hP.integrable_id.const_mul 3).mul_const (signedSecondMoment P)),
    integral_sub hP.integrable_abs_cube (integrable_const (thirdAbsoluteMoment P)),
    integral_mul_const, integral_const_mul]
  simp [hmean, hP.mean_zero, hP.second_moment_one, thirdAbsoluteMoment]

theorem integrable_rawContactExpression {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) :
    Integrable (fun y => contactExpression n H c (thirdAbsoluteMoment P)
      (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n-1) (H-y)) y)
      (P : Measure ℝ) :=
  hP.integrable_contactExpression n H c (thirdAbsoluteMoment P) (signedSecondMoment P)
    (rawSumCDF P n H) (integrable_rawSumCDF_sub P (n-1) H)

theorem integral_rawContactExpression_eq_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (hn : 0 < n) (H c : ℝ) :
    (∫ y : ℝ, contactExpression n H c (thirdAbsoluteMoment P)
      (signedSecondMoment P) (rawSumCDF P n H) (rawSumCDF P (n-1) (H-y)) y
      ∂(P : Measure ℝ)) = 0 :=
  integral_contactExpression_eq_zero hP n H c (rawSumCDF P n H)
    (integrable_rawSumCDF_sub P (n-1) H) (integral_rawSumCDF_pred P n hn H)

end BerryEsseen
