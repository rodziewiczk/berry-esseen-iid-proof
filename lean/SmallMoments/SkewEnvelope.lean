module

public import SmallMoments.Conditioning
public import Mathlib.Analysis.Real.Sqrt

/-! A cubic minorant of the third absolute moment, with equality at the
matched two-point law. No support or fourth moment bound is needed. -/

public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

/-- Write u=2+g*x and v=s*|x|. Then u^3-3v^2*u+2v^3 is nonnegative
because it equals (u-v)^2*(u+2v). -/
private theorem cubic_minorant (g x : ℝ) :
    let s := Real.sqrt (g^2+4)
    (-4:ℝ) - 6*g*x + 12*x^2 + g*(g^2+6)*x^3 ≤ s^3*|x|^3 := by
  let s := Real.sqrt (g^2+4)
  have ss : s^2 = g^2+4 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hg : |g| ≤ s := by nlinarith [sq_abs g,abs_nonneg g]
  have dom : -(s*|x|) ≤ g*x := by
    have := neg_abs_le (g*x)
    rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_right hg (abs_nonneg x)]
  have nonneg : 0 ≤ (2+g*x-s*|x|)^2*(2+g*x+2*s*|x|) :=
    mul_nonneg (sq_nonneg _) (by linarith [mul_nonneg hs (abs_nonneg x)])
  have factor : (2+g*x-s*|x|)^2*(2+g*x+2*s*|x|) =
      2*(s^3*|x|^3 - (-4-6*g*x+12*x^2+g*(g^2+6)*x^3)) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      linear_combination (-6*x^2-3*g*x^3)*ss
    · rw [abs_of_nonpos hx]
      linear_combination (-6*x^2-3*g*x^3)*ss
  rw [factor] at nonneg
  change _ ≤ s^3*|x|^3
  linarith

/-- The admissible moment band used to discard empty rectangles. -/
theorem signed_moment_envelope {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let g := ∫ x : ℝ, x^3 ∂(P : Measure ℝ)
    (g^2+2)^2 ≤ (thirdAbsoluteMoment P)^2*(g^2+4) := by
  let g := ∫ x : ℝ, x^3 ∂(P : Measure ℝ)
  let s := Real.sqrt (g^2+4)
  have ss : s^2 = g^2+4 := Real.sq_sqrt (by positivity)
  have cube : Integrable (fun x : ℝ => x^3) (P : Measure ℝ) := by
    refine hP.integrable_abs_cube.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
  have i₀ := integrable_const (μ := (P : Measure ℝ)) (-4:ℝ)
  have i₁ := hP.integrable_id.const_mul (-6*g)
  have i₂ := hP.integrable_sq.const_mul 12
  have i₃ := cube.const_mul (g*(g^2+6))
  have i₀₁ : Integrable (fun x : ℝ => -4+(-6*g)*x) (P : Measure ℝ) := i₀.add i₁
  have i₀₂ : Integrable (fun x : ℝ => -4+(-6*g)*x+12*x^2) (P : Measure ℝ) := i₀₁.add i₂
  have h := integral_mono (i₀₂.add i₃) (hP.integrable_abs_cube.const_mul (s^3))
    (fun x => by simpa [sub_eq_add_neg, neg_mul] using cubic_minorant g x)
  change (∫ x : ℝ, -4+(-6*g)*x+12*x^2+g*(g^2+6)*x^3 ∂(P:Measure ℝ)) ≤ _ at h
  rw [integral_add i₀₂ i₃,integral_add i₀₁ i₂,integral_add i₀ i₁,
    integral_const,integral_const_mul (-6*g) (fun x : ℝ => x)] at h
  simp only [integral_const_mul,hP.mean_zero,hP.second_moment_one,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul,mul_zero,
    mul_one,add_zero] at h
  change -4+12+g*(g^2+6)*g ≤ s^3*thirdAbsoluteMoment P at h
  have positive : 0 < s^2 := by rw [ss]; positivity
  have linear : g^2+2 ≤ s*thirdAbsoluteMoment P := by
    apply (mul_le_mul_iff_right₀ positive).mp
    calc
      s^2*(g^2+2) = -4+12+g*(g^2+6)*g := by rw [ss]; ring
      _ ≤ _ := h
      _ = _ := by ring
  change (g^2+2)^2 ≤ (thirdAbsoluteMoment P)^2*(g^2+4)
  rw [← ss,← mul_pow]
  simpa only [mul_comm] using pow_le_pow_left₀ (show 0 ≤ g^2+2 by positivity) linear 2

end Sharp.SmallMoments
