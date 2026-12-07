module

public import BerryEsseen.Probability.ContaminationEvent

/-! A cubic majorant for the CDF after conditioning on one summand. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

/-- Subtracting the same multiple of the third absolute moment at each draw
keeps the previous CDF and the one-variable polynomial on the same scale. -/
def chargedCDF (P : ProbabilityMeasure ℝ) (c : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  rawSumCDF P m t - m * c * thirdAbsoluteMoment P

/-- The portion paid at the last draw integrates to precisely one charge. -/
theorem condition_last (P : ProbabilityMeasure ℝ) (h : StandardizedLaw P)
    (c : ℝ) (m : ℕ) (t : ℝ) :
    chargedCDF P c (m+1) t =
      ∫ x : ℝ, chargedCDF P c m (t-x) - c * |x|^3 ∂(P : Measure ℝ) := by
  unfold chargedCDF
  have ic : Integrable (fun y : ℝ => rawSumCDF P m (t-y) - m*c*thirdAbsoluteMoment P) (P : Measure ℝ) :=
    (integrable_rawSumCDF_sub P m t).sub (integrable_const _)
  rw [integral_sub ic
    (h.integrable_abs_cube.const_mul c), integral_sub (integrable_rawSumCDF_sub P m t) (integrable_const _),
    integral_rawSumCDF_succ, integral_const, integral_const_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    thirdAbsoluteMoment, Nat.cast_add, Nat.cast_one]
  ring

/-- The signed and absolute cubic moments are evaluated against the same law. -/
theorem cubic_majorant_ae (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    (c : ℝ) (m : ℕ) (t b a₁ a₂ a₃ a₄ : ℝ)
    (majorizes : ∀ᵐ x ∂(P : Measure ℝ), chargedCDF P c m (t-x) - c*|x|^3 ≤
        b + a₁*x + a₂*x^2 + a₃*x^3 + a₄*|x|^3) :
    chargedCDF P c (m+1) t ≤ b + a₂ +
      a₃ * (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) + a₄ * thirdAbsoluteMoment P := by
  have cube : Integrable (fun x : ℝ => x^3) (P : Measure ℝ) := by
    refine hP.integrable_abs_cube.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
  have i₀ := integrable_const (μ := (P : Measure ℝ)) b
  have i₁ := hP.integrable_id.const_mul a₁
  have i₂ := hP.integrable_sq.const_mul a₂
  have i₃ := cube.const_mul a₃
  have i₄ := hP.integrable_abs_cube.const_mul a₄
  have i₀₁ : Integrable (fun x : ℝ => b+a₁*x) (P : Measure ℝ) := i₀.add i₁
  have i₀₂ : Integrable (fun x : ℝ => b+a₁*x+a₂*x^2) (P : Measure ℝ) := i₀₁.add i₂
  have i₀₃ : Integrable (fun x : ℝ => b+a₁*x+a₂*x^2+a₃*x^3) (P : Measure ℝ) := i₀₂.add i₃
  rw [condition_last P hP]
  calc
    _ ≤ ∫ x : ℝ, b + a₁*x + a₂*x^2 + a₃*x^3 + a₄*|x|^3 ∂(P : Measure ℝ) := by
      exact integral_mono_ae (((integrable_rawSumCDF_sub P m t).sub (integrable_const _)).sub
        (hP.integrable_abs_cube.const_mul c)) ((((i₀.add i₁).add i₂).add i₃).add i₄) majorizes
    _ = _ := by
      rw [integral_add i₀₃ i₄,
        integral_add i₀₂ i₃, integral_add i₀₁ i₂,
        integral_add i₀ i₁, integral_const,
        integral_const_mul a₁ (fun x : ℝ => x)]
      simp only [integral_const_mul, hP.mean_zero, hP.second_moment_one,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_zero,
        add_zero, mul_one, thirdAbsoluteMoment]

end Sharp.SmallMoments
