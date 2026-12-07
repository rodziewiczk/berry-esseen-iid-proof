module

public import Sharp.RayEnvelope
public import Sharp.GaussianFourthExpansion
public import BerryEsseen.Analysis.GaussianHermiteEnvelope

/-! Uniform bounds for the second and third derivatives of the Gaussian density. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory
namespace Sharp.SupportRay

theorem phi_upper : gaussianPDFReal 0 1 0 ≤ (density:ℝ) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,inv_eq_one_div]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  have hs : Real.sqrt (2*Real.pi)^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  norm_num only [density,Rat.cast_div,Rat.cast_ofNat]
  nlinarith only [hs,Real.pi_gt_d6,Real.sqrt_nonneg (2*Real.pi)]

theorem third_derivative (z : ℝ) : |gaussianDensityD3 z| ≤ 16/25 := by
  let u := z^2
  have hu : 0 ≤ u := sq_nonneg z
  have exp := Real.sum_le_exp_of_nonneg hu 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at exp
  have poly : u*(u-3)^2 ≤ (64/25:ℝ)*Real.exp u := by
    nlinarith only [exp,hu,pow_nonneg hu 3,sq_nonneg (u-1/2),sq_nonneg (u-1),
      mul_nonneg (sq_nonneg u) (sq_nonneg (u-3))]
  have bound := mul_le_mul_of_nonneg_right poly (Real.exp_nonneg (-u))
  rw [mul_assoc (64/25:ℝ), ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at bound
  have es : Real.exp (-u/2)^2 = Real.exp (-u) := by
    rw [sq,← Real.exp_add]; congr 1; ring
  have sqbound : (|3*z-z^3| * Real.exp (-u/2))^2 ≤ (8/5:ℝ)^2 := by
    rw [mul_pow,sq_abs,es,show (3*z-z^3)^2=u*(u-3)^2 by dsimp [u]; ring]
    linarith only [bound]
  have plain : |3*z-z^3| * Real.exp (-u/2) ≤ 8/5 := by nlinarith only [sqbound]
  calc
    _ = gaussianPDFReal 0 1 0 * (|3*z-z^3| * Real.exp (-u/2)) := by
      rw [gaussianDensityD3,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_std_eq z]
      dsimp [u]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left plain (gaussianPDFReal_nonneg 0 1 0),
        gaussianPDFReal_zero_lt_two_fifths]

theorem leading_bound (a z : ℝ) :
    -a*gaussianDensityD2 z ≤ max ((density:ℝ)*a) (-(density:ℝ)*a/2) := by
  have bounds := abs_le.mp (abs_gaussianDensityD2_le z)
  rcases le_total 0 a with ha | ha
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [mul_le_mul_of_nonneg_right ((neg_le_neg phi_upper).trans bounds.1) ha]
  · apply le_trans _ (le_max_right _ _)
    have h := (gaussianDensityD2_le_half_zero z).trans (div_le_div_of_nonneg_right phi_upper (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h (neg_nonneg.mpr ha)]

end Sharp.SupportRay
