module

public import BerryEsseen.Analysis.FourierPairedLeading

/-! # A Gaussian second-moment bound for the paired Fourier coefficients

Under the half-Gaussian weight proportional to `x² exp(-x²/2)`, the
first two moments of `x²` are 3 and 15. A quadratic majorant of the
absolute value therefore reduces the cancellation integral to a single
quadratic expression in its two coefficients. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BerryEsseen

theorem pairedCancelNorm_le_quadratic {z c d : ℝ} (hd : 0 < d)
    (hq : z^2-6*z*c+15*c^2 ≤ d^2) :
    pairedCancelNorm z c ≤ Real.sqrt (Real.pi/2)*d := by
  let m (k : ℕ) := fun x : ℝ => x^k * Real.exp (-(x^2/2))
  have hm (k : ℕ) : IntegrableOn (m k) (Ioi 0) := integrableOn_pow_mul_exp_neg_sq_div_two k le_rfl
  have hcomp := integral_mono_ae (μ := volume.restrict (Ioi (0:ℝ)))
    ((integrableOn_pairedCancelIntegrand z c).const_mul (2*d))
    ((((hm 2).const_mul (z^2+d^2)).add ((hm 4).const_mul (-2*z*c))).add ((hm 6).const_mul (c^2)))
    (Filter.Eventually.of_forall (fun x => by
      change 2*d*(Real.exp (-(x^2/2))*|z*x^2-c*x^4|) ≤
        (z^2+d^2)*m 2 x+(-2*z*c)*m 4 x+c^2*m 6 x
      rw [show z*x^2-c*x^4=(z-c*x^2)*x^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg x)]
      have h := mul_nonneg (sq_nonneg (|z-c*x^2|-d)) (mul_nonneg (sq_nonneg x) (Real.exp_pos (-(x^2/2))).le)
      dsimp [m]
      nlinarith only [h, show |z-c*x^2|^2*x^2*Real.exp (-(x^2/2)) =
        (z-c*x^2)^2*x^2*Real.exp (-(x^2/2)) by rw [sq_abs]]))
  change (∫ x in Ioi (0:ℝ), 2*d*(Real.exp (-(x^2/2))*|z*x^2-c*x^4|)) ≤
    ∫ x in Ioi (0:ℝ), (z^2+d^2)*m 2 x+(-2*z*c)*m 4 x+c^2*m 6 x at hcomp
  have h2 := (hm 2).const_mul (z^2+d^2)
  have h4 := (hm 4).const_mul (-2*z*c)
  have h6 := (hm 6).const_mul (c^2)
  have split := integral_add (h2.add h4) h6
  simp only [Pi.add_apply] at split
  rw [split,integral_add h2 h4] at hcomp
  simp only [integral_const_mul] at hcomp
  dsimp only [m] at hcomp
  rw [integral_Ioi_zero_sq_mul_exp,integral_Ioi_zero_pow4_mul_exp,integral_Ioi_zero_pow6_mul_exp] at hcomp
  change 2*d*pairedCancelNorm z c ≤ _ at hcomp
  apply le_of_mul_le_mul_left (a:=2*d) _ (by positivity)
  nlinarith only [hcomp,mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (Real.pi/2))]

end BerryEsseen
