module

public import BerryEsseen.Analysis.GaussianHigherDerivatives

/-!
# The Hermite-polynomial part of the fifth-order Gaussian envelope

The positive displacement uses a quadratic majorant on `|z| ≤ 1` and the
uniform derivative bounds outside that interval. The negative displacement
uses a one-sided bound on the second Gaussian derivative. All estimates are
for the actual Gaussian density and preserve the signs of the coefficients.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

/-- On the central interval, the third density derivative has a linear bound
in the absolute threshold. This is stronger there than its uniform bound. -/
theorem abs_gaussianDensityD3_le_linear {z : ℝ} (hz : |z| ≤ 1) :
    |gaussianDensityD3 z| ≤ 3 * |z| * gaussianPDFReal 0 1 0 := by
  have hsq : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
  have hq : 0 ≤ 3 - z ^ 2 := by linarith
  have hd := (gaussianPDFReal_bounds_of_abs_le (le_refl |z|)).2
  calc
    |gaussianDensityD3 z| = (|z| * (3 - z ^ 2)) * gaussianPDFReal 0 1 z := by
      rw [gaussianDensityD3, show 3 * z - z ^ 3 = z * (3 - z ^ 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hq,
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    _ ≤ (3 * |z|) * gaussianPDFReal 0 1 0 := by
      apply mul_le_mul _ hd (gaussianPDFReal_nonneg _ _ _) (by positivity)
      nlinarith [mul_nonneg (abs_nonneg z) (sq_nonneg z)]

private theorem twice_sub_one_le_exp_half (u : ℝ) :
    2 * (u - 1) ≤ Real.exp (u / 2) := by
  have hfour : (4 : ℝ) ≤ Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he := Real.add_one_le_exp ((u - 3) / 2)
  calc
    2 * (u - 1) ≤ 4 * Real.exp ((u - 3) / 2) := by linarith
    _ ≤ Real.exp (3 / 2) * Real.exp ((u - 3) / 2) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = Real.exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- A one-sided second-derivative estimate. The exponential tangent bound
proves it directly, without locating the derivative's maximizer. -/
theorem gaussianDensityD2_le_half_zero (z : ℝ) :
    gaussianDensityD2 z ≤ gaussianPDFReal 0 1 0 / 2 := by
  have he := mul_le_mul_of_nonneg_right (twice_sub_one_le_exp_half (z ^ 2))
    (Real.exp_nonneg (-z ^ 2 / 2))
  have hc : Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    rw [show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [hc] at he
  have hb : (z ^ 2 - 1) * Real.exp (-z ^ 2 / 2) ≤ 1 / 2 := by linarith
  calc
    gaussianDensityD2 z = gaussianPDFReal 0 1 0 *
        ((z ^ 2 - 1) * Real.exp (-z ^ 2 / 2)) := by
      rw [gaussianDensityD2, gaussianPDFReal_std_eq z]
      ring
    _ ≤ gaussianPDFReal 0 1 0 * (1 / 2) :=
      mul_le_mul_of_nonneg_left hb (gaussianPDFReal_nonneg _ _ _)
    _ = gaussianPDFReal 0 1 0 / 2 := by ring

/-- Completing the square controls the central quadratic. Positivity of
the coefficient is the only division hypothesis. -/
theorem hermite_quadratic_le {W : ℝ} (hW : 0 < W) (B r : ℝ) :
    -W * r ^ 2 + 3 * B * r ≤ 9 * B ^ 2 / (4 * W) := by
  apply (le_div_iff₀ (show 0 < 4 * W by positivity)).mpr
  nlinarith [sq_nonneg (2 * W * r - 3 * B)]

/-- The positive-displacement Hermite expression on the central interval.
The lower fourth-derivative estimate is used because its coefficient is `-D`.
Completing the square then eliminates the threshold. -/
theorem gaussian_hermite_positive_inner_le {A B D z : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hW : 0 < A - 15 * D / 2) (hz : |z| ≤ 1) :
    A * (1 - z ^ 2) * gaussianPDFReal 0 1 z + B * gaussianDensityD3 z -
      D * gaussianDensityD4 z ≤
      gaussianPDFReal 0 1 0 * (A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2))) := by
  have hsq : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
  have hphi := gaussianPDFReal_nonneg (0 : ℝ) 1 0
  have hd := (gaussianPDFReal_bounds_of_abs_le (le_refl |z|)).2
  have hfirst := mul_le_mul_of_nonneg_left hd
    (mul_nonneg hA (show 0 ≤ 1 - z ^ 2 by linarith))
  have hsecond := mul_le_mul_of_nonneg_left
    ((le_abs_self (gaussianDensityD3 z)).trans (abs_gaussianDensityD3_le_linear hz)) hB
  have hthird := mul_le_mul_of_nonneg_left (gaussianDensityD4_lower z) hD
  have hquad := hermite_quadratic_le hW B |z|
  rw [sq_abs] at hquad
  calc
    _ ≤ gaussianPDFReal 0 1 0 *
        (A - 3 * D - (A - 15 * D / 2) * z ^ 2 + 3 * B * |z|) := by
      nlinarith only [hfirst, hsecond, hthird]
    _ ≤ gaussianPDFReal 0 1 0 *
        (A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2))) := by
      apply mul_le_mul_of_nonneg_left _ hphi
      linarith only [hquad]

private theorem gaussianDensityD3_le_two_zero (z : ℝ) :
    gaussianDensityD3 z ≤ 2 * gaussianPDFReal 0 1 0 := by
  have h := (le_abs_self (gaussianDensityD3 z)).trans (abs_gaussianDensityD3_le z)
  nlinarith only [h, gaussianPDFReal_nonneg (0 : ℝ) 1 0]

/-- The positive-displacement main term in manuscript
`j:local:support:envelope(iii)`. The target dominates both the central quadratic
maximum and the outside-interval estimate, with all coefficient signs explicit. -/
theorem gaussian_hermite_positive_le {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hW : 0 < A - 15 * D / 2)
    (hT : A / 2 + 2 * B + 3 * D ≤
      A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2))) (z : ℝ) :
    A * (1 - z ^ 2) * gaussianPDFReal 0 1 z + B * gaussianDensityD3 z -
      D * gaussianDensityD4 z ≤
      gaussianPDFReal 0 1 0 * (A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2))) := by
  by_cases hz : |z| ≤ 1
  · exact gaussian_hermite_positive_inner_le hA hB hD hW hz
  have hsq : 1 ≤ z ^ 2 := by
    have habs : 1 < |z| := lt_of_not_ge hz
    nlinarith [sq_abs z, abs_nonneg z]
  have hphi := gaussianPDFReal_nonneg (0 : ℝ) 1 0
  have hfirst : A * (1 - z ^ 2) * gaussianPDFReal 0 1 z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hA (by linarith))
      (gaussianPDFReal_nonneg _ _ _)
  have hsecond := mul_le_mul_of_nonneg_left (gaussianDensityD3_le_two_zero z) hB
  have hthird := mul_le_mul_of_nonneg_left
    ((neg_le_abs (gaussianDensityD4 z)).trans (abs_gaussianDensityD4_le z)) hD
  calc
    _ ≤ gaussianPDFReal 0 1 0 * (2 * B + 3 * D) := by
      nlinarith only [hfirst, hsecond, hthird]
    _ ≤ gaussianPDFReal 0 1 0 *
        (A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2))) := by
      apply mul_le_mul_of_nonneg_left _ hphi
      linarith only [hA, hT]

/-- The negative-displacement main term has a uniform upper bound by
`phi0*(A/2+2B+3D)`. Any `T` above that expression is admissible; its particular
quadratic formula and positivity of `W` are unnecessary for this sign branch. -/
theorem gaussian_hermite_negative_le {A B D T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hT : A / 2 + 2 * B + 3 * D ≤ T) (z : ℝ) :
    A * (z ^ 2 - 1) * gaussianPDFReal 0 1 z + B * gaussianDensityD3 z +
      D * gaussianDensityD4 z ≤ gaussianPDFReal 0 1 0 * T := by
  have hphi := gaussianPDFReal_nonneg (0 : ℝ) 1 0
  have hfirst := mul_le_mul_of_nonneg_left (gaussianDensityD2_le_half_zero z) hA
  unfold gaussianDensityD2 at hfirst
  have hsecond := mul_le_mul_of_nonneg_left (gaussianDensityD3_le_two_zero z) hB
  have hthird := mul_le_mul_of_nonneg_left
    ((le_abs_self (gaussianDensityD4 z)).trans (abs_gaussianDensityD4_le z)) hD
  calc
    _ ≤ gaussianPDFReal 0 1 0 * (A / 2 + 2 * B + 3 * D) := by
      nlinarith only [hfirst, hsecond, hthird]
    _ ≤ gaussianPDFReal 0 1 0 * T := mul_le_mul_of_nonneg_left hT hphi

end BerryEsseen
