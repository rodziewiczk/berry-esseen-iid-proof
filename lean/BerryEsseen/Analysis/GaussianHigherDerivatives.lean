module

public import BerryEsseen.Analysis.GaussianDensityDerivatives
public import BerryEsseen.Analysis.TaylorRemainderBounds
public import BerryEsseen.Certificates.GaussianDerivativeCerts

/-!
# Higher Gaussian derivatives and elementary uniform bounds

The derivative chain extends through order six by ordinary product rules.
Exponential Taylor lower polynomials and exact sums of squares bound the
fourth and sixth derivatives. The fifth derivative uses the finite rational
certificate proved in `GaussianDerivativeCerts`, including its unbounded tail.
The lower fourth-derivative bound then follows from first-order Taylor's
theorem at zero; its second-derivative bound is the sixth Gaussian bound.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

def gaussianDensityD4 (x : ℝ) : ℝ :=
  (x ^ 4 - 6 * x ^ 2 + 3) * gaussianPDFReal 0 1 x

def gaussianDensityD5 (x : ℝ) : ℝ :=
  (-x ^ 5 + 10 * x ^ 3 - 15 * x) * gaussianPDFReal 0 1 x

def gaussianDensityD6 (x : ℝ) : ℝ :=
  (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) * gaussianPDFReal 0 1 x

theorem hasDerivAt_gaussianDensityD3 (x : ℝ) :
    HasDerivAt gaussianDensityD3 (gaussianDensityD4 x) x := by
  have h := (((hasDerivAt_id x).const_mul 3).sub
    ((hasDerivAt_id x).pow 3)).mul (hasDerivAt_gaussianPDFReal_std x)
  convert h using 1
  · rfl
  · dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    simp only [gaussianDensityD1, gaussianDensityD4]
    ring

theorem hasDerivAt_gaussianDensityD4 (x : ℝ) :
    HasDerivAt gaussianDensityD4 (gaussianDensityD5 x) x := by
  have h := ((((hasDerivAt_id x).pow 4).sub
    (((hasDerivAt_id x).pow 2).const_mul 6)).add_const 3).mul
      (hasDerivAt_gaussianPDFReal_std x)
  convert h using 1
  · rfl
  · dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    simp only [gaussianDensityD1, gaussianDensityD5]
    ring

theorem hasDerivAt_gaussianDensityD5 (x : ℝ) :
    HasDerivAt gaussianDensityD5 (gaussianDensityD6 x) x := by
  have h := (((((hasDerivAt_id x).pow 5).neg).add
    (((hasDerivAt_id x).pow 3).const_mul 10)).sub
      ((hasDerivAt_id x).const_mul 15)).mul (hasDerivAt_gaussianPDFReal_std x)
  convert h using 1
  · rfl
  · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
    simp only [gaussianDensityD1, gaussianDensityD6]
    ring

theorem continuous_gaussianDensityD4 : Continuous gaussianDensityD4 := by
  unfold gaussianDensityD4 gaussianPDFReal
  fun_prop

theorem continuous_gaussianDensityD5 : Continuous gaussianDensityD5 := by
  unfold gaussianDensityD5 gaussianPDFReal
  fun_prop

theorem continuous_gaussianDensityD6 : Continuous gaussianDensityD6 := by
  unfold gaussianDensityD6 gaussianPDFReal
  fun_prop

theorem gaussianDensityD4_zero : gaussianDensityD4 0 = 3 * gaussianPDFReal 0 1 0 := by
  norm_num [gaussianDensityD4]

theorem gaussianDensityD5_zero : gaussianDensityD5 0 = 0 := by
  norm_num [gaussianDensityD5]

/-- The sixth derivative is negative at zero. -/
theorem gaussianDensityD6_zero : gaussianDensityD6 0 = -15 * gaussianPDFReal 0 1 0 := by
  norm_num [gaussianDensityD6]

private theorem abs_fourthHermite_le_exp (u : ℝ) (hu : 0 ≤ u) :
    |u ^ 2 - 6 * u + 3| ≤ 3 * Real.exp (u / 2) := by
  have he2 := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity) 3
  have he3 := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he2 he3
  have hi2 : 3 * (1 + u / 2 + u ^ 2 / 8) + (u ^ 2 - 6 * u + 3) =
      (11 / 8 : ℝ) * (u - 18 / 11) ^ 2 + 51 / 22 := by ring
  have hi3 : 3 * (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 48) -
      (u ^ 2 - 6 * u + 3) = u / 16 * ((u - 5) ^ 2 + 95) := by ring
  have hp2 : 0 ≤ (11 / 8 : ℝ) * (u - 18 / 11) ^ 2 + 51 / 22 := by positivity
  have hp3 : 0 ≤ u / 16 * ((u - 5) ^ 2 + 95) := by positivity
  exact abs_le.mpr ⟨by nlinarith only [he2, hi2, hp2],
    by nlinarith only [he3, hi3, hp3]⟩

private theorem abs_sixthHermite_le_exp (u : ℝ) (hu : 0 ≤ u) :
    |u ^ 3 - 15 * u ^ 2 + 45 * u - 15| ≤ 15 * Real.exp (u / 2) := by
  have he3 := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity) 4
  have he4 := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he3 he4
  have hi3 : 15 * (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 48) +
      (u ^ 3 - 15 * u ^ 2 + 45 * u - 15) =
      21 * u / 16 * ((u - 5) ^ 2 + 15) := by ring
  have hi4 : 15 * (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 48 + u ^ 4 / 384) -
      (u ^ 3 - 15 * u ^ 2 + 45 * u - 15) =
      30 * (1 - 5 * u / 8) ^ 2 + (5 / 128 : ℝ) * u ^ 2 * (u - 44 / 5) ^ 2 +
        (341 / 160 : ℝ) * u ^ 2 := by ring
  have hp3 : 0 ≤ 21 * u / 16 * ((u - 5) ^ 2 + 15) := by positivity
  have hp4 : 0 ≤ 30 * (1 - 5 * u / 8) ^ 2 +
      (5 / 128 : ℝ) * u ^ 2 * (u - 44 / 5) ^ 2 + (341 / 160 : ℝ) * u ^ 2 := by
    positivity
  exact abs_le.mpr ⟨by nlinarith only [he3, hi3, hp3],
    by nlinarith only [he4, hi4, hp4]⟩

private theorem hermite_mul_gaussian_bound (p c x : ℝ)
    (hp : |p| ≤ c * Real.exp (x ^ 2 / 2)) :
    |p * gaussianPDFReal 0 1 x| ≤ c * gaussianPDFReal 0 1 0 := by
  have he := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg (-x ^ 2 / 2))
  have hc : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    rw [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [mul_assoc, hc, mul_one] at he
  calc
    |p * gaussianPDFReal 0 1 x| = gaussianPDFReal 0 1 0 *
        (|p| * Real.exp (-x ^ 2 / 2)) := by
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_std_eq x]
      ring
    _ ≤ gaussianPDFReal 0 1 0 * c :=
      mul_le_mul_of_nonneg_left he (gaussianPDFReal_nonneg _ _ _)
    _ = c * gaussianPDFReal 0 1 0 := mul_comm _ _

theorem abs_gaussianDensityD4_le (x : ℝ) :
    |gaussianDensityD4 x| ≤ 3 * gaussianPDFReal 0 1 0 := by
  apply hermite_mul_gaussian_bound
  simpa only [← pow_mul] using abs_fourthHermite_le_exp (x ^ 2) (sq_nonneg x)

theorem abs_gaussianDensityD6_le (x : ℝ) :
    |gaussianDensityD6 x| ≤ 15 * gaussianPDFReal 0 1 0 := by
  apply hermite_mul_gaussian_bound
  simpa only [← pow_mul] using abs_sixthHermite_le_exp (x ^ 2) (sq_nonneg x)

theorem abs_gaussianDensityD6_lt_six (x : ℝ) : |gaussianDensityD6 x| < 6 := by
  have hb := abs_gaussianDensityD6_le x
  have hc := gaussianPDFReal_zero_lt_two_fifths
  linarith

private theorem fifth_sq_le_exp (u : ℝ) (hu : 0 ≤ u) :
    u * (u ^ 2 - 10 * u + 15) ^ 2 ≤ (625 / 16 : ℝ) * Real.exp u := by
  have he := Real.sum_le_exp_of_nonneg hu 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hp := (gaussianFifthSqPoly_pos u hu).le
  unfold gaussianFifthSqPoly at hp
  nlinarith only [hp, he]

private theorem abs_fifth_mul_exp_le (x : ℝ) :
    |-x ^ 5 + 10 * x ^ 3 - 15 * x| * Real.exp (-x ^ 2 / 2) ≤ 25 / 4 := by
  have he := mul_le_mul_of_nonneg_right (fifth_sq_le_exp (x ^ 2) (sq_nonneg x))
    (Real.exp_nonneg (-(x ^ 2)))
  have hc : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-(x ^ 2)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hb : (|-x ^ 5 + 10 * x ^ 3 - 15 * x| * Real.exp (-x ^ 2 / 2)) ^ 2 ≤
      (25 / 4 : ℝ) ^ 2 := by
    rw [mul_pow, sq_abs, hs]
    calc
      (-x ^ 5 + 10 * x ^ 3 - 15 * x) ^ 2 * Real.exp (-(x ^ 2)) =
          (x ^ 2 * ((x ^ 2) ^ 2 - 10 * x ^ 2 + 15) ^ 2) * Real.exp (-(x ^ 2)) := by ring
      _ ≤ (625 / 16 : ℝ) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by
        simpa only [mul_assoc] using he
      _ = (25 / 4 : ℝ) ^ 2 := by rw [hc]; norm_num
  nlinarith only [hb]

theorem abs_gaussianDensityD5_le (x : ℝ) :
    |gaussianDensityD5 x| ≤ (25 / 4 : ℝ) * gaussianPDFReal 0 1 0 := by
  calc
    |gaussianDensityD5 x| = gaussianPDFReal 0 1 0 *
        (|-x ^ 5 + 10 * x ^ 3 - 15 * x| * Real.exp (-x ^ 2 / 2)) := by
      rw [gaussianDensityD5, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_std_eq x]
      ring
    _ ≤ gaussianPDFReal 0 1 0 * (25 / 4) :=
      mul_le_mul_of_nonneg_left (abs_fifth_mul_exp_le x) (gaussianPDFReal_nonneg _ _ _)
    _ = (25 / 4 : ℝ) * gaussianPDFReal 0 1 0 := mul_comm _ _

theorem abs_gaussianDensityD5_lt_five_halves (x : ℝ) :
    |gaussianDensityD5 x| < 5 / 2 := by
  have hb := abs_gaussianDensityD5_le x
  have hc := gaussianPDFReal_zero_lt_two_fifths
  linarith

theorem abs_gaussianDensityD5_lt_fifty_one_twentieths (x : ℝ) :
    |gaussianDensityD5 x| < 51 / 20 :=
  (abs_gaussianDensityD5_lt_five_halves x).trans (by norm_num)

/-- Quadratic Taylor control at zero, valid for both signs of x. -/
theorem abs_gaussianDensityD4_sub_zero_le (x : ℝ) :
    |gaussianDensityD4 x - 3 * gaussianPDFReal 0 1 0| ≤
      15 * gaussianPDFReal 0 1 0 * x ^ 2 / 2 := by
  by_cases hx : 0 ≤ x
  · have h := abs_first_order_remainder_le hx
      (fun t _ => hasDerivAt_gaussianDensityD4 t)
      (fun t _ => hasDerivAt_gaussianDensityD5 t)
      (fun t _ => abs_gaussianDensityD6_le t)
    simpa only [gaussianDensityD4_zero, gaussianDensityD5_zero, sub_zero, mul_zero] using h
  · have h := abs_first_order_remainder_right_le (le_of_not_ge hx)
      (fun t _ => hasDerivAt_gaussianDensityD4 t)
      (fun t _ => hasDerivAt_gaussianDensityD5 t)
      (fun t _ => abs_gaussianDensityD6_le t)
    simpa only [gaussianDensityD4_zero, gaussianDensityD5_zero, zero_sub, mul_zero,
      sub_zero, neg_sq, abs_sub_comm] using h

theorem gaussianDensityD4_lower (x : ℝ) :
    gaussianPDFReal 0 1 0 * (3 - 15 * x ^ 2 / 2) ≤ gaussianDensityD4 x := by
  have h := (abs_le.mp (abs_gaussianDensityD4_sub_zero_le x)).1
  nlinarith only [h]

end BerryEsseen
