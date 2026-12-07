module

public import BerryEsseen.Analysis.QuarticIntegration

/-!
# Expectation and moment loss of the quartic majorant

The exact expectation identity retains the signed third moment. The subsequent
bound is manuscript equation `dc:tail-loss`, with its second-, third- and
fourth-moment assumptions explicit. This file does not assert that the moments
of an iid conditional sum satisfy those assumptions.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

private theorem integral_shift_centered
    (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (u : ℝ) :
    (∫ ω, X ω - u ∂μ) = -u := by
  have h1 : Integrable X μ := by
    simpa only [pow_one] using integrable_pow_of_abs_fourth hXm hX4 1 (by norm_num)
  rw [integral_sub h1 (integrable_const u), hcentered]
  simp

private theorem integral_shift_sq_centered
    (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (u : ℝ) :
    (∫ ω, (X ω - u) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + u ^ 2 := by
  have h1 : Integrable X μ := by
    simpa only [pow_one] using integrable_pow_of_abs_fourth hXm hX4 1 (by norm_num)
  have h2 := integrable_pow_of_abs_fourth hXm hX4 2 (by norm_num)
  have h21 : Integrable (fun ω => X ω ^ 2 - (2 * u) * X ω) μ :=
    h2.sub (h1.const_mul (2 * u))
  have he : (fun ω => (X ω - u) ^ 2) =
      (fun ω => X ω ^ 2 - (2 * u) * X ω + u ^ 2) := by
    funext ω
    ring
  rw [he, integral_add h21 (integrable_const (u ^ 2)),
    integral_sub h2 (h1.const_mul (2 * u)), integral_const_mul, hcentered]
  simp

private theorem integral_shift_fourth_centered
    (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (u : ℝ) :
    (∫ ω, (X ω - u) ^ 4 ∂μ) =
      (∫ ω, X ω ^ 4 ∂μ) - 4 * u * (∫ ω, X ω ^ 3 ∂μ) +
        6 * u ^ 2 * (∫ ω, X ω ^ 2 ∂μ) + u ^ 4 := by
  have h1 : Integrable X μ := by
    simpa only [pow_one] using integrable_pow_of_abs_fourth hXm hX4 1 (by norm_num)
  have h2 := integrable_pow_of_abs_fourth hXm hX4 2 (by norm_num)
  have h3 := integrable_pow_of_abs_fourth hXm hX4 3 (by norm_num)
  have h4 := integrable_pow_of_abs_fourth hXm hX4 4 (by norm_num)
  have h43 : Integrable (fun ω => X ω ^ 4 - (4 * u) * X ω ^ 3) μ :=
    h4.sub (h3.const_mul (4 * u))
  have h432 : Integrable (fun ω => X ω ^ 4 - (4 * u) * X ω ^ 3 +
      (6 * u ^ 2) * X ω ^ 2) μ := h43.add (h2.const_mul (6 * u ^ 2))
  have h4321 : Integrable (fun ω => X ω ^ 4 - (4 * u) * X ω ^ 3 +
      (6 * u ^ 2) * X ω ^ 2 - (4 * u ^ 3) * X ω) μ :=
    h432.sub (h1.const_mul (4 * u ^ 3))
  have he : (fun ω => (X ω - u) ^ 4) =
      (fun ω => X ω ^ 4 - (4 * u) * X ω ^ 3 +
        (6 * u ^ 2) * X ω ^ 2 - (4 * u ^ 3) * X ω + u ^ 4) := by
    funext ω
    ring
  rw [he,
    integral_add h4321 (integrable_const (u ^ 4)),
    integral_sub h432 (h1.const_mul (4 * u ^ 3)),
    integral_add h43 (h2.const_mul (6 * u ^ 2)),
    integral_sub h4 (h3.const_mul (4 * u))]
  simp only [integral_const_mul, hcentered, mul_zero, sub_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact quartic expectation for a centered random variable. No sign
restriction on the scale or repair is required for this algebraic identity. -/
theorem integral_matchedSlopeMajorant_eq
    (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (a c R₀ u : ℝ) :
    (∫ ω, matchedSlopeMajorant a c R₀ (X ω - u) ∂μ) =
      a * u + a ^ 2 * (matchedSlopeEta a c R₀ - 1 / 2) *
        ((∫ ω, X ω ^ 2 ∂μ) + u ^ 2) +
      a ^ 4 / 2 * ((∫ ω, X ω ^ 4 ∂μ) - 4 * u * (∫ ω, X ω ^ 3 ∂μ) +
        6 * u ^ 2 * (∫ ω, X ω ^ 2 ∂μ) + u ^ 4) := by
  have hs1 : Integrable (fun ω => X ω - u) μ := by
    simpa only [pow_one] using integrable_shift_pow hXm hX4 u 1 (by norm_num)
  have hs2 := integrable_shift_pow hXm hX4 u 2 (by norm_num)
  have hs4 := integrable_shift_pow hXm hX4 u 4 (by norm_num)
  have hs12 : Integrable (fun ω => (-a) * (X ω - u) +
      (a ^ 2 * (matchedSlopeEta a c R₀ - 1 / 2)) * (X ω - u) ^ 2) μ :=
    (hs1.const_mul (-a)).add (hs2.const_mul (a ^ 2 * (matchedSlopeEta a c R₀ - 1 / 2)))
  have he : (fun ω => matchedSlopeMajorant a c R₀ (X ω - u)) =
      (fun ω => (-a) * (X ω - u) +
        (a ^ 2 * (matchedSlopeEta a c R₀ - 1 / 2)) * (X ω - u) ^ 2 +
        (a ^ 4 / 2) * (X ω - u) ^ 4) := by
    funext ω
    unfold matchedSlopeMajorant tailQuartic
    ring
  rw [he, integral_add hs12 (hs4.const_mul (a ^ 4 / 2)),
    integral_add (hs1.const_mul (-a))
      (hs2.const_mul (a ^ 2 * (matchedSlopeEta a c R₀ - 1 / 2)))]
  simp only [integral_const_mul]
  rw [integral_shift_centered hXm hX4 hcentered,
    integral_shift_sq_centered hXm hX4 hcentered,
    integral_shift_fourth_centered hXm hX4 hcentered]
  ring

/-- The explicit loss in manuscript equation `dc:tail-loss`. The third-moment
envelope uses `|u|`, and the mixed second-moment term uses `u² = |u|²`. -/
def quarticTailLoss (a c R₀ A t u : ℝ) : ℝ :=
  a ^ 2 * (1 / 2 - matchedSlopeEta a c R₀) * (t + |u| ^ 2) -
    a ^ 4 / 2 * (A ^ 2 * t + 3 * t ^ 2 + 4 * A * |u| * t +
      6 * u ^ 2 * t + |u| ^ 4)

/-- The tail loss follows from explicit moment bounds and exact cancellation
of the linear term. The moment bounds are hypotheses, not consequences claimed
here of independence or a support bound. -/
theorem matchedSlopeMajorant_tail_loss
    (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0)
    (a c R₀ A t u f : ℝ) (hA : 0 ≤ A)
    (hsecond : (∫ ω, X ω ^ 2 ∂μ) = t)
    (hthird : |∫ ω, X ω ^ 3 ∂μ| ≤ A * t)
    (hfourth : (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * t + 3 * t ^ 2)
    (hf : a * u ≤ f) :
    quarticTailLoss a c R₀ A t u ≤
      f - ∫ ω, matchedSlopeMajorant a c R₀ (X ω - u) ∂μ := by
  have ht : 0 ≤ t := by
    rw [← hsecond]
    exact integral_nonneg (fun ω => sq_nonneg (X ω))
  have hAt : 0 ≤ A * t := mul_nonneg hA ht
  have hthird_shift : -(4 * u * (∫ ω, X ω ^ 3 ∂μ)) ≤ 4 * A * |u| * t := by
    calc
      -(4 * u * (∫ ω, X ω ^ 3 ∂μ)) = 4 * (-(u * (∫ ω, X ω ^ 3 ∂μ))) := by ring
      _ ≤ 4 * |u * (∫ ω, X ω ^ 3 ∂μ)| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ = 4 * |u| * |∫ ω, X ω ^ 3 ∂μ| := by rw [abs_mul]; ring
      _ ≤ 4 * |u| * (A * t) :=
        mul_le_mul (le_refl _) hthird (abs_nonneg _) (by positivity)
      _ = 4 * A * |u| * t := by ring
  have habs4 : |u| ^ 4 = u ^ 4 := by
    calc
      |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [sq_abs]
      _ = u ^ 4 := by ring
  have hbound :
      (∫ ω, X ω ^ 4 ∂μ) - 4 * u * (∫ ω, X ω ^ 3 ∂μ) +
          6 * u ^ 2 * (∫ ω, X ω ^ 2 ∂μ) + u ^ 4 ≤
        A ^ 2 * t + 3 * t ^ 2 + 4 * A * |u| * t + 6 * u ^ 2 * t + |u| ^ 4 := by
    rw [hsecond, habs4]
    linarith only [hfourth, hthird_shift]
  have hpaid := mul_le_mul_of_nonneg_left hbound (show 0 ≤ a ^ 4 / 2 by positivity)
  rw [hsecond] at hpaid
  rw [integral_matchedSlopeMajorant_eq hXm hX4 hcentered, hsecond]
  unfold quarticTailLoss
  rw [sq_abs]
  nlinarith only [hf, hpaid]

end BerryEsseen
