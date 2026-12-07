module

public import Sharp.SeedMoments

/-! On each half-line write y = |X| and let R be its support radius.
Integrating y²(y-t)² and y(R-y)(y-t)² prices the same fourth moment from
both sides. Only moments through degree four enter the two inequalities. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

private noncomputable def radial (μ : Measure ℝ) (k : ℕ) : ℝ := ∫ x, |x|^k ∂μ

private theorem integrate_nonnegative {μ : Measure ℝ}
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) μ) (a b c d : ℝ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ a*|x|^4 + b*|x|^3 + c*|x|^2 + d*|x|^1) :
    0 ≤ a*radial μ 4 + b*radial μ 3 + c*radial μ 2 + d*radial μ 1 := by
  have h := integral_nonneg_of_ae hn
  have i4 := (hi 4).const_mul a
  have i3 := (hi 3).const_mul b
  have i2 := (hi 2).const_mul c
  have i1 := (hi 1).const_mul d
  have i43 : Integrable (fun x : ℝ => a*|x|^4 + b*|x|^3) μ := i4.add i3
  have i432 : Integrable (fun x : ℝ => a*|x|^4 + b*|x|^3 + c*|x|^2) μ := i43.add i2
  rw [integral_add i432 i1, integral_add i43 i2,
    integral_add i4 i3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  exact h

structure FourthTangents (R m a b d : ℝ) : Prop where
  second_le : a ≤ R*m
  lower : ∀ t : ℝ, 2*t*b - t^2*a ≤ d
  upper : ∀ t : ℝ, 2*t*(R*a-b) - t^2*(R*m-a) ≤ R*b-d

private theorem radial_tangents {μ : Measure ℝ} {R : ℝ}
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => |x|^k) μ)
    (supp : ∀ᵐ x ∂μ, |x| ≤ R) :
    FourthTangents R (radial μ 1) (radial μ 2) (radial μ 3) (radial μ 4) := by
  constructor
  · have h := integrate_nonnegative hi 0 0 (-1) R (by
      filter_upwards [supp] with x hx
      nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)])
    linarith only [h]
  · intro t
    have h := integrate_nonnegative hi 1 (-2*t) (t^2) 0 (by
      filter_upwards with x
      nlinarith only [mul_nonneg (sq_nonneg |x|) (sq_nonneg (|x|-t))])
    linarith only [h]
  · intro t
    have h := integrate_nonnegative hi (-1) (R+2*t) (-2*R*t-t^2) (R*t^2) (by
      filter_upwards [supp] with x hx
      nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx))
        (sq_nonneg (|x|-t))])
    linarith only [h]

theorem abs_four (x : ℝ) : |x|^4 = x^4 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]

/-- Quantitative sign-specific support, with no restriction on mass at zero. -/
structure SignRadii (P : ProbabilityMeasure ℝ) (left right : ℚ) : Prop where
  left_nonneg : 0 ≤ left
  right_nonneg : 0 ≤ right
  negative : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), x < 0 → |x| ≤ (left:ℝ)
  positive : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), 0 < x → |x| ≤ (right:ℝ)

theorem SignRadii.global {P : ProbabilityMeasure ℝ} {L R : ℚ} (h : SignRadii P L R) :
    ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), |x| ≤ ((max L R : ℚ):ℝ) := by
  rw [Rat.cast_max]
  filter_upwards [h.negative,h.positive] with x neg pos
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · exact (neg hn).trans (le_max_left _ _)
  · rw [abs_zero]
    exact ((Rat.cast_nonneg (K := ℝ)).mpr h.left_nonneg).trans (le_max_left _ _)
  · exact (pos hp).trans (le_max_right _ _)

theorem SignRadii.tangents {P : ProbabilityMeasure ℝ} {L R : ℚ}
    (h : SignRadii P L R) (law : StandardizedLaw P) :
    FourthTangents R (halfAbsMean P) (posSecondMoment P) (posThirdMoment P) (posFourthMoment P) ∧
    FourthTangents L (halfAbsMean P) (negSecondMoment P) (negThirdMoment P) (negFourthMoment P) := by
  have hi := integrable_abs_pow_of_ae_abs_le h.global
  have pos : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ).restrict (Ioi 0), |x| ≤ (R:ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact h.positive
  have neg : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ).restrict (Iio 0), |x| ≤ (L:ℝ) := by
    rw [ae_restrict_iff' measurableSet_Iio]
    exact h.negative
  have mp : (∫ x in Ioi 0, |x| ∂(P:Measure ℝ)) = halfAbsMean P :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => abs_of_pos hx
  have mn : (∫ x in Iio 0, |x| ∂(P:Measure ℝ)) = halfAbsMean P := by
    rw [← law.integral_neg_Iio_eq_halfAbsMean]
    exact setIntegral_congr_fun measurableSet_Iio fun _ hx => abs_of_neg hx
  have p := radial_tangents (fun k => (hi k).restrict) pos
  have n := radial_tangents (fun k => (hi k).restrict) neg
  simp only [radial,pow_one,sq_abs,abs_four,mp,mn] at p n
  exact ⟨p,n⟩

end Sharp
