module

public import BerryEsseen.Probability.AcquisitionSignedGap
public import BerryEsseen.Certificates.Floor42MomentChecker
public import BerryEsseen.Analysis.PolynomialMomentFeasibility

/-! # Pricing the signwise fourth moments at the floor-42 entry

The support bounds each one-sided fourth moment from above. The corresponding
second and third moments bound it from below by Cauchy–Schwarz. These two
prices also enclose their signed difference and hence the coefficient K₁. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BerryEsseen
namespace Floor42Moment

private theorem side_fourth_lower {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {s : Set ℝ} (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) (t : ℝ) :
    2*t*(∫ x in s, |x|^3 ∂(P:Measure ℝ))-t^2*(∫ x in s, x^2 ∂(P:Measure ℝ)) ≤
      ∫ x in s, x^4 ∂(P:Measure ℝ) := by
  have hh : (fun x : ℝ => x^2*(|x|-t)^2) =
      (fun x : ℝ => x^4-2*t*|x|^3+t^2*x^2) := by
    funext x
    rw [show |x|^3 = |x|^2*|x| by ring,sq_abs]
    nlinarith only [sq_abs x,show x^2*|x|^2=x^4 by rw [sq_abs]; ring]
  have h := integral_nonneg (μ := (P:Measure ℝ).restrict s)
    (fun x : ℝ => mul_nonneg (sq_nonneg x) (sq_nonneg (|x|-t)))
  have h₁ : Integrable (fun x : ℝ => x^4 - 2*t*|x|^3) ((P:Measure ℝ).restrict s) :=
    h4.restrict.sub (hP.integrable_abs_cube.restrict.const_mul (2*t))
  rw [hh,integral_add h₁ (hP.integrable_sq.restrict.const_mul (t^2)),
    integral_sub h4.restrict (hP.integrable_abs_cube.restrict.const_mul (2*t)),
    integral_const_mul,integral_const_mul] at h
  linarith only [h]

theorem signedFourth_eq_difference {P : ProbabilityMeasure ℝ}
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) :
    signedFourthMoment P = posFourthMoment P-negFourthMoment P := by
  have hf := integrable_mul_abs_cube_of_fourth h4
  rw [signedFourthMoment,←integral_add_compl measurableSet_Ioi hf]
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)]
  have hp : EqOn (fun x : ℝ => x*|x|^3) (fun x => x^4) (Ioi 0) := by
    intro x hx
    dsimp
    rw [abs_of_pos hx]
    ring
  have hm : EqOn (fun x : ℝ => x*|x|^3) (fun x => -(x^4)) (Iio 0) := by
    intro x hx
    dsimp
    rw [abs_of_neg hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hp,setIntegral_congr_fun measurableSet_Iio hm,integral_neg]
  rfl


private theorem boundedSide {a b c ah bl : ℝ} (hA : 0 < ah)
    (ha : a ≤ ah) (hb : 0 ≤ b) (hb' : bl ≤ b)
    (hsq : ∀ t : ℝ, 2*t*b-t^2*a ≤ c) : (max 0 bl)^2/ah ≤ c := by
  set t := max 0 bl/ah with ht
  have ht0 : 0 ≤ t := div_nonneg (le_max_left _ _) hA.le
  have H := hsq t
  have hu := mul_le_mul_of_nonneg_left (max_le hb hb') (mul_nonneg (by norm_num : (0:ℝ)≤2) ht0)
  have hA' := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  have hid : (max 0 bl)^2/ah = 2*t*max 0 bl - t^2*ah := by rw [ht]; field_simp; ring
  linarith only [hu,hA',H,hid]

/-- Lower and upper endpoints for the positive and negative fourth moments,
computed from the same signed box. -/
theorem side_fourth_bounds {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hR : 0 ≤ R) (hS : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ R)
    {l u b B g G : ℚ}
    (hr : thirdAbsoluteMoment P ∈ Icc (l:ℝ) u)
    (hb : signedSecondMoment P ∈ Icc (b:ℝ) B)
    (hg : thirdSignedMoment P ∈ Icc (g:ℝ) G)
    (hab : -1 < B) (hb1 : b < 1) :
    (sidePrice ((1+B)/2) ((l+g)/2):ℝ) ≤ posFourthMoment P ∧
    posFourthMoment P ≤ R*((u:ℝ)+G)/2 ∧
    (sidePrice ((1-b)/2) ((l-G)/2):ℝ) ≤ negFourthMoment P ∧
    negFourthMoment P ≤ R*((u:ℝ)-g)/2 := by
  have h4 := integrable_fourth_of_ae_abs_le hS
  have hp := (hP.pos_hankel_bounds (hS.mono fun x hx _ => (le_abs_self x).trans hx)).2.1.2.2.2.1
  have hm := (hP.neg_hankel_bounds (hS.mono fun x hx _ => (neg_le_abs x).trans hx)).2.1.2.2.2.1
  have hL : (-1:ℝ) < B := by exact_mod_cast hab
  have hU : (b:ℝ) < 1 := by exact_mod_cast hb1
  unfold sidePrice
  push_cast
  refine ⟨boundedSide (a:=posSecondMoment P) (b:=posThirdMoment P) (by linarith) (by rw [posSecondMoment_eq hP]; linarith only [hb.2])
    hP.pos_and_neg_thirdMoment_pos.1.le (by rw [posThirdMoment_eq hP]; linarith only [hr.1,hg.1])
    (side_fourth_lower (s:=Ioi 0) hP h4), ?_,
    boundedSide (a:=negSecondMoment P) (b:=negThirdMoment P) (by linarith) (by rw [negSecondMoment_eq hP]; linarith only [hb.1])
    hP.pos_and_neg_thirdMoment_pos.2.le (by rw [negThirdMoment_eq hP]; linarith only [hr.1,hg.2])
    (side_fourth_lower (s:=Iio 0) hP h4), ?_⟩
  · rw [posThirdMoment_eq hP] at hp
    linarith only [hp,mul_le_mul_of_nonneg_left (add_le_add hr.2 hg.2) hR]
  · rw [negThirdMoment_eq hP] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left (sub_le_sub hr.2 hg.1) hR]

end Floor42Moment
end BerryEsseen
