module

public import Sharp.NormalComparison
public import Mathlib.Analysis.Convex.Deriv

/-! The Gaussian gain in fixed_jump.py is a chord corrected by a curvature
bound. The correction vanishes at both endpoints. These lemmas apply to
every polynomial family and every fixed reference count. -/

@[expose] public section
open MeasureTheory ProbabilityTheory BerryEsseen
namespace Sharp

theorem gaussian_cdf_derivative (x : ℝ) :
    HasDerivAt gaussianCDF (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable :
      IntervalIntegrable (gaussianPDFReal 0 1) volume 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have e : (fun t : ℝ => (∫ y in (0:ℝ)..t, gaussianPDFReal 0 1 y) + gaussianCDF 0) = gaussianCDF := by
    funext t; rw [← gaussianCDF_sub_eq_integral]; ring
  rw [← e]
  exact h.add_const _

private theorem density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul (gaussianPDFReal 0 1 0)
  convert h using 1
  · funext t; exact gaussianPDFReal_std_eq t
  · rw [gaussianPDFReal_std_eq]; dsimp; ring

/-- Reference gain after subtracting the finite-binomial CDF and adding the
Bernoulli moment allowance, both constant with respect to the phase. -/
noncomputable def referenceGain (offset scale mass constant phase : ℝ) : ℝ :=
  (constant + gaussianCDF ((offset+phase)/scale))/mass

/-- The two curvature bounds used by the exporter. The global maximum of
|x| exp(-x²/2) is exp(-1/2), by 2|x| ≤ 1+x² and 1+y ≤ exp y. -/
theorem gaussian_curvature_cap (x : ℝ) {upper : ℝ} (hu : -x ≤ upper) (hu₀ : 0 ≤ upper) :
    -x*gaussianPDFReal 0 1 x ≤ min (243/1000) ((39895/100000)*upper) := by
  have phi := lt_phi0RatHi.le
  norm_num [phi0RatHi] at phi
  have hφ : gaussianPDFReal 0 1 0 ≤ 39895/100000 := by linarith
  have exp₁ : Real.exp (-(1/2:ℝ)) ≤ 233/384 := by
    have h := le_expNegAltSum_two_mul_add_one 2 (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num [expNegAltSum,Finset.sum_range_succ,Nat.factorial] at h
    exact h
  have hloc : gaussianPDFReal 0 1 x ≤ 39895/100000 := by
    rw [gaussianPDFReal_std_eq]
    have he : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
    simpa using (mul_le_mul hφ he (Real.exp_pos _).le (by norm_num))
  apply le_min
  · have hlin : -x ≤ Real.exp ((x^2-1)/2) := by
      nlinarith only [sq_nonneg (x+1),Real.add_one_le_exp ((x^2-1)/2)]
    have hm := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-x^2/2)).le
    rw [← Real.exp_add,show (x^2-1)/2 + -x^2/2 = -(1/2:ℝ) by ring] at hm
    have scaled := mul_le_mul_of_nonneg_left (hm.trans exp₁) (gaussianPDFReal_nonneg 0 1 0)
    rw [gaussianPDFReal_std_eq]
    linarith only [hφ,scaled]
  · linarith only [mul_le_mul hu hloc (gaussianPDFReal_nonneg 0 1 x) hu₀]

/-- Two endpoint lower bounds control the entire phase interval. The units of
the curvature are those of the normalized gain, before rescaling by c. -/
theorem gaussian_gain_chord {a b d scale mass constant curvature left right u : ℝ}
    (hab : a < b) (hu : u ∈ Set.Icc a b)
    (ha : left ≤ referenceGain d scale mass constant a)
    (hb : right ≤ referenceGain d scale mass constant b)
    (hcurv : ∀ x ∈ Set.Icc a b, -((d+x)/scale)*gaussianPDFReal 0 1 ((d+x)/scale) /
        (scale^2*mass) ≤ curvature) :
    left + (right-left)/(b-a)*(u-a) + curvature*(u-a)*(u-b)/2 ≤
      referenceGain d scale mass constant u := by
  let f (x : ℝ) := referenceGain d scale mass constant x - curvature*x^2/2
  let slope (x : ℝ) := gaussianPDFReal 0 1 ((d+x)/scale)/scale/mass - curvature*x
  have inner (x : ℝ) : HasDerivAt (fun y : ℝ => (d+y)/scale) (1/scale) x :=
    ((hasDerivAt_id x).const_add d).div_const _
  have diff (x : ℝ) : HasDerivAt f (slope x) x := by
    have h := ((((gaussian_cdf_derivative _).comp x (inner x)).const_add constant).div_const mass).sub
      (((((hasDerivAt_id x).pow 2).const_mul curvature)).div_const 2)
    apply h.congr_deriv
    dsimp [slope]
    ring
  have diff' (x : ℝ) : HasDerivAt slope
      (-((d+x)/scale)*gaussianPDFReal 0 1 ((d+x)/scale)/(scale^2*mass)-curvature) x := by
    have h := ((((density_deriv _).comp x (inner x)).div_const scale).div_const mass).sub
      ((hasDerivAt_id x).const_mul curvature)
    apply h.congr_deriv
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have eqSlope : deriv f = slope := funext (fun x => (diff x).deriv)
  have conc : ConcaveOn ℝ (Set.Icc a b) f := concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun x _ => (diff x).differentiableAt.differentiableWithinAt)
    (by rw [eqSlope]; exact fun x _ => (diff' x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      change deriv (deriv f) x ≤ 0
      rw [eqSlope, (diff' x).deriv]
      exact sub_nonpos.mpr (hcurv x hx))
  let t := (u-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hab).le
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hu.2])
  have lin : t*(b-a) = u-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have eq : (1-t)*a+t*b = u := by linarith only [lin]
  have chord := conc.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (sub_nonneg.mpr ht') ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul, eq, f] at chord
  have exactChord : left+(right-left)/(b-a)*(u-a)+curvature*(u-a)*(u-b)/2 =
      (1-t)*(left-curvature*a^2/2)+t*(right-curvature*b^2/2)+curvature*u^2/2 := by
    dsimp only [t]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  rw [exactChord]
  linarith only [chord, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hb ht]

/-- In the coordinate y=-u/c the exported gain is quadratic. Its value
is exactly the curvature-corrected chord through its endpoint values. -/
theorem quadratic_gain_identity (g₀ g₁ g₂ : ℝ) {a b c u : ℝ} (hab : a < b) (hc : 0 < c) :
    let g (t : ℝ) := g₀+(-t/c)*(g₁+(-t/c)*g₂)
    g u = g a+(g b-g a)/(b-a)*(u-a)+(2*g₂/c^2)*(u-a)*(u-b)/2 := by
  intro g
  dsimp only [g]; field_simp [hc.ne',sub_ne_zero.mpr hab.ne']; ring

end Sharp
