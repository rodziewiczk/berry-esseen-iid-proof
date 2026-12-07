module

public import Sharp.GaussianChord
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Bound the effect of replacing the Bernoulli variance by the variance
of the physical marginal. For negative displacement the signed upper price
can itself be negative, so both a lower density and an upper variance matter. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory Set
namespace Sharp

def varianceSlope (n d t : ℝ) : ℝ :=
  d*gaussianPDFReal 0 1 (d/Real.sqrt (n*t))/(2*t*Real.sqrt t)

theorem gaussian_variance_loss {n d v w price : ℝ} (hn : 0 < n) (hv : 0 < v) (hw : v ≤ w)
    (hs : ∀ t ∈ Icc v w, varianceSlope n d t ≤ price) :
    Real.sqrt n*(gaussianCDF (d/Real.sqrt (n*v))-gaussianCDF (d/Real.sqrt (n*w))) ≤ price*(w-v) := by
  let f (t : ℝ) := -Real.sqrt n*gaussianCDF ((d/Real.sqrt n)/Real.sqrt t)
  have derivative (t : ℝ) (ht : 0 < t) : HasDerivAt f (varianceSlope n d t) t := by
    have hr := Real.sqrt_pos.mpr ht
    have hroot := Real.sq_sqrt ht.le
    have inner := (hasDerivAt_const t (d/Real.sqrt n)).div (Real.hasDerivAt_sqrt ht.ne') hr.ne'
    have h := ((gaussian_cdf_derivative _).comp t inner).const_mul (-Real.sqrt n)
    apply h.congr_deriv
    dsimp [varianceSlope]
    rw [Real.sqrt_mul hn.le,← div_div]
    field_simp [hr.ne',(Real.sqrt_pos.mpr hn).ne',ht.ne']
    rw [hroot]
    ring
  have hc : ContinuousOn f (Icc v w) := fun t h => (derivative t (hv.trans_le h.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc v w)) := fun t h =>
    (derivative t (hv.trans_le (interior_subset h).1)).differentiableAt.differentiableWithinAt
  have bound := (convex_Icc v w).image_sub_le_mul_sub_of_deriv_le hc hd (C := price)
    (fun t h => by rw [(derivative t (hv.trans_le (interior_subset h).1)).deriv]; exact hs t (interior_subset h))
    v (left_mem_Icc.mpr hw) w (right_mem_Icc.mpr hw) hw
  dsimp only [f] at bound
  rw [Real.sqrt_mul hn.le,Real.sqrt_mul hn.le,← div_div,← div_div]
  linarith only [bound]

theorem gaussian_density_upper (z : ℝ) : gaussianPDFReal 0 1 z ≤ 39895/100000 := by
  rw [gaussianPDFReal_std_eq]
  have h := lt_phi0RatHi.le
  norm_num [phi0RatHi] at h
  have e : Real.exp (-z^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  linarith only [mul_le_mul h e (Real.exp_pos _).le (by norm_num)]

theorem gaussian_density_lower {z S : ℝ} (hs : z^2 ≤ S) :
    39894/100000 * max 0 (1-S/2) ≤ gaussianPDFReal 0 1 z := by
  have h := phi0RatLo_lt.le
  norm_num [phi0RatLo] at h
  have small : 39894/100000 ≤ gaussianPDFReal 0 1 0 := by linarith
  have e : max 0 (1-S/2) ≤ Real.exp (-z^2/2) :=
    max_le (Real.exp_pos _).le (by linarith only [Real.add_one_le_exp (-z^2/2),hs])
  rw [gaussianPDFReal_std_eq]
  exact mul_le_mul small e (le_max_left _ _) (gaussianPDFReal_nonneg 0 1 0)

/-- A Taylor lower bound at the largest squared argument works for the
whole interval. It improves the tangent bound when a signed price is tight. -/
theorem gaussian_density_lower_taylor (m : ℕ) {z S : ℝ} (hs : z^2 ≤ S) :
    39894/100000 * max 0 (expNegAltSum (2*m) (S/2)) ≤ gaussianPDFReal 0 1 z := by
  have h := phi0RatLo_lt.le
  norm_num [phi0RatLo] at h
  have h₀ : 39894/100000 ≤ gaussianPDFReal 0 1 0 := by linarith
  have ht := expNegAltSum_two_mul_le m (show 0 ≤ S/2 by nlinarith only [hs,sq_nonneg z])
  have he : Real.exp (-(S/2)) ≤ Real.exp (-z^2/2) := Real.exp_le_exp.mpr (by linarith)
  rw [gaussianPDFReal_std_eq]
  exact mul_le_mul h₀ (max_le (Real.exp_pos _).le (ht.trans he))
    (le_max_left _ _) (gaussianPDFReal_nonneg 0 1 0)

theorem varianceSlope_upper {n d t dmax vmin : ℝ} (hm : 0 < vmin) (ht : vmin ≤ t) (hd : d ≤ dmax) :
    varianceSlope n d t ≤ (39895/100000)*max 0 dmax/(2*vmin*Real.sqrt vmin) := by
  have htp := hm.trans_le ht
  have den := mul_le_mul ht (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _) htp.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have A := mul_le_mul (hd.trans (le_max_right _ _)) (gaussian_density_upper (d/Real.sqrt (n*t)))
    (gaussianPDFReal_nonneg 0 1 _) (le_max_left _ _)
  have B := mul_le_mul A den (mul_nonneg hm.le (Real.sqrt_nonneg _))
    (show (0:ℝ) ≤ max 0 dmax*(39895/100000) by positivity)
  linarith only [B]

theorem varianceSlope_negative {n d t dmax wmax density : ℝ} (ht : 0 < t) (hw : t ≤ wmax)
    (hd : d ≤ dmax) (hn : dmax ≤ 0) (hφ : density ≤ gaussianPDFReal 0 1 (d/Real.sqrt (n*t)))
    (hφ₀ : 0 ≤ density) :
    varianceSlope n d t ≤ density*dmax/(2*wmax*Real.sqrt wmax) := by
  have hw₀ := ht.trans_le hw
  have denom := mul_le_mul hw (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) hw₀.le
  have A := (mul_le_mul_of_nonneg_right hd (gaussianPDFReal_nonneg 0 1 _)).trans
    (mul_le_mul_of_nonpos_left hφ hn)
  have neg := mul_nonpos_of_nonpos_of_nonneg hn hφ₀
  have B := mul_le_mul_of_nonneg_right A (mul_nonneg hw₀.le (Real.sqrt_nonneg wmax))
  have C := mul_le_mul_of_nonpos_left denom neg
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [B,C]

end Sharp
