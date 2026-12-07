module

public import Sharp.GaussianRayEnvelope

/-! Fourth-order Gaussian contact on a known interval of raw thresholds.
The leading coefficient has a positive lower bound near the origin. Its
sign matters on the negative cubic branch of a support ray. -/

@[expose] public section
open BerryEsseen ProbabilityTheory
namespace Sharp.SupportRay

def hermiteFloor (Z : ℚ) : ℚ :=
  if Z < 1 then (1-Z^2)*(3988/10000)*(1-Z^2/2) else -density/2

def thirdCap (Z : ℚ) : ℚ := min (16/25) (3*density*Z)

private theorem phi_floor : (3988/10000:ℝ) ≤ gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,inv_eq_one_div]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have bound : Real.sqrt (2*Real.pi) ≤ 2507/1000 := by nlinarith only [sq,Real.pi_lt_d6]
  linarith only [bound]

theorem Envelope.threshold_normalized {e : Envelope} (valid : e.valid) {H : ℝ} {M : ℚ}
    (h : |H| ≤ (M:ℝ)) : |H/Real.sqrt e.previous| ≤ ((M/e.root:ℚ):ℝ) := by
  obtain ⟨m,r,lower,_⟩ := e.parameters valid
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr m),Rat.cast_div]
  exact div_le_div₀ ((abs_nonneg H).trans h) h r lower

theorem hermite_interval {z : ℝ} {Z : ℚ} (hz : |z| ≤ (Z:ℝ)) :
    (hermiteFloor Z:ℝ) ≤ -gaussianDensityD2 z ∧ -gaussianDensityD2 z ≤ (density:ℝ) ∧
      |gaussianDensityD3 z| ≤ (thirdCap Z:ℝ) := by
  have Z0 := (abs_nonneg z).trans hz
  have sq : z^2 ≤ (Z:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hi := (abs_le.mp (abs_gaussianDensityD2_le z)).1
  have up : -gaussianDensityD2 z ≤ (density:ℝ) := by linarith only [hi,phi_upper]
  refine ⟨?_,up,?_⟩
  · unfold hermiteFloor
    split
    · rename_i small
      have s : (Z:ℝ) < 1 := by exact_mod_cast small
      have one : 0 ≤ 1-(Z:ℝ)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr s.le) (show 0 ≤ 1+(Z:ℝ) by linarith only [Z0])]
      have e : 1-(Z:ℝ)^2/2 ≤ Real.exp (-z^2/2) := by linarith only [sq,Real.add_one_le_exp (-z^2/2)]
      have phi := mul_le_mul phi_floor e (by linarith only [one]) (gaussianPDFReal_nonneg 0 1 0)
      rw [← gaussianPDFReal_std_eq] at phi
      have prod := mul_le_mul (sub_le_sub_left sq 1) phi
        (mul_nonneg (by norm_num) (by linarith only [one])) (by linarith only [one,sq])
      unfold gaussianDensityD2; push_cast
      linarith only [prod]
    · push_cast
      linarith only [gaussianDensityD2_le_half_zero z,phi_upper]
  · unfold thirdCap; rw [Rat.cast_min]
    apply le_min (by simpa only [Rat.cast_div,Rat.cast_ofNat] using third_derivative z)
    push_cast
    by_cases small : (Z:ℝ) ≤ 1
    · have h := abs_gaussianDensityD3_le_linear (hz.trans small)
      have prod := mul_le_mul hz phi_upper (gaussianPDFReal_nonneg 0 1 0) Z0
      linarith only [h,prod]
    · have h := third_derivative z
      norm_num [density] at *
      linarith

end Sharp.SupportRay
