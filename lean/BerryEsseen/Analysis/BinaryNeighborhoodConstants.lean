module

public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Analysis.GaussianPhase
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical margins for perturbing a finite Bernoulli sum

A lower bound on the Gaussian increment over an eighth of a unit pays for
crossing a gap between two binomial atoms. Only thresholds in [-4,4] need
this estimate. The comparison in the tails uses the variance bound. -/

@[expose] public section
noncomputable section
open Set ProbabilityTheory MeasureTheory
namespace BerryEsseen

theorem binaryNeighborhood_esseen_lower : (40973/100000:ℝ) < esseenConstant := by
  rw [esseenConstant_eq_phi0]
  have hφ : (398942/1000000:ℝ) < gaussianPDFReal 0 1 0 := by
    apply lt_trans _ phi0RatLo_lt
    norm_num [phi0RatLo]
  have hnum : (3+(3162277660/1000000000:ℝ))*(398942/1000000) <
      (3+Real.sqrt 10)*gaussianPDFReal 0 1 0 :=
    calc
      _ < (3+Real.sqrt 10)*(398942/1000000) := mul_lt_mul_of_pos_right
        (by linarith only [certConstSqrt10_lower]) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hφ.le (by positivity)
  linarith only [hnum]

private theorem density_at_cutoff : (1/15000:ℝ) ≤ gaussianPDFReal 0 1 (33/8) := by
  let a : ℝ := (33/8)^2/2
  have h8 : (Real.exp a)^8 ≤ Real.exp (69*(1:ℝ)) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num [a]
  have he : Real.exp a ≤ 5700 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos a).le (by norm_num : (0:ℝ) ≤ 5700) (by decide : 8≠0)).mp
    apply h8.trans
    rw [show (69*(1:ℝ)) = ((69:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 69).trans (by norm_num)
  have hφ : (39/100:ℝ) ≤ gaussianPDFReal 0 1 0 :=
    le_trans (by norm_num [phi0RatLo] : (39/100:ℝ) ≤ (phi0RatLo:ℝ)) phi0RatLo_lt.le
  have hid : gaussianPDFReal 0 1 (33/8) = gaussianPDFReal 0 1 0 / Real.exp a := by
    unfold gaussianPDFReal
    norm_num [a,div_eq_mul_inv, ← Real.exp_neg]
  rw [hid,le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (1/15000:ℝ)*5700 := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 39/100 := by norm_num
    _ ≤ _ := hφ

private theorem density_at_two_cutoff : (1/25:ℝ) ≤ gaussianPDFReal 0 1 (17/8) := by
  let a : ℝ := (17/8)^2/2
  have h32 : (Real.exp a)^32 ≤ Real.exp (73*(1:ℝ)) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num [a]
  have he : Real.exp a ≤ 99/10 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos a).le (by norm_num : (0:ℝ) ≤ 99/10) (by decide : 32≠0)).mp
    apply h32.trans
    rw [show (73*(1:ℝ)) = ((73:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 73).trans (by norm_num)
  have hid : gaussianPDFReal 0 1 (17/8) = gaussianPDFReal 0 1 0 / Real.exp a := by
    unfold gaussianPDFReal
    norm_num [a,div_eq_mul_inv, ← Real.exp_neg]
  rw [hid,le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (1/25:ℝ)*(99/10) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ (phi0RatLo:ℝ) := by norm_num [phi0RatLo]
    _ ≤ _ := phi0RatLo_lt.le

private theorem eighth_increments {x R d : ℝ} (hx : |x| ≤ R)
    (hd : d ≤ gaussianPDFReal 0 1 (R+1/8)) :
    d/8 ≤ gaussianCDF x - gaussianCDF (x-1/8) ∧
    d/8 ≤ gaussianCDF (x+1/8) - gaussianCDF x := by
  have one (y : ℝ) (hlo : -(R+1/8) ≤ y) (hhi : y ≤ R) :
      d/8 ≤ gaussianCDF (y+1/8)-gaussianCDF y := by
    rw [gaussianCDF_sub_eq_integral]
    have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    have h := intervalIntegral.integral_mono_on (show y ≤ y+1/8 by linarith)
      (intervalIntegrable_const (c := d))
      (show IntervalIntegrable (gaussianPDFReal 0 1) volume y (y+1/8) from hc.intervalIntegrable _ _)
      (fun t ht => hd.trans (gaussianPDFReal_bounds_of_abs_le
        (abs_le.mpr ⟨by linarith only [ht.1,hlo],by linarith only [ht.2,hhi]⟩)).1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact ⟨by simpa only [sub_add_cancel] using one (x-1/8) (by linarith) (by linarith),
    one x (by linarith) hu⟩

theorem binaryNeighborhood_gaussian_increments {x : ℝ} (hx : |x| ≤ 4) :
    1/120000 ≤ gaussianCDF x - gaussianCDF (x-1/8) ∧
    1/120000 ≤ gaussianCDF (x+1/8) - gaussianCDF x := by
  convert eighth_increments hx (d:=1/15000) (by convert density_at_cutoff using 2; norm_num) using 1 <;> norm_num

theorem binaryNeighborhood_gaussian_increments_two {x : ℝ} (hx : |x| ≤ 2) :
    1/200 ≤ gaussianCDF x - gaussianCDF (x-1/8) ∧
    1/200 ≤ gaussianCDF (x+1/8) - gaussianCDF x := by
  convert eighth_increments hx (d:=1/25) (by convert density_at_two_cutoff using 2; norm_num) using 1 <;> norm_num

end BerryEsseen
