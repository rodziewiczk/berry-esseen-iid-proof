module

public import BerryEsseen.Probability.BinaryEndpointExtremum
public import BerryEsseen.Analysis.GaussianTailBounds

/-! # The last positive count is uniformly below the sharp target

At the rightmost jump the binomial CDF is one. Its normalized score separates
into a rational Bernoulli factor and the function z(1−Φ(z)), where z is the
positive location of that jump. Mills' inequality controls this function
beyond 2/3, while the half-tail bound suffices up to 2/3. -/

@[expose] public section
noncomputable section
open Set ProbabilityTheory

namespace BerryEsseen

private theorem gaussian_weighted_tail_le_third {z : ℝ} (hz : 0 ≤ z) :
    z*(1-gaussianCDF z) ≤ 1/3 := by
  rcases le_or_gt z (2/3) with hs | hs
  · have hc := gaussianCDF_mono hz
    rw [gaussianCDF_zero_eq_half] at hc
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-gaussianCDF z ≤ 1/2) hz).trans (by linarith)
  · have hzpos : 0 < z := by linarith
    have htail := (le_div_iff₀ hzpos).mp (one_sub_gaussianCDF_le_mills hzpos)
    have hpow : 2/9 ≤ z^2/2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2/3) hs.le]
    have hexp : 11/9 ≤ Real.exp (z^2/2) := by linarith only [hpow,Real.add_one_le_exp (z^2/2)]
    have hinv : Real.exp (-(z^2/2)) ≤ 9/11 := by
      rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
      linarith only [hexp]
    rw [mul_comm]
    apply htail.trans
    rw [gaussianPDFReal_std_eq,neg_div]
    exact (mul_le_mul gaussianPDFReal_zero_lt_two_fifths.le hinv (Real.exp_pos _).le
      (by norm_num : (0:ℝ) ≤ 2/5)).trans (by norm_num)

/-- Uniform last-atom reserve over every n and every interior probability. -/
theorem binaryRightScore_last_lt {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    binaryRightScore p n n < 11/27 := by
  let z := bernoulliSumAtom p n n
  let v := p*(1-p)
  have hv : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hnv : 0 < (n:ℝ)*v := mul_pos (Nat.cast_pos.mpr hn) hv
  have hz : p*z = Real.sqrt ((n:ℝ)*v) := by
    change p*((n-n*p)/Real.sqrt ((n:ℝ)*v)) = _
    rw [← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr hnv).ne',← sq,Real.sq_sqrt hnv.le]
    dsimp only [v]; ring
  have hzpos : 0 < z := (mul_pos_iff_of_pos_left hp.1).mp (hz ▸ Real.sqrt_pos.mpr hnv)
  have hden := one_sub_two_mul_self_sub_pos p
  have hfactor : p/(1-2*p*(1-p)) < 11/9 := by
    rw [div_lt_iff₀ hden]
    nlinarith [sq_nonneg (44*p-31)]
  have hfactor0 : 0 ≤ p/(1-2*p*(1-p)) := div_nonneg hp.1.le hden.le
  have hscale : Real.sqrt n / rhoB p = (p/(1-2*p*(1-p)))*z := by
    rw [rhoB,div_div_eq_mul_div,← Real.sqrt_mul (Nat.cast_nonneg n)]
    change Real.sqrt ((n:ℝ)*v)/_ = _
    rw [← hz]; ring
  rw [binaryRightScore,binaryRightError,sum_bernoulliSumMass,hscale,mul_assoc]
  change p/(1-2*p*(1-p))*(z*(1-gaussianCDF z)) < _
  calc
    _ ≤ p/(1-2*p*(1-p))*(1/3) := mul_le_mul_of_nonneg_left (gaussian_weighted_tail_le_third hzpos.le) hfactor0
    _ < (11/9:ℝ)*(1/3) := mul_lt_mul_of_pos_right hfactor (by norm_num)
    _ = 11/27 := by norm_num

/-- At levels at least 11/27 the explicit critical-point test can omit the
last count for every n, including in a strict upper comparison. -/
theorem uniform_binary_strict_bound_iff_counts_below_last (n : ℕ) (hn : 0 < n)
    {T : ℝ} (hT : 11/27 ≤ T) :
    (∀ p : ℝ, ∀ hp : p ∈ Ioo (0:ℝ) 1, normalizedScore (standardizedBernoulli p hp) n < T) ↔
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ k < n, 0 < binaryRightScore p n k →
      binaryParameterSlope n k (k+1) 1 (binaryRightScore p n k) p = 0 → binaryRightScore p n k < T := by
  rw [uniform_binary_strict_bound_iff_stationary_endpoints n hn]
  constructor
  · intro h p hp k hk
    exact h p hp k hk.le
  · intro h p hp k hk hpos hs
    rcases lt_or_eq_of_le hk with hkn | rfl
    · exact h p hp k hkn hpos hs
    · exact (binaryRightScore_last_lt hn hp).trans_le hT

end BerryEsseen
