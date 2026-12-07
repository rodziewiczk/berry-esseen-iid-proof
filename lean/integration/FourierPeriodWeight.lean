module

public import BerryEsseen.Analysis.FourierPeriodBounds

/-! On each positive period pair equal distances to the left and right of
its center. The resulting inverse-cube weight costs only the zeroth and
second moments on one period. -/

@[expose] public section
noncomputable section
open BerryEsseen
namespace Sharp.HighFrequency

private theorem chord {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1/4) :
    (1+3*z)/(1-z)^3 ≤ 1+340/27*z := by
  have pos : 0 < 1-z := by linarith
  apply (div_le_iff₀ (pow_pos pos 3)).mpr
  have slack := mul_nonneg (mul_nonneg hz (show 0 ≤ 1-4*z by linarith))
    (show 0 ≤ 178-227*z+85*z^2 by linarith only [small,sq_nonneg z])
  linarith only [show (1+340/27*z)*(1-z)^3-(1+3*z) =
    z*(1-4*z)*(178-227*z+85*z^2)/27 by ring,slack]

theorem paired_weight {k x : ℝ} (hk : 1 ≤ k) (hx : |x| ≤ 1/2) :
    (1/(k-x)^3+1/(k+x)^3)/2 ≤ 1/k^3+(340/27)*x^2/k^5 := by
  let z := x^2/k^2
  have k₀ : 0 < k := by linarith
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  have xm : 0 < k-x := by linarith
  have xp : 0 < k+x := by linarith
  have small : z ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos k₀)).mpr
    have xx := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at xx
    nlinarith only [xx,pow_le_pow_left₀ zero_le_one hk 2]
  have pos : (0:ℝ) < k^2-x^2 := by nlinarith only [mul_pos xm xp]
  calc
    _ = (1/k^3)*((1+3*z)/(1-z)^3) := by
      dsimp [z]
      have zeq : 1-x^2/k^2 = (k^2-x^2)/k^2 := by field_simp [k₀.ne']
      rw [zeq]; field_simp [k₀.ne',xm.ne',xp.ne',pos.ne']; ring
    _ ≤ (1/k^3)*(1+340/27*z) := mul_le_mul_of_nonneg_left (chord (by dsimp [z]; positivity) small) (by positivity)
    _ = _ := by dsimp [z]; field_simp [k₀.ne']

theorem period_series :
    (∑' j : ℕ, (((j+1:ℕ):ℝ)^3)⁻¹) ≤ 1203/1000 ∧
    (∑' j : ℕ, (((j+1:ℕ):ℝ)^5)⁻¹) ≤ 1038/1000 := by
  let r : ℚ := 1/100000
  have cube : (∑ j ∈ Finset.Icc (1:ℕ) 20, ((j:ℚ)^3)⁻¹) + 1/800 ≤ 1203/1000 := by decide +kernel
  have fifth : (∑ j ∈ Finset.Icc (1:ℕ) 20, (((j:ℚ)-r)^5)⁻¹) + ((20-r)^4)⁻¹/4 ≤ 1038/1000 := by decide +kernel
  refine ⟨tsum_inv_succ_cube_le_highSeriesS3.trans ?_,?_⟩
  · unfold highSeriesS3
    simpa using (Rat.cast_le (K:=ℝ)).mpr cube
  · have sum := summable_inv_succ_sub_pow5 (r:=(r:ℝ)) (by norm_num [r])
    have zero := summable_inv_succ_sub_pow5 (r:=0) (by norm_num)
    simp only [sub_zero] at zero
    apply le_trans (b:=∑' j : ℕ, ((((j+1:ℕ):ℝ)-(r:ℝ))^5)⁻¹)
    · apply Summable.tsum_le_tsum _ zero sum
      intro j
      have j₁ : (1:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 j
      have pos : 0 < ((j+1:ℕ):ℝ)-(r:ℝ) := by norm_num [r] at *; linarith
      apply inv_anti₀ (pow_pos pos 5)
      exact pow_le_pow_left₀ pos.le (sub_le_self _ (by norm_num [r])) 5
    · apply (tsum_inv_succ_sub_pow5_le_highSeriesS5 (r:=(r:ℝ)) (by norm_num [r]) (by norm_num [r])).trans
      unfold highSeriesS5
      simpa using (Rat.cast_le (K:=ℝ)).mpr fifth

end Sharp.HighFrequency
