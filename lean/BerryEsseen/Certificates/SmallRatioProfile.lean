module

public import BerryEsseen.Analysis.FourierModulusProfile

/-!
# Exact profile floors for the small Lyapunov-ratio regime

With cutoff 4/rho and rho >= 37/20, the profile argument is at most
(228/37)t. Three closed intervals cover the entire high-frequency range
[1/20,1]. The last floor uses a degree-20 cosine Taylor bound; degree 16
is insufficient near 2*pi. All evaluations below are exact rationals.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

theorem fourierProfileA0_ge_four_fifths : (4/5 : ℝ) ≤ fourierProfileA0 := by
  unfold fourierProfileA0 fourierProfileA
  apply (le_div_iff₀ one_sub_cos_four_pos).mpr
  linarith [Real.neg_one_le_cos 4]

theorem smallRatio_profile_low :
    (15/32 : ℝ) ≤ fourierProfileQ ((228/37)*(1/20)) := by
  rw [fourierProfileQ_of_le_four (by norm_num)]
  norm_num [fourierProfileKappa]

theorem smallRatio_profile_half :
    (19/100 : ℝ) ≤ fourierProfileQ ((228/37)*(1/2)) := by
  rw [fourierProfileQ_of_le_four (by norm_num)]
  norm_num [fourierProfileKappa]

theorem smallRatio_profile_nine_tenths :
    (1/200 : ℝ) ≤ fourierProfileQ ((228/37)*(9/10)) := by
  have hz : (228/37 : ℝ)*(9/10) ∈ Set.Icc 4 (2*Real.pi) :=
    ⟨by norm_num, by linarith [certConstPi_lower]⟩
  rw [fourierProfileQ_eq_mid_on_Icc hz]
  have hc := cos_le_fourierProfileCosPoly16 ((228/37)*(9/10))
  have hp : (1/200 : ℝ)*((228/37)*(9/10))^2 ≤
      (4/5)*(1-fourierProfileCosPoly16 ((228/37)*(9/10))) := by
    norm_num [fourierProfileCosPoly16]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < ((228/37)*(9/10))^2)).mpr
  have hm := mul_le_mul_of_nonneg_right fourierProfileA0_ge_four_fifths
    (sub_nonneg.mpr (Real.cos_le_one ((228/37)*(9/10))))
  linarith

theorem smallRatio_profile_one : (1/7000 : ℝ) ≤ fourierProfileQ (228/37) := by
  have hz : (228/37 : ℝ) ∈ Set.Icc 4 (2*Real.pi) :=
    ⟨by norm_num, by linarith [certConstPi_lower]⟩
  rw [fourierProfileQ_eq_mid_on_Icc hz]
  have hc := cos_le_fourierProfileCosTaylor_even 5 (228/37)
  have hp : (1/7000 : ℝ)*(228/37)^2 ≤
      (4/5)*(1-fourierProfileCosTaylor (2*5) (228/37)) := by
    norm_num [fourierProfileCosTaylor, Finset.sum_range_succ, Nat.factorial]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < (228/37)^2)).mpr
  have hm := mul_le_mul_of_nonneg_right fourierProfileA0_ge_four_fifths
    (sub_nonneg.mpr (Real.cos_le_one (228/37)))
  linarith

/-- A common positive exponent floor on the entire closed high interval.
Both joins are covered; no trigonometric sign is extrapolated past 2*pi. -/
theorem smallRatio_sq_mul_profile_high {t : ℝ} (ht : t ∈ Set.Icc (1/20 : ℝ) 1) :
    (81/700000 : ℝ) ≤ t^2*fourierProfileQ ((228/37)*t) := by
  by_cases hhalf : t ≤ 1/2
  · have hq : (19/100 : ℝ) ≤ fourierProfileQ ((228/37)*t) :=
      smallRatio_profile_half.trans
        (antitoneOn_fourierProfileQ (show 0 ≤ (228/37)*t by linarith [ht.1])
          (by norm_num) (by linarith))
    have ht2 : (1/400 : ℝ) ≤ t^2 := by nlinarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]
  · by_cases hnine : t ≤ 9/10
    · have hq : (1/200 : ℝ) ≤ fourierProfileQ ((228/37)*t) :=
        smallRatio_profile_nine_tenths.trans
          (antitoneOn_fourierProfileQ (show 0 ≤ (228/37)*t by linarith [ht.1])
          (by norm_num) (by linarith))
      have ht2 : (1/4 : ℝ) ≤ t^2 := by nlinarith [lt_of_not_ge hhalf]
      nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]
    · have hq : (1/7000 : ℝ) ≤ fourierProfileQ ((228/37)*t) :=
        smallRatio_profile_one.trans
          (antitoneOn_fourierProfileQ (show 0 ≤ (228/37)*t by linarith [ht.1])
            (by norm_num) (by linarith [ht.2]))
      have ht2 : (81/100 : ℝ) ≤ t^2 := by nlinarith [lt_of_not_ge hnine]
      nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

/-- Freezing the small-frequency profile costs less than the chosen Gaussian
variance reserve. The upper reciprocal-index bound 1/40 is explicit. -/
theorem smallRatio_low_exponent {t d : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/20))
    (hd : d ≤ 1/40) :
    (7 : ℝ) ≤ 16*(1-d)*fourierProfileQ ((228/37)*t) := by
  have hq : (15/32 : ℝ) ≤ fourierProfileQ ((228/37)*t) :=
    smallRatio_profile_low.trans
      (antitoneOn_fourierProfileQ (show 0 ≤ (228/37)*t by linarith [ht.1])
        (by norm_num) (by linarith [ht.2]))
  have hd0 : 0 ≤ 1-d := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hq hd0]

end BerryEsseen
