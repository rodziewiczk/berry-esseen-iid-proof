module

public import BerryEsseen.Analysis.SmallRatioPrawitzPointwise
public import BerryEsseen.Analysis.SmallRatioGaussianIntegrals

/-!
# Actual-law low-frequency Prawitz bound for small Lyapunov ratio

At cutoff `4 / rho` and split `1 / 20`, the first and third Prawitz terms,
divided by the actual ratio `a = rho / sqrt n`, have combined integral below
`4073 / 10000` whenever `n ≥ 40`, `rho ≥ 37 / 20`, and `a ≤ 1 / 100`.

The majorants are applied to the actual characteristic function. The proof
requires neither a support bound nor a fourth moment, and all integrability
requirements follow from the existing Prawitz lemmas.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

private theorem smallRatio_pi_mul_le_one {t : ℝ} (ht : t ≤ 1 / 20) :
    Real.pi * t ≤ 1 := by
  calc
    Real.pi * t ≤ Real.pi * (1 / 20) := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
    _ ≤ 1 := by linarith [pi_lt_twenty_two_div_seven]

/-- The actual first Prawitz integrand divided by its Lyapunov ratio is
bounded by the explicitly integrable polynomial Gaussian majorant. -/
theorem StandardizedLaw.smallRatio_prawitz_term1_div_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 20)) :
    (‖prawitzKernelK2 t‖ *
      ‖marginalCharFun P ((4 / thirdAbsoluteMoment P) * t) ^ n -
        (Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) : ℂ)‖) /
      normalizedThirdMoment P n ≤ smallRatioLowGaussianMajorant (normalizedThirdMoment P n) t := by
  have ha := hP.normalizedThirdMoment_pos (show 0 < n by omega)
  have ht0 : 0 < t := ht.1
  have hkernel : ‖prawitzKernelK2 t‖ ≤ 1 + 1 / (3 * t) := by
    apply (norm_prawitzKernelK2_le_one_add_inv_pi_mul ht.1
      (smallRatio_pi_mul_le_one ht.2)).trans
    apply add_le_add le_rfl
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht.1.le)
  have hdiff := hP.smallRatio_normalized_low_difference hn hr ⟨ht.1.le, ht.2⟩
  calc
    _ = ‖prawitzKernelK2 t‖ *
        (‖marginalCharFun P ((4 / thirdAbsoluteMoment P) * t) ^ n -
          (Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) : ℂ)‖ /
            normalizedThirdMoment P n) := by ring
    _ ≤ (1 + 1 / (3 * t)) *
        ((((32 / 3) * t ^ 3 + 10 * t ^ 4) / normalizedThirdMoment P n ^ 3) *
          Real.exp (-7 * t ^ 2 / normalizedThirdMoment P n ^ 2)) :=
      mul_le_mul hkernel hdiff (by positivity) (by positivity)
    _ = smallRatioLowGaussianMajorant (normalizedThirdMoment P n) t := by
      rw [smallRatioLowGaussianMajorant_eq_singular ht.1.ne']
      ring

/-- Exact cutoff normalization and the elementary correction-kernel bound
control the actual third Prawitz integrand. -/
theorem StandardizedLaw.smallRatio_prawitz_term3_div_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 20)) :
    (‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
      Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2)) /
      normalizedThirdMoment P n ≤ smallRatioNormalGaussianMajorant (normalizedThirdMoment P n) t := by
  have ha := hP.normalizedThirdMoment_pos hn
  have hid := hP.normalizedThirdMoment_cutoff_identity hn 4 t
  have hexp : -(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2 =
      -8 * t ^ 2 / normalizedThirdMoment P n ^ 2 := by
    calc
      _ = -((n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2) / 2 := by ring
      _ = -((4 * t / normalizedThirdMoment P n) ^ 2) / 2 := by rw [hid]
      _ = _ := by ring
  rw [hexp]
  unfold smallRatioNormalGaussianMajorant
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (norm_prawitzKernelK2_sub_I_div_le_one_add_pi_mul ht.1 (smallRatio_pi_mul_le_one ht.2))
      (Real.exp_pos _).le) ha.le

/-- The two actual low Prawitz terms have a uniform normalized integral
bound throughout the complete small-ratio region. -/
theorem StandardizedLaw.smallRatio_prawitz_low_integrals_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P)
    (ha1 : normalizedThirdMoment P n ≤ 1 / 100) :
    ((∫ t in Set.Ioc (0 : ℝ) (1 / 20),
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P ((4 / thirdAbsoluteMoment P) * t) ^ n -
          (Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) : ℂ)‖) +
     (∫ t in Set.Ioc (0 : ℝ) (1 / 20),
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2))) /
      normalizedThirdMoment P n < 4073 / 10000 := by
  have hn0 : 0 < n := by omega
  have ha := hP.normalizedThirdMoment_pos hn0
  have hc : 0 < 4 / thirdAbsoluteMoment P := div_pos (by norm_num) hP.thirdAbsoluteMoment_pos
  have hτ : (1 / 20 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  have hif := (hP.integrableOn_prawitzTerm1 n hc hτ).div_const (normalizedThirdMoment P n)
  have hig := (integrableOn_prawitzTerm3 n (4 / thirdAbsoluteMoment P) hτ).div_const
    (normalizedThirdMoment P n)
  have hbound := smallRatioGaussian_integral_comparison ha ha1
    hif.aestronglyMeasurable hig.aestronglyMeasurable
    (fun t _ => by positivity) (fun t _ => by positivity)
    (fun t ht => hP.smallRatio_prawitz_term1_div_le hn hr ht)
    (fun t ht => hP.smallRatio_prawitz_term3_div_le hn0 ht)
  have h := hbound.2.2
  simp only [integral_div] at h
  rwa [add_div]

end BerryEsseen
