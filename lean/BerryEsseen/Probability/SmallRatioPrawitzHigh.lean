module

public import BerryEsseen.Analysis.SmallRatioPrawitzPointwise
public import BerryEsseen.Analysis.SmallRatioExponential

/-!
# Actual high-frequency integral in the small-ratio regime

The entire interval [1/20,1] is covered by exact profile floors. Its right
endpoint is removed only as a Lebesgue-null set: the literal kernel at 1 is
not its continuous left extension. No endpoint value is silently replaced.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

theorem smallRatio_kernel_high {t : ℝ} (ht : t ∈ Set.Ioo (1/20 : ℝ) 1) :
    ‖prawitzKernelK2 t‖ ≤ (23/3 : ℝ) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hk := norm_prawitzKernelK2_le_add_inv_pi_mul_of_mem_Ioo ⟨ht0, ht.2⟩
  have hp : (3/20 : ℝ) ≤ Real.pi*t := by nlinarith [Real.pi_gt_three, ht.1]
  have hi : 1/(Real.pi*t) ≤ (20/3 : ℝ) := by
    apply (div_le_iff₀ (mul_pos Real.pi_pos ht0)).mpr
    linarith
  linarith

/-- The high integral, already divided by the actual Lyapunov ratio, has a
uniform rational bound all the way down to a=0. -/
theorem StandardizedLaw.smallRatio_normalized_high_integral
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    (ha1 : normalizedThirdMoment P n ≤ 1/100) :
    (∫ t in Set.Ioc (1/20 : ℝ) 1,
        ‖prawitzKernelK2 t‖*‖marginalCharFun P ((4/thirdAbsoluteMoment P)*t)‖^n) /
      normalizedThirdMoment P n ≤ 23/30000 := by
  let a := normalizedThirdMoment P n
  have ha : 0 < a := hP.normalizedThirdMoment_pos hn
  have hint := integrableOn_prawitzTerm2 P n (4/thirdAbsoluteMoment P)
    (show (1/20 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint
  rw [integral_Ioc_eq_integral_Ioo]
  apply (div_le_iff₀ ha).mpr
  have hi : (∫ t in Set.Ioo (1/20 : ℝ) 1,
      ‖prawitzKernelK2 t‖*‖marginalCharFun P ((4/thirdAbsoluteMoment P)*t)‖^n) ≤
      ∫ _ in Set.Ioo (1/20 : ℝ) 1, (23/3)*(a/10000) := by
    apply setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo
    intro t ht
    have hb := (hP.smallRatio_high_modulus hn hr ⟨ht.1.le, ht.2.le⟩).trans
      (smallRatio_exp_tail ha ha1)
    exact mul_le_mul (smallRatio_kernel_high ht) hb
      (pow_nonneg (norm_nonneg _) n) (by norm_num)
  have hc : (∫ _ in Set.Ioo (1/20 : ℝ) 1, (23/3)*(a/10000)) =
      (19/20)*((23/3)*(a/10000)) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1-1/20), smul_eq_mul]
    ring
  rw [hc] at hi
  linarith

/-- The normalized, E1-eliminated Gaussian tail at the same cutoff and split.
Both the cutoff and the third-moment denominator refer to the same law. -/
theorem StandardizedLaw.smallRatio_normalized_tail
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (ha1 : normalizedThirdMoment P n ≤ 1/100) :
    ((Real.exp (-(n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2) /
      ((n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2))/(2*Real.pi)) /
        normalizedThirdMoment P n ≤ 1/10000 := by
  have hid : (n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2 =
      (1/50)/normalizedThirdMoment P n^2 := by
    rw [hP.normalizedThirdMoment_cutoff_identity hn 4 (1/20)]
    ring
  have hneg : -(n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2 =
      -((n : ℝ)*(4/thirdAbsoluteMoment P)^2*(1/20)^2/2) := by ring
  rw [hneg, hid]
  simpa only [neg_div] using smallRatio_prawitz_tail (hP.normalizedThirdMoment_pos hn) ha1

end BerryEsseen
