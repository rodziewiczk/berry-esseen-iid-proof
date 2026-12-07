module

public import integration.FourierIntegralPrice

/-! Split the inversion formula at the cutoff used by the certificates. Above the cutoff the rotation by the raw threshold has norm one. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.LowFrequency

def highIntegralAt (n : ℕ) (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ t in Ioi (cutoff:ℝ), ‖compensatedCharDiff P n t‖ / t^3

theorem split_remainder_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ) :
    |fourierRemainderE P n H| ≤
      (2 * Real.sqrt n / Real.pi) * (lowIntegralAt n P H + highIntegralAt n P) := by
  let F (t : ℝ) := (Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im / t^3
  have pos : (0:ℝ) ≤ (cutoff:ℝ) := by norm_num [cutoff]
  have absInt : IntegrableOn (fun t => |F t|) (Ioi 0) :=
    (integrableOn_compensatedCharDiff_im_div_cube law hn H).norm
  have halves : (∫ t in Ioi (0:ℝ), |F t|) =
      (∫ t in Ioc (0:ℝ) (cutoff:ℝ), |F t|) + ∫ t in Ioi (cutoff:ℝ), |F t| := by
    rw [← Ioc_union_Ioi_eq_Ioi pos, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (absInt.mono_set Ioc_subset_Ioi_self) (absInt.mono_set (Ioi_subset_Ioi pos))]
  have low : (∫ t in Ioc (0:ℝ) (cutoff:ℝ), |F t|) = lowIntegralAt n P H := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only [F]
    rw [abs_div,abs_of_pos (pow_pos ht.1 3)]
  have high : (∫ t in Ioi (cutoff:ℝ), |F t|) ≤ highIntegralAt n P := by
    apply setIntegral_mono_on (absInt.mono_set (Ioi_subset_Ioi pos))
      ((integrableOn_fourierHighIntegral P n).mono_set (Ioi_subset_Ioi (by norm_num [cutoff])))
      measurableSet_Ioi
    intro t ht
    have t₀ := lt_of_le_of_lt pos (mem_Ioi.mp ht)
    dsimp only [F]
    rw [abs_div,abs_of_pos (pow_pos t₀ 3)]
    apply div_le_div_of_nonneg_right _ (pow_pos t₀ 3).le
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_exp]
    simp
  have coeff : 0 ≤ 2 * Real.sqrt n / Real.pi := by positivity
  rw [fourierRemainderE_eq_fourier_integral law hn H,abs_mul]
  rw [abs_of_nonneg coeff]
  apply mul_le_mul_of_nonneg_left _ coeff
  have triangle : |∫ t in Ioi (0:ℝ), F t| ≤ ∫ t in Ioi (0:ℝ), |F t| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
  rw [halves,low] at triangle
  exact triangle.trans (add_le_add (le_refl _) high)

abbrev highIntegral := highIntegralAt 15

theorem split_remainder {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ) :
    |fourierRemainderE P 15 H| ≤
      (2 * Real.sqrt 15 / Real.pi) * (lowIntegral P H + highIntegral P) :=
  split_remainder_at (n:=15) (by decide) law H

end Sharp.LowFrequency
