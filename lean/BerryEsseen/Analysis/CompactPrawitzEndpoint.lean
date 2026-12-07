module

public import BerryEsseen.Analysis.UniformPrawitzEnvelope

/-! # The integral near frequency zero and the moving Prawitz split

For a closed parameter slab [l,r], we split off the interval (0,l/64].
The cubic zero of the characteristic-function difference cancels the kernel
singularity. The remaining integrals can be checked on two fixed frequency
intervals that include the moving split for every parameter in the slab.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

def compactLowIntegrand (a t : ℝ) : ℝ :=
  ‖prawitzKernelK2 t‖ * uniformPrawitzDifference a t +
  ‖prawitzKernelK2 t - Complex.I / ((Real.pi*t : ℝ) : ℂ)‖ * uniformPrawitzGaussian a t

def compactHighIntegrand (a t : ℝ) : ℝ :=
  ‖prawitzKernelK2 t‖ * uniformPrawitzModulus a t

theorem compactLowIntegrand_nonneg {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    0 ≤ compactLowIntegrand a t :=
  add_nonneg (mul_nonneg (norm_nonneg _) (uniformPrawitzDifference_nonneg a ht))
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

theorem compactHighIntegrand_nonneg (a t : ℝ) : 0 ≤ compactHighIntegrand a t :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem integrableOn_compactLow {a τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (compactLowIntegrand a) (Ioc 0 τ) :=
  (integrableOn_uniformPrawitzLow hτ).add (integrableOn_uniformPrawitzNormal hτ)

/-- At small positive frequencies the factor 1-t absorbs the cotangent correction. -/
theorem compact_correction_at_zero {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/48) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi*t : ℝ) : ℂ)‖ ≤ 1 := by
  have hpi : Real.pi*t ≤ 4*t :=
    mul_le_mul_of_nonneg_right (by linarith [pi_lt_twenty_two_div_seven]) ht.le
  obtain ⟨h0, h1, h2⟩ := cotSurplus_bounds_on_Ioc_one
    (x := Real.pi*t) ⟨mul_pos Real.pi_pos ht, by linarith⟩
  have hs := pow_le_pow_left₀ h0 ((h1.trans h2).trans hpi) 2
  rw [norm_prawitzKernelK2_sub_I_div_eq ht.ne', abs_of_nonneg (by linarith)]
  have hroot : Real.sqrt (1+(1/(Real.pi*t)-Real.cos (Real.pi*t)/Real.sin (Real.pi*t))^2)
      ≤ 1+t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg ht.le (show 0 ≤ 1-48*t by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 1-t by linarith), sq_nonneg t]

/-- A finite bound for the singular kernel times the cubic error. -/
theorem compact_difference_at_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (ht1 : t ≤ 1/48) (hta : t ≤ a/64) :
    ‖prawitzKernelK2 t‖ * uniformPrawitzDifference a t ≤ 1/1000 := by
  have hY : uniformPrawitzY a t ≤ 1/256 := by
    have h : 4*t/a ≤ 1/16 := (div_le_iff₀ ha).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)
  have hd : uniformPrawitzReciprocal a ≤ (20*a/37)^2 := min_le_right _ _
  have h2 : uniformPrawitzReciprocal a * uniformPrawitzY a t^2 ≤
      (20/37)^2 * 16 * t^2 * (1/256) := by
    calc
      _ ≤ (20*a/37)^2 * uniformPrawitzY a t^2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = ((20/37)^2 * 16 * t^2) * uniformPrawitzY a t := by
        unfold uniformPrawitzY
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hY (show 0 ≤ 4*t by positivity)
  have herr : uniformPrawitzDifference a t ≤ t * (11/4096) := by
    apply (uniformPrawitzDifference_le_error a ht.le).trans
    unfold uniformPrawitzError
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1/48-t by linarith)]
  have hk := norm_prawitzKernelK2_le_one_add_inv_pi_mul ht
    (le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi ≤ 4) ht.le)
      (by linarith))
  have hinv : 1/(Real.pi*t) ≤ 1/(3*t) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht.le)
  calc
    _ ≤ (1+1/(3*t))*(t*(11/4096)) := mul_le_mul (by linarith) herr
      (uniformPrawitzDifference_nonneg a ht.le) (by positivity)
    _ = (t+1/3)*(11/4096) := by field_simp
    _ ≤ _ := by linarith

theorem compact_endpoint_reserve {l a : ℝ} (hl : 0 < l) (hla : l ≤ a) (ha4 : a ≤ 4/3) :
    (∫ t in Ioc 0 (l/64), compactLowIntegrand a t) ≤ (1001/64000)*l := by
  have hτ : l/64 ∈ Ioc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have hh : (∫ t in Ioc 0 (l/64), compactLowIntegrand a t) ≤
      ∫ _ in Ioc (0:ℝ) (l/64), (1001/1000:ℝ) := by
    apply setIntegral_mono_on (integrableOn_compactLow hτ)
      (integrableOn_const (by simp)) measurableSet_Ioc
    intro t ht
    have ht' : t ≤ 1/48 := by linarith [ht.2]
    have hg : uniformPrawitzGaussian a t ≤ 1 :=
      Real.exp_le_one_iff.mpr (by unfold uniformPrawitzY; nlinarith [sq_nonneg (4*t/a)])
    have hc := mul_le_mul (compact_correction_at_zero ht.1 ht') hg (Real.exp_pos _).le zero_le_one
    have hb := compact_difference_at_zero (hl.trans_le hla) ht.1 ht' (by linarith [ht.2])
    unfold compactLowIntegrand
    linarith
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hh
  linarith

end BerryEsseen
