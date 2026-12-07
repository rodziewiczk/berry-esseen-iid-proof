module

public import BerryEsseen.Analysis.FourierLowFrequency
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-!
# Gaussian integration for the small-ratio Fourier region

The low-frequency difference and Gaussian correction are bounded by explicit
polynomial times Gaussian functions. Their half-line integrals give rational
bounds uniformly for `0 < a ≤ 1/100`, without a mesh approaching `a = 0`.

This file proves the integration step. The inequalities relating an actual
characteristic function and smoothing kernel to these majorants belong to the
small-ratio Fourier reduction; they are not assumed by the numerical results
about the displayed majorants themselves.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BerryEsseen

private theorem sqrt_pi_div_two_le_nine_seven : Real.sqrt (Real.pi / 2) ≤ 9 / 7 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · linarith [pi_lt_twenty_two_div_seven]

private theorem sqrt_fourteen_ge : (37 / 10 : ℝ) ≤ Real.sqrt 14 := by
  apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
  norm_num

/-- A rational second Gaussian moment bound at exponent seven. -/
theorem gaussianMoment_seven_two_le :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-7 * t ^ 2)) ≤ 1 / 40 := by
  rw [integral_Ioi_zero_pow_mul_exp_neg_mul_sq 2 (by norm_num),
    integral_Ioi_zero_sq_mul_exp]
  norm_num only [mul_one, Nat.reduceAdd, show (2 : ℝ) * 7 = 14 by norm_num]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 14 ^ 3)).mpr
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have he : Real.sqrt 14 ^ 3 = 14 * Real.sqrt 14 := by
    calc
      _ = Real.sqrt 14 ^ 2 * Real.sqrt 14 := by ring
      _ = _ := by rw [hs]
  rw [he]
  linarith [sqrt_pi_div_two_le_nine_seven, sqrt_fourteen_ge]

/-- The odd third Gaussian moment has an exact rational value. -/
theorem gaussianMoment_seven_three_eq :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-7 * t ^ 2)) = 1 / 98 := by
  rw [integral_Ioi_zero_pow_mul_exp_neg_mul_sq 3 (by norm_num),
    integral_Ioi_zero_pow3_mul_exp]
  norm_num only [Nat.reduceAdd, show (2 : ℝ) * 7 = 14 by norm_num]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have he : Real.sqrt 14 ^ 4 = 196 := by nlinarith [sq_nonneg (Real.sqrt 14 ^ 2 - 14)]
  rw [he]
  norm_num

/-- A rational fourth Gaussian moment bound at exponent seven. -/
theorem gaussianMoment_seven_four_le :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-7 * t ^ 2)) ≤ 3 / 500 := by
  rw [integral_Ioi_zero_pow_mul_exp_neg_mul_sq 4 (by norm_num),
    integral_Ioi_zero_pow4_mul_exp]
  norm_num only [Nat.reduceAdd, show (2 : ℝ) * 7 = 14 by norm_num]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 14 ^ 5)).mpr
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have he : Real.sqrt 14 ^ 5 = 196 * Real.sqrt 14 := by
    calc
      _ = (Real.sqrt 14 ^ 2) ^ 2 * Real.sqrt 14 := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  linarith [sqrt_pi_div_two_le_nine_seven, sqrt_fourteen_ge]

/-- A rational zeroth Gaussian moment bound at exponent eight. -/
theorem gaussianMoment_eight_zero_le :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-8 * t ^ 2)) ≤ 63 / 200 := by
  rw [integral_gaussian_Ioi]
  have hs : Real.sqrt (Real.pi / 8) ≤ 63 / 100 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · linarith [pi_lt_twenty_two_div_seven]
  linarith

/-- The first Gaussian moment at exponent eight is exact. -/
theorem gaussianMoment_eight_one_eq :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-8 * t ^ 2)) = 1 / 16 := by
  have h := integral_Ioi_zero_pow_mul_exp_neg_mul_sq 1 (r := 8) (by norm_num)
  simp only [pow_one, integral_Ioi_zero_id_mul_exp, Nat.reduceAdd] at h
  rw [h]
  norm_num [Real.sq_sqrt]

/-- A direct half-line change of variables. It does not introduce square
roots of the scale parameter, so the behavior as `a` tends to zero remains
transparent. -/
theorem integral_scaled_gaussianMoment (j : ℕ) (r : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2 / a ^ 2)) =
      a ^ (j + 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2) := by
  let f : ℝ → ℝ := fun t => t ^ j * Real.exp (-r * t ^ 2 / a ^ 2)
  have h := integral_comp_mul_left_Ioi f 0 ha
  simp only [mul_zero, smul_eq_mul] at h
  have hlhs : (∫ t in Set.Ioi (0 : ℝ), f (a * t)) =
      a ^ j * ∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [f]
    have he : -r * (a * t) ^ 2 / a ^ 2 = -r * t ^ 2 := by
      field_simp
    rw [he, mul_pow]
    ring
  rw [hlhs] at h
  have hh := congrArg (fun z : ℝ => a * z) h
  dsimp [f] at hh
  have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  simp only [← mul_assoc, haa, one_mul] at hh
  rw [← hh]
  ring

theorem integrableOn_scaled_gaussianMoment (j : ℕ) {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-r * t ^ 2 / a ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_pow_mul_exp_neg_mul_sq j
    (show 0 < r / a ^ 2 by positivity)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  congr 2
  ring

/-- Polynomial form of the normalized low-frequency difference majorant.
It agrees with the form containing `1 / (3*t)` at every positive `t`. -/
def smallRatioLowGaussianMajorant (a t : ℝ) : ℝ :=
  ((32 / 9 : ℝ) * t ^ 2 + 14 * t ^ 3 + 10 * t ^ 4) / a ^ 3 *
    Real.exp (-7 * t ^ 2 / a ^ 2)

def smallRatioNormalGaussianMajorant (a t : ℝ) : ℝ :=
  (1 + Real.pi * t) * Real.exp (-8 * t ^ 2 / a ^ 2) / a

theorem smallRatioLowGaussianMajorant_eq_singular {a t : ℝ} (ht : t ≠ 0) :
    smallRatioLowGaussianMajorant a t =
      (1 + 1 / (3 * t)) * ((32 / 3 : ℝ) * t ^ 3 + 10 * t ^ 4) / a ^ 3 *
        Real.exp (-7 * t ^ 2 / a ^ 2) := by
  unfold smallRatioLowGaussianMajorant
  congr 1
  field_simp
  ring

theorem smallRatioLowGaussianMajorant_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ smallRatioLowGaussianMajorant a t := by
  unfold smallRatioLowGaussianMajorant
  positivity

theorem smallRatioNormalGaussianMajorant_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ smallRatioNormalGaussianMajorant a t := by
  unfold smallRatioNormalGaussianMajorant
  positivity

private theorem low_majorant_decompose (a t : ℝ) :
    smallRatioLowGaussianMajorant a t =
      (32 / 9 / a ^ 3) * (t ^ 2 * Real.exp (-7 * t ^ 2 / a ^ 2)) +
      (14 / a ^ 3) * (t ^ 3 * Real.exp (-7 * t ^ 2 / a ^ 2)) +
      (10 / a ^ 3) * (t ^ 4 * Real.exp (-7 * t ^ 2 / a ^ 2)) := by
  unfold smallRatioLowGaussianMajorant
  ring

private theorem normal_majorant_decompose (a t : ℝ) :
    smallRatioNormalGaussianMajorant a t =
      (1 / a) * (t ^ 0 * Real.exp (-8 * t ^ 2 / a ^ 2)) +
      (Real.pi / a) * (t ^ 1 * Real.exp (-8 * t ^ 2 / a ^ 2)) := by
  unfold smallRatioNormalGaussianMajorant
  ring

theorem integrableOn_smallRatioLowGaussianMajorant {a : ℝ} (ha : 0 < a) :
    IntegrableOn (smallRatioLowGaussianMajorant a) (Set.Ioi (0 : ℝ)) := by
  have h2 := (integrableOn_scaled_gaussianMoment 2 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (32 / 9 / a ^ 3)
  have h3 := (integrableOn_scaled_gaussianMoment 3 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (14 / a ^ 3)
  have h4 := (integrableOn_scaled_gaussianMoment 4 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (10 / a ^ 3)
  apply IntegrableOn.congr_fun ((h2.add h3).add h4)
    (fun t _ => (low_majorant_decompose a t).symm) measurableSet_Ioi

theorem integrableOn_smallRatioNormalGaussianMajorant {a : ℝ} (ha : 0 < a) :
    IntegrableOn (smallRatioNormalGaussianMajorant a) (Set.Ioi (0 : ℝ)) := by
  have h0 := (integrableOn_scaled_gaussianMoment 0 (by norm_num : (0 : ℝ) < 8) ha).const_mul
    (1 / a)
  have h1 := (integrableOn_scaled_gaussianMoment 1 (by norm_num : (0 : ℝ) < 8) ha).const_mul
    (Real.pi / a)
  apply IntegrableOn.congr_fun (h0.add h1)
    (fun t _ => (normal_majorant_decompose a t).symm) measurableSet_Ioi

theorem integral_Ioi_smallRatioLowGaussianMajorant_le {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), smallRatioLowGaussianMajorant a t) ≤
      4 / 45 + a / 7 + 3 * a ^ 2 / 50 := by
  have h2 := (integrableOn_scaled_gaussianMoment 2 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (32 / 9 / a ^ 3)
  have h3 := (integrableOn_scaled_gaussianMoment 3 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (14 / a ^ 3)
  have h4 := (integrableOn_scaled_gaussianMoment 4 (by norm_num : (0 : ℝ) < 7) ha).const_mul
    (10 / a ^ 3)
  simp_rw [low_majorant_decompose]
  have h23 : IntegrableOn (fun t =>
      (32 / 9 / a ^ 3) * (t ^ 2 * Real.exp (-7 * t ^ 2 / a ^ 2)) +
      (14 / a ^ 3) * (t ^ 3 * Real.exp (-7 * t ^ 2 / a ^ 2))) (Set.Ioi (0 : ℝ)) := h2.add h3
  rw [integral_add h23 h4, integral_add h2 h3]
  simp_rw [integral_const_mul, integral_scaled_gaussianMoment _ _ ha]
  rw [gaussianMoment_seven_three_eq]
  have hb2 := mul_le_mul_of_nonneg_left gaussianMoment_seven_two_le
    (show 0 ≤ (32 / 9 / a ^ 3) * a ^ (2 + 1) by positivity)
  have hb4 := mul_le_mul_of_nonneg_left gaussianMoment_seven_four_le
    (show 0 ≤ (10 / a ^ 3) * a ^ (4 + 1) by positivity)
  have he2 : (32 / 9 / a ^ 3) * a ^ (2 + 1) = (32 / 9 : ℝ) := by field_simp
  have he3 : (14 / a ^ 3) * (a ^ (3 + 1) * (1 / 98)) = a / 7 := by field_simp; ring
  have he4 : (10 / a ^ 3) * a ^ (4 + 1) = 10 * a ^ 2 := by field_simp
  rw [he2] at hb2
  rw [he4] at hb4
  rw [← mul_assoc, he2, he3, ← mul_assoc, he4]
  linarith

theorem integral_Ioi_smallRatioNormalGaussianMajorant_le {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), smallRatioNormalGaussianMajorant a t) ≤
      63 / 200 + (11 / 56) * a := by
  have h0 := (integrableOn_scaled_gaussianMoment 0 (by norm_num : (0 : ℝ) < 8) ha).const_mul
    (1 / a)
  have h1 := (integrableOn_scaled_gaussianMoment 1 (by norm_num : (0 : ℝ) < 8) ha).const_mul
    (Real.pi / a)
  simp_rw [normal_majorant_decompose]
  rw [integral_add h0 h1]
  simp_rw [integral_const_mul, integral_scaled_gaussianMoment _ _ ha]
  simp only [Nat.reduceAdd, pow_zero, pow_one, one_mul]
  rw [gaussianMoment_eight_one_eq]
  have he0 : (1 / a) * (a * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-8 * t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-8 * t ^ 2) := by field_simp
  have he1 : (Real.pi / a) * (a ^ (1 + 1) * (1 / 16)) = Real.pi * a / 16 := by
    field_simp
  rw [he0, he1]
  have hp := mul_le_mul_of_nonneg_right pi_lt_twenty_two_div_seven.le ha.le
  linarith [gaussianMoment_eight_zero_le]

/-- Restriction to the actual low interval only decreases the majorant's
integral. The statement permits any real right endpoint. -/
theorem integral_Ioc_smallRatioLowGaussianMajorant_le {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    (∫ t in Set.Ioc (0 : ℝ) τ, smallRatioLowGaussianMajorant a t) ≤
      4 / 45 + a / 7 + 3 * a ^ 2 / 50 := by
  apply le_trans ?_ (integral_Ioi_smallRatioLowGaussianMajorant_le ha)
  refine setIntegral_mono_set (integrableOn_smallRatioLowGaussianMajorant ha) ?_
    Set.Ioc_subset_Ioi_self.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact smallRatioLowGaussianMajorant_nonneg ha (le_of_lt ht)

theorem integral_Ioc_smallRatioNormalGaussianMajorant_le {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    (∫ t in Set.Ioc (0 : ℝ) τ, smallRatioNormalGaussianMajorant a t) ≤
      63 / 200 + (11 / 56) * a := by
  apply le_trans ?_ (integral_Ioi_smallRatioNormalGaussianMajorant_le ha)
  refine setIntegral_mono_set (integrableOn_smallRatioNormalGaussianMajorant ha) ?_
    Set.Ioc_subset_Ioi_self.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact smallRatioNormalGaussianMajorant_nonneg ha (le_of_lt ht)

/-- Combined rational bound for the entire small-ratio low contribution. -/
theorem smallRatioGaussian_integrals_lt {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 100)
    (τ : ℝ) :
    (∫ t in Set.Ioc (0 : ℝ) τ, smallRatioLowGaussianMajorant a t) +
      (∫ t in Set.Ioc (0 : ℝ) τ, smallRatioNormalGaussianMajorant a t) < 4073 / 10000 := by
  have hlow := integral_Ioc_smallRatioLowGaussianMajorant_le ha τ
  have hnormal := integral_Ioc_smallRatioNormalGaussianMajorant_le ha τ
  have hsq : a ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ha.le ha1 2
  nlinarith

/-- The original low-frequency expression, with its apparent singularity
at zero removed only on the integration domain `(0, τ]`. -/
theorem integral_Ioc_smallRatioLowGaussian_singular_le {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    (∫ t in Set.Ioc (0 : ℝ) τ,
      (1 + 1 / (3 * t)) * ((32 / 3 : ℝ) * t ^ 3 + 10 * t ^ 4) / a ^ 3 *
        Real.exp (-7 * t ^ 2 / a ^ 2)) ≤ 4 / 45 + a / 7 + 3 * a ^ 2 / 50 := by
  have he : (∫ t in Set.Ioc (0 : ℝ) τ,
      (1 + 1 / (3 * t)) * ((32 / 3 : ℝ) * t ^ 3 + 10 * t ^ 4) / a ^ 3 *
        Real.exp (-7 * t ^ 2 / a ^ 2)) =
      ∫ t in Set.Ioc (0 : ℝ) τ, smallRatioLowGaussianMajorant a t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact (smallRatioLowGaussianMajorant_eq_singular (ne_of_gt ht.1)).symm
  rw [he]
  exact integral_Ioc_smallRatioLowGaussianMajorant_le ha τ

/-- Pointwise domination supplies both integrability and the combined
small-ratio integral bound. The only function-specific obligations are
measurability, nonnegativity and the displayed majorant inequalities. -/
theorem smallRatioGaussian_integral_comparison {a τ : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1 / 100) {f g : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) τ)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioc (0 : ℝ) τ)))
    (hf0 : ∀ t ∈ Set.Ioc (0 : ℝ) τ, 0 ≤ f t)
    (hg0 : ∀ t ∈ Set.Ioc (0 : ℝ) τ, 0 ≤ g t)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) τ, f t ≤ smallRatioLowGaussianMajorant a t)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) τ, g t ≤ smallRatioNormalGaussianMajorant a t) :
    IntegrableOn f (Set.Ioc (0 : ℝ) τ) ∧ IntegrableOn g (Set.Ioc (0 : ℝ) τ) ∧
      (∫ t in Set.Ioc (0 : ℝ) τ, f t) +
        (∫ t in Set.Ioc (0 : ℝ) τ, g t) < 4073 / 10000 := by
  have hil : IntegrableOn (smallRatioLowGaussianMajorant a) (Set.Ioc (0 : ℝ) τ) :=
    (integrableOn_smallRatioLowGaussianMajorant ha).mono_set Set.Ioc_subset_Ioi_self
  have hin : IntegrableOn (smallRatioNormalGaussianMajorant a) (Set.Ioc (0 : ℝ) τ) :=
    (integrableOn_smallRatioNormalGaussianMajorant ha).mono_set Set.Ioc_subset_Ioi_self
  have hif : IntegrableOn f (Set.Ioc (0 : ℝ) τ) := by
    apply hil.mono' hfm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t ht)]
    exact hf t ht
  have hig : IntegrableOn g (Set.Ioc (0 : ℝ) τ) := by
    apply hin.mono' hgm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t ht)]
    exact hg t ht
  refine ⟨hif, hig, ?_⟩
  exact (add_le_add (setIntegral_mono_on hif hil measurableSet_Ioc hf)
    (setIntegral_mono_on hig hin measurableSet_Ioc hg)).trans_lt
      (smallRatioGaussian_integrals_lt ha ha1 τ)

end BerryEsseen
