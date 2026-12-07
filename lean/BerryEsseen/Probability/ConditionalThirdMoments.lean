module

public import BerryEsseen.Probability.PartitionThirdMoments
public import BerryEsseen.Probability.SignSupport
public import BerryEsseen.Probability.SignNormalization

/-!
# The original third absolute moment in sign-noise coordinates

Both conditional cubic moments come from the same original marginal. The
nonpositive class contributes `(p-U₀)³` and the positive class contributes
`(q+U₁)³`. Actual sign support justifies removal of absolute values, including
an atom at zero; conditional centering then removes the linear terms.

All moment integrability follows from the original finite third absolute
moment. No support bound, fourth moment or free cubic parameter is introduced.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- The two actual sign noises have integrable signed cubic moments. -/
theorem signNoises_integrable_cube {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => x ^ 3) (negativeSignNoise P) ∧
      Integrable (fun x : ℝ => x ^ 3) (positiveSignNoise P) := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  exact ⟨partitionNoise_integrable_cube P (Set.Ioi 0)ᶜ hq
    hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _,
    partitionNoise_integrable_cube P (Set.Ioi 0) hp
    hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _⟩

/-- Their absolute third moments are finite as well. -/
theorem signNoises_integrable_abs_cube {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => |x| ^ 3) (negativeSignNoise P) ∧
      Integrable (fun x : ℝ => |x| ^ 3) (positiveSignNoise P) := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  exact ⟨partitionNoise_integrable_abs_cube P (Set.Ioi 0)ᶜ hq
    hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _,
    partitionNoise_integrable_abs_cube P (Set.Ioi 0) hp
    hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _⟩

private theorem negative_component_abs_cube {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, |x| ^ 3 ∂(partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
      signGap P ^ 3 * ((P (Set.Ioi 0) : ℝ) ^ 3 +
        3 * (P (Set.Ioi 0) : ℝ) * (∫ x : ℝ, x ^ 2 ∂negativeSignNoise P) -
        ∫ x : ℝ, x ^ 3 ∂negativeSignNoise P) := by
  have hd := signGap_pos hP
  have he := partitionNoise_reconstruct_abs_cube P (Set.Ioi 0)ᶜ
    (signCenter P) (signGap P) (ne_of_gt hd)
  change (∫ u : ℝ, |signCenter P + signGap P * u| ^ 3 ∂negativeSignNoise P) = _ at he
  have hae : (fun u : ℝ => |signCenter P + signGap P * u| ^ 3) =ᵐ[negativeSignNoise P]
      (fun u : ℝ => signGap P ^ 3 * ((P (Set.Ioi 0) : ℝ) - u) ^ 3) := by
    filter_upwards [negativeSignNoise_le_prob hP] with u hu
    rw [signCenter_eq_neg_gap_mul_prob hP]
    rw [show -signGap P * (P (Set.Ioi 0) : ℝ) + signGap P * u =
      -(signGap P * ((P (Set.Ioi 0) : ℝ) - u)) by ring]
    rw [abs_neg, abs_mul, abs_of_pos hd, abs_of_nonneg (sub_nonneg.mpr hu), mul_pow]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub_cube_of_centered _ (signNoises_integrable hP).1
      (signNoises_integrable_sq hP).1 (signNoises_integrable_cube hP).1
      (signNoises_centered hP).1] at he
  exact he.symm

private theorem positive_component_abs_cube {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, |x| ^ 3 ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
      signGap P ^ 3 * ((P (Set.Ioi 0)ᶜ : ℝ) ^ 3 +
        3 * (P (Set.Ioi 0)ᶜ : ℝ) * (∫ x : ℝ, x ^ 2 ∂positiveSignNoise P) +
        ∫ x : ℝ, x ^ 3 ∂positiveSignNoise P) := by
  have hd := signGap_pos hP
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hc : signCenter P + signGap P = signGap P * (P (Set.Ioi 0)ᶜ : ℝ) := by
    rw [signCenter_eq_neg_gap_mul_prob hP]
    nlinarith
  have he := partitionNoise_reconstruct_abs_cube P (Set.Ioi 0)
    (signCenter P + signGap P) (signGap P) (ne_of_gt hd)
  change (∫ u : ℝ, |signCenter P + signGap P + signGap P * u| ^ 3 ∂positiveSignNoise P) = _ at he
  have hae : (fun u : ℝ => |signCenter P + signGap P + signGap P * u| ^ 3) =ᵐ[positiveSignNoise P]
      (fun u : ℝ => signGap P ^ 3 * ((P (Set.Ioi 0)ᶜ : ℝ) + u) ^ 3) := by
    filter_upwards [positiveSignNoise_ge_neg_compl_prob hP] with u hu
    rw [hc, ← mul_add, abs_mul, abs_of_pos hd, abs_of_nonneg (by linarith : 0 ≤ (P (Set.Ioi 0)ᶜ : ℝ) + u), mul_pow]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add_cube_of_centered _ (signNoises_integrable hP).2
      (signNoises_integrable_sq hP).2 (signNoises_integrable_cube hP).2
      (signNoises_centered hP).2] at he
  exact he.symm

/-- The manuscript's exact common-marginal third-absolute-moment identity.
The cubic terms have opposite signs and are the moments of the actual
conditional laws, not independently chosen numbers. -/
theorem thirdAbsoluteMoment_div_signGap_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let p := (P (Set.Ioi 0) : ℝ)
    let q := (P (Set.Ioi 0)ᶜ : ℝ)
    let s₀ := ∫ x : ℝ, x ^ 2 ∂negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂positiveSignNoise P
    thirdAbsoluteMoment P / signGap P ^ 3 =
      p * q * (1 - 2 * p * q) + 3 * p * q * (s₀ + s₁) - q * μ₀ + p * μ₁ := by
  dsimp only
  have hm := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_abs_cube
  rw [negative_component_abs_cube hP, positive_component_abs_cube hP] at hm
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  have hd : signGap P ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt (signGap_pos hP))
  apply (div_eq_iff hd).2
  change _ = thirdAbsoluteMoment P at hm
  rw [hq] at hm ⊢
  rw [← hm]
  ring

/-- The original third absolute moment in the normalized noise coordinates.
The denominator is positive because the actual total variance is positive. -/
theorem thirdAbsoluteMoment_eq_noise_formula {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let p := (P (Set.Ioi 0) : ℝ)
    let q := (P (Set.Ioi 0)ᶜ : ℝ)
    let s₀ := ∫ x : ℝ, x ^ 2 ∂negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂positiveSignNoise P
    thirdAbsoluteMoment P =
      (p * q * (1 - 2 * p * q) + 3 * p * q * (s₀ + s₁) - q * μ₀ + p * μ₁) /
        (Real.sqrt (signTotalVariance P)) ^ 3 := by
  have h := thirdAbsoluteMoment_div_signGap_cube hP
  dsimp only at h ⊢
  rw [signGap_eq_inv_sqrt hP, inv_pow, div_inv_eq_mul] at h
  exact (eq_div_iff (pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2 (signTotalVariance_pos hP))))).2 h

end BerryEsseen.Mixture
