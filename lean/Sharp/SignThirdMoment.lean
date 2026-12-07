module

public import Sharp.SignMoments
public import BerryEsseen.Probability.PartitionThirdMoments

/-! Recover the measured third absolute moment from the same two sign
distributions that enter the quartic comparison. In particular the left
conditional cubic enters with the opposite sign. -/

@[expose] public section
noncomputable section
open BerryEsseen BerryEsseen.Mixture MeasureTheory
namespace Sharp.IidCounts

private theorem component_support (P : ProbabilityMeasure ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hm : P s ≠ 0) : ∀ᵐ x ∂(partitionComponent P s : Measure ℝ), x ∈ s := by
  rw [partitionComponent_eq_inv_mass_smul P s hm]
  exact Measure.ae_smul_measure (ae_restrict_mem hs) _

theorem sign_noise_endpoints {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∀ᵐ x ∂lowerNoise P (gap P), x ≤ p P) ∧ (∀ᵐ x ∂upperNoise P (gap P), -(1-p P) ≤ x) := by
  obtain ⟨hp,hq⟩ := hP.sign_partition_masses_ne_zero
  constructor
  · unfold lowerNoise partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Iic).2
    filter_upwards [component_support P (Set.Ioi 0)ᶜ measurableSet_Ioi.compl hq] with x hx
    have hx₀ : x ≤ 0 := not_lt.mp hx
    rw [div_le_iff₀ (gap_pos hP)]; linarith
  · unfold upperNoise partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Ici).2
    filter_upwards [component_support P (Set.Ioi 0) measurableSet_Ioi hp] with x hx
    have hx₀ : 0 < x := hx
    rw [le_div_iff₀ (gap_pos hP)]; linarith

def third (ν : Measure ℝ) : ℝ := ∫ x : ℝ, x^3 ∂ν

theorem normalized_third_moment {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p' := p P
    let q := 1-p'
    let v := p'*q
    let ν₀ := lowerNoise P (gap P)
    let ν₁ := upperNoise P (gap P)
    thirdAbsoluteMoment P/(gap P)^3 =
      v*(1-2*v) + 3*v*(second ν₀+second ν₁) - q*third ν₀ + p'*third ν₁ := by
  intro p' q v ν₀ ν₁
  let g := gap P
  have hg := gap_pos hP
  obtain ⟨hp,hq⟩ := hP.sign_partition_masses_ne_zero
  obtain ⟨s₀,s₁⟩ := sign_noise_endpoints hP
  have bounds₀ : (∫ x, |x|^3 ∂(partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
      g^3*(p'^3+3*p'*second ν₀-third ν₀) := by
    have he := partitionNoise_reconstruct_abs_cube P (Set.Ioi 0)ᶜ (-p'*g) g hg.ne'
    change (∫ x, |-p'*g+g*x|^3 ∂ν₀) = _ at he
    have ev : (fun x => |-p'*g+g*x|^3) =ᵐ[ν₀] (fun x => g^3*(p'-x)^3) := by
      filter_upwards [s₀] with x hx
      rw [show -p'*g+g*x = -(g*(p'-x)) by ring, abs_neg,abs_mul,abs_of_pos hg,
        abs_of_nonneg (sub_nonneg.mpr hx),mul_pow]
    rw [integral_congr_ae ev,integral_const_mul,
      integral_sub_cube_of_centered ν₀ (partitionNoise_integrable P _ hq hP.integrable_id _ _)
        (partitionNoise_integrable_sq P _ hq hP.integrable_id hP.integrable_sq _ _)
        (partitionNoise_integrable_cube P _ hq hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _)
        (noise_means hP).1] at he
    exact he.symm
  have bounds₁ : (∫ x, |x|^3 ∂(partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
      g^3*(q^3+3*q*second ν₁+third ν₁) := by
    have he := partitionNoise_reconstruct_abs_cube P (Set.Ioi 0) (-p'*g+g) g hg.ne'
    change (∫ x, |-p'*g+g+g*x|^3 ∂ν₁) = _ at he
    have ev : (fun x => |-p'*g+g+g*x|^3) =ᵐ[ν₁] (fun x => g^3*(q+x)^3) := by
      filter_upwards [s₁] with x hx
      rw [show -p'*g+g+g*x = g*(q+x) by dsimp [q]; ring, abs_mul,abs_of_pos hg,
        abs_of_nonneg (show 0 ≤ q+x by change -q ≤ x at hx; linarith),mul_pow]
    rw [integral_congr_ae ev,integral_const_mul,
      integral_add_cube_of_centered ν₁ (partitionNoise_integrable P _ hp hP.integrable_id _ _)
        (partitionNoise_integrable_sq P _ hp hP.integrable_id hP.integrable_sq _ _)
        (partitionNoise_integrable_cube P _ hp hP.integrable_id hP.integrable_sq hP.integrable_abs_cube _ _)
        (noise_means hP).2] at he
    exact he.symm
  have partition := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_abs_cube
  rw [bounds₀,bounds₁] at partition
  have hw : (P (Set.Ioi 0)ᶜ : ℝ)+p' = 1 := by
    dsimp only [p',p]; exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  symm at partition
  change thirdAbsoluteMoment P = _ at partition
  rw [show (P (Set.Ioi 0)ᶜ : ℝ) = q by dsimp [q]; linarith only [hw]] at partition
  apply (div_eq_iff (pow_ne_zero 3 hg.ne')).mpr
  change thirdAbsoluteMoment P = _*g^3
  dsimp only [v,q] at partition ⊢
  change thirdAbsoluteMoment P = (1-p')* _+p'*_ at partition
  linear_combination partition

end Sharp.IidCounts
