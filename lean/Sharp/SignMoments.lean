module

public import Sharp.IidCounts
public import BerryEsseen.Probability.SignPartition
public import BerryEsseen.Probability.PartitionSecondMoments
public import BerryEsseen.Probability.CommonNoiseVariance

/-! Choose the gap between the actual two sign-conditional means. For a
standardized law, the resulting count noise is centered and its second
moment uses k upper-cluster summands and n-k lower-cluster summands. -/

@[expose] public section
noncomputable section
open MeasureTheory BerryEsseen BerryEsseen.Mixture
namespace Sharp.IidCounts

def meanOn (P : ProbabilityMeasure ℝ) (S : Set ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(partitionComponent P S : Measure ℝ)

def gap (P : ProbabilityMeasure ℝ) : ℝ := meanOn P (Set.Ioi 0) - meanOn P (Set.Ioi 0)ᶜ

theorem gap_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) : 0 < gap P :=
  hP.sign_component_mean_gap_pos

/-- Standardization identifies the centers used to represent the CDF with
the true conditional means, also for marginals with an atom at zero. -/
theorem centers {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    -(p P)*gap P = meanOn P (Set.Ioi 0)ᶜ ∧ -(p P)*gap P + gap P = meanOn P (Set.Ioi 0) := by
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + p P = 1 := by
    unfold p
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1-p P := by linarith
  have hm := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_id
  rw [hP.mean_zero, hq] at hm
  change (1-p P)*meanOn P (Set.Ioi 0)ᶜ + p P*meanOn P (Set.Ioi 0) = 0 at hm
  unfold gap
  constructor <;> linarith only [hm]

def second (ν : Measure ℝ) : ℝ := ∫ x : ℝ, x^2 ∂ν

theorem noise_means {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x, x ∂lowerNoise P (gap P)) = 0 ∧ (∫ x, x ∂upperNoise P (gap P)) = 0 := by
  obtain ⟨hp,hq⟩ := hP.sign_partition_masses_ne_zero
  constructor
  · unfold lowerNoise
    rw [(centers hP).1]
    exact integral_partitionNoise_centered P _ hq hP.integrable_id _
  · unfold upperNoise
    rw [(centers hP).2]
    exact integral_partitionNoise_centered P _ hp hP.integrable_id _

/-- Variance in the count coordinate: the Bernoulli variance plus the
two components' weighted conditional variances. -/
def totalVariance (P : ProbabilityMeasure ℝ) : ℝ :=
  p P*(1-p P) + (1-p P)*second (lowerNoise P (gap P)) + p P*second (upperNoise P (gap P))

/-- In the units of the original marginal the total variance is one.
This identifies the denominator of the Gaussian CDF in the fixed-jump test. -/
theorem gap_sq_mul_total {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    gap P ^ 2 * totalVariance P = 1 := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  let g := gap P
  let a := -(p P)*g
  have hlo := partitionNoise_second_moment P (Set.Ioi 0)ᶜ hq hP.integrable_id hP.integrable_sq a g (gap_pos hP).ne'
  have hhi := partitionNoise_second_moment P (Set.Ioi 0) hp hP.integrable_id hP.integrable_sq (a+g) g (gap_pos hP).ne'
  change g^2 * second (lowerNoise P g) = _ - 2*a*meanOn P (Set.Ioi 0)ᶜ + a^2 at hlo
  change g^2 * second (upperNoise P g) = _ - 2*(a+g)*meanOn P (Set.Ioi 0) + (a+g)^2 at hhi
  rw [← (centers hP).1] at hlo
  rw [← (centers hP).2] at hhi
  have hm := integral_marginal_partition P (Set.Ioi 0) measurableSet_Ioi hP.integrable_sq
  rw [hP.second_moment_one] at hm
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + p P = 1 := by
    unfold p; exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  rw [show (P (Set.Ioi 0)ᶜ : ℝ) = 1-p P by linarith] at hm
  change (1-p P)*_ + p P*_ = 1 at hm
  dsimp only [totalVariance]
  dsimp only [a] at hlo hhi
  change g^2*(p P*(1-p P) + (1-p P)*second (lowerNoise P g) + p P*second (upperNoise P g)) = 1
  linear_combination hm + (1-p P)*hlo + p P*hhi

theorem gaussian_coordinate {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) {H u : ℝ} (hphase : (k : ℝ)+u = n*p P + H/gap P) :
    H/Real.sqrt n = (k+u-n*p P)/Real.sqrt (n*totalVariance P) := by
  have hg := gap_pos hP
  have hv := gap_sq_mul_total hP
  have hw : 0 < totalVariance P := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (gap P)) h
    linarith
  have hroot : gap P * Real.sqrt (totalVariance P) = 1 := by
    have hsq : (gap P * Real.sqrt (totalVariance P))^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hw.le, hv]
    nlinarith only [hsq, mul_nonneg hg.le (Real.sqrt_nonneg (totalVariance P))]
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hraw : k+u-n*p P = H/gap P := by linarith only [hphase]
  rw [hraw, Real.sqrt_mul (Nat.cast_nonneg n)]
  field_simp [hg.ne', hs.ne', (Real.sqrt_pos.mpr hw).ne']
  linear_combination H*hroot

/-- All integrability and centering hypotheses used by the outgoing square,
and its exact second moment, derived from the standardized marginal. -/
theorem count_moments {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hk : k ≤ n) (c : ℝ) :
    let g := gap P
    let μ := law P g n
    let X := fun ω : Fin n → ℝ × ℝ => noise k ω/c
    Integrable X μ ∧ Integrable (fun ω => X ω^2) μ ∧ (∫ ω, X ω ∂μ) = 0 ∧
      (∫ ω, X ω^2 ∂μ) = ((n-k : ℕ)*second (lowerNoise P g) + k*second (upperNoise P g))/c^2 := by
  let g := gap P
  let μ := law P g n
  let ν₀ := lowerNoise P g
  let ν₁ := upperNoise P g
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  have sq₀ : Integrable (fun x : ℝ => x^2) ν₀ :=
    partitionNoise_integrable_sq P _ hq hP.integrable_id hP.integrable_sq _ _
  have sq₁ : Integrable (fun x : ℝ => x^2) ν₁ :=
    partitionNoise_integrable_sq P _ hp hP.integrable_id hP.integrable_sq _ _
  obtain ⟨mean₀,mean₁⟩ := noise_means hP
  let Y (i : Fin n) (ω : Fin n → ℝ × ℝ) := if i.val < k then (ω i).2 else (ω i).1
  have hLp (i : Fin n) : MemLp (Y i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (show Measurable (Y i) by dsimp [Y]; split <;> fun_prop).aestronglyMeasurable).2
    dsimp only [Y]
    split
    · exact (pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable sq₁
    · exact (pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable sq₀
  have hsum : MemLp (noise (n := n) k) 2 μ := memLp_finsetSum Finset.univ (fun i _ => hLp i)
  have hzero (i : Fin n) : (∫ ω, Y i ω ∂μ) = 0 := by
    dsimp only [Y]
    split
    · have h := pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have he := integral_map (f := fun x : ℝ => x) h.aemeasurable (by fun_prop)
      rw [h.map_eq] at he
      exact he.symm.trans mean₁
    · have h := pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have he := integral_map (f := fun x : ℝ => x) h.aemeasurable (by fun_prop)
      rw [h.map_eq] at he
      exact he.symm.trans mean₀
  refine ⟨(hsum.integrable (by norm_num)).div_const c, ?_, ?_, ?_⟩
  · simpa only [div_pow] using hsum.integrable_sq.div_const (c^2)
  · rw [integral_div]
    change (∫ ω, ∑ i, Y i ω ∂μ)/c = 0
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp [hzero]
  · simp only [div_pow, integral_div]
    exact congrArg (fun t : ℝ => t/c^2) (commonNoiseSum_second_moment ν₀ ν₁ sq₀ sq₁ mean₀ mean₁ n k hk)

end Sharp.IidCounts
