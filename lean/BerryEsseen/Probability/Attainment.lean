module

public import BerryEsseen.Probability.MaximizingSequence
public import BerryEsseen.Probability.ThresholdConfinement
public import BerryEsseen.Probability.RatioLimit

/-!
# Attainment of the optimal positive closed-CDF ratio

This is the existence part of manuscript `j:core:attainment`. A maximizing
sequence stays above a fixed positive score. Its thresholds and third moments
are therefore bounded. Extract their limits, then extract a weak limit of the
marginals. The moment and closed-event limit theorems prove that the limit
attains the original supremum over all standardized laws.

Compact support and the contact inequalities are NOT conclusions of this
module. Those require the subsequent contamination and support arguments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set BerryEsseen.Mixture
open scoped Topology

namespace BerryEsseen

/-- The optimal constant is attained by an actual standardized marginal and
a finite normalized closed threshold, for every positive sample size. -/
theorem exists_positiveCdfScore_eq_optimalConstant (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧
      ∃ x : ℝ, positiveCdfScore P n x = optimalConstant n := by
  obtain ⟨Ps, xs, hPs, hscore, _, hlim⟩ := exists_positiveCdfScore_maximizing_sequence n hn
  have ha : 0 < optimalConstant n / 2 := half_pos (optimalConstant_pos n hn)
  obtain ⟨R, _, hR⟩ := exists_threshold_bound_of_positiveCdfScore_ge n hn ha
  let M := Real.sqrt (n : ℝ) / (optimalConstant n / 2)
  have hparams (j : ℕ) :
      (xs j, thirdAbsoluteMoment (Ps j)) ∈ (Icc (-R) R) ×ˢ (Icc 1 M) := by
    exact ⟨hR (Ps j) (hPs j) (xs j) (hscore j),
      (hPs j).thirdAbsoluteMoment_ge_one,
      thirdAbsoluteMoment_le_of_positiveCdfScore_ge (hPs j) ha (hscore j)⟩
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hparams
  obtain ⟨P, ψ, hψ, hweak⟩ := exists_tendsto_subseq_of_standardized (Ps ∘ φ)
    (fun j => hPs (φ j))
  have hscorelim := hlim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hx := (continuous_fst.tendsto v).comp (hv.comp hψ.tendsto_atTop)
  have hrho := (continuous_snd.tendsto v).comp (hv.comp hψ.tendsto_atTop)
  obtain ⟨hP, heq, _⟩ := maximizing_limit_attains_and_preserves_thirdMoment
    (fun j => hPs (φ (ψ j))) hn hweak hx hrho hscorelim
  exact ⟨P, hP, v.1, heq⟩

/-- The law attaining the positive point score also attains the original
Kolmogorov-distance score. No strict upper bound follows from this alone. -/
theorem exists_normalizedScore_eq_optimalConstant (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧
      normalizedScore P n = optimalConstant n := by
  obtain ⟨P, hP, x, hx⟩ := exists_positiveCdfScore_eq_optimalConstant n hn
  refine ⟨P, hP, le_antisymm (normalizedScore_le_optimalConstant hP n) ?_⟩
  rw [← hx]
  exact positiveCdfScore_le_normalizedScore P hP n x

/-- The same attained ratio in the manuscript's raw-sum threshold notation. -/
theorem exists_rawRatio_eq_optimalConstant (n : ℕ) (hn : 0 < n) :
    ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ ∃ H : ℝ,
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        ((Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
          {sample | (∑ i : Fin n, sample i) ≤ H} -
            gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n := by
  obtain ⟨P, hP, x, hx⟩ := exists_positiveCdfScore_eq_optimalConstant n hn
  refine ⟨P, hP, x * Real.sqrt (n : ℝ), ?_⟩
  rw [← closedCDF_normalizedSumLaw_raw P n hn]
  simpa only [positiveCdfScore,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'] using hx

end BerryEsseen
