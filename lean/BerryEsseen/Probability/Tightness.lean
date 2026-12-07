module

public import BerryEsseen.Probability.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sequences

/-!
# Tightness of standardized laws

The unit second moment gives a common Chebyshev bound, so the entire class of
standardized laws is tight. Prokhorov then supplies a weakly convergent
subsequence. Its limit is only asserted to be a probability measure here:
preservation of mean and variance needs the additional common third-moment
bound supplied separately by the attainment argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BerryEsseen

/-- Chebyshev's bound for an actual standardized marginal. -/
theorem StandardizedLaw.measureReal_abs_gt_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {K : ℝ} (hK : 0 < K) :
    (P : Measure ℝ).real {x | K < |x|} ≤ 1 / K ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := (P : Measure ℝ)) (f := fun x : ℝ => x ^ 2)
    (Filter.Eventually.of_forall fun x => sq_nonneg x) hP.integrable_sq (K ^ 2)
  rw [hP.second_moment_one] at hm
  have hsub : {x : ℝ | K < |x|} ⊆ {x : ℝ | K ^ 2 ≤ x ^ 2} := by
    intro x hx
    change K < |x| at hx
    change K ^ 2 ≤ x ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ hK.le hx.le 2
  apply (le_div_iff₀ (sq_pos_of_pos hK)).2
  calc
    (P : Measure ℝ).real {x | K < |x|} * K ^ 2
      ≤ (P : Measure ℝ).real {x | K ^ 2 ≤ x ^ 2} * K ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg K)
    _ ≤ 1 := by simpa [mul_comm] using hm

/-- Tightness needs only the unit second moment, not a common cubic ceiling. -/
theorem isTightMeasureSet_standardizedLaws :
    IsTightMeasureSet
      ((fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) ''
        {P : ProbabilityMeasure ℝ | StandardizedLaw P}) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hδpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let K : ℝ := 1 + (δ : ℝ)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [inv_nonneg.mpr hδpos.le]
  have hδK : (δ : ℝ) * K = δ + 1 := by
    dsimp [K]
    rw [mul_add, mul_one, mul_inv_cancel₀ hδpos.ne']
  have hbound : 1 / K ^ 2 ≤ (δ : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hK)).2
    nlinarith [mul_nonneg hδpos.le (mul_nonneg hK.le (sub_nonneg.mpr hK1))]
  refine ⟨Icc (-K) K, isCompact_Icc, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  have hset : (Icc (-K) K)ᶜ = {x : ℝ | K < |x|} := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le]
  rw [hset]
  have hb := (hP.measureReal_abs_gt_le hK).trans hbound
  calc
    (P : Measure ℝ) {x | K < |x|}
      = ENNReal.ofReal ((P : Measure ℝ).real {x | K < |x|}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hb
    _ ≤ ε := by simpa using hδε.le

/-- Prokhorov compactness for the closure of the standardized-law class.
The closure can contain laws of smaller variance. -/
theorem isCompact_closure_standardizedLaws :
    IsCompact (closure {P : ProbabilityMeasure ℝ | StandardizedLaw P}) := by
  exact isCompact_closure_of_isTightMeasureSet isTightMeasureSet_standardizedLaws

/-- Every sequence of standardized laws has a weakly convergent subsequence.
No moment property of the limiting law is asserted without an extra bound. -/
theorem exists_tendsto_subseq_of_standardized (P : ℕ → ProbabilityMeasure ℝ)
    (hP : ∀ j, StandardizedLaw (P j)) :
    ∃ Q : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  obtain ⟨Q, _, φ, hφ, hlim⟩ := isCompact_closure_standardizedLaws.tendsto_subseq
    (fun j => subset_closure (hP j))
  exact ⟨Q, φ, hφ, hlim⟩

end BerryEsseen
