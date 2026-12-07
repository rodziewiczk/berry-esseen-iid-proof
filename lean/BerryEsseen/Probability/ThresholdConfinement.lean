module

public import BerryEsseen.Probability.Tightness
public import BerryEsseen.Probability.WeakSum
public import BerryEsseen.Probability.TargetScore
public import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Compact threshold ranges for positive scores

For fixed sample size, the normalized sum laws form a tight family by weak
continuity and Prokhorov compactness. Together with tightness of the Gaussian,
this makes positive CDF discrepancies uniformly small on both distant rays.
A fixed positive score cutoff therefore confines the threshold and bounds
the third absolute moment. No attained law is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BerryEsseen

open Mixture

private def sumGaussianFamily (n : ℕ) : Set (ProbabilityMeasure ℝ) :=
  (fun P => normalizedSumProbabilityLaw P n) ''
      closure {P : ProbabilityMeasure ℝ | StandardizedLaw P} ∪ {standardGaussian}

private theorem sumGaussianFamily_compact (n : ℕ) : IsCompact (sumGaussianFamily n) := by
  exact (isCompact_closure_standardizedLaws.image
    (continuous_normalizedSumProbabilityLaw n)).union (isCompact_singleton)

/-- Both the iid sum laws and the Gaussian have uniformly small distant tails. -/
theorem exists_uniform_sum_gaussian_tail_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
        (normalizedSumLaw P n).real {y : ℝ | R < |y|} ≤ ε) ∧
      (gaussianReal 0 1).real {y : ℝ | R < |y|} ≤ ε := by
  have ht := isTightMeasureSet_of_isCompact_closure
    (S := sumGaussianFamily n)
    (by simpa only [(sumGaussianFamily_compact n).isClosed.closure_eq] using
      sumGaussianFamily_compact n)
  have hlim := tendsto_measure_norm_gt_of_isTightMeasureSet ht
  obtain ⟨R₀, hR₀⟩ := ENNReal.tendsto_atTop_zero.mp hlim
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hb (Q : ProbabilityMeasure ℝ) (hQ : Q ∈ sumGaussianFamily n) :
      (Q : Measure ℝ).real {y : ℝ | R < |y|} ≤ ε := by
    have hi : (Q : Measure ℝ) {y : ℝ | R < ‖y‖} ≤ ENNReal.ofReal ε := by
      refine le_trans ?_ (hR₀ R (le_max_left _ _))
      exact le_iSup_of_le (i := (Q : Measure ℝ))
        (le_iSup_of_le (i := ⟨Q, hQ, rfl⟩) le_rfl)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    simpa only [Measure.real, Real.norm_eq_abs, ENNReal.toReal_ofReal hε.le] using hr
  refine ⟨R, hR, ?_, ?_⟩
  · intro P hP
    simpa only [coe_normalizedSumProbabilityLaw] using
      hb (normalizedSumProbabilityLaw P n) (Or.inl ⟨P, subset_closure hP, rfl⟩)
  · exact hb standardGaussian (Or.inr rfl)

/-- A positive lower score bound forces an upper bound on the third moment. -/
theorem thirdAbsoluteMoment_le_of_positiveCdfScore_ge
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} {x a : ℝ} (ha : 0 < a) (hscore : a ≤ positiveCdfScore P n x) :
    thirdAbsoluteMoment P ≤ Real.sqrt (n : ℝ) / a := by
  have hdisc : closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤ 1 := by
    have hf : closedCDF (normalizedSumLaw P n) x ≤ 1 := measureReal_le_one
    have hg : 0 ≤ gaussianCDF x := measureReal_nonneg
    linarith
  have hs : a ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P :=
    hscore.trans (mul_le_of_le_one_right (div_nonneg (Real.sqrt_nonneg _)
      hP.thirdAbsoluteMoment_pos.le) hdisc)
  have hm := (le_div_iff₀ hP.thirdAbsoluteMoment_pos).mp hs
  exact (le_div_iff₀ ha).mpr (by nlinarith)

/-- Positive scores bounded below cannot escape to either threshold tail. -/
theorem exists_threshold_bound_of_positiveCdfScore_ge
    (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      ∀ x : ℝ, a ≤ positiveCdfScore P n x → x ∈ Icc (-R) R := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let ε : ℝ := a / (2 * Real.sqrt (n : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K, hK, hsum, hgauss⟩ := exists_uniform_sum_gaussian_tail_bound n hε
  refine ⟨K + 1, by linarith, ?_⟩
  intro P hP x hscore
  have hdisc_lower : a / Real.sqrt (n : ℝ) ≤
      closedCDF (normalizedSumLaw P n) x - gaussianCDF x := by
    have h := (le_div_iff₀ hP.thirdAbsoluteMoment_pos).mp
      (show a ≤ Real.sqrt (n : ℝ) *
        (closedCDF (normalizedSumLaw P n) x - gaussianCDF x) /
          thirdAbsoluteMoment P from by simpa [positiveCdfScore, div_mul_eq_mul_div] using hscore)
    apply (div_le_iff₀ hs).mpr
    nlinarith [hP.thirdAbsoluteMoment_ge_one]
  have hsmall : ε < a / Real.sqrt (n : ℝ) := by
    dsimp [ε]
    apply div_lt_div_of_pos_left ha hs
    linarith
  constructor
  · by_contra hx
    have hx : x < -(K + 1) := lt_of_not_ge hx
    have htail : closedCDF (normalizedSumLaw P n) x ≤ ε := by
      refine (measureReal_mono ?_).trans (hsum P hP)
      intro y hy
      change y ≤ x at hy
      change K < |y|
      have := neg_le_abs y
      linarith
    have hg : 0 ≤ gaussianCDF x := measureReal_nonneg
    linarith
  · by_contra hx
    have hx : K + 1 < x := lt_of_not_ge hx
    have htail : 1 - gaussianCDF x ≤ ε := by
      unfold gaussianCDF closedCDF
      rw [← probReal_compl_eq_one_sub measurableSet_Iic]
      refine (measureReal_mono ?_).trans hgauss
      intro y hy
      change ¬y ≤ x at hy
      change K < |y|
      have := le_abs_self y
      linarith
    have hf : closedCDF (normalizedSumLaw P n) x ≤ 1 := measureReal_le_one
    linarith

end BerryEsseen
