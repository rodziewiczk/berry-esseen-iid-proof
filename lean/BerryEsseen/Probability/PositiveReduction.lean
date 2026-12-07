module

public import BerryEsseen.Probability.Reflection
public import BerryEsseen.Probability.TargetScore
public import BerryEsseen.Targets

/-!
# Reduction to positive closed-CDF errors, including atoms

Reflection turns a negative closed-CDF error into a positive closed-CDF
error at least as large. The inequality, rather than a pointwise equality,
is essential at an atom. As the standardized-law class is closed under
reflection and the third absolute moment is unchanged, the supremum over
positive signed scores is exactly the existing optimal constant.

These are reductions of the upper-bound problem. They do not prove its
numerical bound or attain its supremum.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open BerryEsseen.Mixture

namespace BerryEsseen

/-- Reflection dominates the negative closed-CDF error. -/
theorem negative_error_le_reflected_positive (P : ProbabilityMeasure ℝ)
    (n : ℕ) (x : ℝ) :
    gaussianCDF x - closedCDF (normalizedSumLaw P n) x ≤
      closedCDF (normalizedSumLaw (reflectedLaw P) n) (-x) - gaussianCDF (-x) := by
  have h := one_sub_closedCDF_le_reflectedSum_neg P n x
  rw [gaussianCDF_neg]
  linarith

/-- Two positive-error estimates, for a law and its reflection, control the
absolute error at the original threshold. No atomlessness is required. -/
theorem cdfError_le_of_positive_bounds (P : ProbabilityMeasure ℝ)
    (n : ℕ) (x b : ℝ)
    (hpos : closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤ b)
    (href : closedCDF (normalizedSumLaw (reflectedLaw P) n) (-x) - gaussianCDF (-x) ≤ b) :
    cdfError P n x ≤ b := by
  apply abs_le.mpr
  exact ⟨by linarith [negative_error_le_reflected_positive P n x], hpos⟩

/-- At one index, it suffices to bound the positive closed error of every
standardized law. Reflection supplies the other branch with the same rho. -/
theorem fixedIndexUpperBound_iff_positive (n : ℕ) (c : ℝ) :
    FixedIndexUpperBound n c ↔
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
        closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤
          c * thirdAbsoluteMoment P / Real.sqrt (n : ℝ) := by
  constructor
  · intro h P hP x
    exact (le_abs_self _).trans (h P hP x)
  · intro h P hP x
    apply cdfError_le_of_positive_bounds P n x _ (h P hP x)
    simpa only [thirdAbsoluteMoment_reflectedLaw] using h (reflectedLaw P) hP.reflected (-x)

/-- A positive signed score is bounded by the actual absolute-error score. -/
theorem positiveCdfScore_le_normalizedScore (P : ProbabilityMeasure ℝ)
    (hP : StandardizedLaw P) (n : ℕ) (x : ℝ) :
    positiveCdfScore P n x ≤ normalizedScore P n := by
  have hs : 0 ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P :=
    div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le
  calc
    positiveCdfScore P n x ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P * cdfError P n x :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hs
    _ ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P * kolmogorovDistance P n :=
      mul_le_mul_of_nonneg_left (cdfError_le_kolmogorovDistance P n x) hs
    _ = normalizedScore P n := by unfold normalizedScore; ring

/-- The actual absolute point score is controlled by the two positive signed
scores. At an atom, reflection may strictly increase the relevant error. -/
theorem absolute_point_score_le_max_positive (P : ProbabilityMeasure ℝ)
    (hP : StandardizedLaw P) (n : ℕ) (x : ℝ) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P * cdfError P n x ≤
      max (positiveCdfScore P n x) (positiveCdfScore (reflectedLaw P) n (-x)) := by
  have hs : 0 ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P :=
    div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le
  have hm := mul_le_mul_of_nonneg_left (negative_error_le_reflected_positive P n x) hs
  unfold positiveCdfScore
  rw [thirdAbsoluteMoment_reflectedLaw]
  unfold cdfError
  rcases le_total 0 (closedCDF (normalizedSumLaw P n) x - gaussianCDF x) with h | h
  · rw [abs_of_nonneg h]
    exact le_max_left _ _
  · rw [abs_of_nonpos h]
    apply le_trans ?_ (le_max_right _ _)
    nlinarith only [hm]

/-- For positive sample size, the manuscript's normalized target is equivalent
to a bound on all positive signed scores. -/
theorem fixedIndexUpperBound_iff_positiveCdfScore_le (n : ℕ) (hn : 0 < n) (c : ℝ) :
    FixedIndexUpperBound n c ↔
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
        positiveCdfScore P n x ≤ c := by
  rw [fixedIndexUpperBound_iff_positive]
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  constructor
  · intro h P hP x
    have hb := (le_div_iff₀ hs).mp (h P hP x)
    unfold positiveCdfScore
    rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
    nlinarith only [hb]
  · intro h P hP x
    have hb := h P hP x
    unfold positiveCdfScore at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos] at hb
    apply (le_div_iff₀ hs).mpr
    nlinarith only [hb]

/-- The fixed-index supremum is bounded precisely when all positive signed
scores are bounded. No maximizing law is assumed to exist. -/
theorem optimalConstant_le_iff_positiveCdfScore_le (n : ℕ) (hn : 0 < n) (c : ℝ) :
    optimalConstant n ≤ c ↔
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
        positiveCdfScore P n x ≤ c :=
  (fixedIndexUpperBound_iff_optimalConstant_le n hn c).symm.trans
    (fixedIndexUpperBound_iff_positiveCdfScore_le n hn c)

/-- All actual positive closed-CDF scores at one index. -/
def positiveScoreSet (n : ℕ) : Set ℝ :=
  {c | ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧
    ∃ x : ℝ, c = positiveCdfScore P n x}

theorem positiveScoreSet_nonempty (n : ℕ) : (positiveScoreSet n).Nonempty :=
  ⟨positiveCdfScore standardGaussian n 0, standardGaussian, standardGaussian_standardized, 0, rfl⟩

theorem positiveScoreSet_bddAbove (n : ℕ) : BddAbove (positiveScoreSet n) := by
  refine ⟨Real.sqrt (n : ℝ), ?_⟩
  rintro y ⟨P, hP, x, rfl⟩
  exact (positiveCdfScore_le_normalizedScore P hP n x).trans (hP.normalizedScore_le_sqrt n)

/-- The exact positive-score representation used before ratio attainment.
This equality of suprema does not establish their attainment. -/
theorem optimalConstant_eq_sSup_positiveScoreSet (n : ℕ) (hn : 0 < n) :
    optimalConstant n = sSup (positiveScoreSet n) := by
  apply le_antisymm
  · apply (optimalConstant_le_iff_positiveCdfScore_le n hn _).mpr
    intro P hP x
    exact le_csSup (positiveScoreSet_bddAbove n) ⟨P, hP, x, rfl⟩
  · apply csSup_le (positiveScoreSet_nonempty n)
    rintro y ⟨P, hP, x, rfl⟩
    exact (positiveCdfScore_le_normalizedScore P hP n x).trans
      (normalizedScore_le_optimalConstant hP n)

/-- Reformulation of the open sharp target using positive closed scores.
The universal numerical bound on the right is still an obligation. -/
theorem sharpUpperBound_iff_positiveCdfScore_le :
    SharpUpperBound ↔ ∀ n : ℕ, 0 < n →
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
        positiveCdfScore P n x ≤ esseenConstant := by
  constructor
  · intro h n hn
    exact (fixedIndexUpperBound_iff_positiveCdfScore_le n hn esseenConstant).mp (h n hn)
  · intro h n hn
    exact (fixedIndexUpperBound_iff_positiveCdfScore_le n hn esseenConstant).mpr (h n hn)

end BerryEsseen
