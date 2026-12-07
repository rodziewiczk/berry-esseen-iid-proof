module

public import BerryEsseen.Certificates.OneSummandDualCerts
public import BerryEsseen.Probability.CantelliBound

/-!
# Unconditional Sharp Berry–Esseen Bound at One Summand (`n = 1`)

This module proves the complete, unconditional `n = 1` case of Theorem `j:finite:n123`:

- `StandardizedLaw.closedCDF_sub_gaussianCDF_le_two_fifths_rho`:
  for every `StandardizedLaw P` and every `x : ℝ`,
  `closedCDF (P : Measure ℝ) x - gaussianCDF x ≤ (2 / 5) * thirdAbsoluteMoment P`.
- `fixedIndexUpperBound_one_two_fifths : FixedIndexUpperBound 1 (2 / 5)`
- `optimalConstant_one_le_two_fifths : optimalConstant 1 ≤ 2 / 5`
- `optimalConstant_one_lt_esseenConstant : optimalConstant 1 < esseenConstant`
- `fixedIndexUpperBound_one_esseenConstant : FixedIndexUpperBound 1 esseenConstant`
- `StandardizedLaw.kolmogorovDistance_one_le`
- `StandardizedLaw.normalizedScore_one_le_two_fifths`
- `StandardizedLaw.normalizedScore_one_lt_esseenConstant`

No bounded-support, atomlessness, higher-moment, or external-literature assumption is used:
- on `[-2, 1]`, expectation of the kernel-verified 150-cell dual cubic majorant
  (`n1_dual_cover_pointwise`) cancels the first and second moments;
- on `(-∞, -2]`, Cantelli (`StandardizedLaw.closedCDF_le_cantelli_neg`) bounds
  `closedCDF P x ≤ 1 / (1 + x^2) ≤ 1 / 5 ≤ (2 / 5) * thirdAbsoluteMoment P`;
- on `[1, ∞)`, `1 - gaussianCDF x ≤ 1 - gaussianCDF 1 < 2 / 5 ≤ (2 / 5) * thirdAbsoluteMoment P`;
- reflection (`fixedIndexUpperBound_iff_positive`) handles the negative closed-CDF branch,
  retaining closed-event mass at threshold atoms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Positive closed-CDF error bound at one summand (`j:finite:n123`, lines 2241–2251):
for every `StandardizedLaw P` and every `x : ℝ`,
`closedCDF (P : Measure ℝ) x - gaussianCDF x ≤ (2 / 5) * thirdAbsoluteMoment P`. -/
theorem StandardizedLaw.closedCDF_sub_gaussianCDF_le_two_fifths_rho
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (x : ℝ) :
    closedCDF (P : Measure ℝ) x - gaussianCDF x ≤ (2 / 5 : ℝ) * thirdAbsoluteMoment P := by
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  by_cases hxl : x < -2
  · have hc := hP.closedCDF_le_cantelli_neg (by linarith : x ≤ 0)
    have hden : (5 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
    have hc5 : 1 / (1 + x ^ 2) ≤ (1 / 5 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hg0 : 0 ≤ gaussianCDF x := gaussianCDF_nonneg x
    linarith
  · by_cases hxr : 1 < x
    · have hF1 : closedCDF (P : Measure ℝ) x ≤ 1 := measureReal_le_one
      have hg_mono : gaussianCDF 1 ≤ gaussianCDF x := gaussianCDF_mono hxr.le
      have htail := one_sub_gaussianCDF_one_lt_two_fifths
      linarith
    · have hx_mem : x ∈ Set.Icc (-2 : ℝ) 1 := ⟨le_of_not_gt hxl, le_of_not_gt hxr⟩
      obtain ⟨b, L_a, u, v, hxb, hLa, hpoly⟩ := n1_dual_cover_pointwise hx_mem
      have hind_le :
          ∀ y : ℝ,
            (Set.Iic b).indicator (fun _ => (1 : ℝ)) y ≤
              (L_a - v) + u * y + v * y ^ 2 + (2 / 5 : ℝ) * |y| ^ 3 := fun y => by
        linarith [hpoly y]
      have hint_lhs : Integrable ((Set.Iic b).indicator (fun _ => (1 : ℝ))) (P : Measure ℝ) :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      have hint_12 : Integrable (fun y : ℝ => (L_a - v) + u * y) (P : Measure ℝ) :=
        (integrable_const (L_a - v)).add (hP.integrable_id.const_mul u)
      have hint_123 : Integrable (fun y : ℝ => ((L_a - v) + u * y) + v * y ^ 2) (P : Measure ℝ) :=
        hint_12.add (hP.integrable_sq.const_mul v)
      have hint_rhs :
          Integrable
            (fun y : ℝ => (L_a - v) + u * y + v * y ^ 2 + (2 / 5 : ℝ) * |y| ^ 3)
            (P : Measure ℝ) :=
        hint_123.add (hP.integrable_abs_cube.const_mul (2 / 5 : ℝ))
      have hmono := integral_mono hint_lhs hint_rhs hind_le
      rw [integral_indicator_Iic_one (P : Measure ℝ) b] at hmono
      have hrhs_eval :
          (∫ y : ℝ, (L_a - v) + u * y + v * y ^ 2 + (2 / 5 : ℝ) * |y| ^ 3 ∂(P : Measure ℝ)) =
            L_a + (2 / 5 : ℝ) * thirdAbsoluteMoment P := by
        rw [integral_add hint_123 (hP.integrable_abs_cube.const_mul (2 / 5 : ℝ)),
          integral_add hint_12 (hP.integrable_sq.const_mul v),
          integral_add (integrable_const (L_a - v)) (hP.integrable_id.const_mul u),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hP.mean_zero, hP.second_moment_one]
        unfold thirdAbsoluteMoment
        ring
      rw [hrhs_eval] at hmono
      have hF_mono : closedCDF (P : Measure ℝ) x ≤ closedCDF (P : Measure ℝ) b :=
        measureReal_mono (Set.Iic_subset_Iic.mpr hxb)
      linarith

/-- Unconditional sharp fixed-index upper bound `FixedIndexUpperBound 1 (2 / 5)`
(`j:finite:n123`). -/
theorem fixedIndexUpperBound_one_two_fifths : FixedIndexUpperBound 1 (2 / 5) := by
  rw [fixedIndexUpperBound_iff_positive]
  intro P hP x
  rw [normalizedSumLaw_one, Nat.cast_one, Real.sqrt_one, div_one]
  exact hP.closedCDF_sub_gaussianCDF_le_two_fifths_rho x

/-- Unconditional supremum bound `C₁ = optimalConstant 1 ≤ 2 / 5` (`j:finite:n123`). -/
theorem optimalConstant_one_le_two_fifths : optimalConstant 1 ≤ (2 / 5 : ℝ) :=
  (fixedIndexUpperBound_iff_optimalConstant_le 1 (by decide) (2 / 5)).mp
    fixedIndexUpperBound_one_two_fifths

/-- Unconditional strict supremum margin `C₁ = optimalConstant 1 < esseenConstant`
(`j:finite:n123`). -/
theorem optimalConstant_one_lt_esseenConstant : optimalConstant 1 < esseenConstant :=
  optimalConstant_one_le_two_fifths.trans_lt two_fifths_lt_esseenConstant

/-- Unconditional sharp fixed-index upper bound `FixedIndexUpperBound 1 esseenConstant`
(the `n = 1` case of `SharpUpperBound` in `Targets.lean`). -/
theorem fixedIndexUpperBound_one_esseenConstant : FixedIndexUpperBound 1 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 1 (by decide) esseenConstant).mpr
    optimalConstant_one_lt_esseenConstant.le

/-- Unconditional one-summand Kolmogorov distance bound
`kolmogorovDistance P 1 ≤ (2 / 5) * thirdAbsoluteMoment P`. -/
theorem StandardizedLaw.kolmogorovDistance_one_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    kolmogorovDistance P 1 ≤ (2 / 5 : ℝ) * thirdAbsoluteMoment P := by
  apply csSup_le (Set.range_nonempty (cdfError P 1))
  rintro _ ⟨x, rfl⟩
  have h := fixedIndexUpperBound_one_two_fifths P hP x
  simpa [Real.sqrt_one] using h

/-- Unconditional one-summand normalized score bound `normalizedScore P 1 ≤ 2 / 5`. -/
theorem StandardizedLaw.normalizedScore_one_le_two_fifths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    normalizedScore P 1 ≤ (2 / 5 : ℝ) :=
  (normalizedScore_le_optimalConstant hP 1).trans optimalConstant_one_le_two_fifths

/-- Unconditional strict one-summand score bound `normalizedScore P 1 < esseenConstant`. -/
theorem StandardizedLaw.normalizedScore_one_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    normalizedScore P 1 < esseenConstant :=
  hP.normalizedScore_one_le_two_fifths.trans_lt two_fifths_lt_esseenConstant

end BerryEsseen
