module

public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Certificates.FiniteBaseCerts
public import BerryEsseen.Probability.ContaminationEvent
public import BerryEsseen.Probability.PositiveReduction
public import BerryEsseen.Probability.TruncatedSumMoments

/-!
# One-Sided Cantelli Bounds and Universal All-Law Kolmogorov Enclosures

This module proves the one-sided closed-CDF Cantelli inequality for centered
finite-variance probability laws on `ℝ`, retaining closed-event semantics at
threshold atoms (`Set.Iic t`), together with a self-contained universal upper
bound `kolmogorovDistance P n ≤ 271 / 500` (`= 0.542 < 11 / 20`) valid for every
standardized iid marginal `P` and every positive sample size `0 < n`:

1. **General variance Cantelli inequality:**
   `closedCDF_le_cantelli_of_var : closedCDF μ (-d) ≤ V / (V + d^2)` for `0 ≤ d`,
   `0 ≤ V`, `0 < V + d^2`, centered `μ`, and `∫ y^2 ∂μ ≤ V`.
2. **Unit-variance and raw-sum Cantelli inequalities:**
   `closedCDF_le_cantelli_neg : closedCDF μ t ≤ 1 / (1 + t^2)` (`t ≤ 0`), and
   `StandardizedLaw.rawSumCDF_le_cantelli_neg : rawSumCDF P n H ≤ n / (n + H^2)`
   (`0 < n`, `H ≤ 0`).
3. **Universal Kolmogorov distance bound (`kolmogorovDistance ≤ 271 / 500`):**
   Using the exact cubic Positivstellensatz identity
   `(1 + z^2) * (521 / 500 - (2 / 5) * z) - 1 =
      ((2 / 5) * (1 - z) + 233 / 500) * (z - 11 / 50)^2 + (1 / 2500) * z + 107 / 1250000`
   on `z = -x ∈ [0, 1]`, every centered unit-variance law satisfies
   `closedCDF μ x - gaussianCDF x < 271 / 500` across all `x : ℝ`. Applying this
   to `normalizedSumLaw P n` and its reflection proves
   `kolmogorovDistance P n ≤ 271 / 500` (`< 11 / 20`) for all `0 < n`.
4. **Unconditional large-`ρ` score bounds (without `Shevtsova 2013`):**
   - At `n = 2` and `19 / 10 ≤ thirdAbsoluteMoment P` (in particular `2 ≤ ρ`):
     `normalizedScore P 2 < finiteConstK2` (`= 2 * √2 / 7`).
   - At `n = 3` and `23 / 10 ≤ thirdAbsoluteMoment P`:
     `normalizedScore P 3 < finiteConstK3` (`= 59 * √3 / 250`).
   - At any `0 < n` with `(5420 / 4097) * √n < thirdAbsoluteMoment P`:
     `normalizedScore P n < 4097 / 10000 < esseenConstant`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Closed-CDF expectation of `Set.indicator (Set.Iic t) 1` and general Cantelli -/

/-- The integral of the closed-ray indicator `(Set.Iic t).indicator 1` against a real
measure equals `closedCDF μ t`, preserving closed-event mass at `t`. -/
theorem integral_indicator_Iic_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ y : ℝ, (Set.Iic t).indicator (fun _ => (1 : ℝ)) y ∂μ) = closedCDF μ t := by
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  rfl

/-- Pointwise quadratic majorant of the closed ray `y ≤ -d`:
for `0 ≤ d`, `0 ≤ V`, and `0 < V + d^2`,
`(Set.Iic (-d)).indicator 1 y ≤ (V - d * y)^2 / (V + d^2)^2` for all `y : ℝ`. -/
theorem indicator_Iic_neg_le_cantelli_quad {V d : ℝ}
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hpos : 0 < V + d ^ 2) (y : ℝ) :
    (Set.Iic (-d)).indicator (fun _ => (1 : ℝ)) y ≤ (V - d * y) ^ 2 / (V + d ^ 2) ^ 2 := by
  by_cases hy : y ≤ -d
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
    rw [le_div_iff₀ (sq_pos_of_pos hpos), one_mul]
    have hdy : d ^ 2 ≤ -d * y := by nlinarith
    have hlin : V + d ^ 2 ≤ V - d * y := by linarith
    nlinarith
  · rw [Set.indicator_of_notMem (show y ∉ Set.Iic (-d) from hy)]
    positivity

/-- General one-sided closed-CDF Cantelli bound for any centered finite-variance
probability measure `μ`: if `∫ y ∂μ = 0` and `∫ y^2 ∂μ ≤ V` (`0 ≤ V`, `0 ≤ d`,
`0 < V + d^2`), then `closedCDF μ (-d) ≤ V / (V + d^2)`. -/
theorem closedCDF_le_cantelli_of_var (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable (fun y : ℝ => y) μ)
    (hsq : Integrable (fun y : ℝ => y ^ 2) μ)
    (hmean : (∫ y : ℝ, y ∂μ) = 0)
    {V d : ℝ} (hV : 0 ≤ V) (hd : 0 ≤ d) (hpos : 0 < V + d ^ 2)
    (hvar : (∫ y : ℝ, y ^ 2 ∂μ) ≤ V) :
    closedCDF μ (-d) ≤ V / (V + d ^ 2) := by
  rw [← integral_indicator_Iic_one μ (-d)]
  have hind_int : Integrable ((Set.Iic (-d)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hquad_eq :
      (fun y : ℝ => (V - d * y) ^ 2 / (V + d ^ 2) ^ 2) =
        fun y : ℝ =>
          (V ^ 2 / (V + d ^ 2) ^ 2) -
            (2 * V * d / (V + d ^ 2) ^ 2) * y +
            (d ^ 2 / (V + d ^ 2) ^ 2) * y ^ 2 := by
    funext y
    ring
  have hquad_int : Integrable (fun y : ℝ => (V - d * y) ^ 2 / (V + d ^ 2) ^ 2) μ := by
    rw [hquad_eq]
    exact ((integrable_const _).sub (hid.const_mul _)).add (hsq.const_mul _)
  have hmono := integral_mono hind_int hquad_int
    (indicator_Iic_neg_le_cantelli_quad hV hd hpos)
  have hint_eval :
      (∫ y : ℝ, (V - d * y) ^ 2 / (V + d ^ 2) ^ 2 ∂μ) =
        (V ^ 2 + d ^ 2 * ∫ y : ℝ, y ^ 2 ∂μ) / (V + d ^ 2) ^ 2 := by
    rw [hquad_eq]
    have h1 : Integrable (fun y : ℝ => (V ^ 2 / (V + d ^ 2) ^ 2) -
        (2 * V * d / (V + d ^ 2) ^ 2) * y) μ :=
      (integrable_const _).sub (hid.const_mul _)
    have h2 : Integrable (fun y : ℝ => (d ^ 2 / (V + d ^ 2) ^ 2) * y ^ 2) μ :=
      hsq.const_mul _
    rw [integral_add h1 h2, integral_sub (integrable_const _) (hid.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hmean]
    ring
  rw [hint_eval] at hmono
  refine hmono.trans ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
  have hd2_var : d ^ 2 * (∫ y : ℝ, y ^ 2 ∂μ) ≤ d ^ 2 * V :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg d)
  nlinarith

/-- Unit-second-moment Cantelli inequality: for any centered probability measure `μ`
with `∫ y^2 ∂μ ≤ 1` and any `t ≤ 0`, `closedCDF μ t ≤ 1 / (1 + t^2)`. -/
theorem closedCDF_le_cantelli_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable (fun y : ℝ => y) μ)
    (hsq : Integrable (fun y : ℝ => y ^ 2) μ)
    (hmean : (∫ y : ℝ, y ∂μ) = 0)
    (hvar : (∫ y : ℝ, y ^ 2 ∂μ) ≤ 1)
    {t : ℝ} (ht : t ≤ 0) :
    closedCDF μ t ≤ 1 / (1 + t ^ 2) := by
  have h := closedCDF_le_cantelli_of_var μ hid hsq hmean
    (by norm_num : (0 : ℝ) ≤ 1) (show 0 ≤ -t by linarith) (by positivity) hvar
  simpa [neg_neg, neg_sq] using h

/-- One-sided Cantelli bound for a single standardized law `P` at `t ≤ 0`. -/
theorem StandardizedLaw.closedCDF_le_cantelli_neg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {t : ℝ} (ht : t ≤ 0) :
    closedCDF (P : Measure ℝ) t ≤ 1 / (1 + t ^ 2) :=
  BerryEsseen.closedCDF_le_cantelli_neg (P : Measure ℝ)
    hP.integrable_id hP.integrable_sq hP.mean_zero hP.second_moment_one.le ht

/-- One-sided Cantelli bound for `normalizedSumLaw P n` (`0 < n`) at `t ≤ 0`. -/
theorem StandardizedLaw.closedCDF_normalizedSumLaw_le_cantelli_neg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≤ 0) :
    closedCDF (normalizedSumLaw P n) t ≤ 1 / (1 + t ^ 2) :=
  BerryEsseen.closedCDF_le_cantelli_neg (normalizedSumLaw P n)
    (integrable_id_normalizedSumLaw hP n)
    (integrable_sq_normalizedSumLaw hP n)
    (integral_id_normalizedSumLaw hP n)
    (integral_sq_normalizedSumLaw hP n hn).le ht

/-- Raw-threshold Cantelli bound `rawSumCDF P n H ≤ n / (n + H^2)` for `0 < n` and `H ≤ 0`
(`j:finite:n123`, lines 2296 and 2313). -/
theorem StandardizedLaw.rawSumCDF_le_cantelli_neg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {H : ℝ} (hH : H ≤ 0) :
    rawSumCDF P n H ≤ (n : ℝ) / ((n : ℝ) + H ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have ht : H / Real.sqrt (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hH hsqrt_pos.le
  have hc := hP.closedCDF_normalizedSumLaw_le_cantelli_neg hn ht
  rw [closedCDF_normalizedSumLaw_raw P n hn H] at hc
  change rawSumCDF P n H ≤ 1 / (1 + (H / Real.sqrt (n : ℝ)) ^ 2) at hc
  refine hc.trans (le_of_eq ?_)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  rw [div_pow, hsq]
  have hden1 : (n : ℝ) ≠ 0 := hnR.ne'
  have hden2 : (n : ℝ) + H ^ 2 ≠ 0 := by positivity
  field_simp [hden1, hden2]

/-! ## 2. Universal all-law Kolmogorov bound `kolmogorovDistance P n ≤ 271 / 500` -/

private theorem cantelli_gaussian_cubic_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < (1 + z ^ 2) * ((521 / 500 : ℝ) - (2 / 5) * z) - 1 := by
  have hid :
      (1 + z ^ 2) * ((521 / 500 : ℝ) - (2 / 5) * z) - 1 =
        ((2 / 5 : ℝ) * (1 - z) + 233 / 500) * (z - 11 / 50) ^ 2 +
          (1 / 2500) * z + 107 / 1250000 := by
    ring
  rw [hid]
  have h1z : 0 ≤ 1 - z := by linarith
  have hw : 0 ≤ (2 / 5 : ℝ) * (1 - z) + 233 / 500 := by positivity
  have hsq : 0 ≤ ((2 / 5 : ℝ) * (1 - z) + 233 / 500) * (z - 11 / 50) ^ 2 :=
    mul_nonneg hw (sq_nonneg _)
  have hlin : 0 ≤ (1 / 2500 : ℝ) * z := mul_nonneg (by norm_num) hz0
  linarith

private theorem gaussianCDF_neg_ge_linear {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) - (2 / 5) * z ≤ gaussianCDF (-z) := by
  have hsub := gaussianCDF_sub_eq_integral (-z) 0
  rw [gaussianCDF_zero_eq_half] at hsub
  have hint1 : IntervalIntegrable (gaussianPDFReal 0 1) volume (-z) 0 :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ => (2 / 5 : ℝ)) volume (-z) 0 :=
    intervalIntegrable_const
  have hpdf_le : ∀ s : ℝ, gaussianPDFReal 0 1 s ≤ (2 / 5 : ℝ) := fun s => by
    rw [gaussianPDFReal_std_eq s]
    have hexp : Real.exp (-s ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    have h1 : gaussianPDFReal 0 1 0 * Real.exp (-s ^ 2 / 2) ≤ gaussianPDFReal 0 1 0 * 1 :=
      mul_le_mul_of_nonneg_left hexp (gaussianPDFReal_nonneg 0 1 0)
    linarith [certConstPhi0_upper]
  have hmono :
      (∫ s in (-z)..(0 : ℝ), gaussianPDFReal 0 1 s) ≤
        ∫ s in (-z)..(0 : ℝ), (2 / 5 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun s _ => hpdf_le s
  have hconst : (∫ s in (-z)..(0 : ℝ), (2 / 5 : ℝ)) = (2 / 5 : ℝ) * z := by
    simp
    ring
  linarith

/-- For every centered probability measure `μ` with `∫ y^2 ∂μ ≤ 1` and every real
threshold `x`, the positive signed closed-CDF discrepancy satisfies
`closedCDF μ x - gaussianCDF x < 271 / 500` (`= 0.542 < 11 / 20`). -/
theorem closedCDF_sub_gaussianCDF_lt_271_div_500
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable (fun y : ℝ => y) μ)
    (hsq : Integrable (fun y : ℝ => y ^ 2) μ)
    (hmean : (∫ y : ℝ, y ∂μ) = 0)
    (hvar : (∫ y : ℝ, y ^ 2 ∂μ) ≤ 1)
    (x : ℝ) :
    closedCDF μ x - gaussianCDF x < (271 / 500 : ℝ) := by
  by_cases hx0 : 0 ≤ x
  · have hμ1 : closedCDF μ x ≤ 1 := measureReal_le_one
    have hg0 : (1 / 2 : ℝ) ≤ gaussianCDF x := by
      have hm := gaussianCDF_mono hx0
      rwa [gaussianCDF_zero_eq_half] at hm
    linarith
  · have hx0' : x < 0 := lt_of_not_ge hx0
    by_cases hx1 : x < -1
    · have hc := closedCDF_le_cantelli_neg μ hid hsq hmean hvar hx0'.le
      have hden : (2 : ℝ) < 1 + x ^ 2 := by nlinarith
      have hc2 : 1 / (1 + x ^ 2) < (1 / 2 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hg_nn : 0 ≤ gaussianCDF x := gaussianCDF_nonneg x
      linarith
    · have hx1' : -1 ≤ x := le_of_not_gt hx1
      have hz0 : 0 ≤ -x := by linarith
      have hz1 : -x ≤ 1 := by linarith
      have hc := closedCDF_le_cantelli_neg μ hid hsq hmean hvar hx0'.le
      have hg_lin := gaussianCDF_neg_ge_linear hz0
      rw [neg_neg] at hg_lin
      have hpos := cantelli_gaussian_cubic_pos hz0 hz1
      have hden : 0 < 1 + (-x) ^ 2 := by positivity
      have hdiv : 1 / (1 + x ^ 2) < (521 / 500 : ℝ) - (2 / 5) * (-x) := by
        have hsq_eq : 1 + x ^ 2 = 1 + (-x) ^ 2 := by ring
        rw [hsq_eq, div_lt_iff₀ hden]
        linarith
      linarith

/-- Universal all-law Kolmogorov distance bound `kolmogorovDistance P n ≤ 271 / 500`
(`= 0.542`), valid for every `StandardizedLaw P` and every `0 < n` with no support or
moment-cap assumption. -/
theorem StandardizedLaw.kolmogorovDistance_le_271_div_500
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) :
    kolmogorovDistance P n ≤ (271 / 500 : ℝ) := by
  apply csSup_le (Set.range_nonempty (cdfError P n))
  rintro _ ⟨x, rfl⟩
  apply cdfError_le_of_positive_bounds P n x (271 / 500 : ℝ)
  · exact (closedCDF_sub_gaussianCDF_lt_271_div_500 (normalizedSumLaw P n)
      (integrable_id_normalizedSumLaw hP n)
      (integrable_sq_normalizedSumLaw hP n)
      (integral_id_normalizedSumLaw hP n)
      (integral_sq_normalizedSumLaw hP n hn).le x).le
  · exact (closedCDF_sub_gaussianCDF_lt_271_div_500 (normalizedSumLaw (reflectedLaw P) n)
      (integrable_id_normalizedSumLaw hP.reflected n)
      (integrable_sq_normalizedSumLaw hP.reflected n)
      (integral_id_normalizedSumLaw hP.reflected n)
      (integral_sq_normalizedSumLaw hP.reflected n hn).le (-x)).le

/-- Convenient `11 / 20 = 0.55` corollary of `kolmogorovDistance_le_271_div_500`. -/
theorem StandardizedLaw.kolmogorovDistance_le_eleven_twentieths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) :
    kolmogorovDistance P n ≤ (11 / 20 : ℝ) :=
  (hP.kolmogorovDistance_le_271_div_500 hn).trans (by norm_num)

/-! ## 3. Second signed moment bound `|∫ x * |x| ∂P| ≤ 1` and unconditional large-`ρ` bounds -/

/-- For every `StandardizedLaw P`, `|∫ x * |x| ∂P| ≤ 1`. -/
theorem StandardizedLaw.abs_integral_mul_abs_le_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    |∫ x : ℝ, x * |x| ∂(P : Measure ℝ)| ≤ 1 := by
  calc
    |∫ x : ℝ, x * |x| ∂(P : Measure ℝ)|
        ≤ ∫ x : ℝ, ‖x * |x|‖ ∂(P : Measure ℝ) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => x * |x|)
    _ = ∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          have hx : ‖x * |x|‖ = |x| ^ 2 := by
            rw [Real.norm_eq_abs, abs_mul, abs_abs, sq]
          rw [hx, sq_abs]
    _ = 1 := hP.second_moment_one

/-- Unconditional two-summand large-`ρ` exclusion (`19 / 10 ≤ ρ`, covering `2 ≤ ρ`
with margin and eliminating `Shevtsova 2013` at `n = 2`):
`normalizedScore P 2 < finiteConstK2` (`= 2 * √2 / 7`). -/
theorem StandardizedLaw.normalizedScore_two_lt_finiteConstK2_of_19_div_10_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : (19 / 10 : ℝ) ≤ thirdAbsoluteMoment P) :
    normalizedScore P 2 < finiteConstK2 := by
  unfold normalizedScore finiteConstK2
  have hpos_ρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hk := hP.kolmogorovDistance_le_271_div_500 (by decide : 0 < 2)
  have hsqrt2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Nat.cast_ofNat, div_lt_div_iff₀ hpos_ρ (by norm_num)]
  have h1 : Real.sqrt 2 * kolmogorovDistance P 2 * 7 ≤ Real.sqrt 2 * (271 / 500) * 7 := by
    nlinarith
  have h2 : Real.sqrt 2 * (271 / 500 : ℝ) * 7 < 2 * Real.sqrt 2 * (19 / 10) := by
    nlinarith
  have h3 : 2 * Real.sqrt 2 * (19 / 10 : ℝ) ≤ 2 * Real.sqrt 2 * thirdAbsoluteMoment P := by
    nlinarith
  linarith

/-- Unconditional three-summand large-`ρ` exclusion (`23 / 10 ≤ ρ`):
`normalizedScore P 3 < finiteConstK3` (`= 59 * √3 / 250`). -/
theorem StandardizedLaw.normalizedScore_three_lt_finiteConstK3_of_23_div_10_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : (23 / 10 : ℝ) ≤ thirdAbsoluteMoment P) :
    normalizedScore P 3 < finiteConstK3 := by
  unfold normalizedScore finiteConstK3
  have hpos_ρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hk := hP.kolmogorovDistance_le_271_div_500 (by decide : 0 < 3)
  have hsqrt3 : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Nat.cast_ofNat, div_lt_div_iff₀ hpos_ρ (by norm_num)]
  have h1 : Real.sqrt 3 * kolmogorovDistance P 3 * 250 ≤ Real.sqrt 3 * (271 / 500) * 250 := by
    nlinarith
  have h2 : Real.sqrt 3 * (271 / 500 : ℝ) * 250 < 59 * Real.sqrt 3 * (23 / 10) := by
    nlinarith
  have h3 : 59 * Real.sqrt 3 * (23 / 10 : ℝ) ≤ 59 * Real.sqrt 3 * thirdAbsoluteMoment P := by
    nlinarith
  linarith

/-- Universal large-`ρ` Fourier-cap exclusion at any positive sample size `0 < n`:
whenever `(5420 / 4097) * √n < thirdAbsoluteMoment P`,
`normalizedScore P n < 4097 / 10000` (and hence `< esseenConstant`). -/
theorem StandardizedLaw.normalizedScore_lt_fourier_cap_of_cantelli
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n)
    (hρ : (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < thirdAbsoluteMoment P) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  unfold normalizedScore
  have hpos_ρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hk := hP.kolmogorovDistance_le_271_div_500 hn
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [div_lt_iff₀ hpos_ρ]
  have h1 : Real.sqrt (n : ℝ) * kolmogorovDistance P n ≤ Real.sqrt (n : ℝ) * (271 / 500) :=
    mul_le_mul_of_nonneg_left hk hsqrtn.le
  linarith

end BerryEsseen
