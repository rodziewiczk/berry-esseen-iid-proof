module

public import BerryEsseen.Certificates.DirectSupportChecker
public import BerryEsseen.Probability.SignNormalization

/-!
# The Signed Fifth-Index Positive Corner (`Proposition j:finite:gapfree5-result`)

Formalizes Subsection `j:finite:gapfree5` (`main.tex`, lines 3060–3091):

1. **Exact sign-partition moment and conditional-variance identities**
   (retaining threshold atoms and atoms at `0`):
   For every `StandardizedLaw P` with positive-label mass `p = (P (Set.Ioi 0) : ℝ)`,
   complementary mass `q = (P (Set.Ioi 0)ᶜ : ℝ) = 1 - p`, and half-absolute mean
   `m = halfAbsMean P`,
   - `Mixture.signCenter P = -m / q`,
   - `Mixture.signGap P = m / (p * q)` (so `h = p * q / m = (Mixture.signGap P)⁻¹`),
   - `m ^ 2 ≤ p * q`,
   - `∫ x^2 ∂Mixture.negativeSignNoise P = p^2 * (q * negSecondMoment P / m^2 - 1)`,
   - `∫ x^2 ∂Mixture.positiveSignNoise P = q^2 * (p * posSecondMoment P / m^2 - 1)`,
   - `(1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) ≤ m`,
   - `m ^ 2 / posSecondMoment P ≤ p ≤ 1 - m ^ 2 / negSecondMoment P`.
2. **Conditional Cantelli majorant (`equation j:finite:gapfree-bound`):**
   With `gapfreeCantelliTerm V d = 1` (`d ≤ 0`) and `V / (V + d^2)` (`0 < d`), retaining
   `gapfreeCantelliTerm 0 0 = 1` at threshold atoms, every `StandardizedLaw P`, sample size
   `n : ℕ`, and raw threshold `t : ℝ` satisfy `rawSumCDF_le_gapfree_cantelli`. Specializing
   to `n = 5` gives equation `j:finite:gapfree-bound`
   (`StandardizedLaw.rawScore_five_le_gapfreeFiveScoreMajorant` and
   `StandardizedLaw.positiveCdfScore_five_le_gapfreeFiveScoreMajorant`).
3. **Proposition `j:finite:gapfree5-result` (`The positive corner`):**
   Across the 12 closed `β`-slabs covering `[17 / 50, 35139006743001 / 10^14]` at
   `477 / 400 ≤ thirdAbsoluteMoment P ≤ 6 / 5`, pure-`DInterval` adaptive `(p, z)` box
   bisection (`1,414` kernel-checked leaves on `z ∈ [0, 5]`, `2` leaves on `z ≤ 0`) plus
   an elementary Mills tail bound on `z ≥ 5` prove that both `gapfreeFiveScoreMajorant P t`
   and `Mixture.positiveCdfScore P 5 x` are strictly below `4097 / 10000 < esseenConstant`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

/-! ## 1. Truncated Cantelli Term `T(V, d)` -/

/-- Truncated one-sided Cantelli factor `T(V, d)` (`main.tex`, line 3064):
`1` for `d ≤ 0` (retaining `T(0, 0) = 1` at threshold atoms) and `V / (V + d^2)` for `0 < d`. -/
def gapfreeCantelliTerm (V d : ℝ) : ℝ :=
  if d ≤ 0 then 1 else V / (V + d ^ 2)

@[simp] theorem gapfreeCantelliTerm_of_nonpos (V : ℝ) {d : ℝ} (hd : d ≤ 0) :
    gapfreeCantelliTerm V d = 1 := by
  simp [gapfreeCantelliTerm, hd]

@[simp] theorem gapfreeCantelliTerm_zero_zero :
    gapfreeCantelliTerm 0 0 = 1 := by
  simp [gapfreeCantelliTerm]

theorem gapfreeCantelliTerm_nonneg {V : ℝ} (hV : 0 ≤ V) (d : ℝ) :
    0 ≤ gapfreeCantelliTerm V d := by
  unfold gapfreeCantelliTerm
  split_ifs with hd
  · norm_num
  · have hd' : 0 < d := lt_of_not_ge hd
    positivity

theorem gapfreeCantelliTerm_le_one {V : ℝ} (hV : 0 ≤ V) (d : ℝ) :
    gapfreeCantelliTerm V d ≤ 1 := by
  unfold gapfreeCantelliTerm
  split_ifs with hd
  · exact le_rfl
  · have hd' : 0 < d := lt_of_not_ge hd
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg d]

/-- Monotone lower bound on the Cantelli savings `1 - T(V, d) = d^2 / (V + d^2)` when
`0 ≤ V ≤ Vhi` and `0 < s ≤ d^2` (`0 < d`). -/
theorem one_sub_gapfreeCantelliTerm_ge {V Vhi d s : ℝ}
    (hV : 0 ≤ V) (hVhi : V ≤ Vhi) (hs_pos : 0 < s) (hd_pos : 0 < d) (hs_le : s ≤ d ^ 2) :
    s / (Vhi + s) ≤ 1 - gapfreeCantelliTerm V d := by
  have hd_not : ¬ d ≤ 0 := not_le.mpr hd_pos
  unfold gapfreeCantelliTerm
  rw [ite_eq_right hd_not]
  have hden1 : 0 < Vhi + s := by linarith
  have hden2 : 0 < V + d ^ 2 := by positivity
  have hsub : 1 - V / (V + d ^ 2) = d ^ 2 / (V + d ^ 2) := by
    field_simp [hden2.ne']
    ring
  rw [hsub, div_le_div_iff₀ hden1 hden2]
  have h1 : s * V ≤ d ^ 2 * V := mul_le_mul_of_nonneg_right hs_le hV
  have h2 : d ^ 2 * V ≤ d ^ 2 * Vhi := mul_le_mul_of_nonneg_left hVhi (sq_nonneg d)
  nlinarith

/-! ## 2. Exact Sign-Partition Moment and Variance Identities -/

private theorem probMeasure_coe_eq_measureReal (P : ProbabilityMeasure ℝ) (S : Set ℝ) :
    (P S : ℝ) = (P : Measure ℝ).real S := by
  rw [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

private theorem mass_mul_integral_partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (f : ℝ → ℝ) :
    (P S : ℝ) * (∫ x, f x ∂(Mixture.partitionComponent P S : Measure ℝ)) =
      ∫ x in S, f x ∂(P : Measure ℝ) := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ)
    (Mixture.mass_smul_partitionComponent P S)
  rw [integral_smul_nnreal_measure] at h
  simpa only [NNReal.smul_def, smul_eq_mul] using h

/-- Positive sign-partition weights `0 < p`, `0 < q`, and `p + q = 1`. -/
theorem StandardizedLaw.signMass_pos_and_add_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < (P (Set.Ioi 0) : ℝ) ∧
      0 < (P (Set.Ioi 0)ᶜ : ℝ) ∧
      (P (Set.Ioi 0) : ℝ) + (P (Set.Ioi 0)ᶜ : ℝ) = 1 := by
  obtain ⟨hp, hq⟩ := hP.sign_partition_masses_ne_zero
  have hpR : 0 < (P (Set.Ioi 0) : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hp
  have hqR : 0 < (P (Set.Ioi 0)ᶜ : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hq
  have hsum : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  exact ⟨hpR, hqR, by linarith⟩

/-- `Mixture.signCenter P = -halfAbsMean P / q`, including when `P` carries an atom at `0`. -/
theorem StandardizedLaw.signCenter_eq_neg_halfAbsMean_div_negMass {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Mixture.signCenter P = -halfAbsMean P / (P (Set.Ioi 0)ᶜ : ℝ) := by
  obtain ⟨_, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  have hm := mass_mul_integral_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x)
  change (P (Set.Ioi 0)ᶜ : ℝ) * Mixture.signCenter P =
    ∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ) at hm
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero rfl] at hm
  have hneg := hP.integral_neg_Iio_eq_halfAbsMean
  rw [integral_neg] at hneg
  rw [eq_div_iff hq_pos.ne']
  linarith

/-- `Mixture.signGap P = halfAbsMean P / (p * q)` (`h = p * q / m = (signGap P)⁻¹`,
`main.tex`, line 3062). -/
theorem StandardizedLaw.signGap_eq_halfAbsMean_div_prod {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Mixture.signGap P =
      halfAbsMean P / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) := by
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  have hc1 := Mixture.signCenter_eq_neg_gap_mul_prob hP
  have hc2 := hP.signCenter_eq_neg_halfAbsMean_div_negMass
  have heq : -Mixture.signGap P * (P (Set.Ioi 0) : ℝ) =
      -halfAbsMean P / (P (Set.Ioi 0)ᶜ : ℝ) := hc1.symm.trans hc2
  rw [eq_div_iff (mul_pos hp_pos hq_pos).ne']
  have hmul : (-Mixture.signGap P * (P (Set.Ioi 0) : ℝ)) * (P (Set.Ioi 0)ᶜ : ℝ) =
      -halfAbsMean P := by
    rw [heq, div_mul_cancel₀ _ hq_pos.ne']
  linarith

/-- Variance decomposition yields `m^2 ≤ p * q` (`main.tex`, line 3062), including when `P`
carries an atom at `0`. -/
theorem StandardizedLaw.halfAbsMean_sq_le_signMass_prod {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 ≤ (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) := by
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  have hvar := Mixture.signGap_sq_mul_variance hP
  have hbud := Mixture.signNoiseBudget_nonneg P
  have hg_nn : 0 ≤ Mixture.signGap P ^ 2 := sq_nonneg _
  have hle1 : Mixture.signGap P ^ 2 * ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) ≤ 1 := by
    nlinarith
  rw [hP.signGap_eq_halfAbsMean_div_prod, div_pow] at hle1
  have hpq_pos : 0 < (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) := mul_pos hp_pos hq_pos
  have hmul := mul_le_mul_of_nonneg_right hle1 hpq_pos.le
  have hsimp :
      halfAbsMean P ^ 2 / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) ^ 2 *
          ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) *
          ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) =
        halfAbsMean P ^ 2 := by
    field_simp [hpq_pos.ne']
  linarith

/-- Exact formula `v_0 = p^2 * (q * a_- / m^2 - 1)` for the negative sign-noise variance
(`main.tex`, line 3063), valid even when `P` has an atom at `0`. -/
theorem StandardizedLaw.negativeSignNoise_second_moment_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (P (Set.Ioi 0) : ℝ) ^ 2 *
        ((P (Set.Ioi 0)ᶜ : ℝ) * negSecondMoment P / halfAbsMean P ^ 2 - 1) := by
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  obtain ⟨_, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have h0 := Mixture.partitionNoise_second_moment P (Set.Ioi 0)ᶜ hq_ne
    hP.integrable_id hP.integrable_sq (Mixture.signCenter P) (Mixture.signGap P)
    (Mixture.signGap_pos hP).ne'
  change Mixture.signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) -
      2 * Mixture.signCenter P * Mixture.signCenter P + Mixture.signCenter P ^ 2 at h0
  have hq_sq := mass_mul_integral_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x ^ 2)
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num)] at hq_sq
  change (P (Set.Ioi 0)ᶜ : ℝ) *
      (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
    negSecondMoment P at hq_sq
  have hcomp_sq :
      (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
        negSecondMoment P / (P (Set.Ioi 0)ᶜ : ℝ) := by
    rw [eq_div_iff hq_pos.ne']
    linarith
  rw [hcomp_sq, hP.signCenter_eq_neg_halfAbsMean_div_negMass,
    hP.signGap_eq_halfAbsMean_div_prod] at h0
  have hp_ne : (P (Set.Ioi 0) : ℝ) ≠ 0 := hp_pos.ne'
  have hq_ne' : (P (Set.Ioi 0)ᶜ : ℝ) ≠ 0 := hq_pos.ne'
  have hm_ne : halfAbsMean P ≠ 0 := hm_pos.ne'
  have hfac :
      (halfAbsMean P / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ))) ^ 2 *
          ((P (Set.Ioi 0) : ℝ) ^ 2 *
            ((P (Set.Ioi 0)ᶜ : ℝ) * negSecondMoment P / halfAbsMean P ^ 2 - 1)) =
        negSecondMoment P / (P (Set.Ioi 0)ᶜ : ℝ) -
          2 * (-halfAbsMean P / (P (Set.Ioi 0)ᶜ : ℝ)) *
            (-halfAbsMean P / (P (Set.Ioi 0)ᶜ : ℝ)) +
          (-halfAbsMean P / (P (Set.Ioi 0)ᶜ : ℝ)) ^ 2 := by
    field_simp [hp_ne, hq_ne', hm_ne]
    ring
  have hg2_pos :
      0 < (halfAbsMean P / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ))) ^ 2 := by
    positivity
  nlinarith

/-- Exact formula `v_1 = q^2 * (p * a_+ / m^2 - 1)` for the positive sign-noise variance
(`main.tex`, line 3063), valid even when `P` has an atom at `0`. -/
theorem StandardizedLaw.positiveSignNoise_second_moment_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      (P (Set.Ioi 0)ᶜ : ℝ) ^ 2 *
        ((P (Set.Ioi 0) : ℝ) * posSecondMoment P / halfAbsMean P ^ 2 - 1) := by
  obtain ⟨hp_pos, hq_pos, hsum⟩ := hP.signMass_pos_and_add_one
  obtain ⟨hp_ne, _⟩ := hP.sign_partition_masses_ne_zero
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have h1 := Mixture.partitionNoise_second_moment P (Set.Ioi 0) hp_ne
    hP.integrable_id hP.integrable_sq (Mixture.signCenter P + Mixture.signGap P)
    (Mixture.signGap P) (Mixture.signGap_pos hP).ne'
  have hmean :
      (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        Mixture.signCenter P + Mixture.signGap P := by
    unfold Mixture.signGap
    ring
  change Mixture.signGap P ^ 2 * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) -
      2 * (Mixture.signCenter P + Mixture.signGap P) *
        (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) +
      (Mixture.signCenter P + Mixture.signGap P) ^ 2 at h1
  rw [hmean] at h1
  have hp_sq := mass_mul_integral_partitionComponent P (Set.Ioi 0) (fun x => x ^ 2)
  change (P (Set.Ioi 0) : ℝ) *
      (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
    posSecondMoment P at hp_sq
  have hcomp_sq :
      (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        posSecondMoment P / (P (Set.Ioi 0) : ℝ) := by
    rw [eq_div_iff hp_pos.ne']
    linarith
  have hpos_mean :
      Mixture.signCenter P + Mixture.signGap P = halfAbsMean P / (P (Set.Ioi 0) : ℝ) := by
    rw [hP.signCenter_eq_neg_halfAbsMean_div_negMass, hP.signGap_eq_halfAbsMean_div_prod]
    have hq_eq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
    have hp_ne' : (P (Set.Ioi 0) : ℝ) ≠ 0 := hp_pos.ne'
    have hq_ne' : (P (Set.Ioi 0)ᶜ : ℝ) ≠ 0 := hq_pos.ne'
    field_simp [hp_ne', hq_ne']
    linarith
  rw [hcomp_sq, hpos_mean, hP.signGap_eq_halfAbsMean_div_prod] at h1
  have hp_ne' : (P (Set.Ioi 0) : ℝ) ≠ 0 := hp_pos.ne'
  have hq_ne' : (P (Set.Ioi 0)ᶜ : ℝ) ≠ 0 := hq_pos.ne'
  have hm_ne : halfAbsMean P ≠ 0 := hm_pos.ne'
  have hfac :
      (halfAbsMean P / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ))) ^ 2 *
          ((P (Set.Ioi 0)ᶜ : ℝ) ^ 2 *
            ((P (Set.Ioi 0) : ℝ) * posSecondMoment P / halfAbsMean P ^ 2 - 1)) =
        posSecondMoment P / (P (Set.Ioi 0) : ℝ) -
          2 * (halfAbsMean P / (P (Set.Ioi 0) : ℝ)) * (halfAbsMean P / (P (Set.Ioi 0) : ℝ)) +
          (halfAbsMean P / (P (Set.Ioi 0) : ℝ)) ^ 2 := by
    field_simp [hp_ne', hq_ne', hm_ne]
    ring
  have hg2_pos :
      0 < (halfAbsMean P / ((P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ))) ^ 2 := by
    positivity
  nlinarith

/-- Lower bound `(1 + β^2) / (2 * ρ) ≤ m` (`main.tex`, line 3061). -/
theorem StandardizedLaw.halfAbsMean_ge_of_beta_rho {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) ≤ halfAbsMean P := by
  have hrho_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  rw [div_le_iff₀ (by positivity)]
  have hsum := posThirdMoment_add_negThirdMoment hP
  have h1 := hP.posSecondMoment_sq_le
  have h2 := hP.negSecondMoment_sq_le
  rw [posSecondMoment_eq hP] at h1
  rw [negSecondMoment_eq hP] at h2
  nlinarith

/-- Sign-mass Cauchy–Schwarz enclosure `m^2 / a_+ ≤ p ≤ 1 - m^2 / a_-` (`main.tex`, line 3061),
allowing any atom at `0`. -/
theorem StandardizedLaw.signMass_bounds_of_moments {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 / posSecondMoment P ≤ (P (Set.Ioi 0) : ℝ) ∧
      (P (Set.Ioi 0) : ℝ) ≤ 1 - halfAbsMean P ^ 2 / negSecondMoment P := by
  obtain ⟨hap, han⟩ := hP.pos_and_neg_secondMoment_pos
  obtain ⟨_, _, hsum⟩ := hP.signMass_pos_and_add_one
  have hp_lo : halfAbsMean P ^ 2 / posSecondMoment P ≤ (P (Set.Ioi 0) : ℝ) := by
    rw [probMeasure_coe_eq_measureReal, div_le_iff₀ hap]
    linarith [hP.halfAbsMean_sq_le_pos_prob_mul_second]
  have hq_lo : halfAbsMean P ^ 2 / negSecondMoment P ≤ (P (Set.Ioi 0)ᶜ : ℝ) := by
    rw [probMeasure_coe_eq_measureReal, div_le_iff₀ han]
    have hle : (P : Measure ℝ).real (Set.Iio 0) ≤ (P : Measure ℝ).real (Set.Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hm := mul_le_mul_of_nonneg_right hle han.le
    linarith [hP.halfAbsMean_sq_le_neg_prob_mul_second]
  exact ⟨hp_lo, by linarith⟩

/-! ## 3. Conditional Cantelli Inequality and Equation `j:finite:gapfree-bound` -/

private theorem commonNoiseSum_map_integrable_and_mean_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n j : ℕ) :
    let μ := (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
      (Mixture.positiveSignNoise P) n).map
      (fun ω => commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2))
    Integrable (fun y : ℝ => y) μ ∧ (∫ y : ℝ, y ∂μ) = 0 := by
  set ν₀ := Mixture.negativeSignNoise P
  set ν₁ := Mixture.positiveSignNoise P
  set μPair := Mixture.pairedNoiseLaw ν₀ ν₁ n
  obtain ⟨hInt₀, hInt₁⟩ := Mixture.signNoises_integrable hP
  obtain ⟨hMean₀, hMean₁⟩ := Mixture.signNoises_centered hP
  let X := fun (i : Fin n) (ω : Fin n → ℝ × ℝ) =>
    if i.val < j then (ω i).2 else (ω i).1
  have hX_meas : Measurable (fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)) :=
    measurable_commonNoiseSum (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j
  have hXi_int : ∀ i : Fin n, Integrable (X i) μPair := by
    intro i
    dsimp [X]
    split
    · exact Mixture.integrable_pairedNoiseLaw_snd ν₀ ν₁ n i hInt₁
    · exact Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀
  have hsum_int : Integrable (fun ω => ∑ i : Fin n, X i ω) μPair :=
    integrable_finsetSum _ fun i _ => hXi_int i
  have hmap_int : Integrable (fun y : ℝ => y)
      (μPair.map (fun ω => commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2))) := by
    rw [integrable_map_measure (by fun_prop) hX_meas.aemeasurable]
    exact hsum_int
  refine ⟨hmap_int, ?_⟩
  rw [integral_map hX_meas.aemeasurable (by fun_prop)]
  change (∫ ω, (∑ i : Fin n, X i ω) ∂μPair) = 0
  rw [integral_finsetSum _ fun i _ => hXi_int i]
  refine Finset.sum_eq_zero fun i _ => ?_
  dsimp [X]
  split
  · have hp := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
    have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hMean₁
  · have hp := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
    have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hMean₀

theorem signCountVariance_nonneg (P : ProbabilityMeasure ℝ) (n j : ℕ) :
    0 ≤ Mixture.signCountVariance P n j := by
  unfold Mixture.signCountVariance
  exact add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))

/-- General-`n` conditional Cantelli closed-CDF bound on the common sign-noise space:
retains closed-threshold events and `gapfreeCantelliTerm 0 0 = 1` at atoms. -/
theorem StandardizedLaw.rawSumCDF_le_gapfree_cantelli {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (t : ℝ) :
    let z := (n : ℝ) * (P (Set.Ioi 0) : ℝ) + t / Mixture.signGap P
    rawSumCDF P n t ≤
      ∑ j ∈ Finset.range (n + 1),
        (Mixture.binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P n j) ((j : ℝ) - z) := by
  intro z
  unfold rawSumCDF
  have hg_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  rw [Mixture.original_iid_closedProbability_commonNoise P (Set.Ioi 0) measurableSet_Ioi
    (Mixture.signCenter P) (Mixture.signGap P) hg_pos n t]
  have hz_eq : (t - (n : ℝ) * Mixture.signCenter P) / Mixture.signGap P = z := by
    dsimp [z]
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    field_simp [hg_pos.ne']
    ring
  rw [hz_eq]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hw_nn : 0 ≤ (Mixture.binomialWeight n (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) :=
    NNReal.coe_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  set ν₀ := Mixture.negativeSignNoise P
  set ν₁ := Mixture.positiveSignNoise P
  set μPair := Mixture.pairedNoiseLaw ν₀ ν₁ n
  set V := Mixture.signCountVariance P n j
  have hV_nn : 0 ≤ V := signCountVariance_nonneg P n j
  by_cases hd : (j : ℝ) - z ≤ 0
  · rw [gapfreeCantelliTerm_of_nonpos V hd]
    exact measureReal_le_one
  · have hd_pos : 0 < (j : ℝ) - z := lt_of_not_ge hd
    unfold gapfreeCantelliTerm
    rw [ite_eq_right hd]
    let Sfn := fun ω : Fin n → ℝ × ℝ => commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)
    have hS_meas : Measurable Sfn :=
      measurable_commonNoiseSum (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) j
    let μ := μPair.map Sfn
    have : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hev :
        μPair.real {ω | commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ z} =
          closedCDF μ (-((j : ℝ) - z)) := by
      unfold closedCDF
      rw [map_measureReal_apply hS_meas measurableSet_Iic]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, commonCountPosition]
      constructor <;> intro h <;> linarith
    change μPair.real {ω | commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ z} ≤
      V / (V + ((j : ℝ) - z) ^ 2)
    rw [hev]
    obtain ⟨hid_μ, hmean_μ⟩ := commonNoiseSum_map_integrable_and_mean_zero hP n j
    have hsq_pair : Integrable (fun ω => Sfn ω ^ 2) μPair := by
      obtain ⟨hSq₀, hSq₁⟩ := Mixture.signNoises_integrable_sq hP
      let X := fun (i : Fin n) (ω : Fin n → ℝ × ℝ) =>
        if i.val < j then (ω i).2 else (ω i).1
      have hXm : ∀ i, Measurable (X i) := by
        intro i; dsimp [X]; split <;> fun_prop
      have hXp : ∀ i, MemLp (X i) 2 μPair := by
        intro i
        apply (memLp_two_iff_integrable_sq (hXm i).aestronglyMeasurable).2
        dsimp [X]
        split
        · exact (Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hSq₁
        · exact (Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hSq₀
      have hsum_lp : MemLp (fun ω => ∑ i : Fin n, X i ω) 2 μPair :=
        memLp_finsetSum Finset.univ fun i _ => hXp i
      have hfun : (fun ω => ∑ i : Fin n, X i ω) = Sfn := by
        funext ω; simp [X, Sfn, commonNoiseSum]
      rw [hfun] at hsum_lp
      exact (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mp hsum_lp
    have hsq_μ : Integrable (fun y : ℝ => y ^ 2) μ :=
      (integrable_map_measure (by fun_prop) hS_meas.aemeasurable).mpr hsq_pair
    have hvar_μ : (∫ y : ℝ, y ^ 2 ∂μ) ≤ V := by
      rw [integral_map hS_meas.aemeasurable (by fun_prop)]
      exact (Mixture.sign_commonNoise_second_moment hP n j hj_le).le
    exact closedCDF_le_cantelli_of_var μ hid_μ hsq_μ hmean_μ hV_nn hd_pos.le
      (by positivity) hvar_μ

/-- Right-hand side of equation `j:finite:gapfree-bound` (`main.tex`, line 3068) for a marginal
`P` and raw five-summand threshold `t`. -/
def gapfreeFiveScoreMajorant (P : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  let p := (P (Set.Ioi 0) : ℝ)
  let q := (P (Set.Ioi 0)ᶜ : ℝ)
  let m := halfAbsMean P
  let z := 5 * p + p * q / m * t
  Real.sqrt 5 / thirdAbsoluteMoment P *
    ((∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
      gaussianCDF ((z - 5 * p) * m / (Real.sqrt 5 * p * q)))

/-- **Equation `j:finite:gapfree-bound` (`main.tex`, lines 3066–3070):**
At raw threshold `t`, the five-summand positive signed score is bounded above by
`gapfreeFiveScoreMajorant P t`, retaining `gapfreeCantelliTerm 0 0 = 1` at threshold atoms. -/
theorem StandardizedLaw.rawScore_five_le_gapfreeFiveScoreMajorant {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (t : ℝ) :
    Real.sqrt 5 / thirdAbsoluteMoment P * (rawSumCDF P 5 t - gaussianCDF (t / Real.sqrt 5)) ≤
      gapfreeFiveScoreMajorant P t := by
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hscale_nn : 0 ≤ Real.sqrt 5 / thirdAbsoluteMoment P :=
    div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le
  unfold gapfreeFiveScoreMajorant
  dsimp only
  have hz_eq :
      (5 : ℝ) * (P (Set.Ioi 0) : ℝ) + t / Mixture.signGap P =
        5 * (P (Set.Ioi 0) : ℝ) + (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t := by
    rw [hP.signGap_eq_halfAbsMean_div_prod]
    field_simp [hp_pos.ne', hq_pos.ne', hm_pos.ne']
  have hw_eq :
      ((5 * (P (Set.Ioi 0) : ℝ) +
            (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t -
          5 * (P (Set.Ioi 0) : ℝ)) * halfAbsMean P) /
        (Real.sqrt 5 * (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ)) =
        t / Real.sqrt 5 := by
    have hs5 : (Real.sqrt 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hp_pos.ne', hq_pos.ne', hm_pos.ne', hs5]
    ring
  rw [hw_eq]
  have hc := hP.rawSumCDF_le_gapfree_cantelli 5 t
  dsimp only at hc
  rw [Nat.cast_ofNat, hz_eq] at hc
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) hscale_nn

/-- Normalized-threshold version of equation `j:finite:gapfree-bound`:
`Mixture.positiveCdfScore P 5 x ≤ gapfreeFiveScoreMajorant P (√5 * x)` for every `x : ℝ`. -/
theorem StandardizedLaw.positiveCdfScore_five_le_gapfreeFiveScoreMajorant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (x : ℝ) :
    Mixture.positiveCdfScore P 5 x ≤ gapfreeFiveScoreMajorant P (Real.sqrt 5 * x) := by
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hx_eq : Real.sqrt 5 * x / Real.sqrt 5 = x := mul_div_cancel_left₀ x hs5.ne'
  have hraw := hP.rawScore_five_le_gapfreeFiveScoreMajorant (Real.sqrt 5 * x)
  have hcdf : closedCDF (normalizedSumLaw P 5) x = rawSumCDF P 5 (Real.sqrt 5 * x) := by
    have hc := closedCDF_normalizedSumLaw_raw P 5 (by decide) (Real.sqrt 5 * x)
    rwa [Nat.cast_ofNat, hx_eq] at hc
  unfold Mixture.positiveCdfScore
  rw [Nat.cast_ofNat, hcdf]
  rwa [hx_eq] at hraw

/-! ## 4. Pure `DInterval` 2D Adaptive Box Checker for `Proposition j:finite:gapfree5-result` -/

/-- Call-by-value `SInt` normalizer for C++ kernel WHNF reduction: forces `s.neg` to `Bool`
and `s.mag` to a `Nat` literal, discarding the expression DAG that produced `s`. -/
def SInt.cbv {α : Type} (s : SInt) (k : SInt → α) : α :=
  match s.neg, s.mag with
  | false, 0 => k ⟨false, 0⟩
  | false, Nat.succ m => k ⟨false, Nat.succ m⟩
  | true, 0 => k ⟨true, 0⟩
  | true, Nat.succ m => k ⟨true, Nat.succ m⟩

theorem SInt.cbv_eq {α : Type} (s : SInt) (k : SInt → α) :
    SInt.cbv s k = k s := by
  cases s with
  | mk neg mag =>
    cases neg <;> cases mag <;> rfl

/-- Call-by-value `DInterval` normalizer for C++ kernel WHNF reduction. -/
def DInterval.cbv {α : Type} (I : DInterval) (k : DInterval → α) : α :=
  SInt.cbv I.lo fun loV =>
    SInt.cbv I.hi fun hiV =>
      k ⟨loV, hiV⟩

theorem DInterval.cbv_eq {α : Type} (I : DInterval) (k : DInterval → α) :
    DInterval.cbv I k = k I := by
  cases I with
  | mk lo hi =>
    dsimp [DInterval.cbv]
    rw [SInt.cbv_eq, SInt.cbv_eq]

/-- Pre-evaluated slab header parameters for `checkGapfree5Slab` and `checkGapfree5Nonpos`. -/
structure Gapfree5Header where
  sqrt5 : DInterval
  scaleI : DInterval
  mlI : DInterval
  m2Box : DInterval
  aMinusBox : DInterval
  aPlusBox : DInterval
  capLo : SInt
  plS : SInt
  puS : SInt

/-- Lower `SInt` bound on `gaussianCDF w` given `wLo.toReal ≤ w`, reusing
`gaussCDFNonnegChecked` from `DirectSupportChecker`. -/
def gaussCDFLowerSInt (wLo : SInt) : Option SInt :=
  if Nat.beq wLo.mag 0 then
    SInt.cbv (DInterval.ofURat ⟨1, 2⟩).lo fun out => some out
  else
    let absPt : DInterval := ⟨⟨false, wLo.mag⟩, ⟨false, wLo.mag⟩⟩
    match gaussCDFNonnegChecked absPt with
    | none => none
    | some c =>
      if wLo.neg then
        SInt.cbv (DInterval.sub (DInterval.ofNat 1) c).lo fun out => some out
      else
        SInt.cbv c.lo fun out => some out

/-- Lower-bound interval for the `j`-th Cantelli savings term
`C(5, j) * p^j * q^(5 - j) * (1 - T(V_j, j - z))` on `p ∈ [pa, pb]`, `q ∈ [qa, qb]`, `z ≤ zb`. -/
def gapfree5SavTerm (j : Nat) (paPt qaPt v0Box v1Box : DInterval) (zb : SInt) : DInterval :=
  SInt.cbv (DInterval.sub (DInterval.ofNat j) ⟨zb, zb⟩).lo fun djLoS =>
    if SInt.blt SInt.zero djLoS then
      let djLoPt : DInterval := ⟨djLoS, djLoS⟩
      SInt.cbv (DInterval.sq djLoPt).lo fun dj2LoS =>
        if SInt.blt SInt.zero dj2LoS then
          DInterval.cbv
            (DInterval.add (DInterval.mulNat (Nat.sub 5 j) v0Box) (DInterval.mulNat j v1Box))
            fun VjBox =>
              let numI : DInterval := ⟨dj2LoS, dj2LoS⟩
              DInterval.cbv (DInterval.add ⟨VjBox.hi, VjBox.hi⟩ numI) fun denI =>
                if denI.posGuard then
                  DInterval.cbv (DInterval.divPos numI denI) fun oneSubT =>
                    DInterval.cbv
                      (DInterval.mulNat (Nat.choose 5 j)
                        (DInterval.mul (DInterval.pow paPt j) (DInterval.pow qaPt (Nat.sub 5 j))))
                      fun bjLoI =>
                        DInterval.cbv (DInterval.mul bjLoI oneSubT) fun res => res
                else
                  DInterval.zero
        else
          DInterval.zero
    else
      DInterval.zero

/-- Computes outward enclosures `(v0Box, v1Box)` of `(v_0, v_1)` on `[0, pb] × [0, qHi]`. -/
def gapfree5VarBoxes (pUpper qUpper m2Box aMinusBox aPlusBox : DInterval) :
    DInterval × DInterval :=
  let oneI := DInterval.ofNat 1
  SInt.cbv
    (SInt.maxZero
      (DInterval.sub (DInterval.divPos (DInterval.mul qUpper aMinusBox) m2Box) oneI).hi)
    fun r0 =>
    SInt.cbv
      (SInt.maxZero
        (DInterval.sub (DInterval.divPos (DInterval.mul pUpper aPlusBox) m2Box) oneI).hi)
      fun r1 =>
      SInt.cbv (DInterval.mul (DInterval.sq pUpper) ⟨SInt.zero, r0⟩).hi fun v0HiS =>
      SInt.cbv (DInterval.mul (DInterval.sq qUpper) ⟨SInt.zero, r1⟩).hi fun v1HiS =>
        (⟨SInt.zero, v0HiS⟩, ⟨SInt.zero, v1HiS⟩)

/-- Upper `SInt` bound on `∑_{j=0}^5 b_j(p) * T(V_j, j - z) = 1 - ∑_{j=0}^5 b_j(p) * (1 - T_j)`. -/
def gapfree5SumHi (paPt qaPt v0Box v1Box : DInterval) (zb : SInt) : SInt :=
  DInterval.cbv (gapfree5SavTerm 0 paPt qaPt v0Box v1Box zb) fun sav0 =>
  DInterval.cbv (DInterval.add sav0 (gapfree5SavTerm 1 paPt qaPt v0Box v1Box zb)) fun sav1 =>
  DInterval.cbv (DInterval.add sav1 (gapfree5SavTerm 2 paPt qaPt v0Box v1Box zb)) fun sav2 =>
  DInterval.cbv (DInterval.add sav2 (gapfree5SavTerm 3 paPt qaPt v0Box v1Box zb)) fun sav3 =>
  DInterval.cbv (DInterval.add sav3 (gapfree5SavTerm 4 paPt qaPt v0Box v1Box zb)) fun sav4 =>
  DInterval.cbv (DInterval.add sav4 (gapfree5SavTerm 5 paPt qaPt v0Box v1Box zb)) fun sav5 =>
  SInt.cbv (DInterval.sub (DInterval.ofNat 1) sav5).hi fun sumHiS => sumHiS

/-- Lower `SInt` bound on `gaussianCDF ((z - 5*p) * m / (√5 * p * q))` on a `(p, z)` box. -/
def gapfree5GaussLo (withGaussian : Bool) (sqrt5 mlI pI qI : DInterval) (za pb : SInt) :
    Option SInt :=
  if withGaussian then
    let pbPt : DInterval := ⟨pb, pb⟩
    SInt.cbv (DInterval.sub ⟨za, za⟩ (DInterval.mulNat 5 pbPt)).lo fun dispLoS =>
      if SInt.ble SInt.zero dispLoS then
        DInterval.cbv (DInterval.mul ⟨dispLoS, dispLoS⟩ ⟨mlI.lo, mlI.lo⟩) fun numW =>
        DInterval.cbv (DInterval.mul sqrt5 (DInterval.mul pI qI)) fun denW =>
          if denW.posGuard then
            SInt.cbv (DInterval.divPos numW denW).lo fun wLo =>
              gaussCDFLowerSInt wLo
          else
            none
      else
        match DInterval.sqrtCheckedPos (DInterval.mulNat 5 (DInterval.mul pI qI)) with
        | none => none
        | some denSqrt =>
          SInt.cbv (DInterval.divPos ⟨dispLoS, dispLoS⟩ denSqrt).lo fun wLo =>
            gaussCDFLowerSInt wLo
  else
    some SInt.zero

/-- Single `(p, z)` leaf verifier for `gapfreeFiveScoreMajorant < capLo.toReal`. -/
def checkGapfree5Leaf (withGaussian : Bool) (hdr : Gapfree5Header)
    (pa pb za zb : SInt) : Bool :=
  let pI : DInterval := ⟨pa, pb⟩
  DInterval.cbv (DInterval.sub (DInterval.ofNat 1) pI) fun qI =>
    if pI.posGuard && qI.posGuard && hdr.m2Box.posGuard &&
        hdr.sqrt5.posGuard && hdr.scaleI.nonnegGuard then
      let (v0Box, v1Box) :=
        gapfree5VarBoxes ⟨SInt.zero, pb⟩ ⟨SInt.zero, qI.hi⟩
          hdr.m2Box hdr.aMinusBox hdr.aPlusBox
      let sumHiS := gapfree5SumHi ⟨pa, pa⟩ ⟨qI.lo, qI.lo⟩ v0Box v1Box zb
      match gapfree5GaussLo withGaussian hdr.sqrt5 hdr.mlI pI qI za pb with
      | none => false
      | some cdfLoS =>
        SInt.cbv (SInt.sub sumHiS cdfLoS) fun diffHiS =>
          SInt.blt (DInterval.mul hdr.scaleI ⟨diffHiS, diffHiS⟩).hi hdr.capLo
    else
      false

/-- Adaptive 2D `(p, z)` bisection verifier. -/
def bisectGapfree5 (fuel : Nat) (withGaussian : Bool) (hdr : Gapfree5Header)
    (pa pb za zb : SInt) : Bool :=
  if checkGapfree5Leaf withGaussian hdr pa pb za zb then
    true
  else
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let dp := SInt.sub pb pa
      let dz := SInt.sub zb za
      let dp8 := SInt.mulUnscaled (SInt.ofNatUnscaled 8) dp
      if SInt.ble dz dp8 then
        SInt.cbv (SInt.fdivNat (SInt.add pa pb) 2) fun pmV =>
          bisectGapfree5 fuel' withGaussian hdr pa pmV za zb &&
            bisectGapfree5 fuel' withGaussian hdr pmV pb za zb
      else
        SInt.cbv (SInt.fdivNat (SInt.add za zb) 2) fun zmV =>
          bisectGapfree5 fuel' withGaussian hdr pa pb za zmV &&
            bisectGapfree5 fuel' withGaussian hdr pa pb zmV zb

/-- Call-by-value normalizer for `Gapfree5Header` before entering recursive bisection. -/
def Gapfree5Header.cbv {α : Type} (hdr : Gapfree5Header) (k : Gapfree5Header → α) : α :=
  DInterval.cbv hdr.sqrt5 fun sqrt5V =>
  DInterval.cbv hdr.scaleI fun scaleV =>
  DInterval.cbv hdr.mlI fun mlV =>
  DInterval.cbv hdr.m2Box fun m2V =>
  DInterval.cbv hdr.aMinusBox fun aMV =>
  DInterval.cbv hdr.aPlusBox fun aPV =>
  SInt.cbv hdr.capLo fun capV =>
  SInt.cbv hdr.plS fun plV =>
  SInt.cbv hdr.puS fun puV =>
    k ⟨sqrt5V, scaleV, mlV, m2V, aMV, aPV, capV, plV, puV⟩

theorem Gapfree5Header.cbv_eq {α : Type} (hdr : Gapfree5Header) (k : Gapfree5Header → α) :
    Gapfree5Header.cbv hdr k = k hdr := by
  cases hdr with
  | mk s5 sc ml m2 aM aP cap pl pu =>
    dsimp [Gapfree5Header.cbv]
    rw [DInterval.cbv_eq, DInterval.cbv_eq, DInterval.cbv_eq, DInterval.cbv_eq,
      DInterval.cbv_eq, DInterval.cbv_eq, SInt.cbv_eq, SInt.cbv_eq, SInt.cbv_eq]

/-- Header helper: `mlI = 5 * (1 + bLo^2) / 12`. -/
def gapfree5MlI (bLo : URat) : DInterval :=
  DInterval.divNat (DInterval.mulNat 5 (DInterval.add (DInterval.ofNat 1)
    (DInterval.sq (DInterval.ofURat bLo)))) 12

/-- Header helper: lower-endpoint square point interval. -/
def gapfree5Ml2LoPt (mlI : DInterval) : DInterval :=
  let s := (DInterval.sq ⟨mlI.lo, mlI.lo⟩).lo
  ⟨s, s⟩

/-- Header helper: `m2Box = [(gapfree5Ml2LoPt mlI).lo, 1]`. -/
def gapfree5M2Box (mlI : DInterval) : DInterval :=
  ⟨(gapfree5Ml2LoPt mlI).lo, (DInterval.ofNat 1).hi⟩

/-- Header helper: lower-endpoint `2 * ml^2` point interval. -/
def gapfree5TwoMl2LoPt (mlI : DInterval) : DInterval :=
  let s := (DInterval.mulNat 2 (gapfree5Ml2LoPt mlI)).lo
  ⟨s, s⟩

/-- Header helper: `aMinusBox = [0, ((1 - bLo) / 2).hi]`. -/
def gapfree5AMinusBox (bLo : URat) : DInterval :=
  ⟨SInt.zero, (DInterval.divNat (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo)) 2).hi⟩

/-- Header helper: `aPlusBox = [0, ((1 + bHi) / 2).hi]`. -/
def gapfree5APlusBox (bHi : URat) : DInterval :=
  ⟨SInt.zero, (DInterval.divNat (DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi)) 2).hi⟩

/-- Header helper: lower bound `plS` on `p = P(X > 0)`. -/
def gapfree5PlS (mlI : DInterval) (bHi : URat) : SInt :=
  (DInterval.divPos (gapfree5TwoMl2LoPt mlI)
    (DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi))).lo

/-- Header helper: upper bound `puS` on `p = P(X > 0)`. -/
def gapfree5PuS (mlI : DInterval) (bLo : URat) : SInt :=
  let qlS :=
    (DInterval.divPos (gapfree5TwoMl2LoPt mlI)
      (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo))).lo
  (DInterval.sub (DInterval.ofNat 1) ⟨qlS, qlS⟩).hi

/-- Evaluates the shared slab header on `[bLo, bHi]`. -/
def buildGapfree5Header (bLo bHi : URat) : Option Gapfree5Header :=
  if bLo.valid && bHi.valid && URat.ltVal bHi ⟨1, 1⟩ then
    match DInterval.sqrtCheckedPos (DInterval.ofNat 5) with
    | none => none
    | some sqrt5 =>
      let rhoLoI := DInterval.ofURat ⟨477, 400⟩
      let mlI := gapfree5MlI bLo
      let m2Box := gapfree5M2Box mlI
      let denPos := DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi)
      let denNeg := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo)
      if rhoLoI.posGuard && mlI.posGuard && m2Box.posGuard &&
          denPos.posGuard && denNeg.posGuard then
        some
          { sqrt5 := sqrt5
            scaleI := DInterval.divPos sqrt5 rhoLoI
            mlI := mlI
            m2Box := m2Box
            aMinusBox := gapfree5AMinusBox bLo
            aPlusBox := gapfree5APlusBox bHi
            capLo := (DInterval.ofURat ⟨4097, 10000⟩).lo
            plS := gapfree5PlS mlI bHi
            puS := gapfree5PuS mlI bLo }
      else
        none
  else
    none

/-- Checks all `z ∈ [0, 5]` on a closed `β`-slab `[bLo, bHi]` at `477 / 400 ≤ ρ ≤ 6 / 5`. -/
def checkGapfree5Slab (bLo bHi : URat) : Bool :=
  match buildGapfree5Header bLo bHi with
  | none => false
  | some hdr =>
    Gapfree5Header.cbv hdr fun hV =>
      bisectGapfree5 18 true hV hV.plS hV.puS (DInterval.ofNat 0).lo (DInterval.ofNat 1).hi &&
        bisectGapfree5 18 true hV hV.plS hV.puS (DInterval.ofNat 1).lo (DInterval.ofNat 2).hi &&
        bisectGapfree5 18 true hV hV.plS hV.puS (DInterval.ofNat 2).lo (DInterval.ofNat 3).hi &&
        bisectGapfree5 18 true hV hV.plS hV.puS (DInterval.ofNat 3).lo (DInterval.ofNat 4).hi &&
        bisectGapfree5 18 true hV hV.plS hV.puS (DInterval.ofNat 4).lo (DInterval.ofNat 5).hi

/-- Checks the entire left ray `z ≤ 0` across `[bLo, bHi]` at `477 / 400 ≤ ρ ≤ 6 / 5`. -/
def checkGapfree5Nonpos (bLo bHi : URat) : Bool :=
  match buildGapfree5Header bLo bHi with
  | none => false
  | some hdr =>
    Gapfree5Header.cbv hdr fun hV =>
      bisectGapfree5 6 false hV hV.plS hV.puS SInt.zero SInt.zero

/-! ## 5. Soundness of the Executable `DInterval` Checker -/

private theorem bool_ite_true {cond : Bool} {b : Bool}
    (h : (if cond then b else false) = true) : cond = true ∧ b = true := by
  cases cond
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem option_ite_some_val {α : Type*} {cond : Bool} {opt : Option α} {v : α}
    (h : (if cond then opt else none) = some v) : cond = true ∧ opt = some v := by
  cases cond
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem gaussCDFLowerSInt_le {wLo out : SInt} {w : ℝ}
    (h : gaussCDFLowerSInt wLo = some out) (hw : wLo.toReal ≤ w) :
    out.toReal ≤ gaussianCDF w := by
  unfold gaussCDFLowerSInt at h
  by_cases hz : wLo.mag = 0
  · have hb : Nat.beq wLo.mag 0 = true := Nat.beq_eq.mpr hz
    simp only [hb, ↓reduceIte, SInt.cbv_eq, Option.some.injEq] at h
    subst h
    have hw0 : wLo.toReal = 0 := by
      cases wLo with
      | mk neg mag =>
        dsimp at hz
        subst hz
        simp [SInt.toReal, SInt.toInt]
    rw [hw0] at hw
    have hmem := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
    rw [heq] at hmem
    exact (hmem.1.trans gaussianCDF_zero_eq_half.symm.le).trans (gaussianCDF_mono hw)
  · have hb : Nat.beq wLo.mag 0 = false := by
      cases hbeq : Nat.beq wLo.mag 0
      · rfl
      · exfalso; exact hz (Nat.beq_eq.mp hbeq)
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    set absS : SInt := ⟨false, wLo.mag⟩
    set absPt : DInterval := ⟨absS, absS⟩
    have habs_mem : absPt.mem absS.toReal := ⟨le_rfl, le_rfl⟩
    cases hc : gaussCDFNonnegChecked absPt with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      have hc_mem := mem_gaussCDFNonnegChecked hc habs_mem
      cases hneg : wLo.neg
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte, SInt.cbv_eq, Option.some.injEq] at h
        subst h
        have heq_w : wLo.toReal = absS.toReal := by
          cases wLo with
          | mk neg mag =>
            dsimp at hneg
            subst hneg
            rfl
        rw [← heq_w] at hc_mem
        exact hc_mem.1.trans (gaussianCDF_mono hw)
      · simp only [hneg, ↓reduceIte, SInt.cbv_eq, Option.some.injEq] at h
        subst h
        have heq_w : wLo.toReal = -absS.toReal := by
          cases wLo with
          | mk neg mag =>
            dsimp at hneg
            subst hneg
            unfold SInt.toReal SInt.toInt absS
            simp [neg_div]
        have hsub := DInterval.mem_sub (DInterval.mem_ofNat 1) hc_mem
        rw [Nat.cast_one] at hsub
        have hcdf_neg : 1 - gaussianCDF absS.toReal = gaussianCDF wLo.toReal := by
          rw [heq_w, gaussianCDF_neg]
        rw [hcdf_neg] at hsub
        exact hsub.1.trans (gaussianCDF_mono hw)

private theorem gapfree5SavTerm_le (j : Nat) (_hj : j ≤ 5)
    {paPt qaPt v0Box v1Box : DInterval} {zb : SInt}
    {p q v0 v1 z : ℝ}
    (hpa_nn : 0 ≤ paPt.lo.toReal) (hqa_nn : 0 ≤ qaPt.lo.toReal)
    (hpa_mem : paPt.mem paPt.lo.toReal) (hqa_mem : qaPt.mem qaPt.lo.toReal)
    (hpa_le : paPt.lo.toReal ≤ p) (hqa_le : qaPt.lo.toReal ≤ q)
    (hv0_nn : 0 ≤ v0) (hv1_nn : 0 ≤ v1)
    (hv0_mem : v0Box.mem v0) (hv1_mem : v1Box.mem v1)
    (hz_le : z ≤ zb.toReal) :
    (gapfree5SavTerm j paPt qaPt v0Box v1Box zb).lo.toReal ≤
      (Nat.choose 5 j : ℝ) * p ^ j * q ^ (5 - j) *
        (1 - gapfreeCantelliTerm ((5 - j : ℕ) * v0 + (j : ℝ) * v1) ((j : ℝ) - z)) := by
  set Vj := (5 - j : ℕ) * v0 + (j : ℝ) * v1
  have hVj_nn : 0 ≤ Vj := by positivity
  have hp_nn : 0 ≤ p := hpa_nn.trans hpa_le
  have hq_nn : 0 ≤ q := hqa_nn.trans hqa_le
  have h1m_nn : 0 ≤ 1 - gapfreeCantelliTerm Vj ((j : ℝ) - z) :=
    sub_nonneg.mpr (gapfreeCantelliTerm_le_one hVj_nn _)
  have hrhs_nn : 0 ≤ (Nat.choose 5 j : ℝ) * p ^ j * q ^ (5 - j) *
      (1 - gapfreeCantelliTerm Vj ((j : ℝ) - z)) := by positivity
  unfold gapfree5SavTerm
  rw [SInt.cbv_eq]
  set djLoS := (DInterval.sub (DInterval.ofNat j) ⟨zb, zb⟩).lo
  by_cases h1 : SInt.blt SInt.zero djLoS = true
  · rw [ite_eq_left h1, SInt.cbv_eq]
    set djLoPt : DInterval := ⟨djLoS, djLoS⟩
    set dj2LoS := (DInterval.sq djLoPt).lo
    by_cases h2 : SInt.blt SInt.zero dj2LoS = true
    · rw [ite_eq_left h2, DInterval.cbv_eq]
      set VjBox := DInterval.add (DInterval.mulNat (Nat.sub 5 j) v0Box) (DInterval.mulNat j v1Box)
      rw [DInterval.cbv_eq]
      set numI : DInterval := ⟨dj2LoS, dj2LoS⟩
      set denI := DInterval.add ⟨VjBox.hi, VjBox.hi⟩ numI
      by_cases h3 : denI.posGuard = true
      · rw [ite_eq_left h3, DInterval.cbv_eq, DInterval.cbv_eq, DInterval.cbv_eq]
        have hdj_pos : 0 < djLoS.toReal := by
          simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt SInt.zero djLoS).mp h1
        have hdj_sub_mem : (DInterval.sub (DInterval.ofNat j) ⟨zb, zb⟩).mem
            ((j : ℝ) - zb.toReal) :=
          DInterval.mem_sub (DInterval.mem_ofNat j) ⟨le_rfl, le_rfl⟩
        have hdj_le : djLoS.toReal ≤ (j : ℝ) - z :=
          hdj_sub_mem.1.trans (by linarith)
        have hd_pos : 0 < (j : ℝ) - z := hdj_pos.trans_le hdj_le
        have hdj2_pos : 0 < dj2LoS.toReal := by
          simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt SInt.zero dj2LoS).mp h2
        have hsq_mem : (DInterval.sq djLoPt).mem (djLoS.toReal ^ 2) :=
          DInterval.mem_sq ⟨le_rfl, le_rfl⟩
        have hdj2_le : dj2LoS.toReal ≤ ((j : ℝ) - z) ^ 2 :=
          hsq_mem.1.trans (pow_le_pow_left₀ hdj_pos.le hdj_le 2)
        have hVj_mem : VjBox.mem Vj := by
          have hsub_eq : Nat.sub 5 j = 5 - j := rfl
          simpa [VjBox, Vj, hsub_eq] using
            DInterval.mem_add (DInterval.mem_mulNat (5 - j) hv0_mem)
              (DInterval.mem_mulNat j hv1_mem)
        have hdiv_mem :
            (DInterval.divPos numI denI).mem
              (dj2LoS.toReal / (VjBox.hi.toReal + dj2LoS.toReal)) :=
          DInterval.mem_divPos h3 ⟨le_rfl, le_rfl⟩
            (DInterval.mem_add ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        have honeSub_ge :=
          one_sub_gapfreeCantelliTerm_ge hVj_nn hVj_mem.2 hdj2_pos hd_pos hdj2_le
        have hbj_mem :
            (DInterval.mulNat (Nat.choose 5 j)
              (DInterval.mul (DInterval.pow paPt j) (DInterval.pow qaPt (Nat.sub 5 j)))).mem
              ((Nat.choose 5 j : ℝ) * (paPt.lo.toReal ^ j * qaPt.lo.toReal ^ (5 - j))) := by
          have hsub_eq : Nat.sub 5 j = 5 - j := rfl
          simpa [hsub_eq] using
            DInterval.mem_mulNat (Nat.choose 5 j)
              (DInterval.mem_mul (DInterval.mem_pow hpa_mem j)
                (DInterval.mem_pow hqa_mem (5 - j)))
        have hbj_le :
            (Nat.choose 5 j : ℝ) * (paPt.lo.toReal ^ j * qaPt.lo.toReal ^ (5 - j)) ≤
              (Nat.choose 5 j : ℝ) * p ^ j * q ^ (5 - j) := by
          have hpow_p : paPt.lo.toReal ^ j ≤ p ^ j := pow_le_pow_left₀ hpa_nn hpa_le j
          have hpow_q : qaPt.lo.toReal ^ (5 - j) ≤ q ^ (5 - j) :=
            pow_le_pow_left₀ hqa_nn hqa_le (5 - j)
          have hmul_pq : paPt.lo.toReal ^ j * qaPt.lo.toReal ^ (5 - j) ≤ p ^ j * q ^ (5 - j) :=
            mul_le_mul hpow_p hpow_q (by positivity) (by positivity)
          simpa [mul_assoc] using
            mul_le_mul_of_nonneg_left hmul_pq (Nat.cast_nonneg (Nat.choose 5 j))
        have hprod_mem := DInterval.mem_mul hbj_mem hdiv_mem
        have hden_pos : 0 < VjBox.hi.toReal + dj2LoS.toReal := by linarith [hVj_nn, hVj_mem.2]
        have hprod_le :
            ((Nat.choose 5 j : ℝ) * (paPt.lo.toReal ^ j * qaPt.lo.toReal ^ (5 - j))) *
                (dj2LoS.toReal / (VjBox.hi.toReal + dj2LoS.toReal)) ≤
              ((Nat.choose 5 j : ℝ) * p ^ j * q ^ (5 - j)) *
                (1 - gapfreeCantelliTerm Vj ((j : ℝ) - z)) :=
          mul_le_mul hbj_le honeSub_ge (div_nonneg hdj2_pos.le hden_pos.le) (by positivity)
        exact hprod_mem.1.trans hprod_le
      · rw [ite_eq_right h3]; simp [DInterval.zero, SInt.toReal_zero, hrhs_nn]
    · rw [ite_eq_right h2]; simp [DInterval.zero, SInt.toReal_zero, hrhs_nn]
  · rw [ite_eq_right h1]; simp [DInterval.zero, SInt.toReal_zero, hrhs_nn]

private theorem gapfree5VarBoxes_mem {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {pUpper qUpper m2Box aMinusBox aPlusBox : DInterval}
    (hm2G : m2Box.posGuard = true)
    (hpU : pUpper.mem (P (Set.Ioi 0) : ℝ))
    (hqU : qUpper.mem (P (Set.Ioi 0)ᶜ : ℝ))
    (hm2 : m2Box.mem (halfAbsMean P ^ 2))
    (haM : aMinusBox.mem (negSecondMoment P))
    (haP : aPlusBox.mem (posSecondMoment P)) :
    let vb := gapfree5VarBoxes pUpper qUpper m2Box aMinusBox aPlusBox
    vb.1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∧
      vb.2.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  set p := (P (Set.Ioi 0) : ℝ)
  set q := (P (Set.Ioi 0)ᶜ : ℝ)
  set m := halfAbsMean P
  set v0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set v1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hv0_nn : 0 ≤ v0 := integral_nonneg fun x => sq_nonneg x
  have hv1_nn : 0 ≤ v1 := integral_nonneg fun x => sq_nonneg x
  unfold gapfree5VarBoxes
  rw [SInt.cbv_eq]
  set r0 := SInt.maxZero
    (DInterval.sub (DInterval.divPos (DInterval.mul qUpper aMinusBox) m2Box) (DInterval.ofNat 1)).hi
  rw [SInt.cbv_eq]
  set r1 := SInt.maxZero
    (DInterval.sub (DInterval.divPos (DInterval.mul pUpper aPlusBox) m2Box) (DInterval.ofNat 1)).hi
  rw [SInt.cbv_eq, SInt.cbv_eq]
  have hr0_mem : (⟨SInt.zero, r0⟩ : DInterval).mem (q * negSecondMoment P / m ^ 2 - 1) := by
    have h0_nn : 0 ≤ q * negSecondMoment P / m ^ 2 - 1 := by
      have hv0_eq := hP.negativeSignNoise_second_moment_eq
      change v0 = p ^ 2 * (q * negSecondMoment P / m ^ 2 - 1) at hv0_eq
      exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hp_pos)
    have hdiv := DInterval.mem_sub
      (DInterval.mem_divPos hm2G (DInterval.mem_mul hqU haM) hm2)
      (DInterval.mem_ofNat 1)
    rw [Nat.cast_one] at hdiv
    refine ⟨by rw [SInt.toReal_zero]; exact h0_nn, ?_⟩
    dsimp [r0]
    rw [SInt.toReal_maxZero]
    exact hdiv.2.trans (le_max_right 0 _)
  have hr1_mem : (⟨SInt.zero, r1⟩ : DInterval).mem (p * posSecondMoment P / m ^ 2 - 1) := by
    have h1_nn : 0 ≤ p * posSecondMoment P / m ^ 2 - 1 := by
      have hv1_eq := hP.positiveSignNoise_second_moment_eq
      change v1 = q ^ 2 * (p * posSecondMoment P / m ^ 2 - 1) at hv1_eq
      exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hq_pos)
    have hdiv := DInterval.mem_sub
      (DInterval.mem_divPos hm2G (DInterval.mem_mul hpU haP) hm2)
      (DInterval.mem_ofNat 1)
    rw [Nat.cast_one] at hdiv
    refine ⟨by rw [SInt.toReal_zero]; exact h1_nn, ?_⟩
    dsimp [r1]
    rw [SInt.toReal_maxZero]
    exact hdiv.2.trans (le_max_right 0 _)
  have hm_prod0 := DInterval.mem_mul (DInterval.mem_sq hpU) hr0_mem
  rw [← hP.negativeSignNoise_second_moment_eq] at hm_prod0
  have hm_prod1 := DInterval.mem_mul (DInterval.mem_sq hqU) hr1_mem
  rw [← hP.positiveSignNoise_second_moment_eq] at hm_prod1
  exact ⟨⟨by rw [SInt.toReal_zero]; exact hv0_nn, hm_prod0.2⟩,
    ⟨by rw [SInt.toReal_zero]; exact hv1_nn, hm_prod1.2⟩⟩

private theorem gapfree5SumHi_ge {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {paPt qaPt v0Box v1Box : DInterval} {zb : SInt} {z : ℝ}
    (hpa_nn : 0 ≤ paPt.lo.toReal) (hqa_nn : 0 ≤ qaPt.lo.toReal)
    (hpa_mem : paPt.mem paPt.lo.toReal) (hqa_mem : qaPt.mem qaPt.lo.toReal)
    (hpa_le : paPt.lo.toReal ≤ (P (Set.Ioi 0) : ℝ))
    (hqa_le : qaPt.lo.toReal ≤ (P (Set.Ioi 0)ᶜ : ℝ))
    (hv0_mem : v0Box.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hv1_mem : v1Box.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hz_hi : z ≤ zb.toReal) :
    (∑ j ∈ Finset.range 6,
      (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
        gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) ≤
      (gapfree5SumHi paPt qaPt v0Box v1Box zb).toReal := by
  set p := (P (Set.Ioi 0) : ℝ)
  set q := (P (Set.Ioi 0)ᶜ : ℝ)
  obtain ⟨_, _, hpq_sum⟩ := hP.signMass_pos_and_add_one
  have hv0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
    integral_nonneg fun x => sq_nonneg x
  have hv1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
    integral_nonneg fun x => sq_nonneg x
  let fSav (j : ℕ) : ℝ :=
    (Nat.choose 5 j : ℝ) * p ^ j * q ^ (5 - j) *
      (1 - gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z))
  have hj_le (j : Nat) (hj : j ≤ 5) :
      (gapfree5SavTerm j paPt qaPt v0Box v1Box zb).lo.toReal ≤ fSav j := by
    simpa [fSav, Mixture.signCountVariance] using
      gapfree5SavTerm_le j hj hpa_nn hqa_nn hpa_mem hqa_mem hpa_le hqa_le
        hv0_nn hv1_nn hv0_mem hv1_mem hz_hi
  unfold gapfree5SumHi
  rw [DInterval.cbv_eq]
  set sav0 := gapfree5SavTerm 0 paPt qaPt v0Box v1Box zb
  rw [DInterval.cbv_eq]
  set sav1 := DInterval.add sav0 (gapfree5SavTerm 1 paPt qaPt v0Box v1Box zb)
  rw [DInterval.cbv_eq]
  set sav2 := DInterval.add sav1 (gapfree5SavTerm 2 paPt qaPt v0Box v1Box zb)
  rw [DInterval.cbv_eq]
  set sav3 := DInterval.add sav2 (gapfree5SavTerm 3 paPt qaPt v0Box v1Box zb)
  rw [DInterval.cbv_eq]
  set sav4 := DInterval.add sav3 (gapfree5SavTerm 4 paPt qaPt v0Box v1Box zb)
  rw [DInterval.cbv_eq]
  set sav5 := DInterval.add sav4 (gapfree5SavTerm 5 paPt qaPt v0Box v1Box zb)
  rw [SInt.cbv_eq]
  have hsav5_lo : sav5.lo.toReal ≤ ∑ j ∈ Finset.range 6, fSav j := by
    have h0 := hj_le 0 (by decide)
    have h1 := hj_le 1 (by decide)
    have h2 := hj_le 2 (by decide)
    have h3 := hj_le 3 (by decide)
    have h4 := hj_le 4 (by decide)
    have h5 := hj_le 5 (by decide)
    have ha1 : sav1.lo.toReal ≤ sav0.lo.toReal + (gapfree5SavTerm 1 paPt qaPt v0Box v1Box zb).lo.toReal :=
      (DInterval.mem_add (a := ⟨sav0.lo, sav0.lo⟩)
        (b := ⟨(gapfree5SavTerm 1 paPt qaPt v0Box v1Box zb).lo,
          (gapfree5SavTerm 1 paPt qaPt v0Box v1Box zb).lo⟩) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    have ha2 : sav2.lo.toReal ≤ sav1.lo.toReal + (gapfree5SavTerm 2 paPt qaPt v0Box v1Box zb).lo.toReal :=
      (DInterval.mem_add (a := ⟨sav1.lo, sav1.lo⟩)
        (b := ⟨(gapfree5SavTerm 2 paPt qaPt v0Box v1Box zb).lo,
          (gapfree5SavTerm 2 paPt qaPt v0Box v1Box zb).lo⟩) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    have ha3 : sav3.lo.toReal ≤ sav2.lo.toReal + (gapfree5SavTerm 3 paPt qaPt v0Box v1Box zb).lo.toReal :=
      (DInterval.mem_add (a := ⟨sav2.lo, sav2.lo⟩)
        (b := ⟨(gapfree5SavTerm 3 paPt qaPt v0Box v1Box zb).lo,
          (gapfree5SavTerm 3 paPt qaPt v0Box v1Box zb).lo⟩) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    have ha4 : sav4.lo.toReal ≤ sav3.lo.toReal + (gapfree5SavTerm 4 paPt qaPt v0Box v1Box zb).lo.toReal :=
      (DInterval.mem_add (a := ⟨sav3.lo, sav3.lo⟩)
        (b := ⟨(gapfree5SavTerm 4 paPt qaPt v0Box v1Box zb).lo,
          (gapfree5SavTerm 4 paPt qaPt v0Box v1Box zb).lo⟩) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    have ha5 : sav5.lo.toReal ≤ sav4.lo.toReal + (gapfree5SavTerm 5 paPt qaPt v0Box v1Box zb).lo.toReal :=
      (DInterval.mem_add (a := ⟨sav4.lo, sav4.lo⟩)
        (b := ⟨(gapfree5SavTerm 5 paPt qaPt v0Box v1Box zb).lo,
          (gapfree5SavTerm 5 paPt qaPt v0Box v1Box zb).lo⟩) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith
  have hbinom_one :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ)) = 1 := by
    have hs := congrArg (fun x : ℝ≥0 => (x : ℝ))
      (Mixture.sum_binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)))
    rw [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_add] at hs
    have h1 : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by linarith
    rw [h1, one_pow] at hs
    exact hs
  have hcant_sum_eq :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) =
        1 - ∑ j ∈ Finset.range 6, fSav j := by
    have hsplit :
        ∀ j ∈ Finset.range 6,
          (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
              gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z) =
            (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) - fSav j := by
      intro j _
      dsimp [fSav]
      unfold Mixture.binomialWeight
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hbinom_one]
  have hhi_eq :
      (DInterval.sub (DInterval.ofNat 1) sav5).hi =
        (DInterval.sub (DInterval.ofNat 1) ⟨sav5.lo, sav5.lo⟩).hi := rfl
  have hsub_mem := DInterval.mem_sub (DInterval.mem_ofNat 1)
    (show (⟨sav5.lo, sav5.lo⟩ : DInterval).mem sav5.lo.toReal from ⟨le_rfl, le_rfl⟩)
  rw [Nat.cast_one] at hsub_mem
  rw [hcant_sum_eq, hhi_eq]
  exact (show 1 - ∑ j ∈ Finset.range 6, fSav j ≤ 1 - sav5.lo.toReal by linarith).trans hsub_mem.2

private theorem gapfree5GaussLo_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {withGaussian : Bool} {sqrt5 mlI pI qI : DInterval} {za pb cdfLoS : SInt} {z : ℝ}
    (hcdf : gapfree5GaussLo withGaussian sqrt5 mlI pI qI za pb = some cdfLoS)
    (hsqrt5 : sqrt5.mem (Real.sqrt 5))
    (hml_pos : 0 < mlI.lo.toReal) (hml_le : mlI.lo.toReal ≤ halfAbsMean P)
    (hp_mem : pI.mem (P (Set.Ioi 0) : ℝ))
    (hq_mem : qI.mem (P (Set.Ioi 0)ᶜ : ℝ))
    (hpb_eq : pI.hi = pb)
    (hz_lo : withGaussian = true → za.toReal ≤ z) :
    cdfLoS.toReal ≤
      gaussianCDF ((z - 5 * (P (Set.Ioi 0) : ℝ)) * halfAbsMean P /
        (Real.sqrt 5 * (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ))) := by
  set p := (P (Set.Ioi 0) : ℝ)
  set q := (P (Set.Ioi 0)ᶜ : ℝ)
  set m := halfAbsMean P
  set w := (z - 5 * p) * m / (Real.sqrt 5 * p * q)
  obtain ⟨hp_pos, hq_pos, _⟩ := hP.signMass_pos_and_add_one
  have hp_hi : p ≤ pb.toReal := by rw [← hpb_eq]; exact hp_mem.2
  unfold gapfree5GaussLo at hcdf
  cases hwg : withGaussian
  · simp only [hwg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcdf
    subst hcdf
    rw [SInt.toReal_zero]
    exact gaussianCDF_nonneg w
  · simp only [hwg, ↓reduceIte] at hcdf
    rw [SInt.cbv_eq] at hcdf
    set dispLoS := (DInterval.sub ⟨za, za⟩ (DInterval.mulNat 5 ⟨pb, pb⟩)).lo
    have hza_le : za.toReal ≤ z := hz_lo hwg
    have hdisp_mem : (DInterval.sub ⟨za, za⟩ (DInterval.mulNat 5 ⟨pb, pb⟩)).mem
        (za.toReal - 5 * pb.toReal) :=
      DInterval.mem_sub ⟨le_rfl, le_rfl⟩ (DInterval.mem_mulNat 5 ⟨le_rfl, le_rfl⟩)
    have hdisp_le : dispLoS.toReal ≤ z - 5 * p :=
      hdisp_mem.1.trans (by linarith)
    by_cases hdisp_nn : SInt.ble SInt.zero dispLoS = true
    · rw [ite_eq_left hdisp_nn, DInterval.cbv_eq, DInterval.cbv_eq] at hcdf
      set numW := DInterval.mul ⟨dispLoS, dispLoS⟩ ⟨mlI.lo, mlI.lo⟩
      set denW := DInterval.mul sqrt5 (DInterval.mul pI qI)
      obtain ⟨hdenWG, hcdf⟩ := option_ite_some_val hcdf
      rw [SInt.cbv_eq] at hcdf
      have hd0 : 0 ≤ dispLoS.toReal := by
        simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le SInt.zero dispLoS).mp hdisp_nn
      have hnum_mem : numW.mem (dispLoS.toReal * mlI.lo.toReal) :=
        DInterval.mem_mul ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      have hden_mem : denW.mem (Real.sqrt 5 * (p * q)) :=
        DInterval.mem_mul hsqrt5 (DInterval.mem_mul hp_mem hq_mem)
      have hdiv_mem := DInterval.mem_divPos hdenWG hnum_mem hden_mem
      have hw_ge : dispLoS.toReal * mlI.lo.toReal / (Real.sqrt 5 * (p * q)) ≤ w := by
        dsimp [w]
        rw [show Real.sqrt 5 * p * q = Real.sqrt 5 * (p * q) by ring]
        have hden_pos : 0 < Real.sqrt 5 * (p * q) := by
          have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
          positivity
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        exact mul_le_mul hdisp_le hml_le hml_pos.le (hd0.trans hdisp_le)
      exact gaussCDFLowerSInt_le hcdf (hdiv_mem.1.trans hw_ge)
    · rw [ite_eq_right hdisp_nn] at hcdf
      have hdisp_f : SInt.ble SInt.zero dispLoS = false := Bool.eq_false_iff.mpr hdisp_nn
      cases hds : DInterval.sqrtCheckedPos (DInterval.mulNat 5 (DInterval.mul pI qI)) with
      | none => rw [hds] at hcdf; cases hcdf
      | some denSqrt =>
        rw [hds] at hcdf
        dsimp (config := { zeta := false }) only at hcdf
        rw [SInt.cbv_eq] at hcdf
        have h5pq_mem : (DInterval.mulNat 5 (DInterval.mul pI qI)).mem (5 * (p * q)) := by
          simpa using DInterval.mem_mulNat 5 (DInterval.mem_mul hp_mem hq_mem)
        obtain ⟨hdenSqrt_mem, hdenSqrtG, _⟩ := DInterval.mem_sqrtCheckedPos hds h5pq_mem
        have hdiv_mem := DInterval.mem_divPos hdenSqrtG
          (show (⟨dispLoS, dispLoS⟩ : DInterval).mem dispLoS.toReal from ⟨le_rfl, le_rfl⟩)
          hdenSqrt_mem
        have hdisp_neg : dispLoS.toReal < 0 := by
          have hilt := (SInt.ble_eq_false_iff_toInt_lt SInt.zero dispLoS).mp hdisp_f
          rw [SInt.toInt_zero] at hilt
          unfold SInt.toReal
          exact div_neg_of_neg_of_pos (by exact_mod_cast hilt)
            (by unfold prawitzGridScale; positivity)
        have hden_sqrt_pos : 0 < Real.sqrt (5 * (p * q)) :=
          Real.sqrt_pos.mpr (by positivity)
        have hw_ge : dispLoS.toReal / Real.sqrt (5 * (p * q)) ≤ w := by
          by_cases hz5p : 0 ≤ z - 5 * p
          · have hw_nn : 0 ≤ w := by
              dsimp [w]
              have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
              have hm_pos : 0 < m := hP.halfAbsMean_pos
              positivity
            have hneg_q : dispLoS.toReal / Real.sqrt (5 * (p * q)) < 0 :=
              div_neg_of_neg_of_pos hdisp_neg hden_sqrt_pos
            exact hneg_q.le.trans hw_nn
          · have hz5p_neg : z - 5 * p < 0 := lt_of_not_ge hz5p
            have hstep1 :
                dispLoS.toReal / Real.sqrt (5 * (p * q)) ≤
                  (z - 5 * p) / Real.sqrt (5 * (p * q)) :=
              div_le_div_of_nonneg_right hdisp_le hden_sqrt_pos.le
            have hm_pq : m ≤ Real.sqrt (p * q) :=
              Real.le_sqrt_of_sq_le hP.halfAbsMean_sq_le_signMass_prod
            have hsqrt_split :
                Real.sqrt (5 * (p * q)) = Real.sqrt 5 * Real.sqrt (p * q) :=
              Real.sqrt_mul (by norm_num) (p * q)
            have hratio_le :
                m / (Real.sqrt 5 * p * q) ≤ 1 / Real.sqrt (5 * (p * q)) := by
              have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
              have hsq_pq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q :=
                Real.mul_self_sqrt (mul_pos hp_pos hq_pos).le
              rw [hsqrt_split, div_le_div_iff₀ (by positivity) (by positivity)]
              calc
                m * (Real.sqrt 5 * Real.sqrt (p * q)) ≤
                    Real.sqrt (p * q) * (Real.sqrt 5 * Real.sqrt (p * q)) :=
                  mul_le_mul_of_nonneg_right hm_pq (by positivity)
                _ = 1 * (Real.sqrt 5 * (Real.sqrt (p * q) * Real.sqrt (p * q))) := by ring
                _ = 1 * (Real.sqrt 5 * p * q) := by rw [hsq_pq]; ring
            have hstep2 :
                (z - 5 * p) / Real.sqrt (5 * (p * q)) ≤ w := by
              dsimp [w]
              have hmul := mul_le_mul_of_nonpos_left hratio_le hz5p_neg.le
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
            exact hstep1.trans hstep2
        exact gaussCDFLowerSInt_le hcdf (hdiv_mem.1.trans hw_ge)

private def Gapfree5HeaderValid (hdr : Gapfree5Header) (P : ProbabilityMeasure ℝ) : Prop :=
  hdr.sqrt5.mem (Real.sqrt 5) ∧
    (477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧
    hdr.scaleI.mem (Real.sqrt 5 / (477 / 400 : ℝ)) ∧
    0 < hdr.mlI.lo.toReal ∧
    hdr.mlI.lo.toReal ≤ halfAbsMean P ∧
    hdr.m2Box.mem (halfAbsMean P ^ 2) ∧
    hdr.aMinusBox.mem (negSecondMoment P) ∧
    hdr.aPlusBox.mem (posSecondMoment P) ∧
    hdr.capLo.toReal ≤ (4097 / 10000 : ℝ) ∧
    (⟨hdr.plS, hdr.puS⟩ : DInterval).mem (P (Set.Ioi 0) : ℝ)

private theorem checkGapfree5Leaf_sound {withGaussian : Bool} {hdr : Gapfree5Header}
    {pa pb za zb : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {t z : ℝ}
    (hleaf : checkGapfree5Leaf withGaussian hdr pa pb za zb = true)
    (hhdr : Gapfree5HeaderValid hdr P)
    (hp_mem : (⟨pa, pb⟩ : DInterval).mem (P (Set.Ioi 0) : ℝ))
    (hz_eq : z = 5 * (P (Set.Ioi 0) : ℝ) +
      (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t)
    (hz_hi : z ≤ zb.toReal)
    (hz_lo : withGaussian = true → za.toReal ≤ z) :
    gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ) := by
  rcases hhdr with ⟨hsqrt5, hrho_lo, hscale, hml_pos, hml_le, hm2_mem, haM_mem, haP_mem, hcap_le, _⟩
  obtain ⟨hp_pos, hq_pos, hpq_sum⟩ := hP.signMass_pos_and_add_one
  set p := (P (Set.Ioi 0) : ℝ)
  set q := (P (Set.Ioi 0)ᶜ : ℝ)
  have hq_eq : q = 1 - p := by linarith
  unfold checkGapfree5Leaf at hleaf
  rw [DInterval.cbv_eq] at hleaf
  set pI : DInterval := ⟨pa, pb⟩
  set qI := DInterval.sub (DInterval.ofNat 1) pI
  obtain ⟨hguards, hleaf⟩ := bool_ite_true hleaf
  simp only [Bool.and_eq_true] at hguards
  rcases hguards with ⟨⟨⟨⟨hpG, hqG⟩, hm2G⟩, _⟩, _⟩
  have hq_mem : qI.mem q := by
    rw [hq_eq]
    simpa [qI] using DInterval.mem_sub (DInterval.mem_ofNat 1) hp_mem
  have hpa_pos : 0 < pa.toReal := (DInterval.posGuard_iff pI).mp hpG
  have hqa_pos : 0 < qI.lo.toReal := (DInterval.posGuard_iff qI).mp hqG
  set pUpper : DInterval := ⟨SInt.zero, pb⟩
  set qUpper : DInterval := ⟨SInt.zero, qI.hi⟩
  have hpU_mem : pUpper.mem p := ⟨by rw [SInt.toReal_zero]; exact hp_pos.le, hp_mem.2⟩
  have hqU_mem : qUpper.mem q := ⟨by rw [SInt.toReal_zero]; exact hq_pos.le, hq_mem.2⟩
  have hvb := gapfree5VarBoxes_mem hP hm2G hpU_mem hqU_mem hm2_mem haM_mem haP_mem
  rcases hvb_eq : gapfree5VarBoxes pUpper qUpper hdr.m2Box hdr.aMinusBox hdr.aPlusBox with
    ⟨v0Box, v1Box⟩
  rw [hvb_eq] at hleaf hvb
  dsimp (config := { zeta := false }) only at hleaf hvb
  set sumHiS := gapfree5SumHi ⟨pa, pa⟩ ⟨qI.lo, qI.lo⟩ v0Box v1Box zb
  have hsum_le :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) ≤
        sumHiS.toReal :=
    gapfree5SumHi_ge hP hpa_pos.le hqa_pos.le ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      hp_mem.1 hq_mem.1 hvb.1 hvb.2 hz_hi
  cases hcdf : gapfree5GaussLo withGaussian hdr.sqrt5 hdr.mlI pI qI za pb with
  | none =>
    rw [hcdf] at hleaf
    dsimp only at hleaf
    cases hleaf
  | some cdfLoS =>
    rw [hcdf] at hleaf
    dsimp only at hleaf
    rw [SInt.cbv_eq] at hleaf
    have hcdf_le := gapfree5GaussLo_le hP hcdf hsqrt5 hml_pos hml_le hp_mem hq_mem rfl hz_lo
    have hscore_lt_cap :
        (DInterval.mul hdr.scaleI ⟨SInt.sub sumHiS cdfLoS, SInt.sub sumHiS cdfLoS⟩).hi.toReal <
          hdr.capLo.toReal :=
      (SInt.blt_iff_toReal_lt _ _).mp hleaf
    dsimp only [gapfreeFiveScoreMajorant]
    rw [← hz_eq]
    set w := (z - 5 * p) * halfAbsMean P / (Real.sqrt 5 * p * q)
    change Real.sqrt 5 / thirdAbsoluteMoment P *
      ((∑ j ∈ Finset.range 6,
          (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
            gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
        gaussianCDF w) < 4097 / 10000
    set diffReal :=
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
        gaussianCDF w
    have hscale_pos : 0 < Real.sqrt 5 / thirdAbsoluteMoment P :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) hP.thirdAbsoluteMoment_pos
    by_cases hdiff_pos : diffReal ≤ 0
    · have hle0 := mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hdiff_pos
      linarith
    · have hdiff_gt0 : 0 < diffReal := lt_of_not_ge hdiff_pos
      have hscale_le :
          Real.sqrt 5 / thirdAbsoluteMoment P ≤ Real.sqrt 5 / (477 / 400 : ℝ) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg 5) (by norm_num) hrho_lo
      have hdiff_le : diffReal ≤ (SInt.sub sumHiS cdfLoS).toReal := by
        rw [SInt.toReal_sub]
        linarith
      have hmul_le :
          Real.sqrt 5 / thirdAbsoluteMoment P * diffReal ≤
            (Real.sqrt 5 / (477 / 400 : ℝ)) * (SInt.sub sumHiS cdfLoS).toReal := by
        calc
          Real.sqrt 5 / thirdAbsoluteMoment P * diffReal ≤
              (Real.sqrt 5 / (477 / 400 : ℝ)) * diffReal :=
            mul_le_mul_of_nonneg_right hscale_le hdiff_gt0.le
          _ ≤ (Real.sqrt 5 / (477 / 400 : ℝ)) * (SInt.sub sumHiS cdfLoS).toReal :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      have hprod_mem := DInterval.mem_mul hscale
        (show (⟨SInt.sub sumHiS cdfLoS, SInt.sub sumHiS cdfLoS⟩ : DInterval).mem
          (SInt.sub sumHiS cdfLoS).toReal from ⟨le_rfl, le_rfl⟩)
      linarith [hprod_mem.2]

private theorem bisectGapfree5_sound :
    ∀ (fuel : Nat) {withGaussian : Bool} {hdr : Gapfree5Header}
      {pa pb za zb : SInt}
      {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P) {t z : ℝ},
      bisectGapfree5 fuel withGaussian hdr pa pb za zb = true →
      Gapfree5HeaderValid hdr P →
      (⟨pa, pb⟩ : DInterval).mem (P (Set.Ioi 0) : ℝ) →
      z = 5 * (P (Set.Ioi 0) : ℝ) +
        (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t →
      z ≤ zb.toReal →
      (withGaussian = true → za.toReal ≤ z) →
      gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ)
  | 0, withGaussian, hdr, pa, pb, za, zb, P, hP, t, z, hbis, hhdr, hp_mem, hz_eq, hz_hi, hz_lo => by
    unfold bisectGapfree5 at hbis
    by_cases hleaf : checkGapfree5Leaf withGaussian hdr pa pb za zb = true
    · exact checkGapfree5Leaf_sound hP hleaf hhdr hp_mem hz_eq hz_hi hz_lo
    · simp [hleaf] at hbis
  | fuel' + 1, withGaussian, hdr, pa, pb, za, zb, P, hP, t, z, hbis, hhdr, hp_mem, hz_eq, hz_hi, hz_lo => by
    unfold bisectGapfree5 at hbis
    by_cases hleaf : checkGapfree5Leaf withGaussian hdr pa pb za zb = true
    · exact checkGapfree5Leaf_sound hP hleaf hhdr hp_mem hz_eq hz_hi hz_lo
    · rw [ite_eq_right hleaf] at hbis
      dsimp (config := { zeta := false }) only at hbis
      set dp := SInt.sub pb pa
      set dz := SInt.sub zb za
      set dp8 := SInt.mulUnscaled (SInt.ofNatUnscaled 8) dp
      by_cases hsplit : SInt.ble dz dp8 = true
      · rw [ite_eq_left hsplit, SInt.cbv_eq] at hbis
        simp only [Bool.and_eq_true] at hbis
        set pm := SInt.fdivNat (SInt.add pa pb) 2
        rcases le_total (P (Set.Ioi 0) : ℝ) pm.toReal with hle | hge
        · exact bisectGapfree5_sound fuel' hP hbis.1 hhdr ⟨hp_mem.1, hle⟩ hz_eq hz_hi hz_lo
        · exact bisectGapfree5_sound fuel' hP hbis.2 hhdr ⟨hge, hp_mem.2⟩ hz_eq hz_hi hz_lo
      · rw [ite_eq_right hsplit, SInt.cbv_eq] at hbis
        simp only [Bool.and_eq_true] at hbis
        set zm := SInt.fdivNat (SInt.add za zb) 2
        rcases le_total z zm.toReal with hle | hge
        · exact bisectGapfree5_sound fuel' hP hbis.1 hhdr hp_mem hz_eq hle hz_lo
        · exact bisectGapfree5_sound fuel' hP hbis.2 hhdr hp_mem hz_eq hz_hi (fun _ => hge)

private theorem gapfree5MlI_lo_le {bLo : URat} (hbLoV : bLo.valid = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho_hi : thirdAbsoluteMoment P ≤ 6 / 5)
    (hbeta_lo : bLo.toReal ≤ signedSecondMoment P) :
    (gapfree5MlI bLo).lo.toReal ≤ halfAbsMean P := by
  have hbLo_nn : 0 ≤ bLo.toReal := URat.toReal_nonneg bLo
  have hbLo_mem : (DInterval.ofURat bLo).mem bLo.toReal := DInterval.mem_ofURat hbLoV
  have hml_val_mem : (gapfree5MlI bLo).mem ((5 : ℝ) * (1 + bLo.toReal ^ 2) / 12) := by
    unfold gapfree5MlI
    have h1 := DInterval.mem_add (DInterval.mem_ofNat 1) (DInterval.mem_sq hbLo_mem)
    rw [Nat.cast_one] at h1
    have h2 := DInterval.mem_mulNat 5 h1
    simpa [Nat.cast_ofNat] using DInterval.mem_divNat h2 (by decide : 1 ≤ 12)
  have hm_ge := hP.halfAbsMean_ge_of_beta_rho
  have hrho_pos := hP.thirdAbsoluteMoment_pos
  have hb2_le : bLo.toReal ^ 2 ≤ signedSecondMoment P ^ 2 :=
    pow_le_pow_left₀ hbLo_nn hbeta_lo 2
  have hden_le : 2 * thirdAbsoluteMoment P ≤ 12 / 5 := by linarith
  have hm_ge_formula : (5 : ℝ) * (1 + bLo.toReal ^ 2) / 12 ≤ halfAbsMean P := by
    calc
      (5 : ℝ) * (1 + bLo.toReal ^ 2) / 12 = (1 + bLo.toReal ^ 2) / (12 / 5) := by ring
      _ ≤ (1 + signedSecondMoment P ^ 2) / (12 / 5) := by linarith
      _ ≤ (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ ≤ halfAbsMean P := hm_ge
  exact hml_val_mem.1.trans hm_ge_formula

private theorem gapfree5M2Box_mem {mlI : DInterval} (hmlG : mlI.posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hml_le_m : mlI.lo.toReal ≤ halfAbsMean P) :
    (gapfree5M2Box mlI).mem (halfAbsMean P ^ 2) ∧
      (gapfree5TwoMl2LoPt mlI).lo.toReal ≤ 2 * halfAbsMean P ^ 2 := by
  have hml_lo_pos : 0 < mlI.lo.toReal := (DInterval.posGuard_iff mlI).mp hmlG
  have hml2_lo : (gapfree5Ml2LoPt mlI).lo.toReal ≤ halfAbsMean P ^ 2 := by
    unfold gapfree5Ml2LoPt
    have hm0 : (DInterval.sq ⟨mlI.lo, mlI.lo⟩).mem (mlI.lo.toReal ^ 2) :=
      DInterval.mem_sq ⟨le_rfl, le_rfl⟩
    exact hm0.1.trans (pow_le_pow_left₀ hml_lo_pos.le hml_le_m 2)
  refine ⟨⟨hml2_lo, ?_⟩, ?_⟩
  · unfold gapfree5M2Box
    dsimp only
    rw [DInterval.toReal_ofNat_hi, Nat.cast_one]
    nlinarith [hP.four_mul_halfAbsMean_sq_le.2, hP.halfAbsMean_pos]
  · unfold gapfree5TwoMl2LoPt
    have hpt_mem : (gapfree5Ml2LoPt mlI).mem (gapfree5Ml2LoPt mlI).lo.toReal := ⟨le_rfl, le_rfl⟩
    have hm_lo : (DInterval.mulNat 2 (gapfree5Ml2LoPt mlI)).mem
        (2 * (gapfree5Ml2LoPt mlI).lo.toReal) := by
      simpa using DInterval.mem_mulNat 2 hpt_mem
    exact hm_lo.1.trans (by linarith)

private theorem gapfree5AMinusBox_mem {bLo : URat} (hbLoV : bLo.valid = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hbeta_lo : bLo.toReal ≤ signedSecondMoment P) :
    (gapfree5AMinusBox bLo).mem (negSecondMoment P) := by
  unfold gapfree5AMinusBox
  have hbLo_mem : (DInterval.ofURat bLo).mem bLo.toReal := DInterval.mem_ofURat hbLoV
  have hm1 := DInterval.mem_divNat
    (DInterval.mem_sub (DInterval.mem_ofNat 1) hbLo_mem) (by decide : 1 ≤ 2)
  rw [Nat.cast_one, Nat.cast_ofNat] at hm1
  refine ⟨by rw [SInt.toReal_zero]; exact hP.pos_and_neg_secondMoment_pos.2.le, ?_⟩
  have hle : negSecondMoment P ≤ (1 - bLo.toReal) / 2 := by
    rw [negSecondMoment_eq hP]; linarith
  exact hle.trans hm1.2

private theorem gapfree5APlusBox_mem {bHi : URat} (hbHiV : bHi.valid = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hbeta_hi : signedSecondMoment P ≤ bHi.toReal) :
    (gapfree5APlusBox bHi).mem (posSecondMoment P) := by
  unfold gapfree5APlusBox
  have hbHi_mem : (DInterval.ofURat bHi).mem bHi.toReal := DInterval.mem_ofURat hbHiV
  have hm1 := DInterval.mem_divNat
    (DInterval.mem_add (DInterval.mem_ofNat 1) hbHi_mem) (by decide : 1 ≤ 2)
  rw [Nat.cast_one, Nat.cast_ofNat] at hm1
  refine ⟨by rw [SInt.toReal_zero]; exact hP.pos_and_neg_secondMoment_pos.1.le, ?_⟩
  have hle : posSecondMoment P ≤ (1 + bHi.toReal) / 2 := by
    rw [posSecondMoment_eq hP]; linarith
  exact hle.trans hm1.2

private theorem gapfree5PlS_le {mlI : DInterval} {bHi : URat}
    (hbHiV : bHi.valid = true)
    (hdenPosG : (DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi)).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hbeta_hi : signedSecondMoment P ≤ bHi.toReal)
    (h2ml2_lo : (gapfree5TwoMl2LoPt mlI).lo.toReal ≤ 2 * halfAbsMean P ^ 2) :
    (gapfree5PlS mlI bHi).toReal ≤ (P (Set.Ioi 0) : ℝ) := by
  unfold gapfree5PlS
  set denPos := DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi)
  have hpt_mem : (gapfree5TwoMl2LoPt mlI).mem (gapfree5TwoMl2LoPt mlI).lo.toReal :=
    ⟨le_rfl, le_rfl⟩
  have hdenPos_mem : denPos.mem (1 + bHi.toReal) := by
    simpa [denPos] using DInterval.mem_add (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hbHiV)
  have hdiv := DInterval.mem_divPos hdenPosG hpt_mem hdenPos_mem
  have h1bHi_pos : 0 < 1 + bHi.toReal := DInterval.pos_of_posGuard hdenPosG hdenPos_mem
  have h1 : (gapfree5TwoMl2LoPt mlI).lo.toReal / (1 + bHi.toReal) ≤
      (2 * halfAbsMean P ^ 2) / (1 + bHi.toReal) :=
    div_le_div_of_nonneg_right h2ml2_lo h1bHi_pos.le
  have h1b_pos : 0 < 1 + signedSecondMoment P := by
    linarith [(abs_lt.mp hP.abs_signedSecondMoment_lt_one).1]
  have h2 : (2 * halfAbsMean P ^ 2) / (1 + bHi.toReal) ≤
      (2 * halfAbsMean P ^ 2) / (1 + signedSecondMoment P) :=
    div_le_div_of_nonneg_left (by positivity) h1b_pos (by linarith)
  have h3 : (2 * halfAbsMean P ^ 2) / (1 + signedSecondMoment P) =
      halfAbsMean P ^ 2 / posSecondMoment P := by
    rw [posSecondMoment_eq hP]
    have hden_ne : 1 + signedSecondMoment P ≠ 0 := h1b_pos.ne'
    have hden2_ne : (1 + signedSecondMoment P) / 2 ≠ 0 := by linarith
    field_simp [hden_ne, hden2_ne]
  exact (hdiv.1.trans (by linarith)).trans hP.signMass_bounds_of_moments.1

private theorem gapfree5PuS_ge {mlI : DInterval} {bLo : URat}
    (hbLoV : bLo.valid = true)
    (hdenNegG : (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo)).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hbeta_lo : bLo.toReal ≤ signedSecondMoment P)
    (h2ml2_lo : (gapfree5TwoMl2LoPt mlI).lo.toReal ≤ 2 * halfAbsMean P ^ 2) :
    (P (Set.Ioi 0) : ℝ) ≤ (gapfree5PuS mlI bLo).toReal := by
  unfold gapfree5PuS
  set denNeg := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo)
  set qlS := (DInterval.divPos (gapfree5TwoMl2LoPt mlI) denNeg).lo
  have hpt_mem : (gapfree5TwoMl2LoPt mlI).mem (gapfree5TwoMl2LoPt mlI).lo.toReal :=
    ⟨le_rfl, le_rfl⟩
  have hdenNeg_mem : denNeg.mem (1 - bLo.toReal) := by
    simpa [denNeg] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hbLoV)
  have hdiv := DInterval.mem_divPos hdenNegG hpt_mem hdenNeg_mem
  have h1bLo_pos : 0 < 1 - bLo.toReal := DInterval.pos_of_posGuard hdenNegG hdenNeg_mem
  have h1b_neg_pos : 0 < 1 - signedSecondMoment P := by
    linarith [(abs_lt.mp hP.abs_signedSecondMoment_lt_one).2]
  have h1 : (gapfree5TwoMl2LoPt mlI).lo.toReal / (1 - bLo.toReal) ≤
      (2 * halfAbsMean P ^ 2) / (1 - bLo.toReal) :=
    div_le_div_of_nonneg_right h2ml2_lo h1bLo_pos.le
  have h2 : (2 * halfAbsMean P ^ 2) / (1 - bLo.toReal) ≤
      (2 * halfAbsMean P ^ 2) / (1 - signedSecondMoment P) :=
    div_le_div_of_nonneg_left (by positivity) h1b_neg_pos (by linarith)
  have h3 : (2 * halfAbsMean P ^ 2) / (1 - signedSecondMoment P) =
      halfAbsMean P ^ 2 / negSecondMoment P := by
    rw [negSecondMoment_eq hP]
    have hden_ne : 1 - signedSecondMoment P ≠ 0 := h1b_neg_pos.ne'
    have hden2_ne : (1 - signedSecondMoment P) / 2 ≠ 0 := by linarith
    field_simp [hden_ne, hden2_ne]
  have hql_le : qlS.toReal ≤ halfAbsMean P ^ 2 / negSecondMoment P :=
    hdiv.1.trans (by linarith)
  have hsub := DInterval.mem_sub (DInterval.mem_ofNat 1)
    (show (⟨qlS, qlS⟩ : DInterval).mem qlS.toReal from ⟨le_rfl, le_rfl⟩)
  rw [Nat.cast_one] at hsub
  exact (hP.signMass_bounds_of_moments.2.trans (by linarith)).trans hsub.2

private theorem buildGapfree5Header_sound {bLo bHi : URat} {hdr : Gapfree5Header}
    (hb : buildGapfree5Header bLo bHi = some hdr)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc bLo.toReal bHi.toReal) :
    Gapfree5HeaderValid hdr P := by
  unfold buildGapfree5Header at hb
  obtain ⟨hvalid, hb⟩ := option_ite_some_val hb
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨hbLoV, hbHiV⟩, _⟩
  cases hsqrt : DInterval.sqrtCheckedPos (DInterval.ofNat 5) with
  | none => rw [hsqrt] at hb; cases hb
  | some sqrt5 =>
    rw [hsqrt] at hb
    dsimp (config := { zeta := false }) only at hb
    set rhoLoI := DInterval.ofURat ⟨477, 400⟩
    set mlI := gapfree5MlI bLo
    set m2Box := gapfree5M2Box mlI
    set denPos := DInterval.add (DInterval.ofNat 1) (DInterval.ofURat bHi)
    set denNeg := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat bLo)
    obtain ⟨hguards, hb⟩ := option_ite_some_val hb
    simp only [Option.some.injEq] at hb
    subst hb
    simp only [Bool.and_eq_true] at hguards
    rcases hguards with ⟨⟨⟨⟨hrhoG, hmlG⟩, _⟩, hdenPosG⟩, hdenNegG⟩
    obtain ⟨hsqrt5_mem, _, _⟩ := DInterval.mem_sqrtCheckedPos hsqrt
      (by simpa using DInterval.mem_ofNat 5)
    have hrhoLo_mem : rhoLoI.mem (477 / 400 : ℝ) := by
      simpa [rhoLoI, URat.toReal] using DInterval.mem_ofURat (q := ⟨477, 400⟩) (by decide)
    have hscale_mem : (DInterval.divPos sqrt5 rhoLoI).mem (Real.sqrt 5 / (477 / 400 : ℝ)) :=
      DInterval.mem_divPos hrhoG hsqrt5_mem hrhoLo_mem
    have hcap_mem : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
    have hml_lo_pos : 0 < mlI.lo.toReal := (DInterval.posGuard_iff mlI).mp hmlG
    have hml_le_m : mlI.lo.toReal ≤ halfAbsMean P := gapfree5MlI_lo_le hbLoV hP hrho.2 hbeta.1
    obtain ⟨hm2Box_mem, h2ml2_lo⟩ := gapfree5M2Box_mem hmlG hP hml_le_m
    exact ⟨hsqrt5_mem, hrho.1, hscale_mem, hml_lo_pos, hml_le_m, hm2Box_mem,
      gapfree5AMinusBox_mem hbLoV hP hbeta.1,
      gapfree5APlusBox_mem hbHiV hP hbeta.2,
      hcap_mem.1,
      ⟨gapfree5PlS_le hbHiV hdenPosG hP hbeta.2 h2ml2_lo,
       gapfree5PuS_ge hbLoV hdenNegG hP hbeta.1 h2ml2_lo⟩⟩

/-- Soundness of `checkGapfree5Slab`: verifies `gapfreeFiveScoreMajorant P t < 4097 / 10000`
whenever `z ∈ [0, 5]` on `[bLo, bHi]`. -/
theorem checkGapfree5Slab_sound {bLo bHi : URat}
    (hok : checkGapfree5Slab bLo bHi = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc bLo.toReal bHi.toReal)
    {t : ℝ}
    (hz : (5 * (P (Set.Ioi 0) : ℝ) +
      (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t) ∈ Set.Icc (0 : ℝ) 5) :
    gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ) := by
  unfold checkGapfree5Slab at hok
  cases hh : buildGapfree5Header bLo bHi with
  | none => rw [hh] at hok; cases hok
  | some hdr =>
    rw [hh] at hok
    dsimp (config := { zeta := false }) only at hok
    rw [Gapfree5Header.cbv_eq] at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩, hk4⟩
    have hhdr := buildGapfree5Header_sound hh hP hrho hbeta
    have hp_mem : (⟨hdr.plS, hdr.puS⟩ : DInterval).mem (P (Set.Ioi 0) : ℝ) :=
      hhdr.2.2.2.2.2.2.2.2.2
    set z := 5 * (P (Set.Ioi 0) : ℝ) +
      (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t
    rcases le_total z 1 with hz1 | hz1
    · exact bisectGapfree5_sound 18 hP hk0 hhdr hp_mem rfl
        (by rw [DInterval.toReal_ofNat_hi, Nat.cast_one]; exact hz1)
        (fun _ => by rw [DInterval.toReal_ofNat_lo, Nat.cast_zero]; exact hz.1)
    · rcases le_total z 2 with hz2 | hz2
      · exact bisectGapfree5_sound 18 hP hk1 hhdr hp_mem rfl
          (by rw [DInterval.toReal_ofNat_hi, Nat.cast_ofNat]; exact hz2)
          (fun _ => by rw [DInterval.toReal_ofNat_lo, Nat.cast_one]; exact hz1)
      · rcases le_total z 3 with hz3 | hz3
        · exact bisectGapfree5_sound 18 hP hk2 hhdr hp_mem rfl
            (by rw [DInterval.toReal_ofNat_hi, Nat.cast_ofNat]; exact hz3)
            (fun _ => by rw [DInterval.toReal_ofNat_lo, Nat.cast_ofNat]; exact hz2)
        · rcases le_total z 4 with hz4 | hz4
          · exact bisectGapfree5_sound 18 hP hk3 hhdr hp_mem rfl
              (by rw [DInterval.toReal_ofNat_hi, Nat.cast_ofNat]; exact hz4)
              (fun _ => by rw [DInterval.toReal_ofNat_lo, Nat.cast_ofNat]; exact hz3)
          · exact bisectGapfree5_sound 18 hP hk4 hhdr hp_mem rfl
              (by rw [DInterval.toReal_ofNat_hi, Nat.cast_ofNat]; exact hz.2)
              (fun _ => by rw [DInterval.toReal_ofNat_lo, Nat.cast_ofNat]; exact hz4)

/-- Soundness of `checkGapfree5Nonpos`: verifies `gapfreeFiveScoreMajorant P t < 4097 / 10000`
whenever `z ≤ 0` on `[bLo, bHi]`. -/
theorem checkGapfree5Nonpos_sound {bLo bHi : URat}
    (hok : checkGapfree5Nonpos bLo bHi = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc bLo.toReal bHi.toReal)
    {t : ℝ}
    (hz : 5 * (P (Set.Ioi 0) : ℝ) +
      (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t ≤ 0) :
    gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ) := by
  unfold checkGapfree5Nonpos at hok
  cases hh : buildGapfree5Header bLo bHi with
  | none => rw [hh] at hok; cases hok
  | some hdr =>
    rw [hh] at hok
    dsimp (config := { zeta := false }) only at hok
    rw [Gapfree5Header.cbv_eq] at hok
    have hhdr := buildGapfree5Header_sound hh hP hrho hbeta
    have hp_mem : (⟨hdr.plS, hdr.puS⟩ : DInterval).mem (P (Set.Ioi 0) : ℝ) :=
      hhdr.2.2.2.2.2.2.2.2.2
    exact bisectGapfree5_sound 6 hP hok hhdr hp_mem rfl
      (by rw [SInt.toReal_zero]; exact hz)
      (fun h => by cases h)

/-! ## 6. Kernel Verification of the 12 `β`-Slabs + Left Ray (`z ≤ 0`) + Right Ray (`5 ≤ z`) -/

theorem gapfree5_nonpos_ok :
    checkGapfree5Nonpos ⟨17, 50⟩ ⟨35139006743001, 100000000000000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab00_ok : checkGapfree5Slab ⟨17, 50⟩ ⟨341, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab01_ok : checkGapfree5Slab ⟨341, 1000⟩ ⟨342, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab02_ok : checkGapfree5Slab ⟨342, 1000⟩ ⟨343, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab03_ok : checkGapfree5Slab ⟨343, 1000⟩ ⟨344, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab04_ok : checkGapfree5Slab ⟨344, 1000⟩ ⟨345, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab05_ok : checkGapfree5Slab ⟨345, 1000⟩ ⟨346, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab06_ok : checkGapfree5Slab ⟨346, 1000⟩ ⟨347, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab07_ok : checkGapfree5Slab ⟨347, 1000⟩ ⟨348, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab08_ok : checkGapfree5Slab ⟨348, 1000⟩ ⟨349, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab09_ok : checkGapfree5Slab ⟨349, 1000⟩ ⟨350, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab10_ok : checkGapfree5Slab ⟨350, 1000⟩ ⟨351, 1000⟩ = true := by
  prawitz_kernel_rfl

theorem gapfree5_slab11_ok :
    checkGapfree5Slab ⟨351, 1000⟩ ⟨35139006743001, 100000000000000⟩ = true := by
  prawitz_kernel_rfl

/-- Elementary Gaussian Mills tail bound on the right ray `5 ≤ z` (`main.tex`, line 3090):
`w ≥ √5 * m / p > 2`, so `1 - Φ(w) ≤ Φ(-2) ≤ φ(2) / 2 < 1 / 25`, giving score `< 9 / 100`. -/
private theorem gapfreeFiveScoreMajorant_lt_of_five_le_z {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc (17 / 50 : ℝ) (35139006743001 / 100000000000000))
    {t : ℝ}
    (hz5 : 5 ≤ 5 * (P (Set.Ioi 0) : ℝ) +
      (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t) :
    gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ) := by
  set p := (P (Set.Ioi 0) : ℝ)
  set q := (P (Set.Ioi 0)ᶜ : ℝ)
  set m := halfAbsMean P
  set z := 5 * p + p * q / m * t
  obtain ⟨hp_pos, hq_pos, hpq_sum⟩ := hP.signMass_pos_and_add_one
  have hm_ge : (9 / 20 : ℝ) < m := by
    have hm_formula := hP.halfAbsMean_ge_of_beta_rho
    have hrho_pos := hP.thirdAbsoluteMoment_pos
    have hb2 : (17 / 50 : ℝ) ^ 2 ≤ signedSecondMoment P ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hbeta.1 2
    have hden_le : 2 * thirdAbsoluteMoment P ≤ 12 / 5 := by linarith [hrho.2]
    have h1 : (2789 / 6000 : ℝ) ≤ (1 + signedSecondMoment P ^ 2) / (12 / 5) := by linarith
    have h2 : (1 + signedSecondMoment P ^ 2) / (12 / 5) ≤
        (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    linarith
  have hp_lt : p < (2 / 5 : ℝ) := by
    have hp_hi := hP.signMass_bounds_of_moments.2
    have han_pos := hP.pos_and_neg_secondMoment_pos.2
    have han_le : negSecondMoment P ≤ (33 / 100 : ℝ) := by
      rw [negSecondMoment_eq hP]
      linarith [hbeta.1]
    have hm2_gt : (81 / 400 : ℝ) < m ^ 2 := by nlinarith
    have hquot_gt : (3 / 5 : ℝ) < m ^ 2 / negSecondMoment P := by
      rw [lt_div_iff₀ han_pos]
      nlinarith
    linarith
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt : Real.sqrt 5 < (9 / 4 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set w := (z - 5 * p) * m / (Real.sqrt 5 * p * q)
  have hw_gt2 : (2 : ℝ) ≤ w := by
    have hz_sub : 5 * q ≤ z - 5 * p := by linarith
    have hden_pos : 0 < Real.sqrt 5 * p * q := by positivity
    have hstep1 : (5 * q) * m / (Real.sqrt 5 * p * q) ≤ w := by
      dsimp [w]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz_sub hP.halfAbsMean_pos.le) hden_pos.le
    have hsimp : (5 * q) * m / (Real.sqrt 5 * p * q) = Real.sqrt 5 * m / p := by
      have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hs5_ne : (Real.sqrt 5 : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Real.sqrt 5).ne'
      have hp_ne : p ≠ 0 := hp_pos.ne'
      have hq_ne : q ≠ 0 := hq_pos.ne'
      field_simp [hp_ne, hq_ne, hs5_ne]
      rw [hs5_sq]
    rw [hsimp] at hstep1
    have hmp : (2 : ℝ) < Real.sqrt 5 * m / p := by
      rw [lt_div_iff₀ hp_pos]
      nlinarith
    linarith
  -- Bound Cantelli sum by 1
  have hbinom_one :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ)) = 1 := by
    have hs := congrArg (fun x : ℝ≥0 => (x : ℝ))
      (Mixture.sum_binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)))
    rw [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_add] at hs
    have h1 : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by linarith
    rw [h1, one_pow] at hs
    exact hs
  have hsum_le_one :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) ≤ 1 := by
    calc
      (∑ j ∈ Finset.range 6,
          (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
            gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) ≤
          ∑ j ∈ Finset.range 6,
            (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (gapfreeCantelliTerm_le_one (signCountVariance_nonneg P 5 j) _)
          (NNReal.coe_nonneg _)
      _ = 1 := by simpa using hbinom_one
  -- Mills bound `1 - gaussianCDF w ≤ 1 - gaussianCDF 2 = gaussianCDF (-2) < 1 / 25`
  have h1m_cdf_lt : 1 - gaussianCDF w < (1 / 25 : ℝ) := by
    have hmono : gaussianCDF 2 ≤ gaussianCDF w := gaussianCDF_mono hw_gt2
    have hneg2 : 1 - gaussianCDF 2 = gaussianCDF (-2) := by
      linarith [gaussianCDF_neg 2]
    have hmills := gaussianCDF_neg_le_mills (by norm_num : (0 : ℝ) < 2)
    have hpdf2 : gaussianPDFReal 0 1 2 = gaussianPDFReal 0 1 0 * Real.exp (-2) := by
      simpa [neg_div] using (gaussianPDFReal_std_eq 2).trans (by norm_num)
    have hexp2_ge : (5 : ℝ) ≤ Real.exp 2 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3)
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp_neg2 : Real.exp (-2) ≤ (1 / 5 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp2_ge
    have hphi0_lt : gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) :=
      lt_phi0RatHi.trans (by norm_num [phi0RatHi])
    have hpdf2_lt : gaussianPDFReal 0 1 2 / 2 < (1 / 25 : ℝ) := by
      rw [hpdf2]
      have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
      have h1 : gaussianPDFReal 0 1 0 * Real.exp (-2) < (2 / 5 : ℝ) * Real.exp (-2) :=
        mul_lt_mul_of_pos_right hphi0_lt hexp_pos
      linarith
    linarith
  -- Combine with `√5 / ρ < 9 / 4`
  unfold gapfreeFiveScoreMajorant
  change Real.sqrt 5 / thirdAbsoluteMoment P *
    ((∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
      gaussianCDF w) < 4097 / 10000
  have hscale_pos : 0 < Real.sqrt 5 / thirdAbsoluteMoment P :=
    div_pos (by linarith) hP.thirdAbsoluteMoment_pos
  have hscale_lt : Real.sqrt 5 / thirdAbsoluteMoment P < (9 / 4 : ℝ) := by
    rw [div_lt_iff₀ hP.thirdAbsoluteMoment_pos]
    nlinarith [hrho.1]
  have hdiff_lt :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
        gaussianCDF w < (1 / 25 : ℝ) := by
    linarith
  by_cases hdiff_nn :
      (∑ j ∈ Finset.range 6,
        (Mixture.binomialWeight 5 (P (Set.Ioi 0)ᶜ) (P (Set.Ioi 0)) j : ℝ) *
          gapfreeCantelliTerm (Mixture.signCountVariance P 5 j) ((j : ℝ) - z)) -
        gaussianCDF w ≤ 0
  · have hle0 := mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hdiff_nn
    linarith
  · have hgt0 := lt_of_not_ge hdiff_nn
    nlinarith

/-! ## 7. Proposition `j:finite:gapfree5-result` (`The positive corner`) -/

/-- **Proposition `j:finite:gapfree5-result` (majorant form, `main.tex`, lines 3072–3091):**
For every standardized law `P` with `477 / 400 ≤ thirdAbsoluteMoment P ≤ 6 / 5` and
`17 / 50 ≤ signedSecondMoment P ≤ 35139006743001 / 10^14`, the conditional Cantelli score
majorant in equation `j:finite:gapfree-bound` is strictly below `4097 / 10000` across all
`t : ℝ`. -/
theorem StandardizedLaw.gapfreeFiveScoreMajorant_lt_fourier_cap {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc (17 / 50 : ℝ) (35139006743001 / 100000000000000))
    (t : ℝ) :
    gapfreeFiveScoreMajorant P t < (4097 / 10000 : ℝ) := by
  set z := 5 * (P (Set.Ioi 0) : ℝ) +
    (P (Set.Ioi 0) : ℝ) * (P (Set.Ioi 0)ᶜ : ℝ) / halfAbsMean P * t
  by_cases hz0 : z ≤ 0
  · exact checkGapfree5Nonpos_sound gapfree5_nonpos_ok hP hrho
      ⟨by simpa [URat.toReal] using hbeta.1, by simpa [URat.toReal] using hbeta.2⟩ hz0
  · by_cases hz5 : 5 ≤ z
    · exact gapfreeFiveScoreMajorant_lt_of_five_le_z hP hrho hbeta hz5
    · have hz_mem : z ∈ Set.Icc (0 : ℝ) 5 := ⟨le_of_not_ge hz0, le_of_not_ge hz5⟩
      set β := signedSecondMoment P
      rcases le_total β (341 / 1000 : ℝ) with hb1 | hb1
      · exact checkGapfree5Slab_sound gapfree5_slab00_ok hP hrho
          ⟨by simpa [URat.toReal] using hbeta.1, by simpa [URat.toReal] using hb1⟩ hz_mem
      · rcases le_total β (342 / 1000 : ℝ) with hb2 | hb2
        · exact checkGapfree5Slab_sound gapfree5_slab01_ok hP hrho
            ⟨by simpa [URat.toReal] using hb1, by simpa [URat.toReal] using hb2⟩ hz_mem
        · rcases le_total β (343 / 1000 : ℝ) with hb3 | hb3
          · exact checkGapfree5Slab_sound gapfree5_slab02_ok hP hrho
              ⟨by simpa [URat.toReal] using hb2, by simpa [URat.toReal] using hb3⟩ hz_mem
          · rcases le_total β (344 / 1000 : ℝ) with hb4 | hb4
            · exact checkGapfree5Slab_sound gapfree5_slab03_ok hP hrho
                ⟨by simpa [URat.toReal] using hb3, by simpa [URat.toReal] using hb4⟩ hz_mem
            · rcases le_total β (345 / 1000 : ℝ) with hb5 | hb5
              · exact checkGapfree5Slab_sound gapfree5_slab04_ok hP hrho
                  ⟨by simpa [URat.toReal] using hb4, by simpa [URat.toReal] using hb5⟩ hz_mem
              · rcases le_total β (346 / 1000 : ℝ) with hb6 | hb6
                · exact checkGapfree5Slab_sound gapfree5_slab05_ok hP hrho
                    ⟨by simpa [URat.toReal] using hb5, by simpa [URat.toReal] using hb6⟩ hz_mem
                · rcases le_total β (347 / 1000 : ℝ) with hb7 | hb7
                  · exact checkGapfree5Slab_sound gapfree5_slab06_ok hP hrho
                      ⟨by simpa [URat.toReal] using hb6, by simpa [URat.toReal] using hb7⟩ hz_mem
                  · rcases le_total β (348 / 1000 : ℝ) with hb8 | hb8
                    · exact checkGapfree5Slab_sound gapfree5_slab07_ok hP hrho
                        ⟨by simpa [URat.toReal] using hb7, by simpa [URat.toReal] using hb8⟩ hz_mem
                    · rcases le_total β (349 / 1000 : ℝ) with hb9 | hb9
                      · exact checkGapfree5Slab_sound gapfree5_slab08_ok hP hrho
                          ⟨by simpa [URat.toReal] using hb8, by simpa [URat.toReal] using hb9⟩ hz_mem
                      · rcases le_total β (350 / 1000 : ℝ) with hb10 | hb10
                        · exact checkGapfree5Slab_sound gapfree5_slab09_ok hP hrho
                            ⟨by simpa [URat.toReal] using hb9, by simpa [URat.toReal] using hb10⟩ hz_mem
                        · rcases le_total β (351 / 1000 : ℝ) with hb11 | hb11
                          · exact checkGapfree5Slab_sound gapfree5_slab10_ok hP hrho
                              ⟨by simpa [URat.toReal] using hb10, by simpa [URat.toReal] using hb11⟩ hz_mem
                          · exact checkGapfree5Slab_sound gapfree5_slab11_ok hP hrho
                              ⟨by simpa [URat.toReal] using hb11, by simpa [URat.toReal] using hbeta.2⟩ hz_mem

/-- **Proposition `j:finite:gapfree5-result` (raw-sum score form):**
Under the positive-corner moment conditions (`477 / 400 ≤ ρ ≤ 6 / 5`,
`17 / 50 ≤ β ≤ 35139006743001 / 10^14`), the five-summand positive signed raw-sum score is
strictly below `4097 / 10000` for every raw threshold `t : ℝ`. -/
theorem StandardizedLaw.rawScore_five_lt_fourier_cap_of_positive_corner
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc (17 / 50 : ℝ) (35139006743001 / 100000000000000))
    (t : ℝ) :
    Real.sqrt 5 / thirdAbsoluteMoment P * (rawSumCDF P 5 t - gaussianCDF (t / Real.sqrt 5)) <
      (4097 / 10000 : ℝ) :=
  (hP.rawScore_five_le_gapfreeFiveScoreMajorant t).trans_lt
    (hP.gapfreeFiveScoreMajorant_lt_fourier_cap hrho hbeta t)

/-- **Proposition `j:finite:gapfree5-result` (normalized `positiveCdfScore` form):**
Under the positive-corner moment conditions (`477 / 400 ≤ ρ ≤ 6 / 5`,
`17 / 50 ≤ β ≤ 35139006743001 / 10^14`), `Mixture.positiveCdfScore P 5 x < 4097 / 10000`
for every normalized threshold `x : ℝ`. -/
theorem StandardizedLaw.positiveCdfScore_five_lt_fourier_cap_of_positive_corner
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc (17 / 50 : ℝ) (35139006743001 / 100000000000000))
    (x : ℝ) :
    Mixture.positiveCdfScore P 5 x < (4097 / 10000 : ℝ) :=
  (hP.positiveCdfScore_five_le_gapfreeFiveScoreMajorant x).trans_lt
    (hP.gapfreeFiveScoreMajorant_lt_fourier_cap hrho hbeta (Real.sqrt 5 * x))

/-- Direct `esseenConstant` corollary of `Proposition j:finite:gapfree5-result`. -/
theorem StandardizedLaw.positiveCdfScore_five_lt_esseenConstant_of_positive_corner
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ∈ Set.Icc (477 / 400 : ℝ) (6 / 5))
    (hbeta : signedSecondMoment P ∈ Set.Icc (17 / 50 : ℝ) (35139006743001 / 100000000000000))
    (x : ℝ) :
    Mixture.positiveCdfScore P 5 x < esseenConstant := by
  linarith [hP.positiveCdfScore_five_lt_fourier_cap_of_positive_corner hrho hbeta x,
    certConstCE_lower]

end BerryEsseen
