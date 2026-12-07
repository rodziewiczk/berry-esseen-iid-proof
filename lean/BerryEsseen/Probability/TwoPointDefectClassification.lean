module

public import BerryEsseen.Analysis.ConditionalPricing
public import BerryEsseen.Probability.BernoulliSharpness
public import BerryEsseen.Probability.CoupledCountEndpointTest
public import BerryEsseen.Probability.SmoothingAndTailControls
public import BerryEsseen.Probability.SupportGapDefect

/-!
# Two-Point Defect Classification, Zero-Noise Bernoulli Characterization, and Joint Defect Budget

This module formalizes the two-point characterizations and joint-defect theorems of
**Section `j:core`** (`main.tex`, lines 489–491, 517–521, 534–575) together with the zero-noise
central-tail completion of **Section `dc:tail`** (`main.tex`, lines 1510–1512):

1. **Zero sign-noise characterization (`Mixture.signNoiseBudget_eq_zero_iff`,
   `StandardizedLaw.totalCondVariance_eq_zero_iff`):**
   for any `StandardizedLaw P` (retaining arbitrary atoms and unbounded support),
   `Mixture.signNoiseBudget P = 0 ↔ P = Mixture.bernoulliReferenceLaw P hP`
   (and equivalently `totalCondVariance P = 0 ↔ P = Mixture.bernoulliReferenceLaw P hP`).
2. **Zero-noise central-tail dichotomy (`centralTail_dichotomy_pos_noise_or_bernoulli`,
   `centralTail_pstar_row_dichotomy`):**
   removes the `0 < Mixture.signNoiseBudget P` premise from `CentralTailComparison` and
   `centralTail_pstar_row_exclusion` by identifying zero-noise laws with
   `Mixture.bernoulliReferenceLaw P hP`.
3. **Exact Bernoulli support, gap charge, and defect (`support_standardizedBernoulli`,
   `supportGapJ_standardizedBernoulli`, `supportGapDefect_standardizedBernoulli`,
   `supportGapDefect_Pstar`):**
   for every `p ∈ (0, 1)`, `supportGapJ (standardizedBernoulli p hp) = 1 / √(p (1 - p))` and
   `supportGapDefect (standardizedBernoulli p hp) = bernoulliDefectProfile p`, vanishing at `Pstar`.
4. **Theorem `j:core:defect` equality classification (`StandardizedLaw.supportGapDefect_eq_zero_iff`):**
   for every `StandardizedLaw P` (no compact-support, atomlessness, or gap assumption),
   `supportGapDefect P = 0 ↔ P = Pstar`.
5. **Lemma `j:core:joint-defect` (`StandardizedLaw.supportGapDefect_ge_joint_and_simultaneous`,
   `StandardizedLaw.linear_defect_budget_of_central_gap`):**
   exact expectation (`eq. j:core:joint`) and simultaneous (`eq. j:core:simultaneous`) lower bounds
   on `supportGapDefect P` in a canonical central gap `(-A_-, A_+)`, discharging the `hjoint`
   premise of `linear_defect_budget_lower`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

private theorem map_dirac_real {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    (Measure.dirac x).map f = Measure.dirac (f x) := by
  ext S hS
  rw [Measure.map_apply hf hS, Measure.dirac_apply' x (hf hS), Measure.dirac_apply' (f x) hS]
  rfl

private theorem pos_weight_mem_Ioo {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [probMeasure_coe_eq_measureReal]
  exact hP.real_positive_weight_mem_Ioo

private theorem compl_Ioi_ae_eq_Iio_of_zero_atom {P : ProbabilityMeasure ℝ}
    (hzero : (P : Measure ℝ) ({0} : Set ℝ) = 0) :
    ((Set.Ioi (0 : ℝ))ᶜ : Set ℝ) =ᵐ[(P : Measure ℝ)] Set.Iio 0 := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · apply measure_mono_null _ hzero
    intro x ⟨hx1, hx2⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hx1) (not_lt.mp hx2))
  · have hempty : Set.Iio (0 : ℝ) \ (Set.Ioi (0 : ℝ))ᶜ = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_compl_iff, Set.mem_Ioi, not_not,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hx; linarith
    rw [hempty, measure_empty]

/-! ## 1. Zero-variance probability measures and zero sign-noise characterization -/

/-- A Borel probability measure on `ℝ` with vanishing second moment is `Measure.dirac 0`. -/
theorem measure_eq_dirac_zero_of_integral_sq_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x ^ 2) μ)
    (hsq : (∫ x : ℝ, x ^ 2 ∂μ) = 0) :
    μ = Measure.dirac 0 := by
  have hae_sq : (fun x : ℝ => x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg x) hint).mp hsq
  have hae_zero : ∀ᵐ x ∂μ, x = 0 := by
    filter_upwards [hae_sq] with x hx
    exact sq_eq_zero_iff.mp hx
  have hcompl : μ ({0} : Set ℝ)ᶜ = 0 := by
    rw [ae_iff] at hae_zero
    convert hae_zero using 2
    ext x
    simp
  ext S hS
  have hsplit : μ S = μ (S ∩ ({0} : Set ℝ)) + μ (S \ ({0} : Set ℝ)) := by
    rw [← measure_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
      (hS.diff (measurableSet_singleton 0)), Set.inter_union_sdiff]
  have hdiff_zero : μ (S \ ({0} : Set ℝ)) = 0 :=
    measure_mono_null (fun x hx => hx.2) hcompl
  rw [hsplit, hdiff_zero, add_zero, Measure.dirac_apply' 0 hS]
  by_cases h0 : (0 : ℝ) ∈ S
  · have hinter : S ∩ ({0} : Set ℝ) = ({0} : Set ℝ) :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0)
    have huniv : μ ({0} : Set ℝ) = 1 := by
      have hu : μ Set.univ = μ ({0} : Set ℝ) + μ ({0} : Set ℝ)ᶜ := by
        rw [← measure_union disjoint_compl_right (measurableSet_singleton 0).compl,
          Set.union_compl_self]
      rw [measure_univ, hcompl, add_zero] at hu
      exact hu.symm
    simp [Set.indicator_of_mem h0, hinter, huniv]
  · have hinter : S ∩ ({0} : Set ℝ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hx0⟩ =>
        h0 ((Set.mem_singleton_iff.mp hx0) ▸ hxS)
    simp [Set.indicator_of_notMem h0, hinter]

/-- `standardizedBernoulli p hp` has zero sign-noise budget and zero conditional variance. -/
theorem Mixture.signNoiseBudget_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Mixture.signNoiseBudget (standardizedBernoulli p hp) = 0 ∧
      totalCondVariance (standardizedBernoulli p hp) = 0 := by
  set P := standardizedBernoulli p hp
  have hP : StandardizedLaw P := standardizedBernoulli_standardized p hp
  have hp_mass : (P (Set.Ioi 0) : ℝ) = p := standardizedBernoulli_positive_mass p hp
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  set a := -p / Real.sqrt (p * (1 - p))
  set b := (1 - p) / Real.sqrt (p * (1 - p))
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hs_pos
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hp.2) hs_pos
  have hmean_pos : Mixture.signCenter P + Mixture.signGap P = b := by
    have h1 : (∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ)) = p * b := by
      rw [← integral_indicator measurableSet_Ioi, integral_standardizedBernoulli p hp]
      have ha_not : a ∉ Set.Ioi (0 : ℝ) := not_lt.mpr ha_neg.le
      have hb_mem : b ∈ Set.Ioi (0 : ℝ) := hb_pos
      change (1 - p) * Set.indicator (Set.Ioi 0) id a + p * Set.indicator (Set.Ioi 0) id b = p * b
      rw [Set.indicator_of_notMem ha_not, Set.indicator_of_mem hb_mem]
      dsimp [id]
      ring
    have h2 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
    rw [hp_mass] at h2
    have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) = b := by
      nlinarith [hp.1, h1, h2]
    unfold Mixture.signGap
    linarith
  have hmean_neg : Mixture.signCenter P = a := by
    have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
      exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
    have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - p := by linarith [hp_mass]
    have h1 : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) = (1 - p) * a := by
      rw [← integral_indicator measurableSet_Ioi.compl, integral_standardizedBernoulli p hp]
      have ha_mem : a ∈ (Set.Ioi (0 : ℝ))ᶜ := not_lt.mpr ha_neg.le
      have hb_not : b ∉ (Set.Ioi (0 : ℝ))ᶜ := not_not.mpr hb_pos
      change (1 - p) * Set.indicator (Set.Ioi 0)ᶜ id a +
        p * Set.indicator (Set.Ioi 0)ᶜ id b = (1 - p) * a
      rw [Set.indicator_of_mem ha_mem, Set.indicator_of_notMem hb_not]
      dsimp [id]
      ring
    have h2 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x)
    rw [hqc] at h2
    have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
    unfold Mixture.signCenter
    nlinarith [hq_pos, h1, h2]
  have hθ_zero : totalCondVariance P = 0 := by
    unfold totalCondVariance
    rw [integral_standardizedBernoulli p hp]
    have ha_not : ¬(0 < a) := not_lt.mpr ha_neg.le
    have hres_a : signResidual P a = 0 := by
      unfold signResidual signMean
      simp only [ha_not, ↓reduceIte, hmean_neg, sub_self]
    have hres_b : signResidual P b = 0 := by
      unfold signResidual signMean
      simp only [hb_pos, ↓reduceIte, hmean_pos, sub_self]
    change (1 - p) * (signResidual P a) ^ 2 + p * (signResidual P b) ^ 2 = 0
    rw [hres_a, hres_b]
    ring
  have hd_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have hs_zero : Mixture.signNoiseBudget P = 0 := by
    have hrel := hP.totalCondVariance_eq_signGap_sq_mul_budget
    rw [hθ_zero] at hrel
    nlinarith [sq_pos_of_pos hd_pos]
  exact ⟨hs_zero, hθ_zero⟩

/-- **Zero sign-noise characterization (`Section dc:tail`, `main.tex` lines 1510–1511):**
for every `StandardizedLaw P` (allowing arbitrary atoms and unbounded support),
`Mixture.signNoiseBudget P = 0` if and only if `P = Mixture.bernoulliReferenceLaw P hP`. -/
theorem Mixture.signNoiseBudget_eq_zero_iff {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Mixture.signNoiseBudget P = 0 ↔ P = Mixture.bernoulliReferenceLaw P hP := by
  constructor
  · intro hs0
    have hp_ioo0 : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := pos_weight_mem_Ioo hP
    set p : ℝ := (P (Set.Ioi 0) : ℝ)
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := hp_ioo0
    have hw : (P (Set.Ioi 0)ᶜ : ℝ) + p = 1 := by
      dsimp [p]
      exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
    have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - p := by linarith
    have hq_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
    have hint_sq := Mixture.signNoises_integrable_sq hP
    have hs0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
      integral_nonneg fun _ => sq_nonneg _
    have hs1_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
      integral_nonneg fun _ => sq_nonneg _
    have hbud : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
        p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = 0 := by
      have hs0' := hs0
      unfold Mixture.signNoiseBudget at hs0'
      rw [hqc] at hs0'
      exact hs0'
    have hint0_zero : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = 0 := by
      nlinarith [hp_ioo.1, hq_pos]
    have hint1_zero : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = 0 := by
      nlinarith [hp_ioo.1, hq_pos]
    have hdir0 : Mixture.negativeSignNoise P = Measure.dirac 0 :=
      measure_eq_dirac_zero_of_integral_sq_eq_zero _ hint_sq.1 hint0_zero
    have hdir1 : Mixture.positiveSignNoise P = Measure.dirac 0 :=
      measure_eq_dirac_zero_of_integral_sq_eq_zero _ hint_sq.2 hint1_zero
    set a := Mixture.signCenter P
    set d := Mixture.signGap P
    have hd_pos : 0 < d := Mixture.signGap_pos hP
    have hd_eq : d = 1 / Real.sqrt (p * (1 - p)) := by
      have hv : Mixture.signTotalVariance P = p * (1 - p) := by
        unfold Mixture.signTotalVariance
        rw [hqc, hs0, add_zero]
      rw [show d = Mixture.signGap P from rfl, Mixture.signGap_eq_inv_sqrt hP, hv, one_div]
    have ha_eq : a = -p / Real.sqrt (p * (1 - p)) := by
      rw [show a = Mixture.signCenter P from rfl, Mixture.signCenter_eq_neg_gap_mul_prob hP]
      change -d * p = -p / Real.sqrt (p * (1 - p))
      rw [hd_eq]
      ring
    have hab_eq : a + d = (1 - p) / Real.sqrt (p * (1 - p)) := by
      rw [ha_eq, hd_eq]
      ring
    have hpart := Mixture.affine_marginal_partition P (Set.Ioi 0) measurableSet_Ioi a d hd_pos.ne'
    change (P : Measure ℝ).map (fun x => (x - a) / d) =
      P (Set.Ioi 0)ᶜ • Mixture.negativeSignNoise P +
        P (Set.Ioi 0) • shiftOneLaw (Mixture.positiveSignNoise P) at hpart
    rw [hdir0, hdir1] at hpart
    have hinv_meas : Measurable (fun u : ℝ => a + d * u) := by fun_prop
    have hlhs : ((P : Measure ℝ).map (fun x => (x - a) / d)).map (fun u => a + d * u) =
        (P : Measure ℝ) := by
      rw [Measure.map_map hinv_meas (by fun_prop)]
      have hcomp : ((fun u : ℝ => a + d * u) ∘ fun x : ℝ => (x - a) / d) = id := by
        funext x
        dsimp [Function.comp_apply]
        field_simp [hd_pos.ne']
        ring
      rw [hcomp, Measure.map_id]
    have hshift1 : shiftOneLaw (Measure.dirac (0 : ℝ)) = Measure.dirac 1 := by
      unfold shiftOneLaw
      rw [map_dirac_real (by fun_prop) 0]
      simp
    have hrhs := congrArg (fun μ : Measure ℝ => μ.map (fun u => a + d * u)) hpart
    rw [hlhs, hshift1, Measure.map_add _ _ hinv_meas,
      Measure.map_smul _ hinv_meas.aemeasurable, Measure.map_smul _ hinv_meas.aemeasurable,
      map_dirac_real hinv_meas 0, map_dirac_real hinv_meas 1] at hrhs
    simp only [mul_zero, add_zero, mul_one] at hrhs
    apply Subtype.ext
    change (P : Measure ℝ) = (Mixture.bernoulliReferenceLaw P hP : Measure ℝ)
    rw [hrhs]
    unfold Mixture.bernoulliReferenceLaw
    rw [standardizedBernoulli_coe p hp_ioo, hab_eq, ha_eq]
    ext S _hS
    simp only [Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hcoe0 : ((P (Set.Ioi 0)ᶜ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by
      rw [← hqc, ENNReal.ofReal_coe_nnreal]
    have hcoe1 : ((P (Set.Ioi 0) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal p := by
      dsimp [p]
      rw [ENNReal.ofReal_coe_nnreal]
    rw [hcoe0, hcoe1]
  · intro hEq
    rw [hEq]
    unfold Mixture.bernoulliReferenceLaw
    exact (Mixture.signNoiseBudget_standardizedBernoulli _).1

/-- Equivalent characterization in terms of `totalCondVariance P` (`θ = E[W^2] = 0`). -/
theorem StandardizedLaw.totalCondVariance_eq_zero_iff {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    totalCondVariance P = 0 ↔ P = Mixture.bernoulliReferenceLaw P hP := by
  rw [hP.totalCondVariance_eq_signGap_sq_mul_budget]
  have hd_sq_pos : 0 < (Mixture.signGap P) ^ 2 := sq_pos_of_pos (Mixture.signGap_pos hP)
  have hiff : (Mixture.signGap P) ^ 2 * Mixture.signNoiseBudget P = 0 ↔
      Mixture.signNoiseBudget P = 0 :=
    mul_eq_zero.trans (or_iff_right hd_sq_pos.ne')
  exact hiff.trans (Mixture.signNoiseBudget_eq_zero_iff hP)

/-- Vanishing sign-noise budget forces zero mass at the origin `(P : Measure ℝ) {0} = 0`. -/
theorem StandardizedLaw.measure_zero_eq_zero_of_signNoiseBudget_eq_zero
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs0 : Mixture.signNoiseBudget P = 0) :
    (P : Measure ℝ) ({0} : Set ℝ) = 0 := by
  have hEq := (Mixture.signNoiseBudget_eq_zero_iff hP).mp hs0
  have hp_ioo0 : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := pos_weight_mem_Ioo hP
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := hp_ioo0
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp_ioo
  have ha_ne : (0 : ℝ) ≠ -p / Real.sqrt (p * (1 - p)) :=
    ne_of_gt (div_neg_of_neg_of_pos (neg_neg_of_pos hp_ioo.1) hs_pos)
  have hb_ne : (0 : ℝ) ≠ (1 - p) / Real.sqrt (p * (1 - p)) :=
    ne_of_lt (div_pos (sub_pos.mpr hp_ioo.2) hs_pos)
  have hcoe := congrArg (fun Q : ProbabilityMeasure ℝ => (Q : Measure ℝ) ({0} : Set ℝ)) hEq
  rw [hcoe]
  unfold Mixture.bernoulliReferenceLaw
  rw [standardizedBernoulli_coe p hp_ioo]
  simp [ha_ne, hb_ne]

/-! ## 2. Zero-noise completion of the `n ≥ 1000` central-tail comparison (`main.tex` lines 1510–1512) -/

/-- **Central-tail zero-noise dichotomy (`Section dc:tail`, `main.tex` lines 1510–1512):**
under the `centralTail` hypotheses without assuming `0 < Mixture.signNoiseBudget P`,
`Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) ≤ T`, and either the
strict inequality `< T` holds or `P = Mixture.bernoulliReferenceLaw P hP`. In particular,
if `Mixture.binomialReferenceScore P n k < T`, then `< T` holds unconditionally across
all `0 ≤ Mixture.signNoiseBudget P`. -/
theorem centralTail_dichotomy_pos_noise_or_bernoulli
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {a₀ a₁ d₀ c R₀ A aLow aHigh u T : ℝ}
    (hc : (19987 / 20000 : ℝ) ≤ c)
    (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hR₀_nn : 0 ≤ R₀) (hR₀_hi : R₀ ≤ 20039 / 20000)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hAbs₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A)
    (haLow : centralTailSlopeLower ≤ aLow) (haLe : aLow ≤ aHigh)
    (haHigh : aHigh ≤ centralTailSlopeUpper)
    (hderiv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      aLow ≤ deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ∧
      deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ≤ aHigh)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ 2 / 25)
    (ht_lo : (1 - 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P) ≤
      Mixture.signCountVariance P n k)
    (ht_hi : Mixture.signCountVariance P n k ≤
      (1 + 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P))
    (hbk : (4011 / 5000 : ℝ) ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k)
    (hrep : centralTailRepair P n k u ≤
      52 * ((n : ℝ) * Mixture.signNoiseBudget P) / (125 * (n : ℝ)))
    (hCB : Mixture.binomialReferenceScore P n k ≤ T) :
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) ≤ T ∧
      (Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T ∨
        P = Mixture.bernoulliReferenceLaw P hP) ∧
      (Mixture.binomialReferenceScore P n k < T →
        Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T) := by
  have hmain := centralTail_rhoB_mul_score_sub_le P hP hn hk hc hinward hgap
    hR₀_nn hR₀_hi hratio hBound₀ hBound₁ hA_nn hA_hi hAbs₀ hAbs₁
    haLow haLe haHigh hderiv hu hlam_hi ht_lo ht_hi hbk hrep
  have hrhoB_pos : 0 < rhoB (P (Set.Ioi 0) : ℝ) := rhoB_pos_of_mem_Ioo (pos_weight_mem_Ioo hP)
  have hs_nn : 0 ≤ Mixture.signNoiseBudget P := Mixture.signNoiseBudget_nonneg P
  have hrhs_np : -(3803 / 500000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P) ≤ 0 := by
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hscore_le_CB :
      Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) ≤
        Mixture.binomialReferenceScore P n k := by
    by_contra hgt
    have hpos : 0 < rhoB (P (Set.Ioi 0) : ℝ) *
        (Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) -
          Mixture.binomialReferenceScore P n k) :=
      mul_pos hrhoB_pos (sub_pos.mpr (lt_of_not_ge hgt))
    linarith
  refine ⟨hscore_le_CB.trans hCB, ?_, fun hCB_lt => hscore_le_CB.trans_lt hCB_lt⟩
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · exact Or.inr ((Mixture.signNoiseBudget_eq_zero_iff hP).mp hs0.symm)
  · exact Or.inl (centralTail_positiveCdfScore_lt_of_pos_noise P hP hn hk hc hinward hgap
      hR₀_nn hR₀_hi hratio hBound₀ hBound₁ hA_nn hA_hi hAbs₀ hAbs₁
      haLow haLe haHigh hderiv hu hs_pos hlam_hi ht_lo ht_hi hbk hrep hCB)

/-- **End-to-end `pstar`-row dichotomy for `n ≥ 1000` without assuming positive noise:**
on `[418 / 1000, 420 / 1000] ∋ pstar`, either `positiveCdfScore P n (signPhaseThreshold P n k u) < T`
or `P = Mixture.bernoulliReferenceLaw P hP` (and if `normalizedScore (bernoulliReferenceLaw P hP) n < T`,
then `< T` holds unconditionally). -/
theorem centralTail_pstar_row_dichotomy
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {a₀ a₁ u T : ℝ}
    (hp_row : (P (Set.Ioi 0) : ℝ) ∈ Icc (418 / 1000 : ℝ) (420 / 1000 : ℝ))
    (hδ : |(k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)| ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ 13 / 20000)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hAbs₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ 11 / 20)
    (hAbs₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ 11 / 20)
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ 2 / 25)
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hbin_le : Mixture.binomialReferenceScore P n k ≤ T)
    (hT_ge : (2 / 5 : ℝ) ≤ T) :
    (Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T ∨
      P = Mixture.bernoulliReferenceLaw P hP) ∧
    (normalizedScore (Mixture.bernoulliReferenceLaw P hP) n < T →
      Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T) := by
  have hdich : Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T ∨
      P = Mixture.bernoulliReferenceLaw P hP := by
    rcases eq_or_lt_of_le (Mixture.signNoiseBudget_nonneg P) with hs0 | hs_pos
    · exact Or.inr ((Mixture.signNoiseBudget_eq_zero_iff hP).mp hs0.symm)
    · exact Or.inl (centralTail_pstar_row_exclusion P hP hn hk hp_row hδ ha₀ ha₁ hinward
        hBound₀ hBound₁ hAbs₀ hAbs₁ hlam_hi hs_pos hu hbin_le hT_ge)
  refine ⟨hdich, fun hbern_lt => ?_⟩
  rcases hdich with hlt | hEq
  · exact hlt
  · have hle := positiveCdfScore_le_normalizedScore P hP n (Mixture.signPhaseThreshold P n k u)
    have hnorm_eq : normalizedScore P n = normalizedScore (Mixture.bernoulliReferenceLaw P hP) n :=
      congrArg (fun Q => normalizedScore Q n) hEq
    linarith

/-! ## 3. Exact support, gap charge, and defect of `standardizedBernoulli` (`main.tex` lines 534–539) -/

/-- The closed support of `standardizedBernoulli p hp` is the two-point set
`{-p / √(p (1 - p)), (1 - p) / √(p (1 - p))}`. -/
theorem support_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (standardizedBernoulli p hp : Measure ℝ).support =
      {-p / Real.sqrt (p * (1 - p)), (1 - p) / Real.sqrt (p * (1 - p))} := by
  set P := standardizedBernoulli p hp
  set a := -p / Real.sqrt (p * (1 - p))
  set b := (1 - p) / Real.sqrt (p * (1 - p))
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hs_pos
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hp.2) hs_pos
  have hab : a ≠ b := ne_of_lt (ha_neg.trans hb_pos)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hc1 : ENNReal.ofReal (1 - p) ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hc2 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
  have hopen_compl : IsOpen ({a, b} : Set ℝ)ᶜ :=
    (IsClosed.union isClosed_singleton isClosed_singleton).isOpen_compl
  have hcoe_ab : (P : Measure ℝ) =
      ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b :=
    standardizedBernoulli_coe p hp
  have hnull_compl : (P : Measure ℝ) ({a, b} : Set ℝ)ᶜ = 0 := by
    rw [hcoe_ab]
    have ha_not : a ∉ ({a, b} : Set ℝ)ᶜ := fun h => h (Or.inl rfl)
    have hb_not : b ∉ ({a, b} : Set ℝ)ᶜ := fun h => h (Or.inr rfl)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hopen_compl.measurableSet,
      Set.indicator_of_notMem ha_not, Set.indicator_of_notMem hb_not, mul_zero, add_zero]
  have hsub : (P : Measure ℝ).support ⊆ ({a, b} : Set ℝ) := by
    intro x hx
    by_contra hnot
    exact Measure.subset_compl_support_of_isOpen hopen_compl hnull_compl hnot hx
  have ha_mem : a ∈ (P : Measure ℝ).support := by
    by_contra ha_not
    set U : Set ℝ := ((P : Measure ℝ).support ∪ {b})ᶜ
    have hU_open : IsOpen U := (Measure.isClosed_support.union isClosed_singleton).isOpen_compl
    have hU_zero : (P : Measure ℝ) U = 0 :=
      measure_mono_null (fun x hx hxs => hx (Or.inl hxs)) Measure.measure_compl_support
    have haU : a ∈ U := fun h => h.elim ha_not (fun h_eq => hab h_eq)
    rw [hcoe_ab] at hU_zero
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
      Measure.dirac_apply' _ hU_open.measurableSet, Set.indicator_of_mem haU, Pi.one_apply,
      mul_one] at hU_zero
    exact hc1 hU_zero.1
  have hb_mem : b ∈ (P : Measure ℝ).support := by
    by_contra hb_not
    set U : Set ℝ := ((P : Measure ℝ).support ∪ {a})ᶜ
    have hU_open : IsOpen U := (Measure.isClosed_support.union isClosed_singleton).isOpen_compl
    have hU_zero : (P : Measure ℝ) U = 0 :=
      measure_mono_null (fun x hx hxs => hx (Or.inl hxs)) Measure.measure_compl_support
    have hbU : b ∈ U := fun h => h.elim hb_not (fun h_eq => hab h_eq.symm)
    rw [hcoe_ab] at hU_zero
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
      Measure.dirac_apply' _ hU_open.measurableSet, Set.indicator_of_mem hbU, Pi.one_apply,
      mul_one] at hU_zero
    exact hc2 hU_zero.2
  refine Set.Subset.antisymm hsub ?_
  intro x hx
  rcases hx with rfl | rfl
  · exact ha_mem
  · exact hb_mem

/-- `standardizedBernoulli p hp` has a unique canonical `BoundedSupportGap`, namely
`(-p / √(p (1 - p)), (1 - p) / √(p (1 - p)))`. -/
theorem existsUnique_boundedSupportGap_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! g : BoundedSupportGap (standardizedBernoulli p hp),
      g.left = -p / Real.sqrt (p * (1 - p)) ∧
        g.right = (1 - p) / Real.sqrt (p * (1 - p)) := by
  set a := -p / Real.sqrt (p * (1 - p))
  set b := (1 - p) / Real.sqrt (p * (1 - p))
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hs_pos
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hp.2) hs_pos
  have hab : a < b := ha_neg.trans hb_pos
  have hsupp := support_standardizedBernoulli hp
  have ha_mem : a ∈ (standardizedBernoulli p hp : Measure ℝ).support := by
    rw [hsupp]; exact Or.inl rfl
  have hb_mem : b ∈ (standardizedBernoulli p hp : Measure ℝ).support := by
    rw [hsupp]; exact Or.inr rfl
  have hgap : ∀ x ∈ Ioo a b, x ∉ (standardizedBernoulli p hp : Measure ℝ).support := by
    intro x hx hx_mem
    rw [hsupp] at hx_mem
    rcases hx_mem with rfl | rfl
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2
  let g₀ : BoundedSupportGap (standardizedBernoulli p hp) := ⟨(a, b), hab, ha_mem, hb_mem, hgap⟩
  refine ⟨g₀, ⟨rfl, rfl⟩, fun g _ => ?_⟩
  have hl := g.left_mem
  have hr := g.right_mem
  have hlt := g.left_lt_right
  rw [hsupp] at hl hr
  change g.left = a ∨ g.left = b at hl
  change g.right = a ∨ g.right = b at hr
  have hl_eq : g.left = a := by
    rcases hl with h1 | h2
    · exact h1
    · rcases hr with h3 | h4 <;> linarith
  have hr_eq : g.right = b := by
    rcases hr with h1 | h2
    · linarith
    · exact h2
  apply Subtype.ext
  exact Prod.ext hl_eq hr_eq

/-- Exact `halfAbsMean`, `thirdSignedMoment`, `supportGapJ`, and `supportGapDefect` for
`standardizedBernoulli p hp` (`main.tex`, lines 534–539). -/
theorem moments_and_defect_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    halfAbsMean (standardizedBernoulli p hp) = Real.sqrt (p * (1 - p)) ∧
      thirdSignedMoment (standardizedBernoulli p hp) =
        (1 - 2 * p) / Real.sqrt (p * (1 - p)) ∧
      supportGapJ (standardizedBernoulli p hp) = 1 / Real.sqrt (p * (1 - p)) ∧
      supportGapDefect (standardizedBernoulli p hp) = bernoulliDefectProfile p := by
  set P := standardizedBernoulli p hp
  have hv_pos : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have hsq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hv_pos.le
  set a := -p / Real.sqrt (p * (1 - p))
  set b := (1 - p) / Real.sqrt (p * (1 - p))
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hs_pos
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hp.2) hs_pos
  -- 1. `halfAbsMean P = √(p (1 - p))`.
  have hm : halfAbsMean P = Real.sqrt (p * (1 - p)) := by
    unfold halfAbsMean
    rw [← integral_indicator measurableSet_Ioi, integral_standardizedBernoulli p hp]
    have ha_not : a ∉ Set.Ioi (0 : ℝ) := not_lt.mpr ha_neg.le
    have hb_mem : b ∈ Set.Ioi (0 : ℝ) := hb_pos
    change (1 - p) * Set.indicator (Set.Ioi 0) id a +
      p * Set.indicator (Set.Ioi 0) id b = Real.sqrt (p * (1 - p))
    rw [Set.indicator_of_notMem ha_not, Set.indicator_of_mem hb_mem]
    dsimp [id, b]
    field_simp [hs_pos.ne']
    linarith [hsq]
  -- 2. `thirdSignedMoment P = (1 - 2 p) / √(p (1 - p))`.
  have hγ : thirdSignedMoment P = (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
    unfold thirdSignedMoment
    rw [integral_standardizedBernoulli p hp]
    have hcube : (Real.sqrt (p * (1 - p))) ^ 3 =
        Real.sqrt (p * (1 - p)) * (p * (1 - p)) := by
      calc (Real.sqrt (p * (1 - p))) ^ 3
          = Real.sqrt (p * (1 - p)) * (Real.sqrt (p * (1 - p))) ^ 2 := by ring
        _ = Real.sqrt (p * (1 - p)) * (p * (1 - p)) := by rw [hsq]
    calc (1 - p) * (-p / Real.sqrt (p * (1 - p))) ^ 3 +
          p * ((1 - p) / Real.sqrt (p * (1 - p))) ^ 3
        = (p * (1 - p)) * (1 - 2 * p) / (Real.sqrt (p * (1 - p))) ^ 3 := by ring
      _ = (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
          rw [hcube, mul_comm (Real.sqrt (p * (1 - p))) (p * (1 - p)),
            mul_div_mul_left _ _ hv_pos.ne']
  -- 3. `supportGapJ P = 1 / √(p (1 - p))`.
  obtain ⟨g₀, ⟨hg₀_l, hg₀_r⟩, hg₀_uniq⟩ := existsUnique_boundedSupportGap_standardizedBernoulli hp
  have huniq_all : ∀ g : BoundedSupportGap P, g = g₀ := by
    intro g
    have hl := g.left_mem
    have hr := g.right_mem
    have hlt := g.left_lt_right
    rw [support_standardizedBernoulli hp] at hl hr
    change g.left = a ∨ g.left = b at hl
    change g.right = a ∨ g.right = b at hr
    have hl_eq : g.left = a := by
      rcases hl with h1 | h2
      · exact h1
      · rcases hr with h3 | h4 <;> linarith
    have hr_eq : g.right = b := by
      rcases hr with h1 | h2
      · linarith
      · exact h2
    exact hg₀_uniq g ⟨hl_eq, hr_eq⟩
  have hJ : supportGapJ P = 1 / Real.sqrt (p * (1 - p)) := by
    unfold supportGapJ GapFamily.J
    rw [tsum_eq_single g₀ (fun g hg => absurd (huniq_all g) hg)]
    have hu : (boundedSupportGaps P).u g₀ < 0 := by
      change g₀.left < 0
      rw [hg₀_l]
      exact ha_neg
    have hv : 0 < (boundedSupportGaps P).v g₀ := by
      change 0 < g₀.right
      rw [hg₀_r]
      exact hb_pos
    rw [(boundedSupportGaps P).central_charge g₀ hu hv]
    change halfAbsMean P * (-g₀.left + g₀.right) ^ 2 = 1 / Real.sqrt (p * (1 - p))
    rw [hm, hg₀_l, hg₀_r]
    have hlen : -(-p / Real.sqrt (p * (1 - p))) + (1 - p) / Real.sqrt (p * (1 - p)) =
        1 / Real.sqrt (p * (1 - p)) := by ring
    rw [hlen]
    field_simp [hs_pos.ne']
  -- 4. `supportGapDefect P = bernoulliDefectProfile p`.
  have hD : supportGapDefect P = bernoulliDefectProfile p := by
    unfold supportGapDefect GapFamily.defect bernoulliDefectProfile pstar
    change (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
        3 * supportGapJ P =
      (6 + 2 * Real.sqrt 10) * (p - (4 - Real.sqrt 10) / 2) ^ 2 / Real.sqrt (p * (1 - p))
    rw [thirdAbsoluteMoment_standardizedBernoulli p hp, rhoB, hγ, hJ]
    set σ := Real.sqrt 10
    have h10 : σ ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have h10_3 : σ ^ 3 = 10 * σ := by
      calc σ ^ 3 = σ * σ ^ 2 := by ring
        _ = 10 * σ := by rw [h10]; ring
    field_simp [hs_pos.ne']
    ring_nf
    rw [h10_3, h10]
    ring
  exact ⟨hm, hγ, hJ, hD⟩

theorem supportGapJ_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    supportGapJ (standardizedBernoulli p hp) = 1 / Real.sqrt (p * (1 - p)) :=
  (moments_and_defect_standardizedBernoulli hp).2.2.1

theorem supportGapDefect_standardizedBernoulli {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    supportGapDefect (standardizedBernoulli p hp) = bernoulliDefectProfile p :=
  (moments_and_defect_standardizedBernoulli hp).2.2.2

/-- Esseen's extremal standardized Bernoulli law `Pstar` has zero support-gap defect. -/
theorem supportGapDefect_Pstar : supportGapDefect Pstar = 0 := by
  unfold Pstar
  rw [supportGapDefect_standardizedBernoulli pstar_mem_Ioo]
  exact (bernoulliDefectProfile_eq_zero_iff pstar_mem_Ioo).mpr rfl

/-! ## 4. Theorem `j:core:defect` equality classification (`supportGapDefect P = 0 ↔ P = Pstar`) -/

/-- **Theorem `j:core:defect` equality classification (`main.tex`, lines 489–491 & 517–521):**
among all standardized Borel probability laws `P` (with no compact-support, atomlessness, or
gap assumption), `supportGapDefect P = 0` holds if and only if `P = Pstar`. -/
theorem StandardizedLaw.supportGapDefect_eq_zero_iff {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    supportGapDefect P = 0 ↔ P = Pstar := by
  constructor
  · intro hD0
    have hD_le_two : supportGapDefect P ≤ 2 := by linarith
    obtain ⟨g, hgl, hgr, _, hT_sum⟩ := hP.exists_central_gap_of_supportGapDefect_le_two hD_le_two
    have h10 : (3 : ℝ) < Real.sqrt 10 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hr1 := hP.thirdAbsoluteMoment_ge_one
    have hsmall : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P := by
      nlinarith
    have hzero_atom : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
      hP.measure_zero_atom_of_small_supportGapDefect hsmall
    set A := -g.left
    set B := g.right
    have hA_pos : 0 < A := neg_pos.mpr hgl
    have hB_pos : 0 < B := hgr
    have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
      measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A, B] using g.measure_gap)
    obtain ⟨hRp_nn, hRn_nn, hTp_nn, hTn_nn, hTp_ge, hTn_ge, _, _, _⟩ :=
      hP.central_gap_moment_bounds hA_pos.le hB_pos.le hgap_ae
    rw [hD0] at hT_sum
    have hTp_zero : centralTPos P B = 0 := by linarith
    have hTn_zero : centralTNeg P A = 0 := by linarith
    have hRp_zero : centralRPos P B = 0 := by nlinarith
    have hRn_zero : centralRNeg P A = 0 := by nlinarith
    -- Show `x = B` a.e. on `Set.Ioi 0` via `∫_{x > 0} x (x - B)^2 dP = T_+ - 2 B R_+ = 0`.
    have hint_pos_sub : Integrable (fun x : ℝ => |x| ^ 3 - 2 * B * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) :=
      hP.integrable_abs_cube.restrict.sub (hP.integrable_sq.restrict.const_mul (2 * B))
    have hint_pos_zero : (∫ x in Set.Ioi (0 : ℝ), x * (x - B) ^ 2 ∂(P : Measure ℝ)) = 0 := by
      have heq_fn : Set.EqOn (fun x : ℝ => x * (x - B) ^ 2)
          (fun x : ℝ => (|x| ^ 3 - 2 * B * x ^ 2) + B ^ 2 * x) (Set.Ioi 0) := by
        intro x hx
        dsimp only
        rw [abs_of_pos (Set.mem_Ioi.mp hx)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq_fn,
        integral_add hint_pos_sub (hP.integrable_id.restrict.const_mul (B ^ 2)),
        integral_sub hP.integrable_abs_cube.restrict
          (hP.integrable_sq.restrict.const_mul (2 * B)),
        integral_const_mul, integral_const_mul]
      change posThirdMoment P - 2 * B * posSecondMoment P + B ^ 2 * halfAbsMean P = 0
      have hid : posThirdMoment P - 2 * B * posSecondMoment P + B ^ 2 * halfAbsMean P =
          centralTPos P B - 2 * B * centralRPos P B := by
        unfold centralTPos centralRPos
        ring
      rw [hid, hTp_zero, hRp_zero]
      ring
    have hint_pos_int : Integrable (fun x : ℝ => x * (x - B) ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
      have heq_fn : (fun x : ℝ => x * (x - B) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)]
          (fun x : ℝ => (|x| ^ 3 - 2 * B * x ^ 2) + B ^ 2 * x) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun x hx => by
          rw [abs_of_pos (Set.mem_Ioi.mp hx)]; ring
      exact (hint_pos_sub.add (hP.integrable_id.restrict.const_mul (B ^ 2))).congr heq_fn.symm
    have hpos_nn : 0 ≤ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)] (fun x : ℝ => x * (x - B) ^ 2) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun x hx =>
        mul_nonneg (Set.mem_Ioi.mp hx).le (sq_nonneg _)
    have hpos_ae_eq : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), x = B := by
      have hz := (integral_eq_zero_iff_of_nonneg_ae hpos_nn hint_pos_int).mp hint_pos_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hz
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hz] with x hx hx_pos
      have h0 : x * (x - B) ^ 2 = 0 := hx hx_pos
      rcases mul_eq_zero.mp h0 with hx0 | hsq0
      · exact absurd hx0 (ne_of_gt (Set.mem_Ioi.mp hx_pos))
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    -- Show `x = -A` a.e. on `Set.Iio 0` via `∫_{x < 0} (-x) ((-x) - A)^2 dP = T_- - 2 A R_- = 0`.
    have hint_neg_sub : Integrable (fun x : ℝ => |x| ^ 3 - 2 * A * x ^ 2)
        ((P : Measure ℝ).restrict (Set.Iio 0)) :=
      hP.integrable_abs_cube.restrict.sub (hP.integrable_sq.restrict.const_mul (2 * A))
    have hint_neg_zero : (∫ x in Set.Iio (0 : ℝ), (-x) * (-x - A) ^ 2 ∂(P : Measure ℝ)) = 0 := by
      have heq_fn : Set.EqOn (fun x : ℝ => (-x) * (-x - A) ^ 2)
          (fun x : ℝ => (|x| ^ 3 - 2 * A * x ^ 2) - A ^ 2 * x) (Set.Iio 0) := by
        intro x hx
        dsimp only
        rw [abs_of_neg (Set.mem_Iio.mp hx)]
        ring
      rw [setIntegral_congr_fun measurableSet_Iio heq_fn,
        integral_sub hint_neg_sub (hP.integrable_id.restrict.const_mul (A ^ 2)),
        integral_sub hP.integrable_abs_cube.restrict
          (hP.integrable_sq.restrict.const_mul (2 * A)),
        integral_const_mul, integral_const_mul]
      have hm_iio : (∫ x in Set.Iio (0 : ℝ), x ∂(P : Measure ℝ)) = -halfAbsMean P := by
        have hm_neg := hP.integral_neg_Iio_eq_halfAbsMean
        rw [integral_neg] at hm_neg
        linarith
      change negThirdMoment P - 2 * A * negSecondMoment P -
        A ^ 2 * (∫ x in Set.Iio (0 : ℝ), x ∂(P : Measure ℝ)) = 0
      rw [hm_iio]
      have hid : negThirdMoment P - 2 * A * negSecondMoment P - A ^ 2 * (-halfAbsMean P) =
          centralTNeg P A - 2 * A * centralRNeg P A := by
        unfold centralTNeg centralRNeg
        ring
      rw [hid, hTn_zero, hRn_zero]
      ring
    have hint_neg_int : Integrable (fun x : ℝ => (-x) * (-x - A) ^ 2)
        ((P : Measure ℝ).restrict (Set.Iio 0)) := by
      have heq_fn : (fun x : ℝ => (-x) * (-x - A) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
          (fun x : ℝ => (|x| ^ 3 - 2 * A * x ^ 2) - A ^ 2 * x) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
        exact Filter.Eventually.of_forall fun x hx => by
          rw [abs_of_neg (Set.mem_Iio.mp hx)]; ring
      exact (hint_neg_sub.sub (hP.integrable_id.restrict.const_mul (A ^ 2))).congr heq_fn.symm
    have hneg_nn : 0 ≤ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
        (fun x : ℝ => (-x) * (-x - A) ^ 2) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Iio]
      exact Filter.Eventually.of_forall fun x hx =>
        mul_nonneg (neg_nonneg.mpr (Set.mem_Iio.mp hx).le) (sq_nonneg _)
    have hneg_ae_eq : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iio 0)), x = -A := by
      have hz := (integral_eq_zero_iff_of_nonneg_ae hneg_nn hint_neg_int).mp hint_neg_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hz
      rw [ae_restrict_iff' measurableSet_Iio]
      filter_upwards [hz] with x hx hx_neg
      have h0 : (-x) * (-x - A) ^ 2 = 0 := hx hx_neg
      rcases mul_eq_zero.mp h0 with hx0 | hsq0
      · linarith [Set.mem_Iio.mp hx_neg]
      · linarith [sq_eq_zero_iff.mp hsq0]
    -- Upgrade `Set.Iio 0` to `(Set.Ioi 0)ᶜ` via `(P : Measure ℝ) {0} = 0`.
    have hcompl_ae_eq : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ), x = -A := by
      rw [ae_restrict_iff' measurableSet_Ioi.compl]
      rw [ae_restrict_iff' measurableSet_Iio] at hneg_ae_eq
      have hnot0 : ∀ᵐ x ∂(P : Measure ℝ), x ≠ 0 := by
        rw [ae_iff]
        simpa using hzero_atom
      filter_upwards [hneg_ae_eq, hnot0] with x hx hne hx_le
      exact hx (lt_of_le_of_ne (not_lt.mp hx_le) hne)
    -- Compute conditional means `B` and `-A`, proving `totalCondVariance P = 0`.
    have hmean_pos_B : Mixture.signCenter P + Mixture.signGap P = B := by
      have h1 : (∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ)) = (P (Set.Ioi 0) : ℝ) * B := by
        rw [integral_congr_ae hpos_ae_eq, integral_const, Measure.real,
          Measure.restrict_apply_univ, probMeasure_coe_eq_toReal P (Set.Ioi 0), smul_eq_mul]
      have h2 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
      have hp_pos : 0 < (P (Set.Ioi 0) : ℝ) := (pos_weight_mem_Ioo hP).1
      unfold Mixture.signGap
      nlinarith [h1, h2, hp_pos]
    have hmean_neg_A : Mixture.signCenter P = -A := by
      have h1 : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) =
          (P (Set.Ioi 0)ᶜ : ℝ) * (-A) := by
        rw [integral_congr_ae hcompl_ae_eq, integral_const, Measure.real,
          Measure.restrict_apply_univ, probMeasure_coe_eq_toReal P (Set.Ioi 0)ᶜ, smul_eq_mul]
      have h2 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x)
      have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
        exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
      have hp_lt : (P (Set.Ioi 0) : ℝ) < 1 := (pos_weight_mem_Ioo hP).2
      have hq_pos : 0 < (P (Set.Ioi 0)ᶜ : ℝ) := by linarith
      unfold Mixture.signCenter
      nlinarith [h1, h2, hq_pos]
    have hθ_pos_zero : posCondVariance P = 0 := by
      unfold posCondVariance
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      rw [ae_restrict_iff' measurableSet_Ioi] at hpos_ae_eq
      filter_upwards [hpos_ae_eq] with x hx hx_pos
      dsimp only [Pi.zero_apply]
      have hx0 : 0 < x := Set.mem_Ioi.mp hx_pos
      unfold signResidual signMean
      simp only [hx0, ↓reduceIte]
      rw [hmean_pos_B, hx hx_pos]
      ring
    have hθ_neg_zero : negCondVariance P = 0 := by
      unfold negCondVariance
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi.compl]
      rw [ae_restrict_iff' measurableSet_Ioi.compl] at hcompl_ae_eq
      filter_upwards [hcompl_ae_eq] with x hx hx_le
      dsimp only [Pi.zero_apply]
      have hn : ¬(0 < x) := hx_le
      unfold signResidual signMean
      simp only [hn, ↓reduceIte]
      rw [hmean_neg_A, hx hx_le]
      ring
    have hθ_zero : totalCondVariance P = 0 := by
      linarith [hP.posCondVariance_add_negCondVariance, hθ_pos_zero, hθ_neg_zero]
    have hBern : P = Mixture.bernoulliReferenceLaw P hP :=
      (hP.totalCondVariance_eq_zero_iff).mp hθ_zero
    have hp_ioo0 : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := pos_weight_mem_Ioo hP
    set p : ℝ := (P (Set.Ioi 0) : ℝ)
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := hp_ioo0
    have hD_bern : bernoulliDefectProfile p = 0 := by
      have hc := congrArg supportGapDefect hBern
      rw [hD0] at hc
      unfold Mixture.bernoulliReferenceLaw at hc
      rw [supportGapDefect_standardizedBernoulli hp_ioo] at hc
      exact hc.symm
    have hp_eq : p = pstar := (bernoulliDefectProfile_eq_zero_iff hp_ioo).mp hD_bern
    rw [hBern]
    apply Subtype.ext
    change (Mixture.bernoulliReferenceLaw P hP : Measure ℝ) = (Pstar : Measure ℝ)
    unfold Mixture.bernoulliReferenceLaw Pstar
    rw [standardizedBernoulli_coe p hp_ioo, standardizedBernoulli_coe pstar pstar_mem_Ioo, hp_eq]
  · intro hEq
    rw [hEq]
    exact supportGapDefect_Pstar

/-! ## 5. Lemma `j:core:joint-defect` (`main.tex` lines 543–575) and discharge of `hjoint` -/

private theorem joint_defect_deterministic_identity (p ℓ a₀ a₁ : ℝ) :
    let q := 1 - p
    let m := p * q * ℓ
    let w := ℓ ^ 2 * p * q
    let A_bar_neg := ℓ * p
    let A_bar_pos := ℓ * q
    let A_neg := ℓ * (p - a₀)
    let A_pos := ℓ * (q - a₁)
    let d := a₀ + a₁
    let σ := Real.sqrt 10
    (σ - 1) * (m * A_bar_pos ^ 2) + (σ + 1) * (m * A_bar_neg ^ 2) +
        6 * A_pos * (m * A_bar_pos) + 6 * A_neg * (m * A_bar_neg) -
        6 * m * (A_neg ^ 2 + A_neg * A_pos + A_pos ^ 2) =
      ℓ * w * (6 + 2 * σ) * (p - pstar) ^ 2 + 6 * ℓ * w * (d * (1 - d) + a₀ * a₁) := by
  dsimp only
  unfold pstar
  set s10 := Real.sqrt 10
  have hs2 : s10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3 : s10 ^ 3 = 10 * s10 := by
    calc s10 ^ 3 = s10 * s10 ^ 2 := by ring
      _ = 10 * s10 := by rw [hs2]; ring
  ring_nf
  rw [hs3, hs2]
  ring

/-- Magnitude `ā_- = ℓ p = m / q` of the negative conditional mean (`main.tex` line 545). -/
def negSignMeanMag (P : ProbabilityMeasure ℝ) : ℝ :=
  Mixture.signGap P * (P (Set.Ioi 0) : ℝ)

/-- Magnitude `ā_+ = ℓ (1 - p) = m / p` of the positive conditional mean (`main.tex` line 545). -/
def posSignMeanMag (P : ProbabilityMeasure ℝ) : ℝ :=
  Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ))

/-- Raw negative-side inward displacement `Δ_- = ā_- - A_-` from gap endpoint `-A_-` (`main.tex` line 545). -/
def negCentralInward (P : ProbabilityMeasure ℝ) (A_neg : ℝ) : ℝ :=
  negSignMeanMag P - A_neg

/-- Raw positive-side inward displacement `Δ_+ = ā_+ - A_+` from gap endpoint `A_+` (`main.tex` line 545). -/
def posCentralInward (P : ProbabilityMeasure ℝ) (A_pos : ℝ) : ℝ :=
  posSignMeanMag P - A_pos

/-- Bernoulli-normalized negative inward displacement `a₀ = Δ_- / ℓ` (`main.tex` line 546). -/
def negNormInward (P : ProbabilityMeasure ℝ) (A_neg : ℝ) : ℝ :=
  negCentralInward P A_neg / Mixture.signGap P

/-- Bernoulli-normalized positive inward displacement `a₁ = Δ_+ / ℓ` (`main.tex` line 546). -/
def posNormInward (P : ProbabilityMeasure ℝ) (A_pos : ℝ) : ℝ :=
  posCentralInward P A_pos / Mixture.signGap P

/-- Signwise conditional second- and third-moment decompositions (`main.tex` lines 567–569):
when `(P : Measure ℝ) {0} = 0`, `M_{2,+} = m ā_+ + θ_+`, `M_{2,-} = m ā_- + θ_-`,
`M_{3,+} = m ā_+^2 + ∫_{x > 0} (x + 2 ā_+) W^2 dP`, and
`M_{3,-} = m ā_-^2 + ∫_{x < 0} (-x + 2 ā_-) W^2 dP`. -/
theorem StandardizedLaw.signwise_moments_eq_condVariance
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hzero_atom : (P : Measure ℝ) ({0} : Set ℝ) = 0) :
    posSecondMoment P = halfAbsMean P * posSignMeanMag P + posCondVariance P ∧
      negSecondMoment P = halfAbsMean P * negSignMeanMag P + negCondVariance P ∧
      posThirdMoment P = halfAbsMean P * (posSignMeanMag P) ^ 2 +
        (∫ x in Set.Ioi (0 : ℝ),
          (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ∧
      negThirdMoment P = halfAbsMean P * (negSignMeanMag P) ^ 2 +
        (∫ x in Set.Iio (0 : ℝ),
          (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) := by
  have hc_center : Mixture.signCenter P = -negSignMeanMag P := by
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    unfold negSignMeanMag; ring
  have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P = posSignMeanMag P := by
    rw [hc_center]
    unfold negSignMeanMag posSignMeanMag; ring
  have hm_eq : halfAbsMean P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
    have h1 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
    have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        Mixture.signCenter P + Mixture.signGap P := by
      unfold Mixture.signGap; ring
    rw [hcomp, hc_pos_mean] at h1
    unfold halfAbsMean
    unfold posSignMeanMag at h1
    linarith only [h1]
  have hset_eq := compl_Ioi_ae_eq_Iio_of_zero_atom hzero_atom
  -- 1. `posSecondMoment P = m * ā_+ + posCondVariance P`.
  have hM2_pos : posSecondMoment P = halfAbsMean P * posSignMeanMag P + posCondVariance P := by
    have heq_fn : Set.EqOn (fun x : ℝ => x ^ 2)
        (fun x : ℝ => (posSignMeanMag P * x + posSignMeanMag P * signResidual P x) +
          (signResidual P x) ^ 2)
        (Set.Ioi 0) := by
      intro x hx
      have hx0 := Set.mem_Ioi.mp hx
      dsimp only
      unfold signResidual signMean
      simp only [hx0, ↓reduceIte]
      rw [hc_pos_mean]
      ring
    have hint12 : Integrable (fun x : ℝ => posSignMeanMag P * x + posSignMeanMag P * signResidual P x)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) :=
      (hP.integrable_id.restrict.const_mul _).add
        (hP.integrable_signResidual.restrict.const_mul _)
    unfold posSecondMoment
    rw [setIntegral_congr_fun measurableSet_Ioi heq_fn,
      integral_add hint12 hP.integrable_signResidual_sq.restrict,
      integral_add (hP.integrable_id.restrict.const_mul _)
        (hP.integrable_signResidual.restrict.const_mul _),
      integral_const_mul, integral_const_mul, hP.setIntegral_signResidual_Ioi]
    change posSignMeanMag P * halfAbsMean P + posSignMeanMag P * 0 + posCondVariance P = _
    ring
  -- 2. `negSecondMoment P = m * ā_- + negCondVariance P`.
  have hM2_neg : negSecondMoment P = halfAbsMean P * negSignMeanMag P + negCondVariance P := by
    have hsum2 : posSecondMoment P + negSecondMoment P = 1 := by
      have h1 := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_sq
      rw [hP.second_moment_one] at h1
      have hc_iio : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ)) = negSecondMoment P := by
        unfold negSecondMoment; exact setIntegral_congr_set hset_eq
      rw [← hc_iio]
      exact h1
    have h1mθ : 1 - totalCondVariance P =
        halfAbsMean P * (posSignMeanMag P + negSignMeanMag P) := by
      rw [hP.one_sub_totalCondVariance_eq, hm_eq]
      unfold posSignMeanMag negSignMeanMag
      ring
    have hθ_sum := hP.posCondVariance_add_negCondVariance
    linarith only [hM2_pos, hsum2, h1mθ, hθ_sum]
  -- 3. `posThirdMoment P = m * ā_+^2 + ∫_{x > 0} (x + 2 * ā_+) * W^2 dP`.
  have hM3_pos : posThirdMoment P = halfAbsMean P * (posSignMeanMag P) ^ 2 +
      ∫ x in Set.Ioi (0 : ℝ),
        (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    have hint_k : Integrable (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
      have heq_k : (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)]
          (fun x : ℝ => (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun x hx => by
          have hx0 := Set.mem_Ioi.mp hx
          change (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 =
            (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3
          unfold signResidual signMean
          simp only [hx0, ↓reduceIte, abs_of_pos hx0]
          rw [hc_pos_mean]
          ring
      exact ((hP.integrable_abs_cube.restrict.sub
        (hP.integrable_id.restrict.const_mul (3 * (posSignMeanMag P) ^ 2))).add
        (integrable_const _)).congr heq_k.symm
    have heq_fn : Set.EqOn (fun x : ℝ => |x| ^ 3)
        (fun x : ℝ => ((posSignMeanMag P) ^ 2 * x + 2 * (posSignMeanMag P) ^ 2 * signResidual P x) +
          (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2) (Set.Ioi 0) := by
      intro x hx
      have hx0 := Set.mem_Ioi.mp hx
      dsimp only
      unfold signResidual signMean
      simp only [hx0, ↓reduceIte, abs_of_pos hx0]
      rw [hc_pos_mean]
      ring
    have hint12 : Integrable
        (fun x : ℝ => (posSignMeanMag P) ^ 2 * x + 2 * (posSignMeanMag P) ^ 2 * signResidual P x)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) :=
      (hP.integrable_id.restrict.const_mul _).add (hP.integrable_signResidual.restrict.const_mul _)
    unfold posThirdMoment
    rw [setIntegral_congr_fun measurableSet_Ioi heq_fn,
      integral_add hint12 hint_k,
      integral_add (hP.integrable_id.restrict.const_mul _)
        (hP.integrable_signResidual.restrict.const_mul _),
      integral_const_mul, integral_const_mul, hP.setIntegral_signResidual_Ioi]
    change (posSignMeanMag P) ^ 2 * halfAbsMean P + 2 * (posSignMeanMag P) ^ 2 * 0 + _ = _
    ring
  -- 4. `negThirdMoment P = m * ā_-^2 + ∫_{x < 0} (-x + 2 * ā_-) * W^2 dP`.
  have hM3_neg : negThirdMoment P = halfAbsMean P * (negSignMeanMag P) ^ 2 +
      ∫ x in Set.Iio (0 : ℝ),
        (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    have hint_k : Integrable (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2)
        ((P : Measure ℝ).restrict (Set.Iio 0)) := by
      have heq_k : (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
          (fun x : ℝ => (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
        exact Filter.Eventually.of_forall fun x hx => by
          have hx0 := Set.mem_Iio.mp hx
          have hn : ¬(0 < x) := not_lt.mpr hx0.le
          change (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 =
            (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3
          unfold signResidual signMean
          simp only [hn, ↓reduceIte, abs_of_neg hx0]
          rw [hc_center]
          ring
      exact ((hP.integrable_abs_cube.restrict.add
        (hP.integrable_id.restrict.const_mul (3 * (negSignMeanMag P) ^ 2))).add
        (integrable_const _)).congr heq_k.symm
    have heq_fn : Set.EqOn (fun x : ℝ => |x| ^ 3)
        (fun x : ℝ => (-(negSignMeanMag P) ^ 2 * x - 2 * (negSignMeanMag P) ^ 2 * signResidual P x) +
          (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2) (Set.Iio 0) := by
      intro x hx
      have hx0 := Set.mem_Iio.mp hx
      have hn : ¬(0 < x) := not_lt.mpr hx0.le
      dsimp only
      unfold signResidual signMean
      simp only [hn, ↓reduceIte, abs_of_neg hx0]
      rw [hc_center]
      ring
    have hint12 : Integrable
        (fun x : ℝ => -(negSignMeanMag P) ^ 2 * x - 2 * (negSignMeanMag P) ^ 2 * signResidual P x)
        ((P : Measure ℝ).restrict (Set.Iio 0)) :=
      (hP.integrable_id.restrict.const_mul _).sub (hP.integrable_signResidual.restrict.const_mul _)
    have hres_iio : (∫ x in Set.Iio (0 : ℝ), signResidual P x ∂(P : Measure ℝ)) = 0 := by
      rw [← setIntegral_congr_set hset_eq]
      exact hP.setIntegral_signResidual_compl_Ioi
    have hm_iio : (∫ x in Set.Iio (0 : ℝ), x ∂(P : Measure ℝ)) = -halfAbsMean P := by
      have hm_neg := hP.integral_neg_Iio_eq_halfAbsMean
      rw [integral_neg] at hm_neg
      linarith only [hm_neg]
    unfold negThirdMoment
    rw [setIntegral_congr_fun measurableSet_Iio heq_fn,
      integral_add hint12 hint_k,
      integral_sub (hP.integrable_id.restrict.const_mul _)
        (hP.integrable_signResidual.restrict.const_mul _),
      integral_const_mul, integral_const_mul, hres_iio, hm_iio]
    ring
  exact ⟨hM2_pos, hM2_neg, hM3_pos, hM3_neg⟩

/-- **Lemma `j:core:joint-defect` (`eq. j:core:joint` and `eq. j:core:simultaneous`,
`main.tex` lines 543–575):**
for any `StandardizedLaw P` and its canonical central support gap `g : BoundedSupportGap P`
(`g.left < 0 < g.right`), write `A_- = -g.left`, `A_+ = g.right`, `p = P(X > 0)`,
`ℓ = signGap P`, `ā_- = negSignMeanMag P`, `ā_+ = posSignMeanMag P`,
`Δ_- = negCentralInward P A_-`, `Δ_+ = posCentralInward P A_+`,
`a₀ = negNormInward P A_-`, `a₁ = posNormInward P A_+`, `d = a₀ + a₁`, and
`θ = totalCondVariance P`. Then `0 ≤ Δ_-`, `0 ≤ Δ_+`, `0 ≤ a₀`, `0 ≤ a₁`, `d < 1`,
`U₀ ≤ a₀` a.e., `-a₁ ≤ U₁` a.e., and both the exact expectation bound (`eq. j:core:joint`)
and the simultaneous variance/inward bound (`eq. j:core:simultaneous`) hold for
`supportGapDefect P`. -/
theorem StandardizedLaw.supportGapDefect_ge_joint_and_simultaneous
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right) :
    0 ≤ negCentralInward P (-g.left) ∧
      0 ≤ posCentralInward P g.right ∧
      0 ≤ negNormInward P (-g.left) ∧
      0 ≤ posNormInward P g.right ∧
      negNormInward P (-g.left) + posNormInward P g.right < 1 ∧
      (∀ᵐ u_0 ∂Mixture.negativeSignNoise P, u_0 ≤ negNormInward P (-g.left)) ∧
      (∀ᵐ u_1 ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ u_1) ∧
      Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
            ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 +
          6 * Mixture.signGap P * (1 - totalCondVariance P) *
            ((negNormInward P (-g.left) + posNormInward P g.right) *
                (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
              negNormInward P (-g.left) * posNormInward P g.right) +
          (∫ x in Set.Ioi (0 : ℝ),
            ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
          (∫ x in Set.Iio (0 : ℝ),
            ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        supportGapDefect P ∧
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) +
          6 * halfAbsMean P *
            ((-g.left + g.right) *
                (negCentralInward P (-g.left) + posCentralInward P g.right) +
              negCentralInward P (-g.left) * posCentralInward P g.right) +
          3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P ≤
        supportGapDefect P := by
  have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := pos_weight_mem_Ioo hP
  have hq_pos : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp_ioo.2
  have hℓ_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have hA_neg_pos : 0 < -g.left := neg_pos.mpr hu
  have hA_pos_pos : 0 < g.right := hv
  have hw_eq : 1 - totalCondVariance P =
      (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    hP.one_sub_totalCondVariance_eq
  have hw_pos : 0 < 1 - totalCondVariance P := by
    rw [hw_eq]
    exact mul_pos (mul_pos (sq_pos_of_pos hℓ_pos) hp_ioo.1) hq_pos
  have hzero_not_supp : (0 : ℝ) ∉ (P : Measure ℝ).support := g.not_mem_support ⟨hu, hv⟩
  have hzero_atom : (P : Measure ℝ) ({0} : Set ℝ) = 0 := by
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hzero_not_supp
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ g.left ∨ g.right ≤ x := by
    have hg0 : (P : Measure ℝ) (Set.Ioo (-(-g.left)) g.right) = 0 := by
      simpa only [neg_neg] using g.measure_gap
    simpa only [neg_neg] using measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hg0
  have hc_center : Mixture.signCenter P = -negSignMeanMag P := by
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    unfold negSignMeanMag; ring
  have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P = posSignMeanMag P := by
    rw [hc_center]
    unfold negSignMeanMag posSignMeanMag; ring
  have hm_eq : halfAbsMean P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
    have h1 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
    have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        Mixture.signCenter P + Mixture.signGap P := by
      unfold Mixture.signGap; ring
    rw [hcomp, hc_pos_mean] at h1
    unfold halfAbsMean
    unfold posSignMeanMag at h1
    linarith only [h1]
  have hpos_ge : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), g.right ≤ x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hgap_ae] with x hx hx_pos
    rcases hx with h1 | h2
    · linarith [Set.mem_Ioi.mp hx_pos, hu]
    · exact h2
  have hneg_le : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ), x ≤ g.left := by
    rw [ae_restrict_iff' measurableSet_Ioi.compl]
    have hnot0 : ∀ᵐ x ∂(P : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simpa using hzero_atom
    filter_upwards [hgap_ae, hnot0] with x hx _ hx_le
    rcases hx with h1 | h2
    · exact h1
    · linarith [not_lt.mp hx_le, hv]
  have hΔ_pos_nn : 0 ≤ posCentralInward P g.right := by
    have h1 : (P (Set.Ioi 0) : ℝ) * g.right ≤ ∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ) := by
      have hconst : (P (Set.Ioi 0) : ℝ) * g.right =
          ∫ _ in Set.Ioi (0 : ℝ), g.right ∂(P : Measure ℝ) := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ,
          probMeasure_coe_eq_toReal P (Set.Ioi 0), smul_eq_mul]
      rw [hconst]
      exact integral_mono_ae (integrable_const _) hP.integrable_id.restrict hpos_ge
    have hm_val : (∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ)) =
        (P (Set.Ioi 0) : ℝ) * posSignMeanMag P := by
      change halfAbsMean P = (P (Set.Ioi 0) : ℝ) * posSignMeanMag P
      rw [hm_eq]; unfold posSignMeanMag; ring
    rw [hm_val] at h1
    unfold posCentralInward
    have hp0 := hp_ioo.1
    nlinarith only [hp0, h1]
  have hΔ_neg_nn : 0 ≤ negCentralInward P (-g.left) := by
    have hw_mass : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
      exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
    have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith only [hw_mass]
    have h1 : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) ≤
        (1 - (P (Set.Ioi 0) : ℝ)) * g.left := by
      have hconst : (1 - (P (Set.Ioi 0) : ℝ)) * g.left =
          ∫ _ in (Set.Ioi (0 : ℝ))ᶜ, g.left ∂(P : Measure ℝ) := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ,
          probMeasure_coe_eq_toReal P (Set.Ioi 0)ᶜ, hqc, smul_eq_mul]
      rw [hconst]
      exact integral_mono_ae hP.integrable_id.restrict (integrable_const _) hneg_le
    have h2 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x)
    rw [hqc] at h2
    change (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) =
      (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signCenter P at h2
    rw [hc_center] at h2
    unfold negCentralInward
    nlinarith only [hq_pos, h1, h2]
  have ha₀_nn : 0 ≤ negNormInward P (-g.left) := div_nonneg hΔ_neg_nn hℓ_pos.le
  have ha₁_nn : 0 ≤ posNormInward P g.right := div_nonneg hΔ_pos_nn hℓ_pos.le
  have hd_lt_one : negNormInward P (-g.left) + posNormInward P g.right < 1 := by
    have hd_eq : 1 - (negNormInward P (-g.left) + posNormInward P g.right) =
        (-g.left + g.right) / Mixture.signGap P := by
      unfold negNormInward posNormInward negCentralInward posCentralInward
        negSignMeanMag posSignMeanMag
      field_simp [hℓ_pos.ne']
      ring
    have hpos : 0 < 1 - (negNormInward P (-g.left) + posNormInward P g.right) := by
      rw [hd_eq]; positivity
    linarith only [hpos]
  -- Almost-everywhere inward bounds for `negativeSignNoise P` and `positiveSignNoise P`.
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hU₀_le : ∀ᵐ u_0 ∂Mixture.negativeSignNoise P, u_0 ≤ negNormInward P (-g.left) := by
    rw [ae_iff]
    unfold Mixture.negativeSignNoise Mixture.partitionNoise
    have hmeas_set : MeasurableSet {u_0 : ℝ | ¬u_0 ≤ negNormInward P (-g.left)} :=
      (measurableSet_Iic : MeasurableSet (Set.Iic (negNormInward P (-g.left)))).compl
    rw [Measure.map_apply (by fun_prop) hmeas_set,
      Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0)ᶜ hq_ne,
      Measure.smul_apply]
    have hpre_null : ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ)
        ((fun x : ℝ => (x - Mixture.signCenter P) / Mixture.signGap P) ⁻¹'
          {u_0 : ℝ | ¬u_0 ≤ negNormInward P (-g.left)}) = 0 := by
      have hn0 : ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) {x : ℝ | ¬x ≤ g.left} = 0 :=
        ae_iff.mp hneg_le
      refine measure_mono_null ?_ hn0
      intro x hx hx_le
      change ¬(x - Mixture.signCenter P) / Mixture.signGap P ≤ negNormInward P (-g.left) at hx
      apply hx
      rw [hc_center]
      unfold negNormInward negCentralInward
      rw [div_le_div_iff_of_pos_right hℓ_pos]
      linarith only [hx_le]
    change _ • ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ)
      ((fun x : ℝ => (x - Mixture.signCenter P) / Mixture.signGap P) ⁻¹'
        {u_0 : ℝ | ¬u_0 ≤ negNormInward P (-g.left)}) = 0
    rw [hpre_null, smul_zero]
  have hU₁_ge : ∀ᵐ u_1 ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ u_1 := by
    rw [ae_iff]
    unfold Mixture.positiveSignNoise Mixture.partitionNoise
    have hmeas_set : MeasurableSet {u_1 : ℝ | ¬-posNormInward P g.right ≤ u_1} :=
      (measurableSet_Ici : MeasurableSet (Set.Ici (-posNormInward P g.right))).compl
    rw [Measure.map_apply (by fun_prop) hmeas_set,
      Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0) hp_ne,
      Measure.smul_apply]
    have hpre_null : ((P : Measure ℝ).restrict (Set.Ioi 0))
        ((fun x : ℝ => (x - (Mixture.signCenter P + Mixture.signGap P)) / Mixture.signGap P) ⁻¹'
          {u_1 : ℝ | ¬-posNormInward P g.right ≤ u_1}) = 0 := by
      have hp0 : ((P : Measure ℝ).restrict (Set.Ioi 0)) {x : ℝ | ¬g.right ≤ x} = 0 :=
        ae_iff.mp hpos_ge
      refine measure_mono_null ?_ hp0
      intro x hx hx_ge
      change ¬-posNormInward P g.right ≤
        (x - (Mixture.signCenter P + Mixture.signGap P)) / Mixture.signGap P at hx
      apply hx
      rw [hc_pos_mean]
      unfold posNormInward posCentralInward
      rw [← neg_div, div_le_div_iff_of_pos_right hℓ_pos]
      linarith only [hx_ge]
    change _ • ((P : Measure ℝ).restrict (Set.Ioi 0))
      ((fun x : ℝ => (x - (Mixture.signCenter P + Mixture.signGap P)) / Mixture.signGap P) ⁻¹'
        {u_1 : ℝ | ¬-posNormInward P g.right ≤ u_1}) = 0
    rw [hpre_null, smul_zero]
  -- Outer-gap inequality from `CountableGapCentral.lean`.
  have hout := ((boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hu hv).2
  change supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2 ≤
    (centralTPos P g.right - 2 * g.right * centralRPos P g.right) +
      (centralTNeg P (-g.left) - 2 * (-g.left) * centralRNeg P (-g.left)) at hout
  have hdec := hP.central_gap_defect_decomposition (-g.left) g.right
    (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2)
  dsimp only at hdec
  have hJ_split : halfAbsMean P * (-g.left + g.right) ^ 2 +
      (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2) = supportGapJ P := by ring
  rw [hJ_split] at hdec
  change supportGapDefect P = _ at hdec
  have h10_sq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hσ_gt : 3 < Real.sqrt 10 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsp1 : (Real.sqrt (Real.sqrt 10 + 1)) ^ 2 = Real.sqrt 10 + 1 :=
    Real.sq_sqrt (by linarith only [hσ_gt])
  have hsm1 : (Real.sqrt (Real.sqrt 10 - 1)) ^ 2 = Real.sqrt 10 - 1 :=
    Real.sq_sqrt (by linarith only [hσ_gt])
  have hprod : Real.sqrt (Real.sqrt 10 + 1) * Real.sqrt (Real.sqrt 10 - 1) = 3 := by
    rw [← Real.sqrt_mul (by linarith only [hσ_gt])]
    have h9 : (Real.sqrt 10 + 1) * (Real.sqrt 10 - 1) = 9 := by nlinarith only [h10_sq]
    rw [h9, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_term :
      (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) - Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 =
        (Real.sqrt 10 + 1) * (-g.left) ^ 2 - 6 * (-g.left) * g.right +
          (Real.sqrt 10 - 1) * g.right ^ 2 := by
    calc (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) - Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2
        = (Real.sqrt (Real.sqrt 10 + 1)) ^ 2 * (-g.left) ^ 2 -
            2 * (Real.sqrt (Real.sqrt 10 + 1) * Real.sqrt (Real.sqrt 10 - 1)) * (-g.left) * g.right +
            (Real.sqrt (Real.sqrt 10 - 1)) ^ 2 * g.right ^ 2 := by ring
      _ = (Real.sqrt 10 + 1) * (-g.left) ^ 2 - 6 * (-g.left) * g.right +
            (Real.sqrt 10 - 1) * g.right ^ 2 := by
          rw [hsp1, hsm1, hprod]; ring
  have hD_ge_M :
      (Real.sqrt 10 - 1) * posThirdMoment P + (Real.sqrt 10 + 1) * negThirdMoment P +
          6 * g.right * posSecondMoment P + 6 * (-g.left) * negSecondMoment P -
          6 * halfAbsMean P * ((-g.left) ^ 2 + (-g.left) * g.right + g.right ^ 2) ≤
        supportGapDefect P := by
    have houter3 : 6 * g.right * centralRPos P g.right + 6 * (-g.left) * centralRNeg P (-g.left) ≤
        3 * (centralTPos P g.right + centralTNeg P (-g.left) -
          (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2)) := by
      linarith only [hout]
    unfold centralTPos centralTNeg centralRPos centralRNeg at houter3
    unfold centralTPos centralTNeg at hdec
    rw [hdec, hsq_term]
    linarith only [houter3]
  -- Conditional centering identities from `signwise_moments_eq_condVariance`.
  obtain ⟨hM2_pos, hM2_neg, hM3_pos, hM3_neg⟩ :=
    hP.signwise_moments_eq_condVariance hzero_atom
  have hA_neg_sub : -g.left =
      Mixture.signGap P * ((P (Set.Ioi 0) : ℝ) - negNormInward P (-g.left)) := by
    unfold negNormInward negCentralInward negSignMeanMag
    field_simp [hℓ_pos.ne']
    ring
  have hA_pos_sub : g.right =
      Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ) - posNormInward P g.right) := by
    unfold posNormInward posCentralInward posSignMeanMag
    field_simp [hℓ_pos.ne']
    ring
  have hdet_id :
      (Real.sqrt 10 - 1) * (halfAbsMean P * (posSignMeanMag P) ^ 2) +
          (Real.sqrt 10 + 1) * (halfAbsMean P * (negSignMeanMag P) ^ 2) +
          6 * g.right * (halfAbsMean P * posSignMeanMag P) +
          6 * (-g.left) * (halfAbsMean P * negSignMeanMag P) -
          6 * halfAbsMean P * ((-g.left) ^ 2 + (-g.left) * g.right + g.right ^ 2) =
        Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
            ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 +
          6 * Mixture.signGap P * (1 - totalCondVariance P) *
            ((negNormInward P (-g.left) + posNormInward P g.right) *
                (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
              negNormInward P (-g.left) * posNormInward P g.right) := by
    have hid0 := joint_defect_deterministic_identity (P (Set.Ioi 0) : ℝ) (Mixture.signGap P)
      (negNormInward P (-g.left)) (posNormInward P g.right)
    dsimp only at hid0
    conv_lhs => rw [hm_eq, hA_neg_sub, hA_pos_sub]; unfold posSignMeanMag negSignMeanMag
    conv_rhs => rw [hw_eq]
    exact hid0
  have hint_pos3 : Integrable (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2)
      ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
    have heq_k : (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)]
        (fun x : ℝ => (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun x hx => by
        have hx0 := Set.mem_Ioi.mp hx
        change (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 =
          (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3
        unfold signResidual signMean
        simp only [hx0, ↓reduceIte, abs_of_pos hx0]
        rw [hc_pos_mean]
        ring
    exact ((hP.integrable_abs_cube.restrict.sub
      (hP.integrable_id.restrict.const_mul (3 * (posSignMeanMag P) ^ 2))).add
      (integrable_const _)).congr heq_k.symm
  have hint_neg3 : Integrable (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2)
      ((P : Measure ℝ).restrict (Set.Iio 0)) := by
    have heq_k : (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
        (fun x : ℝ => (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
      exact Filter.Eventually.of_forall fun x hx => by
        have hx0 := Set.mem_Iio.mp hx
        have hn : ¬(0 < x) := not_lt.mpr hx0.le
        change (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 =
          (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3
        unfold signResidual signMean
        simp only [hn, ↓reduceIte, abs_of_neg hx0]
        rw [hc_center]
        ring
    exact ((hP.integrable_abs_cube.restrict.add
      (hP.integrable_id.restrict.const_mul (3 * (negSignMeanMag P) ^ 2))).add
      (integrable_const _)).congr heq_k.symm
  have hnegCond_iio : negCondVariance P =
      ∫ x in Set.Iio (0 : ℝ), (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    unfold negCondVariance
    exact setIntegral_congr_set (compl_Ioi_ae_eq_Iio_of_zero_atom hzero_atom)
  have hcomb_pos :
      (Real.sqrt 10 - 1) *
          (∫ x in Set.Ioi (0 : ℝ),
            (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
        6 * g.right * posCondVariance P =
      ∫ x in Set.Ioi (0 : ℝ),
        ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
          (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    unfold posCondVariance
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_pos3.const_mul _) (hP.integrable_signResidual_sq.restrict.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  have hcomb_neg :
      (Real.sqrt 10 + 1) *
          (∫ x in Set.Iio (0 : ℝ),
            (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
        6 * (-g.left) * negCondVariance P =
      ∫ x in Set.Iio (0 : ℝ),
        ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
          (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    rw [hnegCond_iio, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_neg3.const_mul _) (hP.integrable_signResidual_sq.restrict.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Iio fun x _ => ?_
    ring
  have hjoint_eq :
      Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
            ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 +
          6 * Mixture.signGap P * (1 - totalCondVariance P) *
            ((negNormInward P (-g.left) + posNormInward P g.right) *
                (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
              negNormInward P (-g.left) * posNormInward P g.right) +
          (∫ x in Set.Ioi (0 : ℝ),
            ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
          (∫ x in Set.Iio (0 : ℝ),
            ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        supportGapDefect P := by
    rw [hM2_pos, hM2_neg, hM3_pos, hM3_neg] at hD_ge_M
    linarith only [hD_ge_M, hdet_id, hcomb_pos, hcomb_neg]
  -- Derive `eq. j:core:simultaneous` from `eq. j:core:joint`.
  have hk_pos_ge :
      3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P ≤
        ∫ x in Set.Ioi (0 : ℝ),
          ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    have hsub : 3 * g.right * posCondVariance P ≤
        ∫ x in Set.Ioi (0 : ℝ),
          (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
      unfold posCondVariance
      rw [← integral_const_mul]
      refine integral_mono_ae (hP.integrable_signResidual_sq.restrict.const_mul (3 * g.right))
        hint_pos3 ?_
      filter_upwards [hpos_ge] with x hx
      show 3 * g.right * (signResidual P x) ^ 2 ≤ (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2
      have hcoef : 3 * g.right ≤ x + 2 * posSignMeanMag P := by
        unfold posCentralInward at hΔ_pos_nn
        linarith only [hx, hΔ_pos_nn]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    rw [← hcomb_pos]
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ Real.sqrt 10 - 1 by linarith only [hσ_gt])
    linarith only [hm]
  have hk_neg_ge :
      3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P ≤
        ∫ x in Set.Iio (0 : ℝ),
          ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    have hneg_ge_iio : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iio 0)), -g.left ≤ -x := by
      rw [ae_restrict_iff' measurableSet_Iio]
      filter_upwards [hgap_ae] with x hx hx_neg
      rcases hx with h1 | h2
      · linarith only [h1]
      · have hx_lt := Set.mem_Iio.mp hx_neg
        linarith only [h2, hv, hx_lt]
    have hsub : 3 * (-g.left) * negCondVariance P ≤
        ∫ x in Set.Iio (0 : ℝ),
          (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
      rw [hnegCond_iio, ← integral_const_mul]
      refine integral_mono_ae (hP.integrable_signResidual_sq.restrict.const_mul (3 * (-g.left)))
        hint_neg3 ?_
      filter_upwards [hneg_ge_iio] with x hx
      show 3 * (-g.left) * (signResidual P x) ^ 2 ≤
        (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2
      have hcoef : 3 * (-g.left) ≤ -x + 2 * negSignMeanMag P := by
        unfold negCentralInward at hΔ_neg_nn
        linarith only [hx, hΔ_neg_nn]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    rw [← hcomb_neg]
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ Real.sqrt 10 + 1 by linarith only [hσ_gt])
    linarith only [hm]
  have hℓ_sqrt :
      Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) =
        Real.sqrt (1 - totalCondVariance P) := by
    have h1 :
        (Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) ^ 2 =
          1 - totalCondVariance P := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp_ioo.1 hq_pos).le, hw_eq]
      ring
    rw [← h1, Real.sqrt_sq (mul_nonneg hℓ_pos.le (Real.sqrt_nonneg _))]
  have hbern_term :
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) =
        Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
          ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 := by
    unfold bernoulliDefectProfile
    have hsq_pq : 0 < Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
      sqrt_mul_one_sub_pos_of_mem_Ioo hp_ioo
    rw [← hℓ_sqrt]
    field_simp [hsq_pq.ne']
  have hmid_term :
      6 * halfAbsMean P *
          ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
            negCentralInward P (-g.left) * posCentralInward P g.right) =
        6 * Mixture.signGap P * (1 - totalCondVariance P) *
          ((negNormInward P (-g.left) + posNormInward P g.right) *
              (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
            negNormInward P (-g.left) * posNormInward P g.right) := by
    have hΔ_neg_eq : negCentralInward P (-g.left) =
        Mixture.signGap P * negNormInward P (-g.left) := by
      unfold negNormInward; field_simp [hℓ_pos.ne']
    have hΔ_pos_eq : posCentralInward P g.right =
        Mixture.signGap P * posNormInward P g.right := by
      unfold posNormInward; field_simp [hℓ_pos.ne']
    have hA_sum : -g.left + g.right =
        Mixture.signGap P * (1 - (negNormInward P (-g.left) + posNormInward P g.right)) := by
      linarith only [hA_neg_sub, hA_pos_sub]
    conv_lhs => rw [hm_eq, hA_sum, hΔ_neg_eq, hΔ_pos_eq]
    conv_rhs => rw [hw_eq]
    ring
  have hsim :
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) +
          6 * halfAbsMean P *
            ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
              negCentralInward P (-g.left) * posCentralInward P g.right) +
          3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P ≤
        supportGapDefect P := by
    rw [hbern_term, hmid_term]
    linarith only [hjoint_eq, hk_pos_ge, hk_neg_ge]
  exact ⟨hΔ_neg_nn, hΔ_pos_nn, ha₀_nn, ha₁_nn, hd_lt_one, hU₀_le, hU₁_ge, hjoint_eq, hsim⟩

/-- **Actual-law linearized defect budget (`Section dc:budget`, `eq. dc:linear-budget`):**
discharges the `hjoint` hypothesis of `linear_defect_budget_lower` (`CoupledCountEndpointTest.lean`)
on any `StandardizedLaw P` with canonical central gap `g : BoundedSupportGap P` (`g.left < 0 < g.right`). -/
theorem StandardizedLaw.linear_defect_budget_of_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right)
    {P₀ v_hi d₀ Θ b ι β : ℝ}
    (hP₀_nn : 0 ≤ P₀)
    (hP₀_le : P₀ ≤ bernoulliDefectProfile (P (Set.Ioi 0) : ℝ))
    (hv_hi : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ v_hi)
    (hd_le : negNormInward P (-g.left) + posNormInward P g.right ≤ d₀)
    (hd₀_le_one : d₀ ≤ 1)
    (hΘ_lt_one : Θ < 1)
    (hθ_hi : totalCondVariance P ≤ Θ)
    (hb_le : b ≤ min (3 * (Real.sqrt 10 + 1) * g.right)
      (3 * (Real.sqrt 10 + 3) * (-g.left)))
    (hι : ι ≤ 6 * (1 - Θ) * Real.sqrt ((1 - Θ) / v_hi) * (1 - d₀))
    (hβ : β ≤ b - (3 / 2 : ℝ) * P₀) :
    0 ≤ negNormInward P (-g.left) ∧
      0 ≤ posNormInward P g.right ∧
      (∀ᵐ u_0 ∂Mixture.negativeSignNoise P, u_0 ≤ negNormInward P (-g.left)) ∧
      (∀ᵐ u_1 ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ u_1) ∧
      P₀ + ι * (negNormInward P (-g.left) + posNormInward P g.right) +
        β * totalCondVariance P ≤ supportGapDefect P := by
  have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := pos_weight_mem_Ioo hP
  obtain ⟨_, _, ha₀_nn, ha₁_nn, _, hU₀, hU₁, _, hsim⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hu hv
  have hv_pos : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hs_nn : 0 ≤ Mixture.signNoiseBudget P := Mixture.signNoiseBudget_nonneg P
  have hℓ_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have hw_mass : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith only [hw_mass]
  have hvar_tot : Mixture.signTotalVariance P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P := by
    unfold Mixture.signTotalVariance
    rw [hqc]
  have hℓ_sq :
      (Mixture.signGap P) ^ 2 *
        ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) = 1 := by
    have hv1 := Mixture.signGap_sq_mul_variance hP
    rw [hqc] at hv1
    exact hv1
  have hvs_pos :
      0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P :=
    add_pos_of_pos_of_nonneg hv_pos hs_nn
  have hθ_eq :
      totalCondVariance P =
        Mixture.signNoiseBudget P /
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) := by
    rw [hP.totalCondVariance_eq_signGap_sq_mul_budget, eq_div_iff hvs_pos.ne']
    calc (Mixture.signGap P) ^ 2 * Mixture.signNoiseBudget P *
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)
        = ((Mixture.signGap P) ^ 2 *
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
            Mixture.signNoiseBudget P := by ring
      _ = Mixture.signNoiseBudget P := by rw [hℓ_sq, one_mul]
  have h1mθ :
      1 - Mixture.signNoiseBudget P /
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) =
        ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) /
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) := by
    field_simp [hvs_pos.ne']
    ring
  have hℓ_inv :
      Mixture.signGap P =
        1 / Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) := by
    rw [Mixture.signGap_eq_inv_sqrt hP, hvar_tot, one_div]
  have hm_eq : halfAbsMean P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
    have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
        Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) := by
      have hc := Mixture.signCenter_eq_neg_gap_mul_prob hP
      linarith only [hc]
    have h1 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
    have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        Mixture.signCenter P + Mixture.signGap P := by
      unfold Mixture.signGap; ring
    rw [hcomp, hc_pos_mean] at h1
    unfold halfAbsMean
    linarith only [h1]
  have hmid_eq :
      6 * halfAbsMean P *
          ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
            negCentralInward P (-g.left) * posCentralInward P g.right) =
        6 * (1 / Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          (1 - Mixture.signNoiseBudget P /
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          ((negNormInward P (-g.left) + posNormInward P g.right) *
              (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
            negNormInward P (-g.left) * posNormInward P g.right) := by
    have hΔ_n : negCentralInward P (-g.left) = Mixture.signGap P * negNormInward P (-g.left) := by
      unfold negNormInward; field_simp [hℓ_pos.ne']
    have hΔ_p : posCentralInward P g.right = Mixture.signGap P * posNormInward P g.right := by
      unfold posNormInward; field_simp [hℓ_pos.ne']
    have hA_sum : -g.left + g.right =
        Mixture.signGap P * (1 - (negNormInward P (-g.left) + posNormInward P g.right)) := by
      have hAn : -g.left = Mixture.signGap P * (P (Set.Ioi 0) : ℝ) -
          Mixture.signGap P * negNormInward P (-g.left) := by
        unfold negCentralInward negSignMeanMag at hΔ_n; linarith only [hΔ_n]
      have hAp : g.right = Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) -
          Mixture.signGap P * posNormInward P g.right := by
        unfold posCentralInward posSignMeanMag at hΔ_p; linarith only [hΔ_p]
      linarith only [hAn, hAp]
    rw [hm_eq, hΔ_n, hΔ_p, hA_sum, h1mθ]
    have hℓ_cube :
        (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P *
            (Mixture.signGap P) ^ 2 =
          Mixture.signGap P *
            (((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) /
              ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) := by
      rw [mul_div_assoc', eq_div_iff hvs_pos.ne']
      calc (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P *
            (Mixture.signGap P) ^ 2 *
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)
          = ((Mixture.signGap P) ^ 2 *
              ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
              (Mixture.signGap P * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) := by ring
        _ = Mixture.signGap P * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
            rw [hℓ_sq, one_mul]
    calc 6 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P) *
          (Mixture.signGap P * (1 - (negNormInward P (-g.left) + posNormInward P g.right)) *
              (Mixture.signGap P * negNormInward P (-g.left) +
                Mixture.signGap P * posNormInward P g.right) +
            Mixture.signGap P * negNormInward P (-g.left) *
              (Mixture.signGap P * posNormInward P g.right))
        = 6 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P *
              (Mixture.signGap P) ^ 2) *
            ((negNormInward P (-g.left) + posNormInward P g.right) *
                (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
              negNormInward P (-g.left) * posNormInward P g.right) := by ring
      _ = _ := by rw [hℓ_cube, hℓ_inv]; ring
  have hb_term :
      b * (Mixture.signNoiseBudget P /
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) ≤
        3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P := by
    have hb1 : b ≤ 3 * (Real.sqrt 10 + 1) * g.right := hb_le.trans (min_le_left _ _)
    have hb2 : b ≤ 3 * (Real.sqrt 10 + 3) * (-g.left) := hb_le.trans (min_le_right _ _)
    have hθ_sum := hP.posCondVariance_add_negCondVariance
    rw [← hθ_eq, ← hθ_sum, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 (posCondVariance_nonneg P))
      (mul_le_mul_of_nonneg_right hb2 (negCondVariance_nonneg P))
  have hjoint :
      (1 - Mixture.signNoiseBudget P /
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          Real.sqrt (1 - Mixture.signNoiseBudget P /
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) +
        6 * (1 / Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          (1 - Mixture.signNoiseBudget P /
            ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
          ((negNormInward P (-g.left) + posNormInward P g.right) *
              (1 - (negNormInward P (-g.left) + posNormInward P g.right)) +
            negNormInward P (-g.left) * posNormInward P g.right) +
        b * (Mixture.signNoiseBudget P /
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) ≤
      supportGapDefect P := by
    have hbern_eq :
        (1 - Mixture.signNoiseBudget P /
              ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
            Real.sqrt (1 - Mixture.signNoiseBudget P /
              ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P)) *
            bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) =
          (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
      rw [hθ_eq]
    linarith only [hsim, hbern_eq, hmid_eq, hb_term]
  have hθ_hi' :
      Mixture.signNoiseBudget P /
        ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) ≤ Θ :=
    hθ_eq ▸ hθ_hi
  refine ⟨ha₀_nn, ha₁_nn, hU₀, hU₁, ?_⟩
  rw [hθ_eq]
  exact linear_defect_budget_lower hP₀_nn hP₀_le hv_pos hv_hi hs_nn
    ha₀_nn ha₁_nn hd_le hd₀_le_one hΘ_lt_one hθ_hi' hι hβ hjoint

end BerryEsseen
