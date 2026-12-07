module

public import BerryEsseen.Analysis.Floor40Fourier
public import BerryEsseen.Analysis.Floor42PairedNorm
public import BerryEsseen.Analysis.FourierActualRemainder
public import BerryEsseen.Analysis.CountableGapCharges
public import BerryEsseen.Analysis.GapPotentialAndCentralRect
public import BerryEsseen.Analysis.ConditionalPricing
public import BerryEsseen.Analysis.ConditionalMeanK1
public import BerryEsseen.Analysis.RadialPricingAndKBounds
public import BerryEsseen.Probability.TwoPointDefectClassification
public import BerryEsseen.Probability.AcquisitionInwardPrice
public import BerryEsseen.Probability.ConservationRemainderBounds
public import BerryEsseen.Probability.WeightedResourceAcquisition
public import BerryEsseen.Certificates.GapAndCentralCerts
public import BerryEsseen.Certificates.SignMassAndKExactCerts

/-! Transfer estimates for opposite-sign pairs and the signed third moment. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Universal `m_E = 2 / α` and rational Mills paired cancellation -/

/-- Exact opposite-sign conditional variance bound valid for ALL `p ∈ (0, 1)` (no `p < 1/2`
restriction needed): `oppSignCondVarFormula m β p ≤ 1 / (p * (1 - p))`. -/
theorem StandardizedLaw.oppSignCondVarFormula_le_inv_prob_mul {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p ≤ 1 / (p * (1 - p)) := by
  dsimp only
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hps_pos : 0 < p * (1 - p) := mul_pos hp_pos h1mp_pos
  set m := halfAbsMean P
  set āp := m / p
  set ān := m / (1 - p)
  have hint_pos_sq : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (x - āp) ^ 2 ∂(P : Measure ℝ) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hpos_id : (∫ x in Set.Ioi (0 : ℝ), (x - āp) ^ 2 ∂(P : Measure ℝ)) =
      posSecondMoment P - 2 * āp * m + p * āp ^ 2 := by
    have heq : Set.EqOn (fun x : ℝ => (x - āp) ^ 2)
        (fun x : ℝ => x ^ 2 + ((-2 * āp) * x + āp ^ 2)) (Set.Ioi 0) := fun x _ => by ring
    have hi10 : Integrable (fun x : ℝ => (-2 * āp) * x + āp ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) :=
      (hP.integrable_id.restrict.const_mul _).add (integrable_const _)
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add hP.integrable_sq.restrict hi10,
      integral_add (hP.integrable_id.restrict.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, measureReal_def, Measure.restrict_apply_univ,
      ← measureReal_def, smul_eq_mul]
    change posSecondMoment P + ((-2 * āp) * halfAbsMean P + p * āp ^ 2) = _
    ring
  have hm_pos_le : m ^ 2 ≤ p * posSecondMoment P := by
    rw [hpos_id] at hint_pos_sq
    have hmul := mul_le_mul_of_nonneg_left hint_pos_sq hp_pos.le
    have hid : p * (posSecondMoment P - 2 * āp * m + p * āp ^ 2) =
        p * posSecondMoment P - m ^ 2 := by
      dsimp only [āp]
      field_simp [hp_pos.ne']
      ring
    linarith only [hmul, hid]
  have hneg_sq_eq : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ)) = negSecondMoment P := by
    have hadd := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_sq
    rw [hP.second_moment_one] at hadd
    have hsum := posSecondMoment_add_negSecondMoment hP
    change posSecondMoment P + (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ 2 ∂(P : Measure ℝ)) = 1 at hadd
    linarith only [hadd, hsum]
  have hneg_id_eq : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) = -m := by
    have hadd := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hP.integrable_id
    rw [hP.mean_zero] at hadd
    change m + (∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ∂(P : Measure ℝ)) = 0 at hadd
    linarith only [hadd]
  have hcompl_real : (P : Measure ℝ).real (Set.Ioi 0)ᶜ = 1 - p := by
    rw [measureReal_compl measurableSet_Ioi, probReal_univ]
  have hint_neg_sq : 0 ≤ ∫ x in (Set.Ioi (0 : ℝ))ᶜ, (x + ān) ^ 2 ∂(P : Measure ℝ) :=
    setIntegral_nonneg measurableSet_Ioi.compl fun _ _ => sq_nonneg _
  have hneg_id : (∫ x in (Set.Ioi (0 : ℝ))ᶜ, (x + ān) ^ 2 ∂(P : Measure ℝ)) =
      negSecondMoment P - 2 * ān * m + (1 - p) * ān ^ 2 := by
    have heq : Set.EqOn (fun x : ℝ => (x + ān) ^ 2)
        (fun x : ℝ => x ^ 2 + ((2 * ān) * x + ān ^ 2)) (Set.Ioi 0)ᶜ := fun x _ => by ring
    have hi10 : Integrable (fun x : ℝ => (2 * ān) * x + ān ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)ᶜ) :=
      (hP.integrable_id.restrict.const_mul _).add (integrable_const _)
    rw [setIntegral_congr_fun measurableSet_Ioi.compl heq,
      integral_add hP.integrable_sq.restrict hi10,
      integral_add (hP.integrable_id.restrict.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, measureReal_def, Measure.restrict_apply_univ,
      ← measureReal_def, hcompl_real, hneg_sq_eq, hneg_id_eq, smul_eq_mul]
    ring
  have hm_neg_le : m ^ 2 ≤ (1 - p) * negSecondMoment P := by
    rw [hneg_id] at hint_neg_sq
    have hmul := mul_le_mul_of_nonneg_left hint_neg_sq h1mp_pos.le
    have hid : (1 - p) * (negSecondMoment P - 2 * ān * m + (1 - p) * ān ^ 2) =
        (1 - p) * negSecondMoment P - m ^ 2 := by
      dsimp only [ān]
      field_simp [h1mp_pos.ne']
      ring
    linarith only [hmul, hid]
  have hpos_m : 2 * m ^ 2 ≤ p * (1 + signedSecondMoment P) := by
    have h := posSecondMoment_eq hP
    linarith only [hm_pos_le, mul_le_mul_of_nonneg_left (le_of_eq h) hp_pos.le]
  have hneg_m : 2 * m ^ 2 ≤ (1 - p) * (1 - signedSecondMoment P) := by
    have h := negSecondMoment_eq hP
    linarith only [hm_neg_le, mul_le_mul_of_nonneg_left (le_of_eq h) h1mp_pos.le]
  have h4m : 4 * m ^ 2 + (1 - 2 * p) * signedSecondMoment P ≤ 1 := by
    have hid : p * (1 + signedSecondMoment P) + (1 - p) * (1 - signedSecondMoment P) =
        1 - (1 - 2 * p) * signedSecondMoment P := by ring
    linarith only [hpos_m, hneg_m, hid]
  unfold oppSignCondVarFormula
  rw [show (1 + 4 * m ^ 2 + signedSecondMoment P) / (2 * p) +
        (1 + 4 * m ^ 2 - signedSecondMoment P) / (2 * (1 - p)) =
      (1 + 4 * m ^ 2 + (1 - 2 * p) * signedSecondMoment P) / (2 * (p * (1 - p))) by
    field_simp [hp_pos.ne', h1mp_pos.ne']; ring]
  rw [show (1 : ℝ) / (p * (1 - p)) = 2 / (2 * (p * (1 - p))) by
    field_simp [hps_pos.ne']]
  exact div_le_div_of_nonneg_right (by linarith only [h4m]) (by positivity)

/-- Universal `m_E = 2 / α` bound on `oppSignCondVarFormula` for any `α ≤ 2 * p * (1 - p)`. -/
theorem StandardizedLaw.oppSign_pairCondSqDist_le_two_div {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0))) :
    oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ 2 / α := by
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hps : 0 < (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)) :=
    mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
  have hinv := hP.oppSignCondVarFormula_le_inv_prob_mul
  have hdiv : 1 / ((P : Measure ℝ).real (Set.Ioi 0) *
      (1 - (P : Measure ℝ).real (Set.Ioi 0))) ≤ 2 / α := by
    rw [show (1 : ℝ) / ((P : Measure ℝ).real (Set.Ioi 0) *
        (1 - (P : Measure ℝ).real (Set.Ioi 0))) =
      2 / (2 * (P : Measure ℝ).real (Set.Ioi 0) *
        (1 - (P : Measure ℝ).real (Set.Ioi 0))) by field_simp [hps.ne']]
    exact div_le_div_of_nonneg_left (by norm_num) hα_pos hα
  exact hinv.trans hdiv

/-- Computable rational backward denominator matching `PairedCancellationNorm.millsDenomFrom`. -/
def millsDenomFromQ (j : ℕ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n + 1, x => 1 + (j : ℚ) / (x * millsDenomFromQ (j + 1) n x)

/-- Computable rational truncated continued-fraction Mills approximation matching
`PairedCancellationNorm.millsContinuedFraction`. -/
def millsContinuedFractionQ (k : ℕ) (x : ℚ) : ℚ :=
  (millsDenomFromQ 1 k x)⁻¹

theorem millsDenomFromQ_cast (j n : ℕ) {x : ℚ} (hx : 0 < x) :
    ((millsDenomFromQ j n x : ℚ) : ℝ) = millsDenomFrom j n (x : ℝ) := by
  induction n generalizing j with
  | zero => simp [millsDenomFromQ, millsDenomFrom]
  | succ n ih =>
    simp only [millsDenomFromQ, millsDenomFrom]
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hpos : 0 < millsDenomFrom (j + 1) n (x : ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_millsDenomFrom (j + 1) n hxR)
    have hne : (x : ℝ) * millsDenomFrom (j + 1) n (x : ℝ) ≠ 0 := (mul_pos hxR hpos).ne'
    rw [← ih (j + 1)] at hne ⊢
    push_cast
    rfl

theorem millsContinuedFractionQ_cast (k : ℕ) {x : ℚ} (hx : 0 < x) :
    ((millsContinuedFractionQ k x : ℚ) : ℝ) = millsContinuedFraction k (x : ℝ) := by
  unfold millsContinuedFractionQ millsContinuedFraction millsDenom
  rw [← millsDenomFromQ_cast 1 k hx]
  push_cast
  rfl

/-- Computable rational upper bound on `pairedCancelNorm z c` combining the global quadratic
bound `√(π/2) * √(z^2 - 6zc + 15c^2)` with the linear bound (when `z ≤ 0 ∨ c ≤ 0`) and the
truncated continued-fraction Mills bound (`pairedCancelNorm_le_outward_V`, `k = 11` for
`z / c ≥ 3`, `k = 12` for `z / c < 3`). -/
def pairedCancelBoundQ (z c : ℚ) : ℚ :=
  let sqrtPi2 := Floor42Fourier.rootHi (355 / 226)
  let q := sqrtPi2 * Floor42Fourier.rootHi (z ^ 2 - 6 * z * c + 15 * c ^ 2)
  if z ≤ 0 ∨ c ≤ 0 then min q ((251 / 200 : ℚ) * (|z| + 3 * |c|))
  else
    let x := z / c
    let k : ℕ := if 3 ≤ x then 11 else 12
    let idir : ℚ := if z - 3 * c < 0 then (5 / 4 : ℚ) else (251 / 200 : ℚ)
    let mval := idir * (z - 3 * c) +
      Floor42Fourier.rootHi (z * c) * Floor42Fourier.expUpper (x / 2) *
        (6 + 2 * (3 - x) / x * millsContinuedFractionQ k x)
    min q mval

private theorem pairedCancelNorm_le_linear_upper (z c : ℝ) :
    pairedCancelNorm z c ≤ Real.sqrt (Real.pi / 2) * (|z| + 3 * |c|) := by
  have hint_dom : IntegrableOn
      (fun x : ℝ => |z| * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) +
        |c| * (x ^ 4 * Real.exp (-(x ^ 2 / 2)))) (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_pow_mul_exp_neg_sq_div_two 2 le_rfl).const_mul |z|).add
      ((integrableOn_pow_mul_exp_neg_sq_div_two 4 le_rfl).const_mul |c|)
  have hmono : pairedCancelNorm z c ≤ ∫ x in Set.Ioi (0 : ℝ),
      (|z| * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) +
        |c| * (x ^ 4 * Real.exp (-(x ^ 2 / 2)))) := by
    refine setIntegral_mono_on (integrableOn_pairedCancelIntegrand z c) hint_dom measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    have hexp : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
    have habs : |z * x ^ 2 - c * x ^ 4| ≤ |z| * x ^ 2 + |c| * x ^ 4 := by
      calc |z * x ^ 2 - c * x ^ 4| ≤ |z * x ^ 2| + |c * x ^ 4| := abs_sub _ _
        _ = |z| * x ^ 2 + |c| * x ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (pow_nonneg hx0 4)]
    have hmul := mul_le_mul_of_nonneg_left habs hexp
    linarith only [hmul]
  rw [integral_add ((integrableOn_pow_mul_exp_neg_sq_div_two 2 le_rfl).const_mul |z|)
      ((integrableOn_pow_mul_exp_neg_sq_div_two 4 le_rfl).const_mul |c|),
    integral_const_mul, integral_const_mul,
    integral_Ioi_zero_sq_mul_exp, integral_Ioi_zero_pow4_mul_exp] at hmono
  linarith only [hmono]

theorem pairedCancelNorm_le_pairedCancelBoundQ (z c : ℚ) :
    pairedCancelNorm (z : ℝ) (c : ℝ) ≤ (pairedCancelBoundQ z c : ℝ) := by
  have hpi2 : Real.pi / 2 ≤ ((355 / 226 : ℚ) : ℝ) := by
    push_cast; linarith only [Real.pi_lt_d20]
  have hsqrtPi2 : Real.sqrt (Real.pi / 2) ≤ (Floor42Fourier.rootHi (355 / 226) : ℝ) :=
    (Real.sqrt_le_sqrt hpi2).trans (Floor42Fourier.root_bounds (by norm_num)).2.2
  have hq_quad : pairedCancelNorm (z : ℝ) (c : ℝ) ≤
      ((Floor42Fourier.rootHi (355 / 226) *
        Floor42Fourier.rootHi (z ^ 2 - 6 * z * c + 15 * c ^ 2) : ℚ) : ℝ) := by
    have hq_nn : 0 ≤ z ^ 2 - 6 * z * c + 15 * c ^ 2 := by
      have hid : z ^ 2 - 6 * z * c + 15 * c ^ 2 = (z - 3 * c) ^ 2 + 6 * c ^ 2 := by ring
      rw [hid]; positivity
    have hrb := Floor42Fourier.root_bounds hq_nn
    have hd_pos : 0 < (Floor42Fourier.rootHi (z ^ 2 - 6 * z * c + 15 * c ^ 2) : ℝ) := by
      unfold Floor42Fourier.rootHi; push_cast; linarith only [hrb.1]
    have hsq : (z : ℝ) ^ 2 - 6 * (z : ℝ) * (c : ℝ) + 15 * (c : ℝ) ^ 2 ≤
        (Floor42Fourier.rootHi (z ^ 2 - 6 * z * c + 15 * c ^ 2) : ℝ) ^ 2 := by
      have h1 := (Real.sqrt_le_iff.mp hrb.2.2).2
      push_cast at h1; exact h1
    have hpc := pairedCancelNorm_le_quadratic hd_pos hsq
    push_cast
    exact hpc.trans (mul_le_mul_of_nonneg_right hsqrtPi2 hd_pos.le)
  unfold pairedCancelBoundQ
  by_cases hsign : z ≤ 0 ∨ c ≤ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsign), Rat.cast_min]
    refine le_min hq_quad ?_
    have hlin := pairedCancelNorm_le_linear_upper (z : ℝ) (c : ℝ)
    have hsum_nn : (0 : ℝ) ≤ |(z : ℝ)| + 3 * |(c : ℝ)| := by positivity
    have h251 := mul_le_mul_of_nonneg_right certFourierConstSqrtPi2_upper.le hsum_nn
    push_cast
    exact hlin.trans h251
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsign)]
    push Not at hsign
    have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hsign.1
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hsign.2
    have hzc_nn : 0 ≤ z * c := mul_nonneg hsign.1.le hsign.2.le
    have hx_nn : 0 ≤ (z / c) / 2 := div_nonneg (div_nonneg hsign.1.le hsign.2.le) (by norm_num)
    have hsu := (Floor42Fourier.root_bounds hzc_nn).2.2
    have heu := Floor42Fourier.exp_bound hx_nn
    push_cast at hsu heu
    have hout := pairedCancelNorm_le_outward_V hz0 hc0 hsu heu
    dsimp only at hout
    rw [Rat.cast_min]
    refine le_min hq_quad ?_
    have hx_eq : (z : ℝ) / (c : ℝ) = ((z / c : ℚ) : ℝ) := by push_cast; rfl
    have hk_eq : (if (3 : ℝ) ≤ (z : ℝ) / (c : ℝ) then (11 : ℕ) else 12) =
        (if (3 : ℚ) ≤ z / c then (11 : ℕ) else 12) := by
      by_cases h : (3 : ℚ) ≤ z / c
      · have hR : (3 : ℝ) ≤ (z : ℝ) / (c : ℝ) := by
          rw [hx_eq]; simpa using (Rat.cast_le (K := ℝ)).2 h
        simp only [h, hR, ↓reduceIte]
      · have hR : ¬ ((3 : ℝ) ≤ (z : ℝ) / (c : ℝ)) := by
          rw [hx_eq]; simpa using mt (Rat.cast_le (K := ℝ)).1 h
        simp only [h, hR, ↓reduceIte]
    have hmc_eq : millsContinuedFraction (if (3 : ℚ) ≤ z / c then 11 else 12) ((z / c : ℚ) : ℝ) =
        ((millsContinuedFractionQ (if (3 : ℚ) ≤ z / c then 11 else 12) (z / c) : ℚ) : ℝ) :=
      (millsContinuedFractionQ_cast _ (div_pos hsign.1 hsign.2)).symm
    push_cast
    rw [← hmc_eq, ← hx_eq, ← hk_eq]
    have hsub_eq : ((z - 3 * c : ℚ) : ℝ) = (z : ℝ) - 3 * (c : ℝ) := by push_cast; ring
    by_cases hzc : z - 3 * c < 0
    · have hzcR : (z : ℝ) - 3 * (c : ℝ) < 0 := by
        rw [← hsub_eq]; simpa using (Rat.cast_lt (K := ℝ)).2 hzc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hzc)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hzcR)] at hout
      push_cast
      exact hout
    · have hzcR : ¬ ((z : ℝ) - 3 * (c : ℝ) < 0) := by
        rw [← hsub_eq]; simpa using mt (Rat.cast_lt (K := ℝ)).1 hzc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hzc)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hzcR)] at hout
      push_cast
      exact hout

/-! ## 2. Tightened outer-moment residual charge bound from `hjoint_eq` -/

/-- Under `totalCondVariance P ≤ Θ ≤ 1` and `p * (1 - p) ≤ v_hi`,
`(6 + 2 * SL) * theta32 / s_hi_hi * dist^2 ≤ (1 - totalCondVariance P)^(3/2) * bernoulliDefectProfile p`. -/
theorem bernoulli_reserve_with_theta_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {Θ v_hi s_hi_hi theta32 dist : ℝ}
    (hΘ : totalCondVariance P ≤ Θ) (hΘ1 : Θ ≤ 1)
    (hs_hi : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ v_hi)
    (hs_hi_pos : 0 < s_hi_hi) (hs_hi_sq : Real.sqrt v_hi ≤ s_hi_hi)
    (_hθ32_nn : 0 ≤ theta32) (hθ32 : theta32 ≤ (1 - Θ) ^ (3 / 2 : ℝ))
    (hdist_nn : 0 ≤ dist) (hdist : dist ≤ |(P (Set.Ioi 0) : ℝ) - pstar|) :
    (6 + 2 * (3162277660 / 1000000000 : ℝ)) * theta32 / s_hi_hi * dist ^ 2 ≤
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
        bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
  have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hvp : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hsqrt_le : Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤ s_hi_hi :=
    (Real.sqrt_le_sqrt hs_hi).trans hs_hi_sq
  have hpow : theta32 ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) :=
    hθ32.trans (Real.rpow_le_rpow (sub_nonneg.mpr hΘ1) (sub_le_sub_left hΘ 1) (by norm_num))
  have hdist_sq : dist ^ 2 ≤ ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 := by
    rw [← sq_abs ((P (Set.Ioi 0) : ℝ) - pstar)]
    exact pow_le_pow_left₀ hdist_nn hdist 2
  have h6 : 6 + 2 * (3162277660 / 1000000000 : ℝ) ≤ 6 + 2 * Real.sqrt 10 := by
    linarith only [certConstSqrt10_lower]
  have hdiv : (6 + 2 * (3162277660 / 1000000000 : ℝ)) / s_hi_hi ≤
      (6 + 2 * Real.sqrt 10) / Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
    (div_le_div_of_nonneg_right h6 hs_hi_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hvp) hsqrt_le)
  have hbern : (6 + 2 * (3162277660 / 1000000000 : ℝ)) / s_hi_hi * dist ^ 2 ≤
      bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
    unfold bernoulliDefectProfile
    exact (mul_le_mul hdiv hdist_sq (sq_nonneg _) (by positivity)).trans_eq
      (div_mul_eq_mul_div _ _ _)
  have hres := mul_le_mul hpow hbern (by positivity)
    (Real.rpow_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) _)
  rw [show (6 + 2 * (3162277660 / 1000000000 : ℝ)) * theta32 / s_hi_hi * dist ^ 2 =
      theta32 * ((6 + 2 * (3162277660 / 1000000000 : ℝ)) / s_hi_hi * dist ^ 2) by ring]
  exact hres

/-- **Tightened residual outer-moment charge bound (`hjoint_eq` → `d_out`):**
for any central gap `g` (`g.left < 0 < g.right`) with `al ≤ -g.left`, `bl ≤ g.right`,
`0 < al + bl`, `posSignMeanMag P ≤ vPos`, `negSignMeanMag P ≤ vNeg`, and any reserve
`P₀ ≤ (1 - θ_P)^(3/2) * bernoulliDefectProfile p`, we have
`(√10 - 1) * T_+ + (√10 + 1) * T_- ≤ (D - P₀) * max 1 (((√10 - 1)*vPos)/(3*(al+bl))) (((√10 + 1)*vNeg)/(3*(al+bl)))`. -/
theorem StandardizedLaw.outerMoment_residual_charge_bound {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    {al bl vPos vNeg P0 : ℝ}
    (hal : al ≤ -g.left) (hbl : bl ≤ g.right) (hab_pos : 0 < al + bl)
    (hvPos : posSignMeanMag P ≤ vPos) (hvNeg : negSignMeanMag P ≤ vNeg)
    (hP0 : P0 ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
      bernoulliDefectProfile (P (Set.Ioi 0) : ℝ)) :
    (Real.sqrt 10 - 1) * centralTPos P g.right +
        (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤
      (supportGapDefect P - P0) *
        max 1 (max ((Real.sqrt 10 - 1) * vPos / (3 * (al + bl)))
          ((Real.sqrt 10 + 1) * vNeg / (3 * (al + bl)))) := by
  have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < (P (Set.Ioi 0) : ℝ) := hp_ioo.1
  have hq_pos : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp_ioo.2
  have hℓ_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
  have hgap_meas : (P : Measure ℝ) (Set.Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
    no_zero_atom_of_central_gap (neg_pos.mpr hgL) hgR
      (measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas)
  obtain ⟨hΔ_neg_nn, hΔ_pos_nn, _, _, _, _, _, hjoint_eq, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hgL hgR
  obtain ⟨_, _, hM3_pos, hM3_neg⟩ := hP.signwise_moments_eq_condVariance h0
  have hw_eq : 1 - totalCondVariance P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * (Mixture.signGap P) ^ 2 := by
    rw [hP.one_sub_totalCondVariance_eq]; ring
  have hm_eq : halfAbsMean P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
    rw [hP.halfAbsMean_eq_signGap_mul_prob]; ring
  have hℓ_sqrt :
      Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) =
        Real.sqrt (1 - totalCondVariance P) := by
    have h1 :
        (Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) ^ 2 =
          1 - totalCondVariance P := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hp_pos hq_pos).le, hw_eq]; ring
    rw [← h1, Real.sqrt_sq (mul_nonneg hℓ_pos.le (Real.sqrt_nonneg _))]
  have hbern_term :
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) =
        Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
          ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 := by
    rw [rpow_three_halves_eq_mul_sqrt (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)]
    unfold bernoulliDefectProfile
    have hsq_pq : 0 < Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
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
    have hA_neg_sub : negCentralInward P (-g.left) = negSignMeanMag P - (-g.left) := rfl
    have hA_pos_sub : posCentralInward P g.right = posSignMeanMag P - g.right := rfl
    have hA_sum : -g.left + g.right =
        Mixture.signGap P * (1 - (negNormInward P (-g.left) + posNormInward P g.right)) := by
      have hid : posSignMeanMag P + negSignMeanMag P = Mixture.signGap P := by
        unfold posSignMeanMag negSignMeanMag; ring
      rw [hΔ_neg_eq] at hA_neg_sub
      rw [hΔ_pos_eq] at hA_pos_sub
      linarith only [hA_neg_sub, hA_pos_sub, hid]
    conv_lhs => rw [hm_eq, hA_sum, hΔ_neg_eq, hΔ_pos_eq]
    conv_rhs => rw [hw_eq]
    ring
  -- Integrability and nonnegativity of the residual-moment integrals
  have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P = posSignMeanMag P := by
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    unfold posSignMeanMag; ring
  have hc_neg_mean : Mixture.signCenter P = -negSignMeanMag P := by
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    unfold negSignMeanMag; ring
  have hint_pos3 : Integrable (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2)
      ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
    have heq : (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2)
        =ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)]
        (fun x : ℝ => (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun x hx => by
        have hx0 := Set.mem_Ioi.mp hx
        change (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 =
          (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3
        unfold signResidual signMean
        simp only [hx0, ↓reduceIte, abs_of_pos hx0]
        rw [hc_pos_mean]; ring
    exact ((hP.integrable_abs_cube.restrict.sub
      (hP.integrable_id.restrict.const_mul (3 * (posSignMeanMag P) ^ 2))).add
      (integrable_const _)).congr heq.symm
  have hint_neg3 : Integrable (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2)
      ((P : Measure ℝ).restrict (Set.Iio 0)) := by
    have heq : (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2)
        =ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
        (fun x : ℝ => (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
      exact Filter.Eventually.of_forall fun x hx => by
        have hx0 := Set.mem_Iio.mp hx
        have hn : ¬(0 < x) := not_lt.mpr hx0.le
        change (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 =
          (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3
        unfold signResidual signMean
        simp only [hn, ↓reduceIte, abs_of_neg hx0]
        rw [hc_neg_mean]; ring
    exact ((hP.integrable_abs_cube.restrict.add
      (hP.integrable_id.restrict.const_mul (3 * (negSignMeanMag P) ^ 2))).add
      (integrable_const _)).congr heq.symm
  have hnegCond_iio : negCondVariance P =
      ∫ x in Set.Iio (0 : ℝ), (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    unfold negCondVariance
    have hcompl_ae : ((Set.Ioi (0 : ℝ))ᶜ : Set ℝ) =ᵐ[(P : Measure ℝ)] Set.Iio (0 : ℝ) := by
      rw [Set.compl_Ioi]
      refine ae_iff.mpr ?_
      have hsub : {x : ℝ | ¬ ((fun y : ℝ => y ∈ Set.Iic (0 : ℝ)) x =
          (fun y : ℝ => y ∈ Set.Iio (0 : ℝ)) x)} ⊆ ({0} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff,
          eq_iff_iff] at hx ⊢
        by_contra hne
        apply hx
        exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
      exact measure_mono_null hsub h0
    exact setIntegral_congr_set hcompl_ae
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
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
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
    refine setIntegral_congr_fun measurableSet_Iio fun x _ => by ring
  have hpos_var_nn : 0 ≤ 6 * g.right * posCondVariance P := by
    unfold posCondVariance
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _)
  have hneg_var_nn : 0 ≤ 6 * (-g.left) * negCondVariance P := by
    unfold negCondVariance
    exact mul_nonneg (by linarith only [hgL])
      (setIntegral_nonneg measurableSet_Ioi.compl fun _ _ => sq_nonneg _)
  have hTp_eq : centralTPos P g.right =
      halfAbsMean P * (posSignMeanMag P + g.right) * posCentralInward P g.right +
        ∫ x in Set.Ioi (0 : ℝ), (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2
          ∂(P : Measure ℝ) := by
    unfold centralTPos posCentralInward; rw [hM3_pos]; ring
  have hTn_eq : centralTNeg P (-g.left) =
      halfAbsMean P * (negSignMeanMag P + (-g.left)) * negCentralInward P (-g.left) +
        ∫ x in Set.Iio (0 : ℝ), (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2
          ∂(P : Measure ℝ) := by
    unfold centralTNeg negCentralInward; rw [hM3_neg]; ring
  set C := max 1 (max ((Real.sqrt 10 - 1) * vPos / (3 * (al + bl)))
    ((Real.sqrt 10 + 1) * vNeg / (3 * (al + bl))))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos_fac : (Real.sqrt 10 - 1) * vPos / (3 * (al + bl)) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC_neg_fac : (Real.sqrt 10 + 1) * vNeg / (3 * (al + bl)) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hσ_gt : (1 : ℝ) < Real.sqrt 10 := by linarith only [certConstSqrt10_lower]
  have hpos_int_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have h1 : 0 ≤ posSignMeanMag P := mul_nonneg hℓ_pos.le (sub_nonneg.mpr hp_ioo.2.le)
    have h2 : (0 : ℝ) < x := hx
    positivity
  have hneg_int_nn : 0 ≤ ∫ x in Set.Iio (0 : ℝ),
      (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
    refine setIntegral_nonneg measurableSet_Iio fun x hx => ?_
    have h1 : 0 ≤ negSignMeanMag P := mul_nonneg hℓ_pos.le hp_ioo.1.le
    have h2 : (0 : ℝ) < -x := neg_pos.mpr hx
    positivity
  have hAB : al + bl ≤ -g.left + g.right := by linarith only [hal, hbl]
  have hsum_pos_m : posSignMeanMag P + g.right ≤ 2 * vPos := by
    have hB_le_a : g.right ≤ posSignMeanMag P := by unfold posCentralInward at hΔ_pos_nn; linarith
    linarith only [hB_le_a, hvPos]
  have hsum_neg_m : negSignMeanMag P + (-g.left) ≤ 2 * vNeg := by
    have hA_le_a : -g.left ≤ negSignMeanMag P := by unfold negCentralInward at hΔ_neg_nn; linarith
    linarith only [hA_le_a, hvNeg]
  have hlin_pos :
      (Real.sqrt 10 - 1) *
          (halfAbsMean P * (posSignMeanMag P + g.right) * posCentralInward P g.right) ≤
        C * (6 * halfAbsMean P * (-g.left + g.right) * posCentralInward P g.right) := by
    have h1 : (Real.sqrt 10 - 1) * (posSignMeanMag P + g.right) ≤
        (Real.sqrt 10 - 1) * (2 * vPos) :=
      mul_le_mul_of_nonneg_left hsum_pos_m (by linarith only [hσ_gt])
    have h2 : (Real.sqrt 10 - 1) * (2 * vPos) ≤ C * (6 * (al + bl)) := by
      have hm := (div_le_iff₀ (by positivity : 0 < 3 * (al + bl))).mp hC_pos_fac
      linarith only [hm]
    have h3 : C * (6 * (al + bl)) ≤ C * (6 * (-g.left + g.right)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hAB]) (by linarith only [hC1])
    have hcoef := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3))
      (mul_nonneg hm_nn hΔ_pos_nn)
    linarith only [hcoef]
  have hlin_neg :
      (Real.sqrt 10 + 1) *
          (halfAbsMean P * (negSignMeanMag P + (-g.left)) * negCentralInward P (-g.left)) ≤
        C * (6 * halfAbsMean P * (-g.left + g.right) * negCentralInward P (-g.left)) := by
    have h1 : (Real.sqrt 10 + 1) * (negSignMeanMag P + (-g.left)) ≤
        (Real.sqrt 10 + 1) * (2 * vNeg) :=
      mul_le_mul_of_nonneg_left hsum_neg_m (by linarith only [hσ_gt])
    have h2 : (Real.sqrt 10 + 1) * (2 * vNeg) ≤ C * (6 * (al + bl)) := by
      have hm := (div_le_iff₀ (by positivity : 0 < 3 * (al + bl))).mp hC_neg_fac
      linarith only [hm]
    have h3 : C * (6 * (al + bl)) ≤ C * (6 * (-g.left + g.right)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hAB]) (by linarith only [hC1])
    have hcoef := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3))
      (mul_nonneg hm_nn hΔ_neg_nn)
    linarith only [hcoef]
  have hint_p :
      (Real.sqrt 10 - 1) *
          (∫ x in Set.Ioi (0 : ℝ),
            (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        C * (∫ x in Set.Ioi (0 : ℝ),
          ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) := by
    have h1 : (Real.sqrt 10 - 1) *
        (∫ x in Set.Ioi (0 : ℝ),
          (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        C * ((Real.sqrt 10 - 1) *
          (∫ x in Set.Ioi (0 : ℝ),
            (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ))) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith only [hσ_gt]) hpos_int_nn) hC1
    have h2 : C * ((Real.sqrt 10 - 1) *
        (∫ x in Set.Ioi (0 : ℝ),
          (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ))) ≤
        C * (∫ x in Set.Ioi (0 : ℝ),
          ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcomb_pos, hpos_var_nn]) (by linarith only [hC1])
    exact h1.trans h2
  have hint_n :
      (Real.sqrt 10 + 1) *
          (∫ x in Set.Iio (0 : ℝ),
            (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        C * (∫ x in Set.Iio (0 : ℝ),
          ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) := by
    have h1 : (Real.sqrt 10 + 1) *
        (∫ x in Set.Iio (0 : ℝ),
          (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        C * ((Real.sqrt 10 + 1) *
          (∫ x in Set.Iio (0 : ℝ),
            (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ))) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith only [hσ_gt]) hneg_int_nn) hC1
    have h2 : C * ((Real.sqrt 10 + 1) *
        (∫ x in Set.Iio (0 : ℝ),
          (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ))) ≤
        C * (∫ x in Set.Iio (0 : ℝ),
          ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcomb_neg, hneg_var_nn]) (by linarith only [hC1])
    exact h1.trans h2
  have hprod_nn : 0 ≤ 6 * halfAbsMean P * (negCentralInward P (-g.left) * posCentralInward P g.right) :=
    mul_nonneg (mul_nonneg (by norm_num) hm_nn) (mul_nonneg hΔ_neg_nn hΔ_pos_nn)
  have hrhs_le :
      (6 * halfAbsMean P * (-g.left + g.right) * posCentralInward P g.right +
          6 * halfAbsMean P * (-g.left + g.right) * negCentralInward P (-g.left)) +
        (∫ x in Set.Ioi (0 : ℝ),
          ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
        (∫ x in Set.Iio (0 : ℝ),
          ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
      supportGapDefect P - P0 := by
    have hj : Mixture.signGap P * (1 - totalCondVariance P) * (6 + 2 * Real.sqrt 10) *
          ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 +
        6 * halfAbsMean P *
          ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
            negCentralInward P (-g.left) * posCentralInward P g.right) +
        (∫ x in Set.Ioi (0 : ℝ),
          ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
        (∫ x in Set.Iio (0 : ℝ),
          ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
            (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
        supportGapDefect P := by
      rw [hmid_term]; exact hjoint_eq
    rw [← hbern_term] at hj
    linarith only [hj, hP0, hprod_nn]
  have hscale := mul_le_mul_of_nonneg_right hrhs_le (by linarith only [hC1] : 0 ≤ C)
  have hlhs_expand :
      (Real.sqrt 10 - 1) * centralTPos P g.right +
          (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤
        C * ((6 * halfAbsMean P * (-g.left + g.right) * posCentralInward P g.right +
            6 * halfAbsMean P * (-g.left + g.right) * negCentralInward P (-g.left)) +
          (∫ x in Set.Ioi (0 : ℝ),
            ((Real.sqrt 10 - 1) * (x + 2 * posSignMeanMag P) + 6 * g.right) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ)) +
          (∫ x in Set.Iio (0 : ℝ),
            ((Real.sqrt 10 + 1) * (-x + 2 * negSignMeanMag P) + 6 * (-g.left)) *
              (signResidual P x) ^ 2 ∂(P : Measure ℝ))) := by
    rw [hTp_eq, hTn_eq]
    linarith only [hlin_pos, hlin_neg, hint_p, hint_n]
  linarith only [hlhs_expand, hscale]

/-- Unconditional lower bound `(√10 + 1) * T_- ≤ D` for any central gap `g`. -/
theorem StandardizedLaw.sqrt10_add_one_mul_centralTNeg_le_defect {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right) :
    (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ supportGapDefect P := by
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using g.measure_gap)
  obtain ⟨hRp_nn, hRn_nn, hTp_nn, _, _, _, _, _, _⟩ :=
    hP.central_gap_moment_bounds (neg_pos.mpr hu).le hv.le hgap_ae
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
  have hsq_nn : 0 ≤ halfAbsMean P *
      (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) - Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 :=
    mul_nonneg hP.halfAbsMean_pos.le (sq_nonneg _)
  have hrp_nn : 0 ≤ 2 * g.right * centralRPos P g.right := mul_nonneg (by positivity) hRp_nn
  have hrn_nn : 0 ≤ 2 * (-g.left) * centralRNeg P (-g.left) :=
    mul_nonneg (by linarith only [hu]) hRn_nn
  have hout3 : 0 ≤ 3 * (centralTPos P g.right + centralTNeg P (-g.left) -
      (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2)) := by
    linarith only [hout, hrp_nn, hrn_nn]
  have hσ_gt : (1 : ℝ) < Real.sqrt 10 := by linarith only [certConstSqrt10_lower]
  have htp_term : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P g.right :=
    mul_nonneg (by linarith only [hσ_gt]) hTp_nn
  linarith only [hdec, hsq_nn, htp_term, hout3]

/-- From `supportGapDefect P ≤ D`, `(√10 - 1) T_+ + (√10 + 1) T_- ≤ d_out`, and `T_+ + T_- ≤ D / 2`,
derive sharpened `J1_o` bounds and tightened outer completed-square charge bounds (`R = 5/2`). -/
theorem outer_gapJ1_and_completed_square_of_charge {P : ProbabilityMeasure ℝ}
    {ι_pos ι_neg : Type*} (hP : StandardizedLaw P) (g : BoundedSupportGap P)
    (hu : g.left < 0) (hv : 0 < g.right) (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (5 / 2 : ℝ))
    (G_pos : GapFamily P ι_pos) (hG_pos : ∀ i, g.right ≤ G_pos.u i ∧ G_pos.v i ≤ 5 / 2)
    (G_neg : GapFamily P ι_neg) (hG_neg : ∀ j, -(5 / 2 : ℝ) ≤ G_neg.u j ∧ G_neg.v j ≤ g.left)
    {D d_out : ℝ} (hD : supportGapDefect P ≤ D)
    (hdout : (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ d_out) :
    let J1_o := G_pos.J1 + G_neg.J1
    let J2_o := G_pos.J2 + G_neg.J2
    let ρ := thirdAbsoluteMoment P
    let sqrt10m1 : ℝ := 3162277660 / 1000000000 - 1
    let sqrt10p1 : ℝ := 3162277660 / 1000000000 + 1
    (-(5 / 4 : ℝ) * min (D / 2) (d_out / sqrt10p1) ≤ J1_o ∧
      J1_o ≤ (5 / 4 : ℝ) * min (D / 2) (d_out / sqrt10m1)) ∧
    3 * (ρ * J1_o - J2_o) ≤
      (3 / 8 : ℝ) * ((max (ρ - g.right) 0) ^ 2 * min (D / 2) (d_out / sqrt10m1) +
        (5 / 2 - ρ) ^ 2 * min (D / sqrt10p1) (d_out / sqrt10p1)) := by
  dsimp only
  have hA0 : 0 ≤ -g.left := (neg_pos.mpr hu).le
  have hgap_meas : (P : Measure ℝ) (Set.Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  have hG_neg' : ∀ j, -(5 / 2 : ℝ) ≤ G_neg.u j ∧ G_neg.v j ≤ -(-g.left) := by
    intro j; simpa only [neg_neg] using hG_neg j
  obtain ⟨⟨hout_lo, hout_hi⟩, _, hout_sq⟩ := hP.countable_outer_gapJ1_and_completed_square_bounds
    hA0 hv.le hgap_meas hS G_pos hG_pos G_neg hG_neg'
  have hTp_nn : 0 ≤ centralTPos P g.right :=
    (hP.central_gap_moment_bounds hA0 hv.le hgap_ae).2.2.1
  have hTn_nn : 0 ≤ centralTNeg P (-g.left) :=
    (hP.central_gap_moment_bounds hA0 hv.le hgap_ae).2.2.2.1
  have hT_sum : centralTPos P g.right + centralTNeg P (-g.left) ≤ D / 2 :=
    (hP.central_support_gap_defect_bounds g hu hv).1.trans (div_le_div_of_nonneg_right hD (by norm_num))
  have hm1_pos : (0 : ℝ) < 3162277660 / 1000000000 - 1 := by norm_num
  have hp1_pos : (0 : ℝ) < 3162277660 / 1000000000 + 1 := by norm_num
  have hm1_le : (3162277660 / 1000000000 - 1 : ℝ) ≤ Real.sqrt 10 - 1 := by
    linarith only [certConstSqrt10_lower]
  have hp1_le : (3162277660 / 1000000000 + 1 : ℝ) ≤ Real.sqrt 10 + 1 := by
    linarith only [certConstSqrt10_lower]
  have hTp_d2 : centralTPos P g.right ≤ D / 2 := by linarith only [hT_sum, hTn_nn]
  have hTn_d2 : centralTNeg P (-g.left) ≤ D / 2 := by linarith only [hT_sum, hTp_nn]
  have hTn_Dp1 : centralTNeg P (-g.left) ≤ D / (3162277660 / 1000000000 + 1) := by
    have h1 := hP.sqrt10_add_one_mul_centralTNeg_le_defect g hu hv
    have h2 : (3162277660 / 1000000000 + 1 : ℝ) * centralTNeg P (-g.left) ≤ D :=
      (mul_le_mul_of_nonneg_right hp1_le hTn_nn).trans (h1.trans hD)
    exact (le_div_iff₀ hp1_pos).mpr (by linarith only [h2])
  have hTp_dout : centralTPos P g.right ≤ d_out / (3162277660 / 1000000000 - 1) := by
    have h1 : 0 ≤ (Real.sqrt 10 + 1) * centralTNeg P (-g.left) :=
      mul_nonneg (by positivity) hTn_nn
    have h2 : (3162277660 / 1000000000 - 1 : ℝ) * centralTPos P g.right ≤ d_out := by
      have hm := mul_le_mul_of_nonneg_right hm1_le hTp_nn
      linarith only [hm, hdout, h1]
    exact (le_div_iff₀ hm1_pos).mpr (by linarith only [h2])
  have hTn_dout : centralTNeg P (-g.left) ≤ d_out / (3162277660 / 1000000000 + 1) := by
    have h1 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P g.right :=
      mul_nonneg (by linarith only [hm1_pos, hm1_le]) hTp_nn
    have h2 : (3162277660 / 1000000000 + 1 : ℝ) * centralTNeg P (-g.left) ≤ d_out := by
      have hm := mul_le_mul_of_nonneg_right hp1_le hTn_nn
      linarith only [hm, hdout, h1]
    exact (le_div_iff₀ hp1_pos).mpr (by linarith only [h2])
  have hTp_min : centralTPos P g.right ≤
      min (D / 2) (d_out / (3162277660 / 1000000000 - 1)) := le_min hTp_d2 hTp_dout
  have hTn_min2 : centralTNeg P (-g.left) ≤
      min (D / 2) (d_out / (3162277660 / 1000000000 + 1)) := le_min hTn_d2 hTn_dout
  have hTn_minp : centralTNeg P (-g.left) ≤
      min (D / (3162277660 / 1000000000 + 1)) (d_out / (3162277660 / 1000000000 + 1)) :=
    le_min hTn_Dp1 hTn_dout
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith only [hout_lo, mul_le_mul_of_nonneg_left hTn_min2 (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  · linarith only [hout_hi, mul_le_mul_of_nonneg_left hTp_min (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  · have hm1 := mul_le_mul_of_nonneg_left hTp_min (sq_nonneg (max (thirdAbsoluteMoment P - g.right) 0))
    have hm2 := mul_le_mul_of_nonneg_left hTn_minp (sq_nonneg ((5 / 2 : ℝ) - thirdAbsoluteMoment P))
    linarith only [hout_sq, hm1, hm2]

/-! ## 3. General-interval moment & geometry helpers (`[pl, pu] ⊆ (0, 1)`, including `pu ≥ 1/2`) -/

/-- For any `[pl, pu] ⊆ (0, 1)` and `p ∈ [pl, pu]`, `p (1 - p)` lies in `[sLo, sHi]` where
`sLo = min (pl(1-pl)) (pu(1-pu))` and `sHi = max (pl(1-pl)) (pu(1-pu), 1/4 if 1/2 ∈ [pl,pu])`. -/
theorem rightExclusion_mul_one_sub_bounds {pl pu p : ℝ}
    (hp : p ∈ Set.Icc pl pu) :
    min (pl * (1 - pl)) (pu * (1 - pu)) ≤ p * (1 - p) ∧
      p * (1 - p) ≤ max (pl * (1 - pl)) (max (pu * (1 - pu))
        (if pl ≤ 1 / 2 ∧ 1 / 2 ≤ pu then (1 / 4 : ℝ) else 0)) := by
  constructor
  · rcases eq_or_lt_of_le (hp.1.trans hp.2) with hEq | hlt
    · have hpp : p = pl := by linarith only [hp.1, hp.2, hEq]
      rw [hpp]; exact min_le_left _ _
    · set t := (p - pl) / (pu - pl)
      have hden : 0 < pu - pl := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hp.2])
      have hp_comb : p = (1 - t) * pl + t * pu := by dsimp [t]; field_simp [hden.ne']; ring
      have hconv : (1 - t) * (pl * (1 - pl)) + t * (pu * (1 - pu)) ≤ p * (1 - p) := by
        have hid : p * (1 - p) - ((1 - t) * (pl * (1 - pl)) + t * (pu * (1 - pu))) =
            t * (1 - t) * (pu - pl) ^ 2 := by
          rw [hp_comb]; ring
        have hnn : 0 ≤ t * (1 - t) * (pu - pl) ^ 2 :=
          mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
        linarith only [hid, hnn]
      have hm : min (pl * (1 - pl)) (pu * (1 - pu)) ≤
          (1 - t) * (pl * (1 - pl)) + t * (pu * (1 - pu)) := by
        have hm1 := mul_le_mul_of_nonneg_left (min_le_left (pl * (1 - pl)) (pu * (1 - pu))) (sub_nonneg.mpr ht1)
        have hm2 := mul_le_mul_of_nonneg_left (min_le_right (pl * (1 - pl)) (pu * (1 - pu))) ht0
        linarith only [hm1, hm2]
      exact hm.trans hconv
  · by_cases hstr : pl ≤ 1 / 2 ∧ 1 / 2 ≤ pu
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hstr)]
      have h14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      exact h14.trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hstr)]
      have hor : pu < 1 / 2 ∨ 1 / 2 < pl := by
        by_contra hnot
        apply hstr
        push Not at hnot
        exact ⟨hnot.2, hnot.1⟩
      rcases hor with hpu | hpl
      · have h1 : p * (1 - p) ≤ pu * (1 - pu) :=
          mul_one_sub_mono_Iic_half hp.2 hpu.le
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h1 : (1 - p) * (1 - (1 - p)) ≤ (1 - pl) * (1 - (1 - pl)) :=
          mul_one_sub_mono_Iic_half (by linarith only [hp.1]) (by linarith only [hpl])
        have heq : p * (1 - p) ≤ pl * (1 - pl) := by linarith only [h1]
        exact heq.trans (le_max_left _ _)

/-- Antitonicity of `s ↦ (1 - 2 * s) / √s` on `(0, 1/4]`. -/
theorem rhoB_antitone_Ioc_quarter {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (_hs₂ : s₂ ≤ 1 / 4) :
    (1 - 2 * s₂) / Real.sqrt s₂ ≤ (1 - 2 * s₁) / Real.sqrt s₁ := by
  have hs₂_pos : 0 < s₂ := hs₁.trans_le hs
  have hr₁ : 0 < Real.sqrt s₁ := Real.sqrt_pos.mpr hs₁
  have hr₂ : 0 < Real.sqrt s₂ := Real.sqrt_pos.mpr hs₂_pos
  have hr_le : Real.sqrt s₁ ≤ Real.sqrt s₂ := Real.sqrt_le_sqrt hs
  have h1 : 1 / Real.sqrt s₂ ≤ 1 / Real.sqrt s₁ := one_div_le_one_div_of_le hr₁ hr_le
  have h2 : (1 - 2 * s₁) / Real.sqrt s₁ = 1 / Real.sqrt s₁ - 2 * Real.sqrt s₁ := by
    have hsq := Real.sq_sqrt hs₁.le
    field_simp [hr₁.ne']
    nlinarith only [hsq]
  have h3 : (1 - 2 * s₂) / Real.sqrt s₂ = 1 / Real.sqrt s₂ - 2 * Real.sqrt s₂ := by
    have hsq := Real.sq_sqrt hs₂_pos.le
    field_simp [hr₂.ne']
    nlinarith only [hsq]
  rw [h2, h3]
  linarith only [h1, hr_le]

/-- Enclosure of `rhoB p` from `0 < sLo ≤ p(1-p) ≤ sHi ≤ 1/4` and certified roots. -/
theorem rhoB_mem_Icc_of_s_bounds {p sLo sHi sLo_lo sHi_hi : ℝ}
    (hsLo : 0 < sLo) (hs_le : sLo ≤ p * (1 - p) ∧ p * (1 - p) ≤ sHi) (hsHi : sHi ≤ 1 / 4)
    (hsLo_lo_pos : 0 < sLo_lo) (hsLo_lo : sLo_lo ≤ Real.sqrt sLo)
    (hsHi_hi : Real.sqrt sHi ≤ sHi_hi) :
    (1 - 2 * sHi) / sHi_hi ≤ rhoB p ∧ rhoB p ≤ (1 - 2 * sLo) / sLo_lo := by
  have hp_pos : 0 < p * (1 - p) := hsLo.trans_le hs_le.1
  have hsHi_pos : 0 < sHi := hp_pos.trans_le hs_le.2
  have hps_le14 : p * (1 - p) ≤ 1 / 4 := hs_le.2.trans hsHi
  have hsLo_le14 : sLo ≤ 1 / 4 := hs_le.1.trans hps_le14
  have hanti_lo := rhoB_antitone_Ioc_quarter hsLo hs_le.1 hps_le14
  have hanti_hi := rhoB_antitone_Ioc_quarter hp_pos hs_le.2 hsHi
  unfold rhoB
  refine ⟨?_, ?_⟩
  · have hdiv : (1 - 2 * sHi) / sHi_hi ≤ (1 - 2 * sHi) / Real.sqrt sHi :=
      div_le_div_of_nonneg_left (by linarith only [hsHi]) (Real.sqrt_pos.mpr hsHi_pos) hsHi_hi
    rw [← mul_assoc] at hanti_hi
    exact hdiv.trans hanti_hi
  · have hdiv : (1 - 2 * sLo) / Real.sqrt sLo ≤ (1 - 2 * sLo) / sLo_lo :=
      div_le_div_of_nonneg_left (by linarith only [hsLo_le14]) hsLo_lo_pos hsLo_lo
    rw [← mul_assoc] at hanti_lo
    exact hanti_lo.trans hdiv

/-- General `moment_transfer` inequality: `m - (1 - θ)^(3/2) * b ≤ L * θ → m ≤ a + (L - (3/2 - t/2)*a) * θ`. -/
theorem moment_transfer_upper {m θ t a b L : ℝ}
    (hθ : 0 ≤ θ) (ht : θ ≤ t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hab : b ≤ a)
    (hb : m - (1 - θ) ^ (3 / 2 : ℝ) * b ≤ L * θ) :
    m ≤ a + (L - (3 / 2 - t / 2) * a) * θ := by
  have hnn : 0 ≤ 1 - θ := by linarith only [ht, ht1]
  have root : Real.sqrt (1 - θ) ≤ 1 - θ / 2 :=
    (Real.sqrt_le_left (by linarith only [ht, ht1])).2 (by nlinarith only [sq_nonneg θ])
  have pow : (1 - θ) ^ (3 / 2 : ℝ) ≤ 1 - (3 / 2 - t / 2) * θ := by
    rw [rpow_three_halves_eq_mul_sqrt hnn]
    nlinarith only [mul_le_mul_of_nonneg_left root hnn, mul_le_mul_of_nonneg_right ht hθ]
  have scaled := (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hnn _)).trans
    (mul_le_mul_of_nonneg_right pow ha)
  linarith only [scaled, hb]

/-- For `1/2 ≤ l ≤ p ≤ u < 1` (`θ_P ≤ θ ≤ 1`) and `|X| ≤ R` a.e.,
`(1 - 2 * u) / sLo_lo - (R + 2 * vNeg) * θ ≤ thirdSignedMoment P`. -/
theorem StandardizedLaw.thirdSignedMoment_ge_cellLower_of_ge_half {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u R Theta sLo_lo vNeg : ℝ}
    (hl : 1 / 2 ≤ l) (hpl : l ≤ (P (Set.Ioi 0) : ℝ)) (hpu : (P (Set.Ioi 0) : ℝ) ≤ u) (hu : u < 1)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hth : totalCondVariance P ≤ Theta) (_hTheta : Theta ≤ 1)
    (hsLo_lo_pos : 0 < sLo_lo) (hsLo_lo : sLo_lo ≤ Real.sqrt (u * (1 - u)))
    (hvNeg : Real.sqrt (u / (1 - u)) ≤ vNeg) :
    (1 - 2 * u) / sLo_lo - (R + 2 * vNeg) * Theta ≤ thirdSignedMoment P := by
  set p := (P (Set.Ioi 0) : ℝ)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [p]
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hqp_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hqu_pos : 0 < 1 - u := sub_pos.mpr hu
  have h3 := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  have hrhs_int := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  simp only [conditionalPricingKernel_three] at h3 hrhs_int
  have hlhs : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3) =
          partitionSign x * |x| ^ 3 - partitionSign (signMean P x) * |signMean P x| ^ 3 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x ^ 3 - (signMean P x) ^ 3 := by
            rw [partitionSign_mul_abs_cube, partitionSign_mul_abs_cube]
  rw [hlhs, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P),
    ← integral_add_compl measurableSet_Ioi hrhs_int] at h3
  have hpos_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    rw [Set.mem_Ioi] at hx
    simp only [partitionSign, hx, ↓reduceIte, one_mul]
    positivity
  have hneg_ge : -(R + 2 * vNeg) * negCondVariance P ≤
      ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
        partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) := by
    have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith only [totalCondVariance_nonneg P]
    have hae : ∀ᵐ x ∂(P : Measure ℝ).restrict (Set.Ioi (0 : ℝ))ᶜ,
        -(R + 2 * vNeg) * (signResidual P x) ^ 2 ≤
          partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) := by
      rw [ae_restrict_iff' measurableSet_Ioi.compl]
      filter_upwards [hsupp] with x hx hmem
      have hn : ¬ (0 < x) := hmem
      have hxle : x ≤ 0 := not_lt.mp hn
      have hv_bound : |signMean P x| ≤ vNeg := by
        rw [hP.abs_signMean_nonpos_eq hxle]
        refine (Real.sqrt_le_sqrt ?_).trans hvNeg
        calc (1 - totalCondVariance P) * p / (1 - p) ≤ 1 * p / (1 - p) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hp_pos.le) hqp_pos.le
          _ ≤ u / (1 - u) := by
            rw [one_mul, div_le_div_iff₀ hqp_pos hqu_pos]; nlinarith only [hpu]
      unfold partitionSign
      simp only [hn, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff]
      have hcoef : |x| + 2 * |signMean P x| ≤ R + 2 * vNeg := by linarith only [hx, hv_bound]
      have hm := mul_le_mul_of_nonneg_left hcoef (sq_nonneg (signResidual P x))
      linarith only [hm]
    have hmon := integral_mono_ae (hP.integrable_signResidual_sq.restrict.const_mul (-(R + 2 * vNeg)))
      hrhs_int.restrict hae
    rw [integral_const_mul] at hmon
    exact hmon
  have hneg_var_le : negCondVariance P ≤ Theta := by
    have htot : posCondVariance P + negCondVariance P = totalCondVariance P := by
      unfold posCondVariance negCondVariance totalCondVariance
      exact integral_add_compl measurableSet_Ioi hP.integrable_signResidual_sq
    have hpos_v : 0 ≤ posCondVariance P :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
    linarith only [htot, hpos_v, hth]
  have hθ_nonpos : -(R + 2 * vNeg) * Theta ≤ -(R + 2 * vNeg) * negCondVariance P := by
    have hv_nn : 0 ≤ R + 2 * vNeg := by
      have : 0 ≤ Real.sqrt (u / (1 - u)) := Real.sqrt_nonneg _
      linarith only [hR, hvNeg, this]
    nlinarith only [hneg_var_le, hv_nn]
  have hbase_le : (1 - 2 * u) / sLo_lo ≤ ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) := by
    rw [hP.integral_signMean_cube]
    have hpow_le : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 := by
      have h1 : 1 - totalCondVariance P ≤ 1 := by linarith only [totalCondVariance_nonneg P]
      have h0 : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
      calc (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow h0 h1 (by norm_num)
        _ = 1 := Real.one_rpow _
    have h12p_np : 1 - 2 * p ≤ 0 := by linarith only [hl, hpl]
    have hs_ge : u * (1 - u) ≤ p * (1 - p) := by
      have h1 : (1 - u) * (1 - (1 - u)) ≤ (1 - p) * (1 - (1 - p)) :=
        mul_one_sub_mono_Iic_half (by linarith only [hpu]) (by linarith only [hl, hpl])
      linarith only [h1]
    have hr_le : sLo_lo ≤ Real.sqrt (p * (1 - p)) := hsLo_lo.trans (Real.sqrt_le_sqrt hs_ge)
    have h12u_np : 1 - 2 * u ≤ 0 := by linarith only [hl, hpl, hpu]
    have hdiv1 : (1 - 2 * u) / sLo_lo ≤ (1 - 2 * u) / Real.sqrt (p * (1 - p)) := by
      have h := div_le_div_of_nonneg_left (by linarith only [h12u_np] : 0 ≤ -(1 - 2 * u))
        hsLo_lo_pos hr_le
      rw [neg_div, neg_div, neg_le_neg_iff] at h
      exact h
    have hdiv2 : (1 - 2 * u) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * p) / Real.sqrt (p * (1 - p)) :=
      div_le_div_of_nonneg_right (by linarith only [hpu]) (Real.sqrt_nonneg _)
    have hfrac_np : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h12p_np (Real.sqrt_nonneg _)
    have hmul : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤
        (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * ((1 - 2 * p) / Real.sqrt (p * (1 - p))) := by
      nlinarith only [hpow_le, hfrac_np]
    exact (hdiv1.trans hdiv2).trans hmul
  change thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) = _ at h3
  linarith only [h3, hpos_nn, hneg_ge, hθ_nonpos, hbase_le]

/-- For `1/2 ≤ l ≤ p ≤ u < 1`, `θ_P ≤ θ ≤ 2/3`, and `|X| ≤ R` a.e.,
`thirdSignedMoment P ≤ (1 - 3 / 2 * θ) * ((1 - 2 * l) / sHi_hi) + (R + 2 * vPos) * θ`. -/
theorem StandardizedLaw.thirdSignedMoment_le_cellUpper_of_ge_half {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u R Theta sHi_hi vPos : ℝ}
    (hl : 1 / 2 ≤ l) (hpl : l ≤ (P (Set.Ioi 0) : ℝ)) (_hpu : (P (Set.Ioi 0) : ℝ) ≤ u) (_hu : u < 1)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hth : totalCondVariance P ≤ Theta) (hTheta : Theta ≤ 2 / 3)
    (hsHi_hi_pos : 0 < sHi_hi) (hsHi_hi : Real.sqrt (l * (1 - l)) ≤ sHi_hi)
    (hvPos : Real.sqrt ((1 - l) / l) ≤ vPos) :
    thirdSignedMoment P ≤ (1 - (3 / 2 : ℝ) * Theta) * ((1 - 2 * l) / sHi_hi) +
      (R + 2 * vPos) * Theta := by
  set p := (P (Set.Ioi 0) : ℝ)
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [p]
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hl_pos : 0 < l := by linarith only [hl]
  have h3 := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  have hrhs_int := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  simp only [conditionalPricingKernel_three] at h3 hrhs_int
  have hlhs : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3) =
          partitionSign x * |x| ^ 3 - partitionSign (signMean P x) * |signMean P x| ^ 3 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x ^ 3 - (signMean P x) ^ 3 := by
            rw [partitionSign_mul_abs_cube, partitionSign_mul_abs_cube]
  rw [hlhs, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P),
    ← integral_add_compl measurableSet_Ioi hrhs_int] at h3
  have hneg_np : ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
      partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) ≤ 0 := by
    have hpos : 0 ≤ ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
        -(partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|)) ∂(P : Measure ℝ) := by
      refine setIntegral_nonneg measurableSet_Ioi.compl fun x hx => ?_
      have hn : ¬ (0 < x) := hx
      unfold partitionSign
      simp only [hn, ↓reduceIte, neg_mul, one_mul, neg_neg]
      positivity
    rw [integral_neg] at hpos
    linarith only [hpos]
  have hpos_le :
      ∫ x in Set.Ioi (0 : ℝ),
        partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) ≤
      (R + 2 * vPos) * posCondVariance P := by
    have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith only [totalCondVariance_nonneg P]
    have hae : ∀ᵐ x ∂(P : Measure ℝ).restrict (Set.Ioi 0),
        partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ≤
          (R + 2 * vPos) * (signResidual P x) ^ 2 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hsupp] with x hx hmem
      have hx0 : 0 < x := hmem
      have hv_bound : |signMean P x| ≤ vPos := by
        rw [hP.abs_signMean_pos_eq hx0]
        refine (Real.sqrt_le_sqrt ?_).trans hvPos
        have hq_le : 1 - p ≤ 1 - l := by linarith only [hpl]
        calc (1 - totalCondVariance P) * (1 - p) / p ≤ 1 * (1 - p) / p :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (by linarith only [hp_ioo.2])) hp_pos.le
          _ ≤ (1 - l) / l := by
            rw [one_mul, div_le_div_iff₀ hp_pos hl_pos]; nlinarith only [hpl]
      unfold partitionSign
      simp only [hx0, ↓reduceIte, one_mul]
      have hcoef : |x| + 2 * |signMean P x| ≤ R + 2 * vPos := by linarith only [hx, hv_bound]
      have hm := mul_le_mul_of_nonneg_left hcoef (sq_nonneg (signResidual P x))
      linarith only [hm]
    have hmon := integral_mono_ae hrhs_int.restrict
      (hP.integrable_signResidual_sq.restrict.const_mul (R + 2 * vPos)) hae
    rw [integral_const_mul] at hmon
    exact hmon
  have hpos_var_le : posCondVariance P ≤ Theta := by
    have htot : posCondVariance P + negCondVariance P = totalCondVariance P := by
      unfold posCondVariance negCondVariance totalCondVariance
      exact integral_add_compl measurableSet_Ioi hP.integrable_signResidual_sq
    have hneg_v : 0 ≤ negCondVariance P :=
      setIntegral_nonneg measurableSet_Ioi.compl fun _ _ => sq_nonneg _
    linarith only [htot, hneg_v, hth]
  have hθ_pos : (R + 2 * vPos) * posCondVariance P ≤ (R + 2 * vPos) * Theta := by
    have hv_nn : 0 ≤ R + 2 * vPos := by
      have : 0 ≤ Real.sqrt ((1 - l) / l) := Real.sqrt_nonneg _
      linarith only [hR, hvPos, this]
    nlinarith only [hpos_var_le, hv_nn]
  have hbase_le : ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) ≤
      (1 - (3 / 2 : ℝ) * Theta) * ((1 - 2 * l) / sHi_hi) := by
    rw [hP.integral_signMean_cube]
    have hΘ1 : Theta ≤ 1 := by linarith only [hTheta]
    have hpow_ge : 1 - (3 / 2 : ℝ) * Theta ≤ (1 - Theta) ^ (3 / 2 : ℝ) :=
      one_sub_three_halves_mul_le_rpow ⟨(totalCondVariance_nonneg P).trans hth, hΘ1⟩
    have hpow_mono : (1 - Theta) ^ (3 / 2 : ℝ) ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hΘ1) (sub_le_sub_left hth 1) (by norm_num)
    have hp_var_le : p * (1 - p) ≤ l * (1 - l) := by
      have h1 : (1 - p) * (1 - (1 - p)) ≤ (1 - l) * (1 - (1 - l)) :=
        mul_one_sub_mono_Iic_half (by linarith only [hpl]) (by linarith only [hl])
      linarith only [h1]
    have hs_le : Real.sqrt (p * (1 - p)) ≤ sHi_hi :=
      (Real.sqrt_le_sqrt hp_var_le).trans hsHi_hi
    have h12l_np : 1 - 2 * l ≤ 0 := by linarith only [hl]
    have h12p_np : 1 - 2 * p ≤ 0 := by linarith only [hl, hpl]
    have hdiv1 : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * l) / Real.sqrt (p * (1 - p)) :=
      div_le_div_of_nonneg_right (by linarith only [hpl]) (Real.sqrt_nonneg _)
    have hdiv2 : (1 - 2 * l) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * l) / sHi_hi := by
      have h := div_le_div_of_nonneg_left (by linarith only [h12l_np] : 0 ≤ -(1 - 2 * l))
        (Real.sqrt_pos.mpr (mul_pos hp_pos (sub_pos.mpr hp_ioo.2))) hs_le
      rw [neg_div, neg_div, neg_le_neg_iff] at h
      exact h
    have hfrac_np : (1 - 2 * l) / sHi_hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg h12l_np hsHi_hi_pos.le
    have hmul1 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * ((1 - 2 * p) / Real.sqrt (p * (1 - p))) ≤
        (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * ((1 - 2 * l) / sHi_hi) :=
      mul_le_mul_of_nonneg_left (hdiv1.trans hdiv2)
        (Real.rpow_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) _)
    have hmul2 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * ((1 - 2 * l) / sHi_hi) ≤
        (1 - (3 / 2 : ℝ) * Theta) * ((1 - 2 * l) / sHi_hi) :=
      mul_le_mul_of_nonpos_right (hpow_ge.trans hpow_mono) hfrac_np
    exact hmul1.trans hmul2
  change thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) = _ at h3
  linarith only [h3, hneg_np, hpos_le, hθ_pos, hbase_le]

/-- For `0 < l ≤ p ≤ u ≤ 1/2`, `θ_P ≤ θ ≤ 1`, and `|X| ≤ R` a.e.,
`thirdSignedMoment P ≤ skewB + (L - (3/2 - θ/2) * skewB) * θ`. -/
theorem StandardizedLaw.thirdSignedMoment_le_cellUpper_of_le_half {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u R Theta sLo_lo vStar : ℝ}
    (_hl : 0 < l) (hpl : l ≤ (P (Set.Ioi 0) : ℝ)) (hpu : (P (Set.Ioi 0) : ℝ) ≤ u) (hu : u ≤ 1 / 2)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    (hth : totalCondVariance P ≤ Theta) (hTheta : Theta ≤ 1)
    (hsLo_lo_pos : 0 < sLo_lo) (hsLo_lo : sLo_lo ≤ Real.sqrt (l * (1 - l)))
    (hmono : (3 / 2 : ℝ) * ((1 - 2 * l) / sLo_lo) ≤ R + 2 * vStar) :
    let skewB := (1 - 2 * l) / sLo_lo
    thirdSignedMoment P ≤ skewB + ((R + 2 * vStar) - (3 / 2 - Theta / 2) * skewB) * Theta := by
  dsimp only
  set p := (P (Set.Ioi 0) : ℝ)
  have hθ_nn := totalCondVariance_nonneg P
  have hθ0R : 0 ≤ Theta := hθ_nn.trans hth
  have hL3_eq : conditionalPricingCeiling 3 vStar R = R + 2 * vStar := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]
  have h3 := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 3) (by norm_num)
    hR hsupp hvStar isSignClassConst_partitionSign (by simp [partitionSign]) (by simp [partitionSign])
  have heq : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    rw [mul_sub, partitionSign_mul_abs_cube, ← hP.partitionSign_signMean x, partitionSign_mul_abs_cube]
  rw [heq, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P),
    hP.integral_signMean_cube, hL3_eq] at h3
  have hp_le14 : l * (1 - l) ≤ p * (1 - p) := mul_one_sub_mono_Iic_half hpl (hpu.trans hu)
  have hden_ge : sLo_lo ≤ Real.sqrt (p * (1 - p)) := hsLo_lo.trans (Real.sqrt_le_sqrt hp_le14)
  have hnum : 1 - 2 * p ≤ 1 - 2 * l := by linarith only [hpl]
  have hnum_nn : 0 ≤ 1 - 2 * p := by linarith only [hpu, hu]
  have hsk_le : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * l) / sLo_lo :=
    (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith only [hnum, hnum_nn]) hsLo_lo_pos hden_ge)
  have ha0 : 0 ≤ (1 - 2 * l) / sLo_lo :=
    div_nonneg (by linarith only [hnum, hnum_nn]) hsLo_lo_pos.le
  have htr := moment_transfer_upper hθ_nn hth hTheta ha0 hsk_le (le_of_abs_le h3)
  have hpos_sens : 0 ≤ (R + 2 * vStar) - (3 / 2 - Theta / 2) * ((1 - 2 * l) / sLo_lo) := by
    nlinarith only [hmono, hθ0R, ha0]
  have hm := mul_le_mul_of_nonneg_left hth hpos_sens
  change thirdSignedMoment P ≤ _ at htr
  linarith only [htr, hm]

end BerryEsseen
