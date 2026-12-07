module

public import BerryEsseen.Analysis.HankelAndCubicLoss
public import BerryEsseen.Probability.FiveToNineDefectAndFourier
public import BerryEsseen.Probability.WeightedResourceAcquisition
public import BerryEsseen.Probability.UnlicensedRemainderBounds
public import BerryEsseen.Certificates.GapAndCentralCerts

/-!
# Real-Analytic Acquisition Lemmas for `n = 5` `B0` Panels (`FiveCount002Acquisition`)

Isolates the measure-theoretic, moment-enclosure, asymmetric gap-charge, paired-Fourier,
two-corner convexity, and mesh-16 trilinear phase-defect lemmas required by the
zero-contraction 3-stage `DInterval` initializer (`FiveCount002InitialDefs` /
`FiveCount002InitialCerts`) on `n = 5`, `B0` (`ρ ∈ [1, 11 / 10]`), retaining closed CDF events
and arbitrary zero atoms `P {0} ≥ 0` throughout.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace BerryEsseen

/-! ## 1. Asymmetric Support Endpoints and Signwise Hankel Cell Enclosures -/

/-- Under asymmetric closed support `∀ᵐ x ∂P, x ∈ [-R_-, R_+]`, every actual bounded support
gap `g : BoundedSupportGap P` satisfies `-R_- ≤ g.left ∧ g.right ≤ R_+`. -/
theorem boundedSupportGap_endpoints_of_ae_mem_Icc {P : ProbabilityMeasure ℝ}
    {R_neg R_pos : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (g : BoundedSupportGap P) : -R_neg ≤ g.left ∧ g.right ≤ R_pos := by
  have hs : (P : Measure ℝ).support ⊆ Icc (-R_neg) R_pos :=
    Measure.support_subset_of_isClosed isClosed_Icc hsupp
  exact ⟨(hs g.left_mem).1, (hs g.right_mem).2⟩

/-- Asymmetric support `x ∈ [-R_-, R_+]` a.e. entails symmetric radius `|x| ≤ max R_- R_+` a.e. -/
theorem ae_abs_le_max_of_ae_mem_Icc {P : ProbabilityMeasure ℝ}
    {R_neg R_pos : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max R_neg R_pos := by
  filter_upwards [hsupp] with x hx
  exact abs_le.mpr ⟨by linarith [le_max_left R_neg R_pos, hx.1],
    hx.2.trans (le_max_right R_neg R_pos)⟩

/-- Exact signwise decomposition `posFourthMoment P - negFourthMoment P = signedFourthMoment P`,
holding without any zero-atom restriction. -/
theorem posFourthMoment_sub_negFourthMoment {P : ProbabilityMeasure ℝ}
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    posFourthMoment P - negFourthMoment P = signedFourthMoment P := by
  have h := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_mul_abs_cube_of_fourth h4)
  rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by simp)] at h
  have hp : (∫ x in Ioi (0 : ℝ), x * |x| ^ 3 ∂(P : Measure ℝ)) = posFourthMoment P := by
    unfold posFourthMoment
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]; ring
  have hn : (∫ x in Iio (0 : ℝ), x * |x| ^ 3 ∂(P : Measure ℝ)) = -negFourthMoment P := by
    unfold negFourthMoment
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx => ?_
    rw [abs_of_neg hx]; ring
  unfold signedFourthMoment
  linarith

private theorem integral_lin3_acq {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h12 (h₃.const_mul c₃), integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Positive-side cell Hankel enclosure, handling both positive and vanishing Hankel diagonals
(`r * m - a = 0` or `r * a - b = 0`) whenever the cell upper caps `DU_hi > 0`, `denm_hi > 0`. -/
theorem StandardizedLaw.pos_hankel_cell_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r ml mu asl asu bsl bsu : ℝ}
    (hr : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ r)
    (hm_lo : ml ≤ halfAbsMean P) (hm_hi : halfAbsMean P ≤ mu)
    (ha_lo : asl ≤ posSecondMoment P) (ha_hi : posSecondMoment P ≤ asu)
    (hb_lo : bsl ≤ posThirdMoment P) (hb_hi : posThirdMoment P ≤ bsu) :
    0 < r ∧
      0 ≤ r * asu - bsl ∧
      0 ≤ r * mu - asl ∧
      (0 ≤ bsl → 0 < asu → bsl ^ 2 / asu ≤ posFourthMoment P) ∧
      (∀ DU_hi : ℝ, 0 < DU_hi → r * asu - bsl ≤ DU_hi →
        ml / r + (max 0 (r * ml - asu)) ^ 2 / (r * DU_hi) ≤
          (P : Measure ℝ).real (Ioi 0)) ∧
      (∀ denm_hi corr : ℝ, 0 < denm_hi → r * mu - asl ≤ denm_hi →
        corr ≤ (max 0 (r * asl - bsu)) ^ 2 / denm_hi →
        posFourthMoment P ≤ r * posThirdMoment P - corr ∧
          posFourthMoment P ≤ r * bsu - corr) ∧
      (∀ DU_hi c4u corr5 : ℝ, 0 < DU_hi → r * asu - bsl ≤ DU_hi →
        posFourthMoment P ≤ c4u →
        corr5 ≤ (max 0 (r * bsl - c4u)) ^ 2 / DU_hi →
        posFifthMoment P ≤ r * c4u - corr5) := by
  have hh := hP.pos_hankel_bounds hr
  dsimp only at hh
  rcases hh with ⟨hr_pos, ⟨hmp, ham, hba, hc4b, hc5c4⟩, _hd1, _hd2, _hd3,
    hzero_ab, hzero_ma, hp_quot, hc4_quot, hc5_quot⟩
  set p := (P : Measure ℝ).real (Ioi 0)
  set m := halfAbsMean P
  set a := posSecondMoment P
  set b := posThirdMoment P
  set c4 := posFourthMoment P
  set c5 := posFifthMoment P
  have hDU_nn : 0 ≤ r * asu - bsl := by
    have : r * a ≤ r * asu := mul_le_mul_of_nonneg_left ha_hi hr_pos.le
    linarith only [this, hb_lo, hba]
  have hdenm_nn : 0 ≤ r * mu - asl := by
    have : r * m ≤ r * mu := mul_le_mul_of_nonneg_left hm_hi hr_pos.le
    linarith only [this, ha_lo, ham]
  have hc4_lo : 0 ≤ bsl → 0 < asu → bsl ^ 2 / asu ≤ c4 := by
    intro hbsl0 hasu_pos
    obtain ⟨_, hi4, _⟩ := hP.integrable_pos_fourth_and_fifth_of_le hr
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * (a * |x| - b) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg x) (sq_nonneg _)
    have hexp : (fun x : ℝ => x ^ 2 * (a * |x| - b) ^ 2) =
        fun x : ℝ => a ^ 2 * x ^ 4 + (-2 * a * b) * |x| ^ 3 + b ^ 2 * x ^ 2 := by
      funext x
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have h3x : x ^ 2 * |x| = |x| ^ 3 := by rw [← hsq]; ring
      calc x ^ 2 * (a * |x| - b) ^ 2
          = a ^ 2 * (x ^ 2 * |x| ^ 2) + (-2 * a * b) * (x ^ 2 * |x|) + b ^ 2 * x ^ 2 := by ring
        _ = a ^ 2 * x ^ 4 + (-2 * a * b) * |x| ^ 3 + b ^ 2 * x ^ 2 := by rw [h3x, hsq]; ring
    rw [hexp, integral_lin3_acq hi4 hP.integrable_abs_cube.restrict
      hP.integrable_sq.restrict] at hnn
    change 0 ≤ a ^ 2 * c4 + (-2 * a * b) * b + b ^ 2 * a at hnn
    have ha_pos : 0 < a := hP.pos_and_neg_secondMoment_pos.1
    have hbc : b ^ 2 ≤ a * c4 := by
      have hfac : a ^ 2 * c4 + (-2 * a * b) * b + b ^ 2 * a = a * (a * c4 - b ^ 2) := by ring
      rw [hfac] at hnn
      linarith only [nonneg_of_mul_nonneg_right hnn ha_pos]
    have hc4_nn : 0 ≤ c4 := integral_nonneg fun _ => by positivity
    rw [div_le_iff₀ hasu_pos]
    have hbsl_sq : bsl ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hbsl0 hb_lo 2
    have hac4 : a * c4 ≤ asu * c4 := mul_le_mul_of_nonneg_right ha_hi hc4_nn
    linarith only [hbsl_sq, hbc, hac4]
  refine ⟨hr_pos, hDU_nn, hdenm_nn, hc4_lo, ?_, ?_, ?_⟩
  · intro DU_hi hDU_pos hDU_le
    have hrab_nn : 0 ≤ r * a - b := by linarith only [hba]
    have hrm_ge : r * ml ≤ r * m := mul_le_mul_of_nonneg_left hm_lo hr_pos.le
    have hra_le : r * a ≤ r * asu := mul_le_mul_of_nonneg_left ha_hi hr_pos.le
    rcases eq_or_lt_of_le hrab_nn with hrab0 | hrab_pos
    · have hrma0 : r * m - a = 0 := (hzero_ab hrab0.symm).1
      have hle0 : r * ml - asu ≤ 0 := by linarith only [hrm_ge, ha_hi, hrma0]
      rw [max_eq_left hle0]
      have hmp_div : ml / r ≤ p := by
        rw [div_le_iff₀ hr_pos]; linarith only [hm_lo, hmp, mul_comm p r]
      norm_num; exact hmp_div
    · have hpq := hp_quot hrab_pos
      have hrma_ge : max 0 (r * ml - asu) ≤ r * m - a :=
        max_le (by linarith only [ham]) (by linarith only [hrm_ge, ha_hi])
      have hsq : (max 0 (r * ml - asu)) ^ 2 ≤ (r * m - a) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hrma_ge 2
      have hden_le : r * (r * a - b) ≤ r * DU_hi :=
        mul_le_mul_of_nonneg_left (by linarith only [hra_le, hb_lo, hDU_le]) hr_pos.le
      have hq1 : (max 0 (r * ml - asu)) ^ 2 / (r * DU_hi) ≤
          (max 0 (r * ml - asu)) ^ 2 / (r * (r * a - b)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hr_pos hrab_pos) hden_le
      have hq2 : (max 0 (r * ml - asu)) ^ 2 / (r * (r * a - b)) ≤
          (r * m - a) ^ 2 / (r * (r * a - b)) :=
        div_le_div_of_nonneg_right hsq (mul_pos hr_pos hrab_pos).le
      have hm_div : ml / r ≤ m / r := div_le_div_of_nonneg_right hm_lo hr_pos.le
      linarith only [hpq, hq1, hq2, hm_div]
  · intro denm_hi corr hdenm_pos hdenm_le hcorr
    have hrma_nn : 0 ≤ r * m - a := by linarith only [ham]
    have hra_ge : r * asl ≤ r * a := mul_le_mul_of_nonneg_left ha_lo hr_pos.le
    have hrm_le : r * m ≤ r * mu := mul_le_mul_of_nonneg_left hm_hi hr_pos.le
    have hrb_le : r * b ≤ r * bsu := mul_le_mul_of_nonneg_left hb_hi hr_pos.le
    have hc4_tight : c4 ≤ r * b - corr := by
      rcases eq_or_lt_of_le hrma_nn with hrma0 | hrma_pos
      · have hrab0 : r * a - b = 0 := hzero_ma hrma0.symm
        have hle0 : r * asl - bsu ≤ 0 := by linarith only [hra_ge, hb_hi, hrab0]
        rw [max_eq_left hle0] at hcorr
        norm_num at hcorr
        linarith only [hc4b, hcorr]
      · have hc4q := hc4_quot hrma_pos
        have hrab_ge : max 0 (r * asl - bsu) ≤ r * a - b :=
          max_le (by linarith only [hba]) (by linarith only [hra_ge, hb_hi])
        have hsq : (max 0 (r * asl - bsu)) ^ 2 ≤ (r * a - b) ^ 2 :=
          pow_le_pow_left₀ (le_max_left 0 _) hrab_ge 2
        have hden : r * m - a ≤ denm_hi := by linarith only [hrm_le, ha_lo, hdenm_le]
        have hq1 : (max 0 (r * asl - bsu)) ^ 2 / denm_hi ≤
            (max 0 (r * asl - bsu)) ^ 2 / (r * m - a) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hrma_pos hden
        have hq2 : (max 0 (r * asl - bsu)) ^ 2 / (r * m - a) ≤
            (r * a - b) ^ 2 / (r * m - a) :=
          div_le_div_of_nonneg_right hsq hrma_pos.le
        linarith only [hc4q, hcorr, hq1, hq2]
    exact ⟨hc4_tight, by linarith only [hrb_le, hc4_tight]⟩
  · intro DU_hi c4u corr5 hDU_pos hDU_le hc4_le hcorr5
    have hrab_nn : 0 ≤ r * a - b := by linarith only [hba]
    have hrb_ge : r * bsl ≤ r * b := mul_le_mul_of_nonneg_left hb_lo hr_pos.le
    have hrc4_le : r * c4 ≤ r * c4u := mul_le_mul_of_nonneg_left hc4_le hr_pos.le
    have hra_le : r * a ≤ r * asu := mul_le_mul_of_nonneg_left ha_hi hr_pos.le
    rcases eq_or_lt_of_le hrab_nn with hrab0 | hrab_pos
    · have hrbc4 : r * b - c4 = 0 := (hzero_ab hrab0.symm).2
      have hle0 : r * bsl - c4u ≤ 0 := by linarith only [hrb_ge, hc4_le, hrbc4]
      rw [max_eq_left hle0] at hcorr5
      norm_num at hcorr5
      linarith only [hrc4_le, hc5c4, hcorr5]
    · have hc5q := hc5_quot hrab_pos
      have hrbc_ge : max 0 (r * bsl - c4u) ≤ r * b - c4 :=
        max_le (by linarith only [hc4b]) (by linarith only [hrb_ge, hc4_le])
      have hsq : (max 0 (r * bsl - c4u)) ^ 2 ≤ (r * b - c4) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hrbc_ge 2
      have hden : r * a - b ≤ DU_hi := by linarith only [hra_le, hb_lo, hDU_le]
      have hq1 : (max 0 (r * bsl - c4u)) ^ 2 / DU_hi ≤
          (max 0 (r * bsl - c4u)) ^ 2 / (r * a - b) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hrab_pos hden
      have hq2 : (max 0 (r * bsl - c4u)) ^ 2 / (r * a - b) ≤
          (r * b - c4) ^ 2 / (r * a - b) :=
        div_le_div_of_nonneg_right hsq hrab_pos.le
      linarith only [hrc4_le, hc5q, hq1, hq2, hcorr5]

/-- Negative-side cell Hankel enclosure, obtained from `pos_hankel_cell_bounds` via
`reflectedLaw P` without losing zero atoms. -/
theorem StandardizedLaw.neg_hankel_cell_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r ml mu asl asu bsl bsu : ℝ}
    (hr : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ r)
    (hm_lo : ml ≤ halfAbsMean P) (hm_hi : halfAbsMean P ≤ mu)
    (ha_lo : asl ≤ negSecondMoment P) (ha_hi : negSecondMoment P ≤ asu)
    (hb_lo : bsl ≤ negThirdMoment P) (hb_hi : negThirdMoment P ≤ bsu) :
    0 < r ∧
      0 ≤ r * asu - bsl ∧
      0 ≤ r * mu - asl ∧
      (0 ≤ bsl → 0 < asu → bsl ^ 2 / asu ≤ negFourthMoment P) ∧
      (∀ DU_hi : ℝ, 0 < DU_hi → r * asu - bsl ≤ DU_hi →
        ml / r + (max 0 (r * ml - asu)) ^ 2 / (r * DU_hi) ≤
          (P : Measure ℝ).real (Iio 0)) ∧
      (∀ denm_hi corr : ℝ, 0 < denm_hi → r * mu - asl ≤ denm_hi →
        corr ≤ (max 0 (r * asl - bsu)) ^ 2 / denm_hi →
        negFourthMoment P ≤ r * negThirdMoment P - corr ∧
          negFourthMoment P ≤ r * bsu - corr) ∧
      (∀ DU_hi c4u corr5 : ℝ, 0 < DU_hi → r * asu - bsl ≤ DU_hi →
        negFourthMoment P ≤ c4u →
        corr5 ≤ (max 0 (r * bsl - c4u)) ^ 2 / DU_hi →
        negFifthMoment P ≤ r * c4u - corr5) := by
  have hm_set : MeasurableSet {x : ℝ | 0 < x → x ≤ r} := by
    have heq : {x : ℝ | 0 < x → x ≤ r} = (Ioi (0 : ℝ))ᶜ ∪ Iic r := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_Ioi, mem_Iic, imp_iff_not_or]
    rw [heq]
    exact measurableSet_Ioi.compl.union measurableSet_Iic
  have href_supp : ∀ᵐ x ∂(reflectedLaw P : Measure ℝ), 0 < x → x ≤ r := by
    rw [reflectedLaw_coe, ae_map_iff
      (show AEMeasurable (fun x : ℝ => -x) (P : Measure ℝ) by fun_prop) hm_set]
    filter_upwards [hr] with x hx hnx
    exact hx (neg_pos.mp hnx)
  have hm_lo' : ml ≤ halfAbsMean (reflectedLaw P) := by rwa [hP.halfAbsMean_reflectedLaw]
  have hm_hi' : halfAbsMean (reflectedLaw P) ≤ mu := by rwa [hP.halfAbsMean_reflectedLaw]
  have ha_lo' : asl ≤ posSecondMoment (reflectedLaw P) := by rwa [posSecondMoment_reflectedLaw]
  have ha_hi' : posSecondMoment (reflectedLaw P) ≤ asu := by rwa [posSecondMoment_reflectedLaw]
  have hb_lo' : bsl ≤ posThirdMoment (reflectedLaw P) := by rwa [posThirdMoment_reflectedLaw]
  have hb_hi' : posThirdMoment (reflectedLaw P) ≤ bsu := by rwa [posThirdMoment_reflectedLaw]
  have h := hP.reflected.pos_hankel_cell_bounds href_supp hm_lo' hm_hi' ha_lo' ha_hi' hb_lo' hb_hi'
  rwa [measureReal_Ioi_reflectedLaw, posThirdMoment_reflectedLaw,
    posFourthMoment_reflectedLaw, posFifthMoment_reflectedLaw] at h

/-! ## 2. Asymmetric Negative-Gap Charge and Outer Completed-Square Bounds -/

/-- Finite-family asymmetric negative-gap charge bound using only `-R_- ≤ G.u i` and `r ≤ ρ`,
via the elementary AM-GM bound `4 * ((-u) - y) * (y - ρ) ≤ (R_- - r)^2`. -/
theorem StandardizedLaw.negative_gap_charge_asymmetric {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {R_neg r : ℝ} (hG_lo : ∀ i, -R_neg ≤ G.u i) (hr_rho : r ≤ thirdAbsoluteMoment P) :
    3 * (thirdAbsoluteMoment P * gapJ1 G - gapJ2 G) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * gapJ G +
        (3 / 2) * ((R_neg - r) ^ 2 / 8) * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  set ρ := thirdAbsoluteMoment P
  set C_neg : ℝ := (R_neg - r) ^ 2 / 8
  have hC_nn : 0 ≤ C_neg := div_nonneg (sq_nonneg _) (by norm_num)
  have hgap0 : (P : Measure ℝ) (Ioo (-0) 0) = 0 := by simp
  obtain ⟨_, _, _, hid_Tn⟩ := hP.outer_tail_moment_identities le_rfl le_rfl hgap0
  have hftc_2t : ∀ c x : ℝ, (∫ t in c..x, 2 * t) = x ^ 2 - c ^ 2 := by
    intro c x
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable c x)]
  have hi_2t_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), 2 * u)
      (Iic (-0)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), 2 * u) =
        fun x : ℝ => -x ^ 3 := by funext x; rw [hftc_2t]; ring
    rw [heq]; exact hP.integrable_cube.neg.integrableOn
  obtain ⟨hn_2t_int, hn_2t_eq⟩ := hP.neg_tail_tonelli le_rfl
    (show Continuous (fun u : ℝ => 2 * u) by fun_prop).continuousOn
    (fun u hu => by linarith) hi_2t_neg
  rw [neg_zero] at hn_2t_int hn_2t_eq hid_Tn
  have hn_Tn : (∫ t in Iio (0 : ℝ), zeroBiasDensity P t * (2 * (-t))) =
      (ρ - thirdSignedMoment P) / 2 := by
    rw [hn_2t_eq]; simp_rw [hftc_2t]
    have h0 : centralTNeg P 0 = (ρ - thirdSignedMoment P) / 2 := by
      unfold centralTNeg; rw [negThirdMoment_eq hP]; ring
    exact hid_Tn.trans h0
  have hn_int : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * (C_neg * (2 * (-t))))
      (Iio (0 : ℝ)) volume := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (C_neg * (2 * (-t)))) =
        fun t : ℝ => C_neg * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
    rw [heq]; exact hn_2t_int.const_mul C_neg
  have hneg_tail_eq : (∫ t in Iio (0 : ℝ), zeroBiasDensity P t * (C_neg * (2 * (-t)))) =
      C_neg * (ρ - thirdSignedMoment P) / 2 := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (C_neg * (2 * (-t)))) =
        fun t : ℝ => C_neg * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
    rw [heq, integral_const_mul, hn_Tn]; ring
  have hgap_split : ∀ i : ι,
      G.tau i * (ρ * (∫ t in G.u i..G.v i, (t - G.u i) * t) -
          ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) ≤
        (1 / 8) * ρ ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2) +
          ∫ t in Ioo (G.u i) (G.v i) ∩ Iio 0, zeroBiasDensity P t * (C_neg * (2 * (-t))) := by
    intro i
    set u := G.u i
    set v := G.v i
    have huv : u ≤ v := G.le i
    have huR : -R_neg ≤ u := hG_lo i
    have hcomb : ρ * (∫ t in u..v, (t - u) * t) - (∫ t in u..v, (t - u) * t * |t|) =
        ∫ t in u..v, (t - u) * t * (ρ - |t|) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - u) * t)) volume u v :=
        ((show Continuous (fun t : ℝ => (t - u) * t) by fun_prop).const_mul ρ).intervalIntegrable u v
      have hi2 : IntervalIntegrable (fun t : ℝ => (t - u) * t * |t|) volume u v :=
        (show Continuous (fun t : ℝ => (t - u) * t * |t|) by fun_prop).intervalIntegrable u v
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hcomb]
    have hpos_part : ∀ {c : ℝ}, u ≤ c → c ≤ v → 0 ≤ c →
        (∫ t in c..v, (t - u) * t * (ρ - |t|)) ≤ (1 / 8) * ρ ^ 2 * (v - u) ^ 2 := by
      intro c huc hcv hc0
      have h1 : (∫ t in c..v, (t - u) * t * (ρ - |t|)) ≤
          ∫ t in c..v, (ρ ^ 2 / 4) * (t - u) := by
        refine intervalIntegral.integral_mono_on hcv
          ((show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable c v)
          ((show Continuous (fun t : ℝ => (ρ ^ 2 / 4) * (t - u)) by fun_prop).intervalIntegrable c v) ?_
        intro t ht
        have ht0 : 0 ≤ t := hc0.trans ht.1
        have htu : 0 ≤ t - u := sub_nonneg.mpr (huc.trans ht.1)
        rw [abs_of_nonneg ht0]
        have hsq : t * (ρ - t) ≤ ρ ^ 2 / 4 := by nlinarith [sq_nonneg (t - ρ / 2)]
        calc (t - u) * t * (ρ - t) = (t * (ρ - t)) * (t - u) := by ring
          _ ≤ (ρ ^ 2 / 4) * (t - u) := mul_le_mul_of_nonneg_right hsq htu
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t - u) ^ 2 / 2) (x - u) x := by
        convert (((hasDerivAt_id' x).sub_const u).pow 2).div_const 2 using 1; ring
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((continuous_id.sub continuous_const).intervalIntegrable c v)] at h1
      nlinarith [sq_nonneg (c - u), sq_nonneg ρ]
    have hneg_part : ∀ {d : ℝ}, u ≤ d → d ≤ v → d ≤ 0 →
        G.tau i * (∫ t in u..d, (t - u) * t * (ρ - |t|)) ≤
          ∫ t in Ioo u d, zeroBiasDensity P t * (C_neg * (2 * (-t))) := by
      intro d hud hdv hd0
      have h1 : (∫ t in u..d, (t - u) * t * (ρ - |t|)) ≤
          ∫ t in u..d, C_neg * (2 * (-t)) := by
        refine intervalIntegral.integral_mono_on hud
          ((show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable u d)
          ((show Continuous (fun t : ℝ => C_neg * (2 * (-t))) by fun_prop).intervalIntegrable u d) ?_
        intro t ht
        have ht0 : t ≤ 0 := ht.2.trans hd0
        rw [abs_of_nonpos ht0]
        have hy0 : 0 ≤ -t := by linarith
        have htu : 0 ≤ t - u := sub_nonneg.mpr ht.1
        have hrhs0 : 0 ≤ C_neg * (2 * (-t)) := mul_nonneg hC_nn (by linarith)
        by_cases hyρ : -t ≤ ρ
        · have hle0 : (t - u) * t * (ρ - -t) ≤ 0 := by
            have hid : (t - u) * t * (ρ - -t) = (t - u) * (-t) * ((-t) - ρ) := by ring
            rw [hid]
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htu hy0) (by linarith)
          linarith
        · have hρy : ρ < -t := not_le.mp hyρ
          have htuR : 4 * (t - u) ≤ 4 * (R_neg - (-t)) := by linarith
          have hyr : (-t) - ρ ≤ (-t) - r := by linarith [hr_rho]
          have h1' : 4 * (t - u) * ((-t) - ρ) ≤ 4 * (R_neg - (-t)) * ((-t) - r) :=
            mul_le_mul htuR hyr (by linarith) (by linarith [ht.1, huR])
          have h2' : 4 * (R_neg - (-t)) * ((-t) - r) ≤ (R_neg - r) ^ 2 := by
            have hid2 : (R_neg - r) ^ 2 - 4 * (R_neg - (-t)) * ((-t) - r) =
                (R_neg + r + 2 * t) ^ 2 := by ring
            linarith [sq_nonneg (R_neg + r + 2 * t)]
          have hm := mul_le_mul_of_nonneg_right (h1'.trans h2') hy0
          dsimp [C_neg]
          linarith [show (t - u) * t * (ρ - -t) = (t - u) * ((-t) - ρ) * (-t) by ring]
      have hmul := mul_le_mul_of_nonneg_left h1 (G.tau_nonneg hP i)
      have hrhs : G.tau i * (∫ t in u..d, C_neg * (2 * (-t))) =
          ∫ t in Ioo u d, zeroBiasDensity P t * (C_neg * (2 * (-t))) := by
        rw [intervalIntegral.integral_of_le hud, ← integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        dsimp [FiniteGapFamily.tau]
        rw [zeroBiasDensity_eq_on_gap (G.support_gap i) ⟨ht.1, ht.2.trans hdv⟩]
      exact hmul.trans_eq hrhs
    by_cases hu0 : 0 ≤ u
    · have hp := mul_le_mul_of_nonneg_left (hpos_part le_rfl huv hu0) (G.tau_nonneg hP i)
      have hinter : Ioo u v ∩ Iio 0 = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, ht2⟩ => not_lt.mpr (hu0.trans ht1.1.le) ht2
      rw [hinter, setIntegral_empty]; linarith
    · have hu_neg : u < 0 := not_le.mp hu0
      by_cases hv0 : v ≤ 0
      · have hn := hneg_part huv le_rfl hv0
        have hinter : Ioo u v ∩ Iio 0 = Ioo u v :=
          inter_eq_left.mpr fun _ ht => lt_of_lt_of_le ht.2 hv0
        rw [hinter]
        have hpos_nn : 0 ≤ (1 / 8) * ρ ^ 2 * (G.tau i * (v - u) ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (G.tau_nonneg hP i) (sq_nonneg _))
        linarith
      · have hv_pos : 0 < v := not_le.mp hv0
        have hi_all : ∀ a b : ℝ,
            IntervalIntegrable (fun t : ℝ => (t - u) * t * (ρ - |t|)) volume a b :=
          fun a b =>
            (show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable a b
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi_all u 0) (hi_all 0 v), mul_add]
        have hn := hneg_part hu_neg.le hv_pos.le le_rfl
        have hp := mul_le_mul_of_nonneg_left (hpos_part hu_neg.le hv_pos.le le_rfl)
          (G.tau_nonneg hP i)
        have hinter : Ioo u v ∩ Iio 0 = Ioo u 0 := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hv_pos⟩, h2⟩⟩
        rw [hinter]; linarith
  have hlhs_eq : ρ * gapJ1 G - gapJ2 G =
      ∑ i : ι, G.tau i * (ρ * (∫ t in G.u i..G.v i, (t - G.u i) * t) -
          ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) := by
    unfold gapJ1 gapJ2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgap_split i
  rw [Finset.sum_add_distrib] at hsum_step
  have hpos_sum : (∑ i : ι, (1 / 8) * ρ ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2)) =
      (1 / 8) * ρ ^ 2 * gapJ G := by
    unfold gapJ; rw [← Finset.mul_sum]
  have hdisj_neg : Pairwise fun i j : ι =>
      Disjoint (Ioo (G.u i) (G.v i) ∩ Iio 0) (Ioo (G.u j) (G.v j) ∩ Iio 0) :=
    fun _ _ hij => (G.pairwise_disjoint hij).mono inter_subset_left inter_subset_left
  have hsub_neg : (⋃ i : ι, Ioo (G.u i) (G.v i) ∩ Iio 0) ⊆ Iio 0 :=
    iUnion_subset fun _ => inter_subset_right
  have hneg_sum : (∑ i : ι, ∫ t in Ioo (G.u i) (G.v i) ∩ Iio 0,
      zeroBiasDensity P t * (C_neg * (2 * (-t)))) ≤
      ∫ t in Iio (0 : ℝ), zeroBiasDensity P t * (C_neg * (2 * (-t))) := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← integral_iUnion
      (fun _ => measurableSet_Ioo.inter measurableSet_Iio) hdisj_neg (hn_int.mono_set hsub_neg)]
    refine setIntegral_mono_set hn_int ?_ (Eventually.of_forall hsub_neg)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Iio]
    exact Eventually.of_forall fun t (ht : t < 0) =>
      mul_nonneg (hP.zeroBiasDensity_nonneg t) (mul_nonneg hC_nn (by linarith))
  linarith [hlhs_eq, hsum_step, hpos_sum, hneg_sum, hneg_tail_eq]

/-- Countable asymmetric negative-gap charge bound on `boundedSupportGaps P` under
`∀ᵐ x ∂P, x ∈ [-R_-, R_+]` and `r ≤ thirdAbsoluteMoment P`. -/
theorem StandardizedLaw.countable_negative_gap_charge_asymmetric
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R_neg R_pos r : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (hr_rho : r ≤ thirdAbsoluteMoment P) :
    3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P +
        (3 / 2) * ((R_neg - r) ^ 2 / 8) * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  classical
  let G := boundedSupportGaps P
  have hR_max := ae_abs_le_max_of_ae_mem_Icc hsupp
  have h0 : Tendsto (fun s : Finset (BoundedSupportGap P) => ∑ i ∈ s, G.charge i)
      atTop (𝓝 G.J) := (G.summable_charge hP).hasSum
  have h1 : Tendsto (fun s : Finset (BoundedSupportGap P) => ∑ i ∈ s, G.charge1 i)
      atTop (𝓝 G.J1) :=
    (G.summable_charge1 hP (_root_.BerryEsseen.integrable_fourth_of_ae_abs_le hR_max)).hasSum
  have h2 : Tendsto (fun s : Finset (BoundedSupportGap P) => ∑ i ∈ s, G.charge2 i)
      atTop (𝓝 G.J2) :=
    (G.summable_charge2 hP (integrable_abs_pow_of_ae_abs_le hR_max 5)).hasSum
  have hlim := (((h1.const_mul (thirdAbsoluteMoment P)).sub h2).const_mul 3).sub
    (h0.const_mul ((3 / 8) * thirdAbsoluteMoment P ^ 2))
  have hbound := le_of_tendsto hlim (Eventually.of_forall fun s => by
    have hf := hP.negative_gap_charge_asymmetric (G.toFinite s)
      (fun i => (boundedSupportGap_endpoints_of_ae_mem_Icc hsupp i.val).1) hr_rho
    rw [G.gapJ_toFinite, G.gapJ1_toFinite, G.gapJ2_toFinite] at hf
    exact sub_le_iff_le_add'.mpr hf)
  exact sub_le_iff_le_add'.mp hbound

private theorem split_tsum_central {ι : Type*} (f : ι → ℝ) (hf : Summable f) (i₀ : ι)
    (s : Set {i // i ≠ i₀}) :
    (∑' i, f i) = f i₀ + ((∑' i : s, f i.val.val) + (∑' i : ↥(sᶜ), f i.val.val)) := by
  classical
  have h := (hf.sum_add_tsum_subtype_compl ({i₀} : Finset ι)).symm
  rw [Finset.sum_singleton] at h
  refine h.trans (congrArg (f i₀ + ·) ?_)
  calc
    _ = ∑' i : {i // i ≠ i₀}, f i.val :=
      tsum_congr_subtype f (fun i => by simp only [Finset.mem_singleton])
    _ = _ := ((hf.subtype {i | i ≠ i₀}).tsum_subtype_add_tsum_subtype_compl s).symm

/-- Nonnegativity of `centralGapG A r r`:
`12 * centralGapG A r r = (r^2 + r * A - A^2)^2 + r^2 * A^2 ≥ 0`. -/
theorem centralGapG_at_r_nonneg {A r : ℝ} (_hA : 0 ≤ A) (_hr : 0 ≤ r) :
    0 ≤ centralGapG A r r := by
  have hid := certAtlasA3GAtR A r
  have hfac : (1 / 12 : ℝ) * r ^ 4 + (1 / 6) * r ^ 3 * A -
      (1 / 6) * r * A ^ 3 + (1 / 12) * A ^ 4 =
      ((r ^ 2 + r * A - A ^ 2) ^ 2 + r ^ 2 * A ^ 2) / 12 := by ring
  rw [hid, hfac]
  positivity

/-- **Compulsory defect floor (`dlower`):** for every `StandardizedLaw P`,
`Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - 6 * halfAbsMean P ≤ supportGapDefect P`
(holding unconditionally even before central-gap licensing). -/
theorem StandardizedLaw.supportGapDefect_ge_compulsory {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - 6 * halfAbsMean P ≤
      supportGapDefect P := by
  have hJ := hP.supportGapJ_bounds.2.1
  unfold supportGapDefect GapFamily.defect
  change _ ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P
  linarith

/-- Finite-family positive outer completed-square bound: when `0 ≤ B` and `B ≤ G_pos.u i`,
`ρ * gapJ1 G_pos - gapJ2 G_pos ≤ ((max (ρ - B) 0)^2 / 8) * centralTPos P B`. -/
private theorem pos_outer_completed_square_finite {P : ProbabilityMeasure ℝ}
    {ι_pos : Type*} [Fintype ι_pos] (hP : StandardizedLaw P)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : (P : Measure ℝ) (Ioo (-A) B) = 0)
    (G_pos : FiniteGapFamily P ι_pos) (hG_pos : ∀ i, B ≤ G_pos.u i) :
    thirdAbsoluteMoment P * gapJ1 G_pos - gapJ2 G_pos ≤
      ((max (thirdAbsoluteMoment P - B) 0) ^ 2 / 8) * centralTPos P B := by
  set ρ := thirdAbsoluteMoment P
  set M_pos : ℝ := max (ρ - B) 0
  obtain ⟨_, _, hid_Tp, _⟩ := hP.outer_tail_moment_identities hA hB hgap
  have hftc_2t : ∀ c x : ℝ, (∫ t in c..x, 2 * t) = x ^ 2 - c ^ 2 := by
    intro c x
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable c x)]
  have hi_2t_pos : IntegrableOn (fun x : ℝ => x * ∫ t in B..x, 2 * t) (Ici B) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ t in B..x, 2 * t) =
        fun x : ℝ => x ^ 3 - B ^ 2 * x := by funext x; rw [hftc_2t]; ring
    rw [heq]; exact (hP.integrable_cube.sub (hP.integrable_id.const_mul (B ^ 2))).integrableOn
  obtain ⟨hp_2t_int, hp_2t_eq⟩ := hP.pos_tail_tonelli hB
    (show Continuous (fun t : ℝ => 2 * t) by fun_prop).continuousOn
    (fun t ht => by linarith) hi_2t_pos
  have hp_Tp : (∫ t in Ioi B, zeroBiasDensity P t * (2 * t)) = centralTPos P B := by
    rw [hp_2t_eq]; simp_rw [hftc_2t]; exact hid_Tp
  have hcomb : ρ * gapJ1 G_pos - gapJ2 G_pos =
      ∑ i : ι_pos, G_pos.tau i * ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * (ρ - t) := by
    unfold gapJ1 gapJ2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - G_pos.u i) * t)) volume
        (G_pos.u i) (G_pos.v i) :=
      ((show Continuous (fun t : ℝ => (t - G_pos.u i) * t) by fun_prop).const_mul ρ).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => (t - G_pos.u i) * t * |t|) volume
        (G_pos.u i) (G_pos.v i) :=
      (show Continuous (fun t : ℝ => (t - G_pos.u i) * t * |t|) by fun_prop).intervalIntegrable _ _
    have hmul : ρ * (G_pos.tau i * ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t) -
        G_pos.tau i * (∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * |t|) =
        G_pos.tau i * ((∫ t in G_pos.u i..G_pos.v i, ρ * ((t - G_pos.u i) * t)) -
          ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * |t|) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hmul, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (G_pos.le i)] at ht
    have ht0 : 0 ≤ t := hB.trans ((hG_pos i).trans ht.1)
    simp only [abs_of_nonneg ht0]; ring
  rw [hcomb]
  have hF : ∀ i : ι_pos, (∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * (ρ - t)) ≤
      ∫ t in G_pos.u i..G_pos.v i, (M_pos ^ 2 / 8) * (2 * t) := by
    intro i
    refine intervalIntegral.integral_mono_on (G_pos.le i)
      ((show Continuous (fun t : ℝ => (t - G_pos.u i) * t * (ρ - t)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => (M_pos ^ 2 / 8) * (2 * t)) by fun_prop).intervalIntegrable _ _) ?_
    intro t ht
    have ht0 : 0 ≤ t := hB.trans ((hG_pos i).trans ht.1)
    have htu0 : 0 ≤ t - G_pos.u i := sub_nonneg.mpr ht.1
    have hrhs0 : 0 ≤ (M_pos ^ 2 / 8) * (2 * t) :=
      mul_nonneg (div_nonneg (sq_nonneg M_pos) (by norm_num)) (by linarith)
    by_cases hρt : ρ ≤ t
    · have hle0 : (t - G_pos.u i) * t * (ρ - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htu0 ht0) (by linarith)
      linarith
    · have htρ : t < ρ := not_le.mp hρt
      have htuB : 4 * (t - G_pos.u i) ≤ 4 * (t - B) := by linarith [hG_pos i]
      have h1 : 4 * (t - G_pos.u i) * (ρ - t) ≤ 4 * (t - B) * (ρ - t) :=
        mul_le_mul_of_nonneg_right htuB (by linarith)
      have h2 : 4 * (t - B) * (ρ - t) ≤ M_pos ^ 2 := by
        have hρB : ρ - B ≤ M_pos := le_max_left _ _
        have hρB0 : 0 ≤ ρ - B := by linarith [hG_pos i, ht.1]
        have hsqM : (ρ - B) ^ 2 ≤ M_pos ^ 2 := pow_le_pow_left₀ hρB0 hρB 2
        have hid2 : (ρ - B) ^ 2 - 4 * (t - B) * (ρ - t) = (ρ + B - 2 * t) ^ 2 := by ring
        linarith [sq_nonneg (ρ + B - 2 * t)]
      have hm := mul_le_mul_of_nonneg_right (h1.trans h2) ht0
      linarith [show (t - G_pos.u i) * t * (ρ - t) = (t - G_pos.u i) * (ρ - t) * t by ring]
  have hint_cs : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t)))
      (Ioi B) volume := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
        fun t : ℝ => (M_pos ^ 2 / 8) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
    rw [heq]; exact hp_2t_int.const_mul (M_pos ^ 2 / 8)
  have hsum := G_pos.sum_tau_mul_le_setIntegral hP measurableSet_Ioi
    (fun i _ ht => lt_of_le_of_lt (hG_pos i) ht.1)
    (fun t (ht : B < t) =>
      mul_nonneg (div_nonneg (sq_nonneg M_pos) (by norm_num)) (by linarith)) hint_cs hF
  have hrhs : (∫ t in Ioi B, zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
      (M_pos ^ 2 / 8) * centralTPos P B := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
        fun t : ℝ => (M_pos ^ 2 / 8) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
    rw [heq, integral_const_mul, hp_Tp]
  linarith

/-- Finite-family asymmetric negative outer completed-square bound: when `-R_- ≤ G_neg.u j ≤ G_neg.v j ≤ -A`
(`0 ≤ A`) and `r ≤ ρ`, `ρ * gapJ1 G_neg - gapJ2 G_neg ≤ ((R_- - r)^2 / 8) * centralTNeg P A`. -/
private theorem neg_outer_completed_square_finite {P : ProbabilityMeasure ℝ}
    {ι_neg : Type*} [Fintype ι_neg] (hP : StandardizedLaw P)
    {A B R_neg r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : (P : Measure ℝ) (Ioo (-A) B) = 0)
    (G_neg : FiniteGapFamily P ι_neg) (hG_neg : ∀ j, -R_neg ≤ G_neg.u j ∧ G_neg.v j ≤ -A)
    (hr_rho : r ≤ thirdAbsoluteMoment P) :
    thirdAbsoluteMoment P * gapJ1 G_neg - gapJ2 G_neg ≤
      ((R_neg - r) ^ 2 / 8) * centralTNeg P A := by
  set ρ := thirdAbsoluteMoment P
  obtain ⟨_, _, _, hid_Tn⟩ := hP.outer_tail_moment_identities hA hB hgap
  have hftc_2t : ∀ c x : ℝ, (∫ t in c..x, 2 * t) = x ^ 2 - c ^ 2 := by
    intro c x
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable c x)]
  have hi_2t_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * u)
      (Iic (-A)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * u) =
        fun x : ℝ => -x ^ 3 + A ^ 2 * x := by funext x; rw [hftc_2t]; ring
    rw [heq]; exact (hP.integrable_cube.neg.add (hP.integrable_id.const_mul (A ^ 2))).integrableOn
  obtain ⟨hn_2t_int, hn_2t_eq⟩ := hP.neg_tail_tonelli hA
    (show Continuous (fun u : ℝ => 2 * u) by fun_prop).continuousOn
    (fun u hu => by linarith) hi_2t_neg
  have hn_Tn : (∫ t in Iio (-A), zeroBiasDensity P t * (2 * (-t))) = centralTNeg P A := by
    rw [hn_2t_eq]; simp_rw [hftc_2t]; exact hid_Tn
  have hcomb : ρ * gapJ1 G_neg - gapJ2 G_neg =
      ∑ j : ι_neg, G_neg.tau j *
        ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * (-t) * ((-t) - ρ) := by
    unfold gapJ1 gapJ2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - G_neg.u j) * t)) volume
        (G_neg.u j) (G_neg.v j) :=
      ((show Continuous (fun t : ℝ => (t - G_neg.u j) * t) by fun_prop).const_mul ρ).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => (t - G_neg.u j) * t * |t|) volume
        (G_neg.u j) (G_neg.v j) :=
      (show Continuous (fun t : ℝ => (t - G_neg.u j) * t * |t|) by fun_prop).intervalIntegrable _ _
    have hmul : ρ * (G_neg.tau j * ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t) -
        G_neg.tau j * (∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t * |t|) =
        G_neg.tau j * ((∫ t in G_neg.u j..G_neg.v j, ρ * ((t - G_neg.u j) * t)) -
          ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t * |t|) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hmul, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (G_neg.le j)] at ht
    have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
    simp only [abs_of_nonpos ht_nonpos]; ring
  rw [hcomb]
  have hF : ∀ j : ι_neg, (∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * (-t) * ((-t) - ρ)) ≤
      ∫ t in G_neg.u j..G_neg.v j, ((R_neg - r) ^ 2 / 8) * (2 * (-t)) := by
    intro j
    refine intervalIntegral.integral_mono_on (G_neg.le j)
      ((show Continuous (fun t : ℝ => (t - G_neg.u j) * (-t) * ((-t) - ρ)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => ((R_neg - r) ^ 2 / 8) * (2 * (-t))) by fun_prop).intervalIntegrable _ _) ?_
    intro t ht
    have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
    have hy0 : 0 ≤ -t := by linarith
    have htu0 : 0 ≤ t - G_neg.u j := sub_nonneg.mpr ht.1
    have hrhs0 : 0 ≤ ((R_neg - r) ^ 2 / 8) * (2 * (-t)) :=
      mul_nonneg (div_nonneg (sq_nonneg (R_neg - r)) (by norm_num)) (by linarith)
    by_cases hyρ : -t ≤ ρ
    · have hle0 : (t - G_neg.u j) * (-t) * ((-t) - ρ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htu0 hy0) (by linarith)
      linarith
    · have hρy : ρ < -t := not_le.mp hyρ
      have htuR : 4 * (t - G_neg.u j) ≤ 4 * (R_neg - (-t)) := by linarith [(hG_neg j).1]
      have hyr : (-t) - ρ ≤ (-t) - r := by linarith [hr_rho]
      have h1 : 4 * (t - G_neg.u j) * ((-t) - ρ) ≤ 4 * (R_neg - (-t)) * ((-t) - r) :=
        mul_le_mul htuR hyr (by linarith) (by linarith [ht.1, (hG_neg j).1])
      have h2 : 4 * (R_neg - (-t)) * ((-t) - r) ≤ (R_neg - r) ^ 2 := by
        have hid2 : (R_neg - r) ^ 2 - 4 * (R_neg - (-t)) * ((-t) - r) =
            (R_neg + r + 2 * t) ^ 2 := by ring
        linarith [sq_nonneg (R_neg + r + 2 * t)]
      have hm := mul_le_mul_of_nonneg_right (h1.trans h2) hy0
      linarith [show (t - G_neg.u j) * (-t) * ((-t) - ρ) =
        (t - G_neg.u j) * ((-t) - ρ) * (-t) by ring]
  have hint_cs : IntegrableOn
      (fun t : ℝ => zeroBiasDensity P t * (((R_neg - r) ^ 2 / 8) * (2 * (-t))))
      (Iio (-A)) volume := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (((R_neg - r) ^ 2 / 8) * (2 * (-t)))) =
        fun t : ℝ => ((R_neg - r) ^ 2 / 8) * (zeroBiasDensity P t * (2 * (-t))) := by
      funext t; ring
    rw [heq]; exact hn_2t_int.const_mul ((R_neg - r) ^ 2 / 8)
  have hsum := G_neg.sum_tau_mul_le_setIntegral hP measurableSet_Iio
    (fun j _ ht => lt_of_lt_of_le ht.2 (hG_neg j).2)
    (fun t (ht : t < -A) =>
      mul_nonneg (div_nonneg (sq_nonneg (R_neg - r)) (by norm_num)) (by linarith)) hint_cs hF
  have hrhs : (∫ t in Iio (-A), zeroBiasDensity P t * (((R_neg - r) ^ 2 / 8) * (2 * (-t)))) =
      ((R_neg - r) ^ 2 / 8) * centralTNeg P A := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (((R_neg - r) ^ 2 / 8) * (2 * (-t)))) =
        fun t : ℝ => ((R_neg - r) ^ 2 / 8) * (zeroBiasDensity P t * (2 * (-t))) := by
      funext t; ring
    rw [heq, integral_const_mul, hn_Tn]
  linarith

/-- **Licensed central support gap, signed endpoint bounds (`Al, Bl`), and asymmetric outer
completed-square charge bound:**
whenever `0 < sp ≤ Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - supportGapDefect P`:
1. `(0 : ℝ) ∉ (P : Measure ℝ).support` and there is a unique zero-crossing `g : BoundedSupportGap P`
   with `A = -g.left > 0` and `B = g.right > 0`;
2. `sp / (6 * (1 - pl)) ≤ A ≤ min R_- (asu1 / ml)` and `sp / (6 * pu) ≤ B ≤ min R_+ (asu0 / ml)`;
3. `support P` is disjoint from `Ioo (-(sp / (6 * (1 - pl)))) (sp / (6 * pu))`;
4. `3 * (ρ * supportGapJ1 P - supportGapJ2 P)` is bounded by the central `centralGapG Au · ·`
   2-corner max plus the asymmetric positive/negative outer completed-square charge. -/
theorem StandardizedLaw.central_gap_licensed_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    {R_neg R_pos pl pu ml mu asu0 asu1 bsu0 bsu1 rl ru σ_lo d_eff sp : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (hpl_pos : 0 < pl) (hpu_lt1 : pu < 1)
    (hp_mem : (P : Measure ℝ).real (Ioi 0) ∈ Icc pl pu)
    (hml_pos : 0 < ml) (hm_mem : halfAbsMean P ∈ Icc ml mu)
    (hasu0 : posSecondMoment P ≤ asu0) (hasu1 : negSecondMoment P ≤ asu1)
    (hbsu0 : posThirdMoment P ≤ bsu0) (hbsu1 : negThirdMoment P ≤ bsu1)
    (hrl_nn : 0 ≤ rl) (hρ_mem : thirdAbsoluteMoment P ∈ Icc rl ru)
    (hσ_gt1 : 1 < σ_lo) (hσ_lo : σ_lo ≤ Real.sqrt 10)
    (hD_le : supportGapDefect P ≤ d_eff)
    (hsp_pos : 0 < sp)
    (hsp_le : sp ≤ Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - d_eff) :
    ∃ g : BoundedSupportGap P,
      g.left < 0 ∧ 0 < g.right ∧
      sp / (6 * (1 - pl)) ≤ -g.left ∧ -g.left ≤ min R_neg (asu1 / ml) ∧
      sp / (6 * pu) ≤ g.right ∧ g.right ≤ min R_pos (asu0 / ml) ∧
      (∀ y ∈ (P : Measure ℝ).support,
        y ∉ Ioo (-(sp / (6 * (1 - pl)))) (sp / (6 * pu))) ∧
      (∀ Al Bl Au : ℝ, 0 ≤ Al → Al ≤ -g.left → 0 ≤ Bl → Bl ≤ g.right →
        -g.left ≤ Au →
        3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
          3 * mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) +
            (3 / 8) * ((max (ru - Bl) 0) ^ 2 *
              min (max 0 (bsu0 - ml * Bl ^ 2)) (d_eff / (σ_lo - 1)) +
              (R_neg - rl) ^ 2 *
                min (max 0 (bsu1 - ml * Al ^ 2)) (d_eff / (σ_lo + 1)))) := by
  set ρ := thirdAbsoluteMoment P
  set γ := thirdSignedMoment P
  set m := halfAbsMean P
  set p := (P : Measure ℝ).real (Ioi 0)
  have h1mpl_pos : 0 < 1 - pl := by linarith [hp_mem.1, hp_mem.2, hpu_lt1]
  have hpu_pos : 0 < pu := lt_of_lt_of_le hpl_pos (hp_mem.1.trans hp_mem.2)
  have hnot0 : (0 : ℝ) ∉ (P : Measure ℝ).support := by
    intro hzero
    have hJ_le := (hP.supportGapDefect_ge_of_zero_mem_support hzero).1
    have hD_ge : Real.sqrt 10 * ρ - γ ≤ supportGapDefect P := by
      unfold supportGapDefect GapFamily.defect
      change _ ≤ (3 + Real.sqrt 10) * ρ - γ - 3 * supportGapJ P
      linarith
    linarith
  obtain ⟨g, ⟨hgL, hgR⟩, _⟩ := hP.existsUnique_boundedSupportGap_at_zero hnot0
  set A := -g.left
  set B := g.right
  have hA_pos : 0 < A := neg_pos.mpr hgL
  have hB_pos : 0 < B := hgR
  have hgap_meas : (P : Measure ℝ) (Ioo (-A) B) = 0 := by simpa [A, B] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  obtain ⟨hRp_nn, hRn_nn, hTp_nn, hTn_nn, _, _, _, _, _⟩ :=
    hP.central_gap_moment_bounds hA_pos.le hB_pos.le hgap_ae
  have hend_supp := boundedSupportGap_endpoints_of_ae_mem_Icc hsupp g
  have hA_hi : A ≤ min R_neg (asu1 / ml) := by
    refine le_min (by dsimp [A]; linarith only [hend_supp.1]) ?_
    rw [le_div_iff₀ hml_pos]
    have hmA : m * A ≤ negSecondMoment P := by unfold centralRNeg at hRn_nn; linarith only [hRn_nn]
    have hmlA : A * ml ≤ m * A := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm_mem.1 hA_pos.le
    linarith only [hmlA, hmA, hasu1]
  have hB_hi : B ≤ min R_pos (asu0 / ml) := by
    refine le_min hend_supp.2 ?_
    rw [le_div_iff₀ hml_pos]
    have hmB : m * B ≤ posSecondMoment P := by unfold centralRPos at hRp_nn; linarith only [hRp_nn]
    have hmlB : B * ml ≤ m * B := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm_mem.1 hB_pos.le
    linarith only [hmlB, hmB, hasu0]
  have hrem := (boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hgL hgR
  change 0 ≤ supportGapJ P - m * (A + B) ^ 2 ∧
    supportGapJ P - m * (A + B) ^ 2 ≤
      (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A) at hrem
  have hJ_le_6mAB : supportGapJ P ≤ ρ + 2 * m * A * B := by
    have hTsum : centralTPos P B + centralTNeg P A = ρ - m * (A ^ 2 + B ^ 2) := by
      unfold centralTPos centralTNeg
      linarith only [posThirdMoment_add_negThirdMoment hP]
    have hBp : 0 ≤ 2 * B * centralRPos P B := mul_nonneg (by positivity) hRp_nn
    have hAn : 0 ≤ 2 * A * centralRNeg P A := mul_nonneg (by positivity) hRn_nn
    have hid_ab : m * (A + B) ^ 2 - m * (A ^ 2 + B ^ 2) = 2 * m * A * B := by ring
    linarith only [hrem.2, hBp, hAn, hTsum, hid_ab]
  have h6mAB : sp ≤ 6 * m * A * B := by
    have hdef : supportGapDefect P = (3 + Real.sqrt 10) * ρ - γ - 3 * supportGapJ P := rfl
    linarith only [hdef, hD_le, hsp_le, hJ_le_6mAB]
  obtain ⟨hp_pos, _, _, hp_lt1, hm_sq, _⟩ := hP.halfAbsMean_sq_le_pos_mul_one_sub
  obtain ⟨hB_sqrt, hA_sqrt_imp, _⟩ :=
    hP.central_gap_endpoint_bounds hA_pos.le hB_pos.le hgap_meas
  have hA_sqrt := hA_sqrt_imp (Or.inr hB_pos)
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hmB_le : m * B ≤ 1 - p := by
    have hB2 : B ^ 2 ≤ (1 - p) / p := by
      have h1 := pow_le_pow_left₀ hB_pos.le hB_sqrt 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith only [hp_lt1]) hp_pos.le)] at h1
    have hprod : p * (m * B) ^ 2 ≤ p * (1 - p) ^ 2 := by
      have hpB2 : p * B ^ 2 ≤ 1 - p := by
        have htmp := (le_div_iff₀ hp_pos).mp hB2
        change B ^ 2 * p ≤ 1 - p at htmp
        linarith only [htmp, mul_comm p (B ^ 2)]
      calc p * (m * B) ^ 2 = m ^ 2 * (p * B ^ 2) := by ring
        _ ≤ (p * (1 - p)) * (1 - p) :=
          mul_le_mul hm_sq hpB2 (mul_nonneg hp_pos.le (sq_nonneg B))
            (mul_nonneg hp_pos.le (by linarith only [hp_lt1]))
        _ = p * (1 - p) ^ 2 := by ring
    have hsq : (m * B) ^ 2 ≤ (1 - p) ^ 2 := le_of_mul_le_mul_left hprod hp_pos
    have hmB_pos : 0 < m * B := mul_pos hm_pos hB_pos
    nlinarith only [hsq, hmB_pos, hp_lt1]
  have hmA_le : m * A ≤ p := by
    have h1mp_pos : 0 < 1 - p := by linarith only [hp_lt1]
    have hA2 : A ^ 2 ≤ p / (1 - p) := by
      have h1 := pow_le_pow_left₀ hA_pos.le hA_sqrt 2
      rwa [Real.sq_sqrt (div_nonneg hp_pos.le h1mp_pos.le)] at h1
    have hprod : (1 - p) * (m * A) ^ 2 ≤ (1 - p) * p ^ 2 := by
      have hqA2 : (1 - p) * A ^ 2 ≤ p := by
        have htmp := (le_div_iff₀ h1mp_pos).mp hA2
        change A ^ 2 * (1 - p) ≤ p at htmp
        linarith only [htmp, mul_comm (1 - p) (A ^ 2)]
      calc (1 - p) * (m * A) ^ 2 = m ^ 2 * ((1 - p) * A ^ 2) := by ring
        _ ≤ (p * (1 - p)) * p :=
          mul_le_mul hm_sq hqA2 (mul_nonneg h1mp_pos.le (sq_nonneg A))
            (mul_nonneg hp_pos.le h1mp_pos.le)
        _ = (1 - p) * p ^ 2 := by ring
    have hsq : (m * A) ^ 2 ≤ p ^ 2 := le_of_mul_le_mul_left hprod h1mp_pos
    have hmA_pos : 0 < m * A := mul_pos hm_pos hA_pos
    nlinarith only [hsq, hmA_pos, hp_pos]
  have hA_lo : sp / (6 * (1 - pl)) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : m * B ≤ 1 - pl := hmB_le.trans (by linarith only [hp_mem.1])
    have h3 : (6 * A) * (m * B) ≤ (6 * A) * (1 - pl) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h6mAB, h3, show 6 * m * A * B = (6 * A) * (m * B) by ring,
      show (6 * A) * (1 - pl) = A * (6 * (1 - pl)) by ring]
  have hB_lo : sp / (6 * pu) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : m * A ≤ pu := hmA_le.trans hp_mem.2
    have h3 : (6 * B) * (m * A) ≤ (6 * B) * pu :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h6mAB, h3, show 6 * m * A * B = (6 * B) * (m * A) by ring,
      show (6 * B) * pu = B * (6 * pu) by ring]
  have hdisj_supp : ∀ y ∈ (P : Measure ℝ).support,
      y ∉ Ioo (-(sp / (6 * (1 - pl)))) (sp / (6 * pu)) := by
    intro y hy hmem
    have hsub : y ∈ Ioo g.left g.right := ⟨by dsimp [A] at hA_lo; linarith only [hA_lo, hmem.1],
      lt_of_lt_of_le hmem.2 hB_lo⟩
    exact g.not_mem_support hsub hy
  refine ⟨g, hgL, hgR, hA_lo, hA_hi, hB_lo, hB_hi, hdisj_supp, ?_⟩
  intro Al Bl Au hAl0 hAl_le hBl0 hBl_le hAu_ge
  classical
  have hAu0 : 0 ≤ Au := hA_pos.le.trans hAu_ge
  let G := boundedSupportGaps P
  let F := G.restrict {i | i ≠ g}
  let s : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
  have hR_max := ae_abs_le_max_of_ae_mem_Icc hsupp
  have h4 := _root_.BerryEsseen.integrable_fourth_of_ae_abs_le hR_max
  have h5 := integrable_abs_pow_of_ae_abs_le hR_max 5
  have hsplit1 : G.J1 = G.charge1 g + ((F.restrict s).J1 + (F.restrict sᶜ).J1) :=
    split_tsum_central _ (G.summable_charge1 hP h4) g s
  have hsplit2 : G.J2 = G.charge2 g + ((F.restrict s).J2 + (F.restrict sᶜ).J2) :=
    split_tsum_central _ (G.summable_charge2 hP h5) g s
  have hcent_eq : ρ * G.charge1 g - G.charge2 g = m * centralGapG A B ρ := by
    simpa [G, GapFamily.charge1, GapFamily.charge2, GapFamily.tau, boundedSupportGaps, A, B, m] using
      (central_gap_J1_J2_eq hA_pos.le hB_pos.le hgap_meas ρ).2.2
  have hρ_nn : 0 ≤ ρ := hrl_nn.trans hρ_mem.1
  have hG_at_r : centralGapG A B ρ ≤ centralGapG Au ρ ρ :=
    centralGapG_le_at_r hA_pos.le hAu_ge hB_pos.le hρ_nn
  have hG_conv : centralGapG Au ρ ρ ≤ max (centralGapG Au rl rl) (centralGapG Au ru ru) := by
    by_cases hrl_ru : rl = ru
    · have hρ_eq : ρ = rl := le_antisymm (hρ_mem.2.trans_eq hrl_ru.symm) hρ_mem.1
      rw [hρ_eq]; exact le_max_left _ _
    · have hlt : rl < ru := lt_of_le_of_ne (hρ_mem.1.trans hρ_mem.2) hrl_ru
      set θ : ℝ := (ρ - rl) / (ru - rl)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hρ_mem.1) (sub_pos.mpr hlt).le
      have h1mθ0 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hρ_mem.2 rl)
        linarith
      have hcomb_ρ : (1 - θ) * rl + θ * ru = ρ := by
        dsimp [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hc := (convexOn_centralGapG_at_r hAu0).2 hrl_nn (hrl_nn.trans hlt.le) h1mθ0 hθ0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb_ρ] at hc
      have hmx1 := le_max_left (centralGapG Au rl rl) (centralGapG Au ru ru)
      have hmx2 := le_max_right (centralGapG Au rl rl) (centralGapG Au ru ru)
      nlinarith only [hc, hmx1, hmx2, hθ0, h1mθ0]
  have hG_max_nn : 0 ≤ max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
    (centralGapG_at_r_nonneg hAu0 hrl_nn).trans (le_max_left _ _)
  have hcent_bound : 3 * (ρ * G.charge1 g - G.charge2 g) ≤
      3 * mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) := by
    rw [hcent_eq]
    have h1 : m * centralGapG A B ρ ≤ m * max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
      mul_le_mul_of_nonneg_left (hG_at_r.trans hG_conv) hm_pos.le
    have h2 : m * max (centralGapG Au rl rl) (centralGapG Au ru ru) ≤
        mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
      mul_le_mul_of_nonneg_right hm_mem.2 hG_max_nn
    linarith
  -- Pass `pos_outer_completed_square_finite` and `neg_outer_completed_square_finite` to limits:
  let G_pos := F.restrict s
  let G_neg := F.restrict sᶜ
  have hp_out : ρ * G_pos.J1 - G_pos.J2 ≤ ((max (ρ - B) 0) ^ 2 / 8) * centralTPos P B := by
    have hp1 : Tendsto (fun u : Finset s => ∑ i ∈ u, G_pos.charge1 i) atTop (𝓝 G_pos.J1) :=
      (G_pos.summable_charge1 hP h4).hasSum
    have hp2 : Tendsto (fun u : Finset s => ∑ i ∈ u, G_pos.charge2 i) atTop (𝓝 G_pos.J2) :=
      (G_pos.summable_charge2 hP h5).hasSum
    refine le_of_tendsto ((hp1.const_mul ρ).sub hp2) (Eventually.of_forall fun u => ?_)
    have hf := pos_outer_completed_square_finite hP hA_pos.le hB_pos.le hgap_meas
      (G_pos.toFinite u) (fun i => i.val.property)
    rwa [G_pos.gapJ1_toFinite, G_pos.gapJ2_toFinite] at hf
  have hn_out : ρ * G_neg.J1 - G_neg.J2 ≤ ((R_neg - rl) ^ 2 / 8) * centralTNeg P A := by
    have hn1 : Tendsto (fun u : Finset ↥(sᶜ) => ∑ j ∈ u, G_neg.charge1 j) atTop (𝓝 G_neg.J1) :=
      (G_neg.summable_charge1 hP h4).hasSum
    have hn2 : Tendsto (fun u : Finset ↥(sᶜ) => ∑ j ∈ u, G_neg.charge2 j) atTop (𝓝 G_neg.J2) :=
      (G_neg.summable_charge2 hP h5).hasSum
    refine le_of_tendsto ((hn1.const_mul ρ).sub hn2) (Eventually.of_forall fun u => ?_)
    have hf := neg_outer_completed_square_finite hP hA_pos.le hB_pos.le hgap_meas
      (G_neg.toFinite u) (fun j => by
        refine ⟨(boundedSupportGap_endpoints_of_ae_mem_Icc hsupp j.val.val.val).1, ?_⟩
        change G.v j.val.val.val ≤ -A
        rcases G.other_gap_side (fun k => k.left_lt_right) j.val.val.property with hh | hh
        · exact hh.trans_eq (neg_neg g.left).symm
        · exact False.elim (j.val.property hh)) hρ_mem.1
    rwa [G_neg.gapJ1_toFinite, G_neg.gapJ2_toFinite] at hf
  -- Bound `(max (ρ - B) 0)^2 ≤ (max (ru - Bl) 0)^2`, `centralTPos P B`, and `centralTNeg P A`:
  have hkp_le : (max (ρ - B) 0) ^ 2 ≤ (max (ru - Bl) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub hρ_mem.2 hBl_le) le_rfl) 2
  have hdec := hP.central_gap_defect_decomposition A B (supportGapJ P - m * (A + B) ^ 2)
  dsimp only at hdec
  have hdec_eq : supportGapDefect P =
      m * (Real.sqrt (Real.sqrt 10 + 1) * A - Real.sqrt (Real.sqrt 10 - 1) * B) ^ 2 +
        (Real.sqrt 10 - 1) * centralTPos P B + (Real.sqrt 10 + 1) * centralTNeg P A +
        3 * (centralTPos P B + centralTNeg P A - (supportGapJ P - m * (A + B) ^ 2)) := by
    have hdef : supportGapDefect P = (3 + Real.sqrt 10) * ρ - γ - 3 * supportGapJ P := rfl
    change (3 + Real.sqrt 10) * ρ - γ -
        3 * (m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2)) =
      m * (Real.sqrt (Real.sqrt 10 + 1) * A - Real.sqrt (Real.sqrt 10 - 1) * B) ^ 2 +
        (Real.sqrt 10 - 1) * centralTPos P B + (Real.sqrt 10 + 1) * centralTNeg P A +
        3 * (centralTPos P B + centralTNeg P A - (supportGapJ P - m * (A + B) ^ 2)) at hdec
    linarith only [hdef, hdec,
      show (3 : ℝ) * (m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2)) =
        3 * supportGapJ P by ring]
  have houter_excess_nn : 0 ≤ centralTPos P B + centralTNeg P A -
      (supportGapJ P - m * (A + B) ^ 2) := by
    have hBp : 0 ≤ 2 * B * centralRPos P B := mul_nonneg (by positivity) hRp_nn
    have hAn : 0 ≤ 2 * A * centralRNeg P A := mul_nonneg (by positivity) hRn_nn
    linarith only [hrem.2, hBp, hAn]
  have hquad_nn : 0 ≤ m *
      (Real.sqrt (Real.sqrt 10 + 1) * A - Real.sqrt (Real.sqrt 10 - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hTp_cap : centralTPos P B ≤ min (max 0 (bsu0 - ml * Bl ^ 2)) (d_eff / (σ_lo - 1)) := by
    refine le_min ?_ ?_
    · refine (le_max_right 0 (bsu0 - ml * Bl ^ 2)).trans' ?_
      unfold centralTPos
      have hmBl : ml * Bl ^ 2 ≤ m * B ^ 2 :=
        mul_le_mul hm_mem.1 (pow_le_pow_left₀ hBl0 hBl_le 2) (sq_nonneg Bl) hm_pos.le
      linarith [hbsu0]
    · rw [le_div_iff₀ (by linarith)]
      have h1 : (σ_lo - 1) * centralTPos P B ≤ (Real.sqrt 10 - 1) * centralTPos P B :=
        mul_le_mul_of_nonneg_right (by linarith) hTp_nn
      have h2 : 0 ≤ (Real.sqrt 10 + 1) * centralTNeg P A :=
        mul_nonneg (by linarith) hTn_nn
      linarith [hdec_eq, hD_le, houter_excess_nn, hquad_nn]
  have hTn_cap : centralTNeg P A ≤ min (max 0 (bsu1 - ml * Al ^ 2)) (d_eff / (σ_lo + 1)) := by
    refine le_min ?_ ?_
    · refine (le_max_right 0 (bsu1 - ml * Al ^ 2)).trans' ?_
      unfold centralTNeg
      have hmAl : ml * Al ^ 2 ≤ m * A ^ 2 :=
        mul_le_mul hm_mem.1 (pow_le_pow_left₀ hAl0 hAl_le 2) (sq_nonneg Al) hm_pos.le
      linarith [hbsu1]
    · rw [le_div_iff₀ (by linarith)]
      have h1 : (σ_lo + 1) * centralTNeg P A ≤ (Real.sqrt 10 + 1) * centralTNeg P A :=
        mul_le_mul_of_nonneg_right (by linarith) hTn_nn
      have h2 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P B :=
        mul_nonneg (by linarith) hTp_nn
      linarith [hdec_eq, hD_le, houter_excess_nn, hquad_nn]
  have hp_mul : (max (ρ - B) 0) ^ 2 * centralTPos P B ≤
      (max (ru - Bl) 0) ^ 2 * min (max 0 (bsu0 - ml * Bl ^ 2)) (d_eff / (σ_lo - 1)) :=
    mul_le_mul hkp_le hTp_cap hTp_nn (sq_nonneg _)
  have hn_mul : (R_neg - rl) ^ 2 * centralTNeg P A ≤
      (R_neg - rl) ^ 2 * min (max 0 (bsu1 - ml * Al ^ 2)) (d_eff / (σ_lo + 1)) :=
    mul_le_mul_of_nonneg_left hTn_cap (sq_nonneg _)
  change 3 * (ρ * G.J1 - G.J2) ≤ _
  rw [hsplit1, hsplit2]
  change 3 * (ρ * (G.charge1 g + (G_pos.J1 + G_neg.J1)) -
    (G.charge2 g + (G_pos.J2 + G_neg.J2))) ≤ _
  linarith [hcent_bound, hp_out, hn_out, hp_mul, hn_mul]

/-! ## 3. Paired-Rectangle Fourier Remainder Bound at `n = 5` from Cell Moments -/

/-- Paired-rectangle `n = 5` bound on `|fourierRemainderE P 5 H|` taking cell Hankel caps
`fourthMoment P ≤ Mc` (`Mc < 3`, `Mc ≤ 7 / 2`) and `fifthAbsoluteMoment P ≤ etac`, together with
`Real.sqrt 5 * fourierHighIntegral P 5 ≤ I_high_sq5`. -/
theorem StandardizedLaw.abs_fourierRemainderE_five_le_paired_of_moments
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R_pos Mc etac gl g I_high_sq5 c_pi sq5_lo sq5_hi : ℝ}
    {lg2_nm1 lg4_nm1 lg6_n lg4_n lg3_nm1 lg5_min : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R_pos)
    (hM4 : fourthMoment P ≤ Mc) (hMc3 : Mc < 3)
    (hM5 : fifthAbsoluteMoment P ≤ etac)
    (hgl0 : 0 ≤ gl) (hgl_le : gl ≤ |thirdSignedMoment P|)
    (hg_hi : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R_pos) (hg_37 : g ≤ 37 / 20)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ I_high_sq5)
    (hc_pi : 2 / Real.pi ≤ c_pi)
    (hsq5_pos : 0 < sq5_lo) (hsq5_lo : sq5_lo ≤ Real.sqrt (5 : ℝ))
    (hsq5_hi : Real.sqrt (5 : ℝ) ≤ sq5_hi)
    (hlg2 : lowGaussianMoment 2 (((5 : ℝ) - 1) / 2) ≤ lg2_nm1)
    (hlg4_1 : lowGaussianMoment 4 (((5 : ℝ) - 1) / 2) ≤ lg4_nm1)
    (hlg6 : lowGaussianMoment 6 ((5 : ℝ) / 2) ≤ lg6_n)
    (hlg4 : lowGaussianMoment 4 ((5 : ℝ) / 2) ≤ lg4_n)
    (hlg3 : lowGaussianMoment 3 (((5 : ℝ) - 1) / 2) ≤ lg3_nm1)
    (hlg5 : lowGaussianMoment 5 (((5 : ℝ) - 2) * (45 - 7 / 2) / 96) ≤ lg5_min)
    (H : ℝ) :
    let A_low := (2 - gl ^ 2) / 24
    let Z_low := pairedRectZ R_pos Mc etac g
    let M6 := pairedRectM6 R_pos Mc etac gl g
    let E_low := pairedLowE M6 g
    let B_low := pairedLowB A_low Z_low M6 g
    let L0_hi := sq5_hi * (5 * Z_low * lg2_nm1 +
      (10 / 3) * A_low * g * lg4_nm1 +
      (125 / 1296) * g ^ 3 * lg6_n)
    let LH_hi := sq5_hi * (5 * A_low * lg2_nm1 +
      (25 / 72) * g ^ 2 * lg4_n)
    let L2_hi := 5 * (5 * E_low * lg3_nm1 + 10 * B_low ^ 2 * lg5_min)
    |fourierRemainderE P 5 H| ≤
      c_pi * (L0_hi + I_high_sq5 + L2_hi / sq5_lo) + (c_pi * LH_hi) * |H| := by
  dsimp only
  set A_low := (2 - gl ^ 2) / 24
  set Z_low := pairedRectZ R_pos Mc etac g
  set M6 := pairedRectM6 R_pos Mc etac gl g
  set E_low := pairedLowE M6 g
  set B_low := pairedLowB A_low Z_low M6 g
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg_hi
  obtain ⟨_, ha, hz, hm6, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM4 hMc3 hM5 hgl0 hgl_le hg_hi hg2 hR2g
  have ha' : |fourierCoeffA P| ≤ A_low := by simpa only [pairedRectAStar, A_low] using ha
  have hA0 : 0 ≤ A_low := (abs_nonneg _).trans ha'
  have hZ0 : 0 ≤ Z_low := (abs_nonneg _).trans hz
  have hM6_0 : 0 ≤ M6 := (sixthMoment_nonneg P).trans hm6
  have hlow := hP.fourierLowIntegral_le_finite_triple_of_ae_abs_le hsupp (by decide : 2 ≤ 5) H
    ha' hz hM4 hm6 hg_hi hg_37
  have hrem := hP.abs_fourierRemainderE_le_of_low_high (by decide : 0 < 5) H hlow hhigh
  have hlg2_0 : 0 ≤ lowGaussianMoment 2 (((5 : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg4_1_0 : 0 ≤ lowGaussianMoment 4 (((5 : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg6_0 : 0 ≤ lowGaussianMoment 6 ((5 : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg4_0 : 0 ≤ lowGaussianMoment 4 ((5 : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg3_0 : 0 ≤ lowGaussianMoment 3 (((5 : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg5_0 : 0 ≤ lowGaussianMoment 5 (((5 : ℝ) - 2) * (45 - Mc) / 96) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg5_step : lowGaussianMoment 5 (((5 : ℝ) - 2) * (45 - Mc) / 96) ≤ lg5_min :=
    (lowGaussianMoment_anti 5 (by linarith [hMc3])).trans hlg5
  have hE0 : 0 ≤ E_low := by unfold E_low pairedLowE; positivity
  have hB2_0 : 0 ≤ B_low ^ 2 := sq_nonneg _
  have hL0_le : finiteLowL0 5 Z_low A_low g ≤
      sq5_hi * (5 * Z_low * lg2_nm1 + (10 / 3) * A_low * g * lg4_nm1 +
        (125 / 1296) * g ^ 3 * lg6_n) := by
    unfold finiteLowL0; push_cast
    have heq : (5 : ℝ) * ((5 : ℝ) - 1) * A_low * g / 6 = (10 / 3) * A_low * g ∧
        (5 : ℝ) ^ 3 * g ^ 3 / 1296 = (125 / 1296) * g ^ 3 := by constructor <;> ring
    rw [heq.1, heq.2]
    refine mul_le_mul hsq5_hi ?_ (by positivity) ((Real.sqrt_nonneg _).trans hsq5_hi)
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hlg2 (by positivity))
        (mul_le_mul_of_nonneg_left hlg4_1 (by positivity)))
      (mul_le_mul_of_nonneg_left hlg6 (by positivity))
  have hLH_le : finiteLowLH 5 A_low g ≤
      sq5_hi * (5 * A_low * lg2_nm1 + (25 / 72) * g ^ 2 * lg4_n) := by
    unfold finiteLowLH; push_cast
    have heq : (5 : ℝ) ^ 2 * g ^ 2 / 72 = (25 / 72) * g ^ 2 := by ring
    rw [heq]
    refine mul_le_mul hsq5_hi ?_ (by positivity) ((Real.sqrt_nonneg _).trans hsq5_hi)
    exact add_le_add (mul_le_mul_of_nonneg_left hlg2 (by positivity))
      (mul_le_mul_of_nonneg_left hlg4 (by positivity))
  have hL2_le : finiteLowL2 5 A_low Z_low Mc M6 g ≤
      5 * (5 * E_low * lg3_nm1 + 10 * B_low ^ 2 * lg5_min) := by
    unfold finiteLowL2; push_cast
    have heq : (5 : ℝ) * ((5 : ℝ) - 1) * B_low ^ 2 / 2 = 10 * B_low ^ 2 := by ring
    change (5 : ℝ) * (5 * E_low * lowGaussianMoment 3 (((5 : ℝ) - 1) / 2) +
      ((5 : ℝ) * ((5 : ℝ) - 1) * B_low ^ 2 / 2) *
        lowGaussianMoment 5 (((5 : ℝ) - 2) * (45 - Mc) / 96)) ≤ _
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left hlg3 (by positivity))
      (mul_le_mul_of_nonneg_left hlg5_step (by positivity))
  have hL2_div : finiteLowL2 5 A_low Z_low Mc M6 g / Real.sqrt (5 : ℝ) ≤
      (5 * (5 * E_low * lg3_nm1 + 10 * B_low ^ 2 * lg5_min)) / sq5_lo := by
    have hL2_nn : 0 ≤ finiteLowL2 5 A_low Z_low Mc M6 g := by
      unfold finiteLowL2; push_cast; positivity
    exact (div_le_div_of_nonneg_left hL2_nn hsq5_pos hsq5_lo).trans
      (div_le_div_of_nonneg_right hL2_le hsq5_pos.le)
  have hpi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hc_pi_pos : 0 < c_pi := hpi_pos.trans_le hc_pi
  have hI_nn : 0 ≤ I_high_sq5 :=
    (mul_nonneg (Real.sqrt_nonneg _) (fourierHighIntegral_nonneg P 5)).trans hhigh
  have hL0_nn : 0 ≤ finiteLowL0 5 Z_low A_low g :=
    finiteLowL0_nonneg (by decide) hZ0 hA0 hg0
  have hLH_nn : 0 ≤ finiteLowLH 5 A_low g :=
    finiteLowLH_nonneg 5 hA0 g
  have hL2_nn : 0 ≤ finiteLowL2 5 A_low Z_low Mc M6 g / Real.sqrt (5 : ℝ) := by
    unfold finiteLowL2; push_cast; positivity
  have hrem5 : |fourierRemainderE P 5 H| ≤
      (2 / Real.pi) * (finiteLowL0 5 Z_low A_low g + I_high_sq5 +
        finiteLowL2 5 A_low Z_low Mc M6 g / Real.sqrt (5 : ℝ) +
        finiteLowLH 5 A_low g * |H|) := by
    simpa only [Nat.cast_ofNat] using hrem
  have hstep_cpi : |fourierRemainderE P 5 H| ≤
      c_pi * (finiteLowL0 5 Z_low A_low g + I_high_sq5 +
        finiteLowL2 5 A_low Z_low Mc M6 g / Real.sqrt (5 : ℝ) +
        finiteLowLH 5 A_low g * |H|) :=
    hrem5.trans (mul_le_mul_of_nonneg_right hc_pi (by positivity))
  have hmH := mul_le_mul_of_nonneg_right hLH_le (abs_nonneg H)
  have hsum_in : finiteLowL0 5 Z_low A_low g + I_high_sq5 +
      finiteLowL2 5 A_low Z_low Mc M6 g / Real.sqrt (5 : ℝ) +
      finiteLowLH 5 A_low g * |H| ≤
      ((sq5_hi * (5 * Z_low * lg2_nm1 + (10 / 3) * A_low * g * lg4_nm1 +
          (125 / 1296) * g ^ 3 * lg6_n)) +
        I_high_sq5 +
        (5 * (5 * E_low * lg3_nm1 + 10 * B_low ^ 2 * lg5_min)) / sq5_lo) +
        (sq5_hi * (5 * A_low * lg2_nm1 + (25 / 72) * g ^ 2 * lg4_n)) * |H| := by
    linarith only [hL0_le, hL2_div, hmH]
  have hmul_cpi := mul_le_mul_of_nonneg_left hsum_in hc_pi_pos.le
  linarith only [hstep_cpi, hmul_cpi]

/-! ## 4. Constant-Term Enclosures (`A_const` and 16-Corner Shared Gap Price `Astar`) -/

/-- Corner polynomial `val_A(r, b, g, s; gam_pot, loss_val)` in `shared_gap_price`. -/
def sharedGapValA (gam_pot loss_val r b g s : ℝ) : ℝ :=
  b * ((s + 3) * r / 2 + g) + (s + 5) * r ^ 3 / 8 - r ^ 2 * g / 8 +
    (3 / 2) * gam_pot * (r - g) - r / 2 - loss_val

/-- Direct constant-term bound (`A_const`):
`3 * β * J / 2 + 3 * ρ * J_1 - 3 * J_2 - kqMoment P ≤ bj_hi + charge_hi + ru^3 / 4 - rl / 2 - dist^2 / 4`. -/
theorem StandardizedLaw.constantTerm_le_Aconst {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {rl ru dist bj_hi charge_hi : ℝ}
    (hrl0 : 0 ≤ rl) (hρ_mem : thirdAbsoluteMoment P ∈ Icc rl ru)
    (hdist0 : 0 ≤ dist)
    (hdist : dist ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hbj : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ bj_hi)
    (hcharge : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ charge_hi) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      bj_hi + charge_hi + ru ^ 3 / 4 - rl / 2 - dist ^ 2 / 4 := by
  have hloss3 := hP.cubic_moment_gap_le_loss3 h5
  unfold cubicLoss3 at hloss3
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hm_half : 2 * halfAbsMean P ≤ 1 := hP.two_mul_halfAbsMean_le_one
  have hloss_ge : dist ^ 2 / 4 ≤
      (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 /
        (8 * halfAbsMean P) := by
    have hsq : dist ^ 2 ≤
        (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 := by
      have h1 := pow_le_pow_left₀ hdist0 hdist 2
      rwa [sq_abs] at h1
    have hden : 8 * halfAbsMean P ≤ 4 := by linarith
    exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
  have hρ3 : thirdAbsoluteMoment P ^ 3 ≤ ru ^ 3 :=
    pow_le_pow_left₀ (hrl0.trans hρ_mem.1) hρ_mem.2 3
  unfold kqMoment kqFromMoments
  linarith [hρ_mem.1]

/-- 16-corner shared gap-price constant bound (`Astar - (bl / 2 + rl^2 / 8) * supportGapDefect P`):
uses affine linearity of `sharedGapValA` in `(b, g, s)` and exact cubic convexity in `r ∈ [rl, ru]`
whenever `0 ≤ rl`, `0 ≤ σ_lo`, and `gu ≤ 3 * (σ_lo + 5) * rl`. -/
theorem StandardizedLaw.constantTerm_le_Astar_sub_price {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    {R_neg R_pos rl ru bl bu gl gu σ_lo σ_hi dist Astar : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (hrl0 : 0 ≤ rl) (hρ_mem : thirdAbsoluteMoment P ∈ Icc rl ru)
    (hβ_mem : signedSecondMoment P ∈ Icc bl bu)
    (hγ_mem : thirdSignedMoment P ∈ Icc gl gu)
    (hσ_lo0 : 0 ≤ σ_lo) (hσ_mem : Real.sqrt 10 ∈ Icc σ_lo σ_hi)
    (hconv_cond : gu ≤ 3 * (σ_lo + 5) * rl)
    (hdist0 : 0 ≤ dist)
    (hdist : dist ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hcorners : ∀ r_v ∈ ({rl, ru} : Set ℝ), ∀ b_v ∈ ({bl, bu} : Set ℝ),
      ∀ g_v ∈ ({gl, gu} : Set ℝ), ∀ s_v ∈ ({σ_lo, σ_hi} : Set ℝ),
        sharedGapValA ((R_neg - rl) ^ 2 / 8) (dist ^ 2 / 4) r_v b_v g_v s_v ≤ Astar) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      Astar - (bl / 2 + rl ^ 2 / 8) * supportGapDefect P := by
  set ρ := thirdAbsoluteMoment P
  set β := signedSecondMoment P
  set γ := thirdSignedMoment P
  set σ := Real.sqrt 10
  set gam_pot : ℝ := (R_neg - rl) ^ 2 / 8
  set loss_val : ℝ := dist ^ 2 / 4
  have h5 := integrable_abs_pow_of_ae_abs_le (ae_abs_le_max_of_ae_mem_Icc hsupp) 5
  have hloss3 := hP.cubic_moment_gap_le_loss3 h5
  unfold cubicLoss3 at hloss3
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hm_half : 2 * halfAbsMean P ≤ 1 := hP.two_mul_halfAbsMean_le_one
  have hloss_ge : loss_val ≤ (γ - ρ * β) ^ 2 / (8 * halfAbsMean P) := by
    have hsq : dist ^ 2 ≤ (γ - ρ * β) ^ 2 := by
      have h1 := pow_le_pow_left₀ hdist0 hdist 2
      rwa [sq_abs] at h1
    exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have hneg_charge := hP.countable_negative_gap_charge_asymmetric hsupp hρ_mem.1
  have hJ_id : supportGapJ P = ((3 + σ) * ρ - γ - supportGapDefect P) / 3 := by
    unfold supportGapDefect GapFamily.defect
    change supportGapJ P = ((3 + σ) * ρ - γ - ((3 + σ) * ρ - γ - 3 * supportGapJ P)) / 3
    ring
  have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  have hprice_le : (bl / 2 + rl ^ 2 / 8) * supportGapDefect P ≤
      (β / 2 + ρ ^ 2 / 8) * supportGapDefect P := by
    have hρ2 : rl ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hrl0 hρ_mem.1 2
    exact mul_le_mul_of_nonneg_right (by linarith [hβ_mem.1]) hD_nn
  have hstep_val : 3 * β * supportGapJ P / 2 + 3 * ρ * supportGapJ1 P - 3 * supportGapJ2 P -
      kqMoment P ≤ sharedGapValA gam_pot loss_val ρ β γ σ -
        (bl / 2 + rl ^ 2 / 8) * supportGapDefect P := by
    change 3 * (ρ * supportGapJ1 P - supportGapJ2 P) ≤
      (3 / 8) * ρ ^ 2 * supportGapJ P + (3 / 2) * gam_pot * (ρ - γ) at hneg_charge
    change ρ / 2 * fourthMoment P - 1 / 4 * fifthAbsoluteMoment P ≤
      ρ ^ 3 / 4 - (γ - ρ * β) ^ 2 / (8 * halfAbsMean P) at hloss3
    have hkq_eq : kqMoment P = fifthAbsoluteMoment P / 4 - ρ * fourthMoment P / 2 -
        3 * β * γ / 2 + ρ / 2 := rfl
    rw [hkq_eq]
    rw [hJ_id] at hneg_charge ⊢
    unfold sharedGapValA
    have hid_alg : 3 * β * (((3 + σ) * ρ - γ - supportGapDefect P) / 3) / 2 +
        ((3 / 8) * ρ ^ 2 * (((3 + σ) * ρ - γ - supportGapDefect P) / 3) +
          (3 / 2) * gam_pot * (ρ - γ)) +
        (ρ ^ 3 / 4 - loss_val + 3 * β * γ / 2 - ρ / 2) =
        (β * ((σ + 3) * ρ / 2 + γ) + (σ + 5) * ρ ^ 3 / 8 - ρ ^ 2 * γ / 8 +
          (3 / 2) * gam_pot * (ρ - γ) - ρ / 2 - loss_val) -
          (β / 2 + ρ ^ 2 / 8) * supportGapDefect P := by ring
    linarith only [hneg_charge, hloss3, hloss_ge, hprice_le, hid_alg]
  -- Bound `sharedGapValA gam_pot loss_val ρ β γ σ ≤ Astar` by 1D convexity steps in `r`, `b`, `g`, `s`:
  have hr_step : ∀ b_v ∈ ({bl, bu} : Set ℝ), ∀ g_v ∈ ({gl, gu} : Set ℝ),
      ∀ s_v ∈ ({σ_lo, σ_hi} : Set ℝ),
        sharedGapValA gam_pot loss_val ρ b_v g_v s_v ≤ Astar := by
    intro b_v hbv g_v hgv s_v hsv
    have hc_lo := hcorners rl (by simp) b_v hbv g_v hgv s_v hsv
    have hc_hi := hcorners ru (by simp) b_v hbv g_v hgv s_v hsv
    by_cases hrl_ru : rl = ru
    · have hρ_eq : ρ = rl := le_antisymm (hρ_mem.2.trans_eq hrl_ru.symm) hρ_mem.1
      rwa [hρ_eq]
    · have hlt : rl < ru := lt_of_le_of_ne (hρ_mem.1.trans hρ_mem.2) hrl_ru
      set θ : ℝ := (ρ - rl) / (ru - rl)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hρ_mem.1) (sub_pos.mpr hlt).le
      have h1mθ0 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hρ_mem.2 rl)
        linarith
      have hcomb_ρ : (1 - θ) * rl + θ * ru = ρ := by
        dsimp [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hg_le : g_v ≤ gu := by rcases hgv with rfl | rfl <;> linarith only [hγ_mem.1, hγ_mem.2]
      have hs_ge : σ_lo ≤ s_v := by rcases hsv with rfl | rfl <;> linarith only [hσ_mem.1, hσ_mem.2]
      have hid_conv : (1 - θ) * sharedGapValA gam_pot loss_val rl b_v g_v s_v +
          θ * sharedGapValA gam_pot loss_val ru b_v g_v s_v -
          sharedGapValA gam_pot loss_val ((1 - θ) * rl + θ * ru) b_v g_v s_v =
          (1 / 8) * θ * (1 - θ) * (ru - rl) ^ 2 *
            ((s_v + 5) * ((2 - θ) * rl + (1 + θ) * ru) - g_v) := by
        unfold sharedGapValA; ring
      have hcurv_nn : 0 ≤ (s_v + 5) * ((2 - θ) * rl + (1 + θ) * ru) - g_v := by
        have h1 : 3 * rl ≤ (2 - θ) * rl + (1 + θ) * ru := by
          have : 0 ≤ (1 + θ) * (ru - rl) := mul_nonneg (by linarith only [hθ0]) (sub_nonneg.mpr hlt.le)
          linarith only [this, show (2 - θ) * rl + (1 + θ) * ru - 3 * rl = (1 + θ) * (ru - rl) by ring]
        have h2 : 3 * (σ_lo + 5) * rl ≤ (s_v + 5) * ((2 - θ) * rl + (1 + θ) * ru) := by
          calc 3 * (σ_lo + 5) * rl = (σ_lo + 5) * (3 * rl) := by ring
            _ ≤ (s_v + 5) * (3 * rl) :=
              mul_le_mul_of_nonneg_right (by linarith only [hs_ge]) (by positivity)
            _ ≤ (s_v + 5) * ((2 - θ) * rl + (1 + θ) * ru) :=
              mul_le_mul_of_nonneg_left h1 (by linarith only [hσ_lo0, hs_ge])
        linarith only [h2, hconv_cond, hg_le]
      have hdiff_nn : 0 ≤ (1 - θ) * sharedGapValA gam_pot loss_val rl b_v g_v s_v +
          θ * sharedGapValA gam_pot loss_val ru b_v g_v s_v -
          sharedGapValA gam_pot loss_val ρ b_v g_v s_v := by
        rw [← hcomb_ρ, hid_conv]; positivity
      nlinarith only [hc_lo, hc_hi, hθ0, h1mθ0, hdiff_nn]
  -- Helper: affine function `x ↦ α + β_1 * x` bounded at `{L, U}` is bounded on `[L, U]`:
  have haffine_le : ∀ {α β_1 L U x : ℝ}, x ∈ Icc L U →
      α + β_1 * L ≤ Astar → α + β_1 * U ≤ Astar → α + β_1 * x ≤ Astar := by
    intro α β_1 L U x hx hL hU
    by_cases hβ1 : 0 ≤ β_1
    · nlinarith only [hβ1, hx.2, hU]
    · nlinarith only [hβ1, hx.1, hL]
  have hb_step : ∀ g_v ∈ ({gl, gu} : Set ℝ), ∀ s_v ∈ ({σ_lo, σ_hi} : Set ℝ),
      sharedGapValA gam_pot loss_val ρ β g_v s_v ≤ Astar := by
    intro g_v hgv s_v hsv
    have hL := hr_step bl (by simp) g_v hgv s_v hsv
    have hU := hr_step bu (by simp) g_v hgv s_v hsv
    have haff : ∀ x, sharedGapValA gam_pot loss_val ρ x g_v s_v =
        ((s_v + 5) * ρ ^ 3 / 8 - ρ ^ 2 * g_v / 8 + (3 / 2) * gam_pot * (ρ - g_v) -
          ρ / 2 - loss_val) + ((s_v + 3) * ρ / 2 + g_v) * x := by
      intro x; unfold sharedGapValA; ring
    rw [haff] at hL hU ⊢
    exact haffine_le hβ_mem hL hU
  have hg_step : ∀ s_v ∈ ({σ_lo, σ_hi} : Set ℝ),
      sharedGapValA gam_pot loss_val ρ β γ s_v ≤ Astar := by
    intro s_v hsv
    have hL := hb_step gl (by simp) s_v hsv
    have hU := hb_step gu (by simp) s_v hsv
    have haff : ∀ x, sharedGapValA gam_pot loss_val ρ β x s_v =
        (β * ((s_v + 3) * ρ / 2) + (s_v + 5) * ρ ^ 3 / 8 + (3 / 2) * gam_pot * ρ -
          ρ / 2 - loss_val) + (β - ρ ^ 2 / 8 - (3 / 2) * gam_pot) * x := by
      intro x; unfold sharedGapValA; ring
    rw [haff] at hL hU ⊢
    exact haffine_le hγ_mem hL hU
  have hs_step : sharedGapValA gam_pot loss_val ρ β γ σ ≤ Astar := by
    have hL := hg_step σ_lo (by simp)
    have hU := hg_step σ_hi (by simp)
    have haff : ∀ x, sharedGapValA gam_pot loss_val ρ β γ x =
        (β * (3 * ρ / 2 + γ) + 5 * ρ ^ 3 / 8 - ρ ^ 2 * γ / 8 +
          (3 / 2) * gam_pot * (ρ - γ) - ρ / 2 - loss_val) +
          (β * ρ / 2 + ρ ^ 3 / 8) * x := by
      intro x; unfold sharedGapValA; ring
    rw [haff] at hL hU ⊢
    exact haffine_le hσ_mem hL hU
  linarith [hstep_val, hs_step]

/-! ## 5. Two-Corner `c ∈ [c0, ccap]` Remainder Cap and Zero-`sqrt` Threshold Cap -/

/-- Upper bound on `|c * k1 + φ * u|` via the 8 corners of `[kLo, kHi] × [phlo, phhi] × [ulo, uhi]`. -/
theorem abs_linear_term_le_eight_corners {c k1 φ u kLo kHi phlo phhi ulo uhi M : ℝ}
    (_hc0 : 0 ≤ c) (_hph0 : 0 ≤ phlo)
    (hk : k1 ∈ Icc kLo kHi) (hφ : φ ∈ Icc phlo phhi) (hu : u ∈ Icc ulo uhi)
    (hcorners : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, phhi} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |c * kk + ph * uv| ≤ M) :
    |c * k1 + φ * u| ≤ M := by
  have haff_abs : ∀ {α β_1 L U x : ℝ}, x ∈ Icc L U →
      |α + β_1 * L| ≤ M → |α + β_1 * U| ≤ M → |α + β_1 * x| ≤ M := by
    intro α β_1 L U x hx hL hU
    obtain ⟨hLl, hLu⟩ := abs_le.mp hL
    obtain ⟨hUl, hUu⟩ := abs_le.mp hU
    refine abs_le.mpr ⟨?_, ?_⟩ <;> {
      by_cases hβ1 : 0 ≤ β_1
      · nlinarith only [hβ1, hx.1, hx.2, hLl, hLu, hUl, hUu]
      · nlinarith only [hβ1, hx.1, hx.2, hLl, hLu, hUl, hUu]
    }
  have step_u : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, phhi} : Set ℝ),
      |c * kk + ph * u| ≤ M := by
    intro kk hkk ph hph
    exact haff_abs hu (hcorners kk hkk ph hph ulo (by simp))
      (hcorners kk hkk ph hph uhi (by simp))
  have step_ph : ∀ kk ∈ ({kLo, kHi} : Set ℝ), |c * kk + φ * u| ≤ M := by
    intro kk hkk
    have hL := step_u kk hkk phlo (by simp)
    have hU := step_u kk hkk phhi (by simp)
    rw [show c * kk + phlo * u = c * kk + u * phlo by ring] at hL
    rw [show c * kk + phhi * u = c * kk + u * phhi by ring] at hU
    rw [show c * kk + φ * u = c * kk + u * φ by ring]
    exact haff_abs hφ hL hU
  have hL := step_ph kLo (by simp)
  have hU := step_ph kHi (by simp)
  rw [show c * kLo + φ * u = φ * u + c * kLo by ring] at hL
  rw [show c * kHi + φ * u = φ * u + c * kHi by ring] at hU
  rw [show c * k1 + φ * u = φ * u + c * k1 by ring]
  exact haff_abs hk hL hU

/-- **Two-corner `c ∈ [c0, ccap]` convexity for `conservationRemainder` and zero-`sqrt` `|H| ≤ H_cap`:**
given `c ∈ [c0, ccap]` (`0 ≤ c0`), `k1Moment P ∈ [kLo, kHi]`, `φ ∈ [phlo, 2 / 5]` (`0 ≤ phlo`),
`supportGapOmega P ∈ [ulo, uhi]`, `|fourierRemainderE P n H| ≤ KF + sF * |H|` (`0 ≤ sF`),
`3 * β * J / 2 + 3 * ρ * J_1 - 3 * J_2 - kqMoment P ≤ A_const`, `rl ≤ ρ`, and `gl_term ≤ γ * φ / 2`:
1. if at both `c_v ∈ {c0, ccap}` we have `0 < c_v * rl + gl_term` and
   `KF + c_v * A_const + lin_v^2 / (4 * (c_v * rl + gl_term)) ≤ raw_cap` (where `lin_v` bounds
   `|c_v * kk + ph * uv| + sF` over the 8 corners), then `conservationRemainder P n H c ≤ raw_cap`;
2. if additionally `0 ≤ conservationRemainder P n H c - q_extra * H^2` (`0 ≤ q_extra`) and for
   `H_cap ≥ 0` at both `c_v ∈ {c0, ccap}` with `qb_v = c_v * rl + gl_term + q_extra > 0` we have
   `lin_v ≤ 2 * qb_v * H_cap` and `(KF + c_v * A_const) + lin_v * H_cap - qb_v * H_cap^2 < 0`,
   then `|H| ≤ H_cap`. -/
theorem conservationRemainder_and_abs_H_two_corner_bounds
    {P : ProbabilityMeasure ℝ} {n : ℕ} {H c c0 ccap : ℝ}
    {KF sF A_const rl gl_term q_extra kLo kHi phlo ulo uhi lin0 lin1 : ℝ}
    (hc0_nn : 0 ≤ c0) (hc_mem : c ∈ Icc c0 ccap)
    (hphlo_nn : 0 ≤ phlo)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phlo (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLo kHi)
    (hu_mem : supportGapOmega P ∈ Icc ulo uhi)
    (hsF_nn : 0 ≤ sF)
    (hF_rem : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hA_const : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ A_const)
    (hρ_lo : rl ≤ thirdAbsoluteMoment P)
    (hgl_term : gl_term ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hlin0 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |c0 * kk + ph * uv| + sF ≤ lin0)
    (hlin1 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |ccap * kk + ph * uv| + sF ≤ lin1) :
    (∀ raw_cap : ℝ,
      0 < c0 * rl + gl_term → 0 < ccap * rl + gl_term →
      KF + c0 * A_const + lin0 ^ 2 / (4 * (c0 * rl + gl_term)) ≤ raw_cap →
      KF + ccap * A_const + lin1 ^ 2 / (4 * (ccap * rl + gl_term)) ≤ raw_cap →
      conservationRemainder P n H c ≤ raw_cap) ∧
    (∀ H_cap : ℝ, 0 ≤ H_cap →
      0 ≤ conservationRemainder P n H c - q_extra * H ^ 2 →
      0 < c0 * rl + gl_term + q_extra →
      0 < ccap * rl + gl_term + q_extra →
      lin0 ≤ 2 * (c0 * rl + gl_term + q_extra) * H_cap →
      lin1 ≤ 2 * (ccap * rl + gl_term + q_extra) * H_cap →
      (KF + c0 * A_const) + lin0 * H_cap - (c0 * rl + gl_term + q_extra) * H_cap ^ 2 < 0 →
      (KF + ccap * A_const) + lin1 * H_cap - (ccap * rl + gl_term + q_extra) * H_cap ^ 2 < 0 →
      |H| ≤ H_cap) := by
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hc_nn : 0 ≤ c := hc0_nn.trans hc_mem.1
  -- Express `c = (1 - θ) * c0 + θ * ccap` with `θ ∈ [0, 1]`:
  have hex_θ : ∃ θ : ℝ, 0 ≤ θ ∧ 0 ≤ 1 - θ ∧ c = (1 - θ) * c0 + θ * ccap := by
    by_cases h_eq : c0 = ccap
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      have : c = c0 := le_antisymm (hc_mem.2.trans_eq h_eq.symm) hc_mem.1
      linarith
    · have hlt : c0 < ccap := lt_of_le_of_ne (hc_mem.1.trans hc_mem.2) h_eq
      refine ⟨(c - c0) / (ccap - c0),
        div_nonneg (sub_nonneg.mpr hc_mem.1) (sub_pos.mpr hlt).le, ?_, ?_⟩
      · have : (c - c0) / (ccap - c0) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hc_mem.2 c0)
        linarith
      · field_simp [(sub_pos.mpr hlt).ne']; ring
  obtain ⟨θ, hθ0, h1mθ0, hc_θ⟩ := hex_θ
  set lin_θ : ℝ := (1 - θ) * lin0 + θ * lin1
  have hlin0_nn : 0 ≤ lin0 := by
    have h := hlin0 kLo (by simp) phlo (by simp) ulo (by simp)
    linarith [abs_nonneg (c0 * kLo + phlo * ulo), hsF_nn]
  have hlin1_nn : 0 ≤ lin1 := by
    have h := hlin1 kLo (by simp) phlo (by simp) ulo (by simp)
    linarith [abs_nonneg (ccap * kLo + phlo * ulo), hsF_nn]
  have hlin_θ_nn : 0 ≤ lin_θ := by dsimp [lin_θ]; positivity
  -- Bound `|c * k1 + φ * u| + sF ≤ lin_θ`:
  have hlin_c : |c * k1Moment P + φ * supportGapOmega P| + sF ≤ lin_θ := by
    have hc_corners : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({ulo, uhi} : Set ℝ), |c * kk + ph * uv| ≤ lin_θ - sF := by
      intro kk hkk ph hph uv huv
      have h0 := hlin0 kk hkk ph hph uv huv
      have h1 := hlin1 kk hkk ph hph uv huv
      have hid : c * kk + ph * uv =
          (1 - θ) * (c0 * kk + ph * uv) + θ * (ccap * kk + ph * uv) := by
        rw [hc_θ]; ring
      calc |c * kk + ph * uv|
          = |(1 - θ) * (c0 * kk + ph * uv) + θ * (ccap * kk + ph * uv)| := by rw [hid]
        _ ≤ |(1 - θ) * (c0 * kk + ph * uv)| + |θ * (ccap * kk + ph * uv)| := abs_add_le _ _
        _ = (1 - θ) * |c0 * kk + ph * uv| + θ * |ccap * kk + ph * uv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mθ0, abs_of_nonneg hθ0]
        _ ≤ lin_θ - sF := by
            have hsF_eq : (1 - θ) * sF + θ * sF = sF := by ring
            dsimp [lin_θ]; nlinarith only [h0, h1, hθ0, h1mθ0, hsF_eq]
    have habs := abs_linear_term_le_eight_corners hc_nn hphlo_nn hk1_mem hφ_mem hu_mem hc_corners
    linarith only [habs]
  -- Master quadratic upper bound on `conservationRemainder P n H c`:
  have hrem_quad : conservationRemainder P n H c ≤
      KF + c * A_const + lin_θ * |H| - (c * rl + gl_term) * |H| ^ 2 := by
    unfold conservationRemainder
    have hH_lin : H * (c * k1Moment P + φ * supportGapOmega P) ≤
        |H| * |c * k1Moment P + φ * supportGapOmega P| := by
      calc H * (c * k1Moment P + φ * supportGapOmega P)
          ≤ |H * (c * k1Moment P + φ * supportGapOmega P)| := le_abs_self _
        _ = |H| * |c * k1Moment P + φ * supportGapOmega P| := abs_mul _ _
    have hH2 : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
    have hcurv : (c * rl + gl_term) * H ^ 2 ≤
        H ^ 2 * (c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) := by
      have hcρ : c * rl ≤ c * thirdAbsoluteMoment P := mul_le_mul_of_nonneg_left hρ_lo hc_nn
      have h1 : c * rl + gl_term ≤ c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 := by
        linarith only [hcρ, hgl_term]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg H)
      linarith only [hm, mul_comm (c * rl + gl_term) (H ^ 2)]
    have hcA : c * (3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤
        c * A_const := mul_le_mul_of_nonneg_left hA_const hc_nn
    have hfE : fourierRemainderE P n H ≤ KF + sF * |H| := (le_abs_self _).trans hF_rem
    have hlin_H : (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| ≤ lin_θ * |H| :=
      mul_le_mul_of_nonneg_right hlin_c (abs_nonneg H)
    rw [← hH2]
    linarith only [hH_lin, hcurv, hcA, hfE, hlin_H,
      show |H| * |c * k1Moment P + φ * supportGapOmega P| + sF * |H| =
        (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| by ring]
  refine ⟨?_, ?_⟩
  · intro raw_cap hq0 hq1 hcap0 hcap1
    set q0 := c0 * rl + gl_term
    set q1 := ccap * rl + gl_term
    set q_θ := c * rl + gl_term
    have hq_θ_eq : q_θ = (1 - θ) * q0 + θ * q1 := by dsimp [q_θ, q0, q1]; rw [hc_θ]; ring
    have hq_θ_pos : 0 < q_θ := by
      rw [hq_θ_eq]
      by_cases hθ_z : θ = 0
      · subst hθ_z; linarith only [hq0]
      · have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_z)
        positivity
    have hpeak : KF + c * A_const + lin_θ * |H| - q_θ * |H| ^ 2 ≤
        KF + c * A_const + lin_θ ^ 2 / (4 * q_θ) := by
      have hid : KF + c * A_const + lin_θ ^ 2 / (4 * q_θ) -
          (KF + c * A_const + lin_θ * |H| - q_θ * |H| ^ 2) =
          q_θ * (|H| - lin_θ / (2 * q_θ)) ^ 2 := by
        field_simp [hq_θ_pos.ne']; ring
      have hsq_nn := mul_nonneg hq_θ_pos.le (sq_nonneg (|H| - lin_θ / (2 * q_θ)))
      linarith only [hid, hsq_nn]
    have hcs_quad : lin_θ ^ 2 / (4 * q_θ) ≤
        (1 - θ) * (lin0 ^ 2 / (4 * q0)) + θ * (lin1 ^ 2 / (4 * q1)) := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * q_θ)]
      have hmul : ((1 - θ) * (lin0 ^ 2 / (4 * q0)) + θ * (lin1 ^ 2 / (4 * q1))) * (4 * q_θ) -
          lin_θ ^ 2 =
          θ * (1 - θ) * (lin0 * q1 - lin1 * q0) ^ 2 / (q0 * q1) := by
        dsimp [lin_θ]; rw [hq_θ_eq]
        field_simp [hq0.ne', hq1.ne']
        ring
      have hnn : 0 ≤ θ * (1 - θ) * (lin0 * q1 - lin1 * q0) ^ 2 / (q0 * q1) := by positivity
      linarith only [hmul, hnn]
    have hcA_eq : KF + c * A_const =
        (1 - θ) * (KF + c0 * A_const) + θ * (KF + ccap * A_const) := by
      rw [hc_θ]; ring
    have hrc_eq : (1 - θ) * raw_cap + θ * raw_cap = raw_cap := by ring
    have hm0 := mul_le_mul_of_nonneg_left hcap0 h1mθ0
    have hm1 := mul_le_mul_of_nonneg_left hcap1 hθ0
    linarith only [hrem_quad, hpeak, hcs_quad, hcA_eq, hm0, hm1, hrc_eq]
  · intro H_cap hH_cap0 hrem_extra hqb0 hqb1 hslope0 hslope1 hval0 hval1
    set qb0 := c0 * rl + gl_term + q_extra
    set qb1 := ccap * rl + gl_term + q_extra
    set qb_θ := c * rl + gl_term + q_extra
    have hqb_eq : qb_θ = (1 - θ) * qb0 + θ * qb1 := by
      dsimp [qb_θ, qb0, qb1]; rw [hc_θ]; ring
    have hqb_pos : 0 < qb_θ := by
      rw [hqb_eq]
      by_cases hθ_z : θ = 0
      · subst hθ_z; linarith only [hqb0]
      · have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_z)
        positivity
    have hslope_θ : lin_θ ≤ 2 * qb_θ * H_cap := by
      have hm0 := mul_le_mul_of_nonneg_left hslope0 h1mθ0
      have hm1 := mul_le_mul_of_nonneg_left hslope1 hθ0
      have hid : 2 * qb_θ * H_cap = (1 - θ) * (2 * qb0 * H_cap) + θ * (2 * qb1 * H_cap) := by
        rw [hqb_eq]; ring
      dsimp [lin_θ]; linarith only [hm0, hm1, hid]
    have hval_θ : (KF + c * A_const) + lin_θ * H_cap - qb_θ * H_cap ^ 2 < 0 := by
      have hid : (KF + c * A_const) + lin_θ * H_cap - qb_θ * H_cap ^ 2 =
          (1 - θ) * ((KF + c0 * A_const) + lin0 * H_cap - qb0 * H_cap ^ 2) +
            θ * ((KF + ccap * A_const) + lin1 * H_cap - qb1 * H_cap ^ 2) := by
        dsimp [lin_θ]; rw [hqb_eq, hc_θ]; ring
      rw [hid]
      by_cases hθ_z : θ = 0
      · subst hθ_z; linarith only [hval0]
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_z)
        have ht1 : (1 - θ) * ((KF + c0 * A_const) + lin0 * H_cap - qb0 * H_cap ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1mθ0 hval0.le
        have ht2 : θ * ((KF + ccap * A_const) + lin1 * H_cap - qb1 * H_cap ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hθ_pos hval1
        linarith only [ht1, ht2]
    have hquad_nn : 0 ≤ (KF + c * A_const) + lin_θ * |H| - qb_θ * |H| ^ 2 := by
      have hH2 : q_extra * H ^ 2 = q_extra * |H| ^ 2 := by rw [sq_abs]
      have hid_qb : qb_θ * |H| ^ 2 = (c * rl + gl_term) * |H| ^ 2 + q_extra * |H| ^ 2 := by
        dsimp [qb_θ]; ring
      linarith only [hrem_extra, hrem_quad, hH2, hid_qb]
    by_contra hgt_not
    have hgt : H_cap < |H| := not_le.mp hgt_not
    set δ := |H| - H_cap
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    have hid_δ : (KF + c * A_const) + lin_θ * |H| - qb_θ * |H| ^ 2 =
        ((KF + c * A_const) + lin_θ * H_cap - qb_θ * H_cap ^ 2) +
          δ * (lin_θ - 2 * qb_θ * H_cap) - qb_θ * δ ^ 2 := by
      dsimp [δ]; ring
    have hd1 : δ * (lin_θ - 2 * qb_θ * H_cap) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (by linarith only [hslope_θ])
    have hd2 : 0 < qb_θ * δ ^ 2 := mul_pos hqb_pos (sq_pos_of_pos hδ_pos)
    linarith only [hquad_nn, hval_θ, hd1, hd2, hid_δ]

/-! ## 6. Zero-Division Trilinear Mesh-16 Phase-Defect Bound (`supportGapDefect_le_of_phase_mesh16`) -/

/-- Concave/convex quadratic upper bound on `[l_h, r_h]` (`0 ≤ l_h ≤ r_h`):
bounds `a + b * h - q2 * h^2 ≤ M` for all `h ∈ [l_h, r_h]` from scalar upper/lower endpoints
`a ≤ a_hi`, `b ≤ b_hi`, `q2_lo ≤ q2`. -/
theorem quad_interval_upper_of_scalars {a b q2 a_hi b_hi q2_lo l_h r_h h M : ℝ}
    (hl0 : 0 ≤ l_h) (hh : h ∈ Icc l_h r_h)
    (ha : a ≤ a_hi) (hb : b ≤ b_hi) (hq2 : q2_lo ≤ q2)
    (hM : (q2_lo ≤ 0 ∧ a_hi + b_hi * l_h - q2_lo * l_h ^ 2 ≤ M ∧
            a_hi + b_hi * r_h - q2_lo * r_h ^ 2 ≤ M) ∨
          (0 < q2_lo ∧ b_hi ≤ 2 * q2_lo * l_h ∧
            a_hi + b_hi * l_h - q2_lo * l_h ^ 2 ≤ M) ∨
          (0 < q2_lo ∧ 2 * q2_lo * r_h ≤ b_hi ∧
            a_hi + b_hi * r_h - q2_lo * r_h ^ 2 ≤ M) ∨
          (0 < q2_lo ∧ a_hi + b_hi ^ 2 / (4 * q2_lo) ≤ M)) :
    a + b * h - q2 * h ^ 2 ≤ M := by
  have hh0 : 0 ≤ h := hl0.trans hh.1
  have hstep : a + b * h - q2 * h ^ 2 ≤ a_hi + b_hi * h - q2_lo * h ^ 2 := by
    have hbh : b * h ≤ b_hi * h := mul_le_mul_of_nonneg_right hb hh0
    have hqh : q2_lo * h ^ 2 ≤ q2 * h ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg h)
    linarith
  refine hstep.trans ?_
  rcases hM with ⟨hq2_np, hL, hR⟩ | ⟨hq2_pos, hb_lo, hL⟩ | ⟨hq2_pos, hb_hi_r, hR⟩ | ⟨hq2_pos, hpeak⟩
  · -- Convex (`-q2_lo ≥ 0`) on `[l_h, r_h]`:
    have hid : a_hi + b_hi * h - q2_lo * h ^ 2 =
        (a_hi + b_hi * l_h - q2_lo * l_h ^ 2) +
          (h - l_h) * (b_hi - q2_lo * (h + l_h)) := by ring
    have hidR : a_hi + b_hi * r_h - q2_lo * r_h ^ 2 =
        (a_hi + b_hi * h - q2_lo * h ^ 2) +
          (r_h - h) * (b_hi - q2_lo * (r_h + h)) := by ring
    by_cases hslope : b_hi - q2_lo * (h + l_h) ≤ 0
    · have hprod : (h - l_h) * (b_hi - q2_lo * (h + l_h)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1) hslope
      linarith
    · have hslope_pos : 0 < b_hi - q2_lo * (h + l_h) := not_le.mp hslope
      have hslopeR : 0 ≤ b_hi - q2_lo * (r_h + h) := by
        have : -q2_lo * (h + l_h) ≤ -q2_lo * (r_h + h) :=
          mul_le_mul_of_nonneg_left (by linarith [hh.1, hh.2]) (by linarith)
        linarith
      have hprodR : 0 ≤ (r_h - h) * (b_hi - q2_lo * (r_h + h)) :=
        mul_nonneg (sub_nonneg.mpr hh.2) hslopeR
      linarith
  · have hid : a_hi + b_hi * h - q2_lo * h ^ 2 =
        (a_hi + b_hi * l_h - q2_lo * l_h ^ 2) +
          (h - l_h) * (b_hi - 2 * q2_lo * l_h) - q2_lo * (h - l_h) ^ 2 := by ring
    have h1 : (h - l_h) * (b_hi - 2 * q2_lo * l_h) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1) (by linarith)
    have h2 : 0 ≤ q2_lo * (h - l_h) ^ 2 := mul_nonneg hq2_pos.le (sq_nonneg _)
    linarith
  · have hid : a_hi + b_hi * h - q2_lo * h ^ 2 =
        (a_hi + b_hi * r_h - q2_lo * r_h ^ 2) -
          (r_h - h) * (b_hi - 2 * q2_lo * r_h) - q2_lo * (r_h - h) ^ 2 := by ring
    have h1 : 0 ≤ (r_h - h) * (b_hi - 2 * q2_lo * r_h) :=
      mul_nonneg (sub_nonneg.mpr hh.2) (by linarith)
    have h2 : 0 ≤ q2_lo * (r_h - h) ^ 2 := mul_nonneg hq2_pos.le (sq_nonneg _)
    linarith
  · have hid : a_hi + b_hi ^ 2 / (4 * q2_lo) - (a_hi + b_hi * h - q2_lo * h ^ 2) =
        q2_lo * (h - b_hi / (2 * q2_lo)) ^ 2 := by
      field_simp [hq2_pos.ne']; ring
    have hnn : 0 ≤ q2_lo * (h - b_hi / (2 * q2_lo)) ^ 2 := mul_nonneg hq2_pos.le (sq_nonneg _)
    linarith

/-- **Zero-division trilinear mesh-16 phase-defect bound (`supportGapDefect P ≤ d_cell`):**
at an attaining `n = 5` maximizer `(P, H)` with `C = optimalConstant 5 ∈ [c0, ccap]`,
`ρ ∈ [rl, ru]`, `gl ≤ γ`, `√10 ≤ σ_hi`, `|H| ≤ (cells_h : ℝ) / 16` (`1 ≤ cells_h`), and
8-corner trilinear verification on every mesh-16 subinterval `[j / 16, (j + 1) / 16]`
(`j < cells_h`) for both sign branches of `H`, concludes `supportGapDefect P ≤ d_cell`. -/
theorem supportGapDefect_le_of_phase_mesh16
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    {c0 ccap rl ru gl σ_hi KF sF Astar price kLo kHi ulo uhi d_cell : ℝ}
    {cells_h : ℕ}
    (hc0_nn : 0 ≤ c0) (hC_mem : optimalConstant 5 ∈ Icc c0 ccap)
    (hrl_nn : 0 ≤ rl) (hρ_mem : thirdAbsoluteMoment P ∈ Icc rl ru)
    (hγ_lo : gl ≤ thirdSignedMoment P)
    (hσ_hi : Real.sqrt 10 ≤ σ_hi)
    (hF_rem : |fourierRemainderE P 5 H| ≤ KF + sF * |H|)
    (hAstar : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      Astar - price * supportGapDefect P)
    (hk1_mem : k1Moment P ∈ Icc kLo kHi)
    (hu_mem : supportGapOmega P ∈ Icc ulo uhi)
    (hcells_pos : 1 ≤ cells_h)
    (hH_le : |H| ≤ (cells_h : ℝ) / 16)
    (hmesh : ∀ j : ℕ, j < cells_h →
      ∃ phil phiu : ℝ,
        0 ≤ phil ∧ 0 < (5 / 6 : ℝ) * phil + min (c0 * price) (ccap * price) ∧
        (|H| ∈ Icc ((j : ℝ) / 16) (((j + 1 : ℕ) : ℝ) / 16) →
          gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ∈ Icc phil phiu) ∧
        (∀ sgn K_v U_v : ℝ,
          ((sgn = 1 ∧ K_v = kHi ∧ U_v = uhi) ∨ (sgn = -1 ∧ K_v = kLo ∧ U_v = ulo)) →
          ∀ C_v ∈ ({c0, ccap} : Set ℝ), ∀ ρ_v ∈ ({rl, ru} : Set ℝ),
            ∃ pmax qmax : ℝ,
              (∀ h ∈ Icc ((j : ℝ) / 16) (((j + 1 : ℕ) : ℝ) / 16),
                (KF + C_v * Astar - 5 * C_v * ρ_v) + (sF + sgn * C_v * K_v) * h -
                  C_v * ρ_v * h ^ 2 ≤ pmax ∧
                (5 / 6 : ℝ) * (3 + σ_hi) * ρ_v + sgn * U_v * h - (gl / 2) * h ^ 2 ≤ qmax) ∧
              pmax + phil * qmax ≤ d_cell * ((5 / 6 : ℝ) * phil + C_v * price) ∧
              pmax + phiu * qmax ≤ d_cell * ((5 / 6 : ℝ) * phiu + C_v * price))) :
    supportGapDefect P ≤ d_cell := by
  set C := optimalConstant 5
  set ρ := thirdAbsoluteMoment P
  set γ := thirdSignedMoment P
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ))
  set D := supportGapDefect P
  set h := |H|
  have hC_nn : 0 ≤ C := hc0_nn.trans hC_mem.1
  have hρ_nn : 0 ≤ ρ := hrl_nn.trans hρ_mem.1
  have hφ_nn : 0 ≤ φ := gaussianPDFReal_nonneg 0 1 _
  have hh_nn : 0 ≤ h := abs_nonneg H
  have h16h_nn : (0 : ℝ) ≤ 16 * h := mul_nonneg (by norm_num) hh_nn
  -- Locate mesh bin `j < cells_h` containing `h = |H| ∈ [0, cells_h / 16]`:
  have hex_bin : ∃ j : ℕ, j < cells_h ∧ h ∈ Icc ((j : ℝ) / 16) (((j + 1 : ℕ) : ℝ) / 16) := by
    set idx : ℕ := min (Nat.floor (16 * h)) (cells_h - 1)
    refine ⟨idx, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hcells_pos Nat.zero_lt_one),
      ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      rcases le_total (Nat.floor (16 * h)) (cells_h - 1) with hle | hge
      · have hidx : idx = Nat.floor (16 * h) := Nat.min_eq_left hle
        rw [hidx]
        linarith only [Nat.floor_le h16h_nn, mul_comm (16 : ℝ) h]
      · have hidx : idx = cells_h - 1 := Nat.min_eq_right hge
        rw [hidx]
        have h1 : ((cells_h - 1 : ℕ) : ℝ) ≤ (Nat.floor (16 * h) : ℝ) := Nat.cast_le.mpr hge
        linarith only [h1, Nat.floor_le h16h_nn, mul_comm (16 : ℝ) h]
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      rcases lt_or_ge (Nat.floor (16 * h)) (cells_h - 1) with hlt | hge
      · have hidx : idx = Nat.floor (16 * h) := Nat.min_eq_left hlt.le
        rw [hidx]; push_cast
        linarith only [(Nat.lt_floor_add_one (16 * h)).le, mul_comm (16 : ℝ) h]
      · have hidx : idx = cells_h - 1 := Nat.min_eq_right hge
        rw [hidx, Nat.sub_add_cancel hcells_pos]
        have h1 : h * 16 ≤ ((cells_h : ℝ) / 16) * 16 :=
          mul_le_mul_of_nonneg_right hH_le (by norm_num)
        linarith only [h1, show ((cells_h : ℝ) / 16) * 16 = (cells_h : ℝ) by ring]
  obtain ⟨j, hj_lt, hh_mem⟩ := hex_bin
  obtain ⟨phil, phiu, hphil_nn, hden0_pos, hφ_imp, hcorners⟩ := hmesh j hj_lt
  have hφ_mem : φ ∈ Icc phil phiu := hφ_imp hh_mem
  have hphiu_nn : 0 ≤ phiu := hphil_nn.trans (hφ_mem.1.trans hφ_mem.2)
  -- Derive the raw conservation inequality `((5/6) * φ + C * price) * D ≤ P_sgn(C, ρ, h) + φ * Q_sgn(ρ, h)`:
  have hcons := conservation_identity_of_attains hP 5 (by decide) H hmax
  have hL_nn : 0 ≤ contactGapL P 5 H := hP.contactGapL_nonneg 5 H
  have hJ_def : γ + 3 * supportGapJ P = (3 + Real.sqrt 10) * ρ - D := by
    dsimp [D]; unfold supportGapDefect GapFamily.defect
    change γ + 3 * supportGapJ P =
      (3 + Real.sqrt 10) * ρ - ((3 + Real.sqrt 10) * ρ - γ - 3 * supportGapJ P)
    ring
  have hlhs_cons : 5 * C * ρ - (5 / 6 : ℝ) * φ * (3 + Real.sqrt 10) * ρ + (5 / 6 : ℝ) * φ * D ≤
      conservationRemainder P 5 H C := by
    change conservationRemainder P 5 H C =
      (5 : ℝ) * C * ρ - (5 : ℝ) * φ * (γ + 3 * supportGapJ P) / 6 +
        (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H at hcons
    rw [hJ_def] at hcons
    have h5L : 0 ≤ (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H := by positivity
    linarith only [hcons, h5L]
  have hfE : fourierRemainderE P 5 H ≤ KF + sF * h := (le_abs_self _).trans hF_rem
  have hH2 : H ^ 2 = h ^ 2 := (sq_abs H).symm
  have hCA : C * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * ρ * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤
      C * Astar - C * price * D := by
    have hm := mul_le_mul_of_nonneg_left hAstar hC_nn
    linarith only [hm, show C * (Astar - price * D) = C * Astar - C * price * D by ring]
  have hσ_term : (5 / 6 : ℝ) * φ * (3 + Real.sqrt 10) * ρ ≤
      φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ) := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [hσ_hi] : 3 + Real.sqrt 10 ≤ 3 + σ_hi)
      (by positivity : 0 ≤ (5 / 6 : ℝ) * φ * ρ)
    linarith only [hm, show (5 / 6 : ℝ) * φ * ρ * (3 + Real.sqrt 10) =
      (5 / 6 : ℝ) * φ * (3 + Real.sqrt 10) * ρ by ring,
      show (5 / 6 : ℝ) * φ * ρ * (3 + σ_hi) = φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ) by ring]
  have hγ_term : φ * ((gl / 2) * h ^ 2) ≤ H ^ 2 * (γ * φ / 2) := by
    rw [hH2]
    have hm := mul_le_mul_of_nonneg_left hγ_lo (by positivity : 0 ≤ (φ / 2) * h ^ 2)
    linarith only [hm, show (φ / 2) * h ^ 2 * gl = φ * ((gl / 2) * h ^ 2) by ring,
      show (φ / 2) * h ^ 2 * γ = h ^ 2 * (γ * φ / 2) by ring]
  -- Pick `(sgn, K_v, U_v)` according to the sign of `H`:
  have hex_branch : ∃ sgn K_v U_v : ℝ,
      ((sgn = 1 ∧ K_v = kHi ∧ U_v = uhi) ∨ (sgn = -1 ∧ K_v = kLo ∧ U_v = ulo)) ∧
      ((5 / 6 : ℝ) * φ + C * price) * D ≤
        ((KF + C * Astar - 5 * C * ρ) + (sF + sgn * C * K_v) * h - C * ρ * h ^ 2) +
          φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ + sgn * U_v * h - (gl / 2) * h ^ 2) := by
    by_cases hH0 : 0 ≤ H
    · refine ⟨1, kHi, uhi, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      have hh_eq : H = h := (abs_of_nonneg hH0).symm
      have hkH : H * (C * k1Moment P) ≤ (1 * C * kHi) * h := by
        rw [hh_eq]
        have hm := mul_le_mul_of_nonneg_left hk1_mem.2 (mul_nonneg hC_nn hh_nn)
        linarith only [hm, show C * h * k1Moment P = h * (C * k1Moment P) by ring,
          show C * h * kHi = (1 * C * kHi) * h by ring]
      have huH : H * (φ * supportGapOmega P) ≤ φ * (1 * uhi * h) := by
        rw [hh_eq]
        have hm := mul_le_mul_of_nonneg_left hu_mem.2 (mul_nonneg hφ_nn hh_nn)
        linarith only [hm, show φ * h * supportGapOmega P = h * (φ * supportGapOmega P) by ring,
          show φ * h * uhi = φ * (1 * uhi * h) by ring]
      unfold conservationRemainder at hlhs_cons
      change 5 * C * ρ - (5 / 6 : ℝ) * φ * (3 + Real.sqrt 10) * ρ + (5 / 6 : ℝ) * φ * D ≤
        C * (3 * signedSecondMoment P * supportGapJ P / 2 +
            3 * ρ * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
          H * (C * k1Moment P + φ * supportGapOmega P) -
          H ^ 2 * (C * ρ + γ * φ / 2) + fourierRemainderE P 5 H at hlhs_cons
      have hH2_C : H ^ 2 * (C * ρ + γ * φ / 2) = C * ρ * h ^ 2 + H ^ 2 * (γ * φ / 2) := by
        rw [hH2]; ring
      linarith only [hlhs_cons, hfE, hCA, hσ_term, hγ_term, hkH, huH, hH2_C,
        show H * (C * k1Moment P + φ * supportGapOmega P) =
          H * (C * k1Moment P) + H * (φ * supportGapOmega P) by ring,
        show (sF + 1 * C * kHi) * h = sF * h + (1 * C * kHi) * h by ring,
        show φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ + 1 * uhi * h - (gl / 2) * h ^ 2) =
          φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ) + φ * (1 * uhi * h) - φ * ((gl / 2) * h ^ 2) by ring,
        show ((5 / 6 : ℝ) * φ + C * price) * D = (5 / 6 : ℝ) * φ * D + C * price * D by ring]
    · refine ⟨-1, kLo, ulo, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
      have hH_neg : H < 0 := not_le.mp hH0
      have hh_eq : H = -h := by dsimp [h]; rw [abs_of_neg hH_neg]; ring
      have hkH : H * (C * k1Moment P) ≤ (-1 * C * kLo) * h := by
        rw [hh_eq]
        have hm := mul_le_mul_of_nonneg_left hk1_mem.1 (mul_nonneg hC_nn hh_nn)
        linarith only [hm, show C * h * k1Moment P = -(-h * (C * k1Moment P)) by ring,
          show C * h * kLo = -((-1 * C * kLo) * h) by ring]
      have huH : H * (φ * supportGapOmega P) ≤ φ * (-1 * ulo * h) := by
        rw [hh_eq]
        have hm := mul_le_mul_of_nonneg_left hu_mem.1 (mul_nonneg hφ_nn hh_nn)
        linarith only [hm, show φ * h * supportGapOmega P = -(-h * (φ * supportGapOmega P)) by ring,
          show φ * h * ulo = -(φ * (-1 * ulo * h)) by ring]
      unfold conservationRemainder at hlhs_cons
      change 5 * C * ρ - (5 / 6 : ℝ) * φ * (3 + Real.sqrt 10) * ρ + (5 / 6 : ℝ) * φ * D ≤
        C * (3 * signedSecondMoment P * supportGapJ P / 2 +
            3 * ρ * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
          H * (C * k1Moment P + φ * supportGapOmega P) -
          H ^ 2 * (C * ρ + γ * φ / 2) + fourierRemainderE P 5 H at hlhs_cons
      have hH2_C : H ^ 2 * (C * ρ + γ * φ / 2) = C * ρ * h ^ 2 + H ^ 2 * (γ * φ / 2) := by
        rw [hH2]; ring
      linarith only [hlhs_cons, hfE, hCA, hσ_term, hγ_term, hkH, huH, hH2_C,
        show H * (C * k1Moment P + φ * supportGapOmega P) =
          H * (C * k1Moment P) + H * (φ * supportGapOmega P) by ring,
        show (sF + -1 * C * kLo) * h = sF * h + (-1 * C * kLo) * h by ring,
        show φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ + -1 * ulo * h - (gl / 2) * h ^ 2) =
          φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ) + φ * (-1 * ulo * h) - φ * ((gl / 2) * h ^ 2) by ring,
        show ((5 / 6 : ℝ) * φ + C * price) * D = (5 / 6 : ℝ) * φ * D + C * price * D by ring]
  obtain ⟨sgn, K_v, U_v, hbr, hraw_ineq⟩ := hex_branch
  -- Trilinear function `Φ(C', ρ', φ')` at fixed `h`:
  let Φ (C' ρ' φ' : ℝ) : ℝ :=
    ((KF + C' * Astar - 5 * C' * ρ') + (sF + sgn * C' * K_v) * h - C' * ρ' * h ^ 2) +
      φ' * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ' + sgn * U_v * h - (gl / 2) * h ^ 2) -
      d_cell * ((5 / 6 : ℝ) * φ' + C' * price)
  have hcorners_Φ : ∀ C_v ∈ ({c0, ccap} : Set ℝ), ∀ ρ_v ∈ ({rl, ru} : Set ℝ),
      ∀ φ_v ∈ ({phil, phiu} : Set ℝ), Φ C_v ρ_v φ_v ≤ 0 := by
    intro C_v hCv ρ_v hρv φ_v hφv
    obtain ⟨pmax, qmax, hpq_h, hlo_c, hhi_c⟩ := hcorners sgn K_v U_v hbr C_v hCv ρ_v hρv
    obtain ⟨hp_h, hq_h⟩ := hpq_h h hh_mem
    rcases hφv with rfl | rfl
    · have hmq := mul_le_mul_of_nonneg_left hq_h hphil_nn
      dsimp [Φ]; linarith only [hp_h, hmq, hlo_c]
    · have hmq := mul_le_mul_of_nonneg_left hq_h hphiu_nn
      dsimp [Φ]; linarith only [hp_h, hmq, hhi_c]
  have haff0 : ∀ {α β_1 L U x : ℝ}, x ∈ Icc L U →
      α + β_1 * L ≤ 0 → α + β_1 * U ≤ 0 → α + β_1 * x ≤ 0 := by
    intro α β_1 L U x hx hL hU
    by_cases hβ1 : 0 ≤ β_1
    · nlinarith only [hβ1, hx.2, hU]
    · nlinarith only [hβ1, hx.1, hL]
  have step_φ : ∀ C_v ∈ ({c0, ccap} : Set ℝ), ∀ ρ_v ∈ ({rl, ru} : Set ℝ),
      Φ C_v ρ_v φ ≤ 0 := by
    intro C_v hCv ρ_v hρv
    have hL := hcorners_Φ C_v hCv ρ_v hρv phil (by simp)
    have hU := hcorners_Φ C_v hCv ρ_v hρv phiu (by simp)
    have haff : ∀ x, Φ C_v ρ_v x =
        (((KF + C_v * Astar - 5 * C_v * ρ_v) + (sF + sgn * C_v * K_v) * h - C_v * ρ_v * h ^ 2) -
          d_cell * (C_v * price)) +
          (((5 / 6 : ℝ) * (3 + σ_hi) * ρ_v + sgn * U_v * h - (gl / 2) * h ^ 2) -
            d_cell * (5 / 6 : ℝ)) * x := by
      intro x; dsimp [Φ]; ring
    rw [haff] at hL hU ⊢
    exact haff0 hφ_mem hL hU
  have step_ρ : ∀ C_v ∈ ({c0, ccap} : Set ℝ), Φ C_v ρ φ ≤ 0 := by
    intro C_v hCv
    have hL := step_φ C_v hCv rl (by simp)
    have hU := step_φ C_v hCv ru (by simp)
    have haff : ∀ x, Φ C_v x φ =
        ((KF + C_v * Astar + (sF + sgn * C_v * K_v) * h) +
          φ * (sgn * U_v * h - (gl / 2) * h ^ 2) -
          d_cell * ((5 / 6 : ℝ) * φ + C_v * price)) +
          (-5 * C_v - C_v * h ^ 2 + φ * (5 / 6 : ℝ) * (3 + σ_hi)) * x := by
      intro x; dsimp [Φ]; ring
    rw [haff] at hL hU ⊢
    exact haff0 hρ_mem hL hU
  have hΦ_le0 : Φ C ρ φ ≤ 0 := by
    have hL := step_ρ c0 (by simp)
    have hU := step_ρ ccap (by simp)
    have haff : ∀ x, Φ x ρ φ =
        (KF + sF * h + φ * ((5 / 6 : ℝ) * (3 + σ_hi) * ρ + sgn * U_v * h - (gl / 2) * h ^ 2) -
          d_cell * ((5 / 6 : ℝ) * φ)) +
          (Astar - 5 * ρ + sgn * K_v * h - ρ * h ^ 2 - d_cell * price) * x := by
      intro x; dsimp [Φ]; ring
    rw [haff] at hL hU ⊢
    exact haff0 hC_mem hL hU
  -- Conclude `D ≤ d_cell` from `((5/6) * φ + C * price) * (D - d_cell) ≤ 0` and positivity of factor:
  have hCp_ge : min (c0 * price) (ccap * price) ≤ C * price := by
    by_cases hp0 : 0 ≤ price
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hC_mem.1 hp0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hC_mem.2 (not_le.mp hp0).le)
  have hden_pos : 0 < (5 / 6 : ℝ) * φ + C * price := by
    linarith [hden0_pos, hφ_mem.1, hCp_ge]
  have hprod_le : ((5 / 6 : ℝ) * φ + C * price) * D ≤ ((5 / 6 : ℝ) * φ + C * price) * d_cell := by
    dsimp [Φ] at hΦ_le0
    linarith [hraw_ineq, hΦ_le0]
  exact le_of_mul_le_mul_left hprod_le hden_pos

/-- **Raw outer completed-square charge, quadratic defect floor, and quadratic endpoint barriers
for a central support gap `g : BoundedSupportGap P` (`g.left < 0 < g.right`):**
retains `centralTPos P g.right` and `centralTNeg P (-g.left)` explicitly (prior to defect
substitution) together with the quadratic endpoint barriers from `central_gap_quadratic_barriers`,
supplying both `computeGenGapEndpointsDI` and `centralPair` (`AcentralS`, `priceCentralS`) in
`FiveGeneralInitialCerts`. -/
theorem StandardizedLaw.central_gap_raw_outer_and_barriers {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P)
    (hgL : g.left < 0) (hgR : 0 < g.right)
    {R_neg R_pos mu rl ru : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (hmu : halfAbsMean P ≤ mu)
    (hrl_nn : 0 ≤ rl) (hρ_mem : thirdAbsoluteMoment P ∈ Icc rl ru) :
    let A := -g.left
    let B := g.right
    let σ := Real.sqrt 10
    let m := halfAbsMean P
    0 ≤ centralTPos P B ∧ 0 ≤ centralTNeg P A ∧
      (σ - 1) * posThirdMoment P + 6 * posSecondMoment P * B - (σ + 5) * m * B ^ 2 ≤
        supportGapDefect P ∧
      (σ + 1) * negThirdMoment P + 6 * negSecondMoment P * A - (σ + 7) * m * A ^ 2 ≤
        supportGapDefect P ∧
      (σ - 1) * centralTPos P B + (σ + 1) * centralTNeg P A ≤
        supportGapDefect P - m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 ∧
      (∀ Al Bl Au : ℝ, 0 ≤ Al → Al ≤ A → 0 ≤ Bl → Bl ≤ B → A ≤ Au →
        centralTPos P B ≤ posThirdMoment P - m * Bl ^ 2 ∧
        centralTNeg P A ≤ negThirdMoment P - m * Al ^ 2 ∧
        3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
          3 * mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) +
            (3 / 8) * ((max (ru - Bl) 0) ^ 2 * centralTPos P B +
              (R_neg - rl) ^ 2 * centralTNeg P A)) := by
  dsimp only
  set A := -g.left
  set B := g.right
  set σ := Real.sqrt 10
  set m := halfAbsMean P
  set ρ := thirdAbsoluteMoment P
  set γ := thirdSignedMoment P
  have hA_pos : 0 < A := neg_pos.mpr hgL
  have hB_pos : 0 < B := hgR
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hgap_meas : (P : Measure ℝ) (Ioo (-A) B) = 0 := by simpa [A, B] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  obtain ⟨hRp_nn, hRn_nn, hTp_nn, hTn_nn, _, _, _, _, _⟩ :=
    hP.central_gap_moment_bounds hA_pos.le hB_pos.le hgap_ae
  have hrem := (boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hgL hgR
  change 0 ≤ supportGapJ P - m * (A + B) ^ 2 ∧
    supportGapJ P - m * (A + B) ^ 2 ≤
      (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A) at hrem
  have hbar := hP.central_gap_quadratic_barriers hA_pos hB_pos hgap_ae hrem.2
  dsimp only at hbar
  have hD_rew : (3 + σ) * ρ - γ - 3 * (m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2)) =
      supportGapDefect P := by
    have hdef : supportGapDefect P = (3 + σ) * ρ - γ - 3 * supportGapJ P := rfl
    linarith only [hdef, show (3 : ℝ) * (m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2)) =
      3 * supportGapJ P by ring]
  rw [hD_rew] at hbar
  have hdec := hP.central_gap_defect_decomposition A B (supportGapJ P - m * (A + B) ^ 2)
  dsimp only at hdec
  rw [hD_rew] at hdec
  have houter_nn : 0 ≤ centralTPos P B + centralTNeg P A - (supportGapJ P - m * (A + B) ^ 2) := by
    have hBp : 0 ≤ 2 * B * centralRPos P B := mul_nonneg (by positivity) hRp_nn
    have hAn : 0 ≤ 2 * A * centralRNeg P A := mul_nonneg (by positivity) hRn_nn
    linarith only [hrem.2, hBp, hAn]
  refine ⟨hTp_nn, hTn_nn, hbar.2.1, hbar.2.2.1, by linarith only [hdec, houter_nn], ?_⟩
  intro Al Bl Au hAl0 hAl_le hBl0 hBl_le hAu_ge
  have hTp_le : centralTPos P B ≤ posThirdMoment P - m * Bl ^ 2 := by
    unfold centralTPos
    have hmBl : m * Bl ^ 2 ≤ m * B ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBl0 hBl_le 2) hm_pos.le
    linarith only [hmBl]
  have hTn_le : centralTNeg P A ≤ negThirdMoment P - m * Al ^ 2 := by
    unfold centralTNeg
    have hmAl : m * Al ^ 2 ≤ m * A ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAl0 hAl_le 2) hm_pos.le
    linarith only [hmAl]
  refine ⟨hTp_le, hTn_le, ?_⟩
  classical
  have hAu0 : 0 ≤ Au := hA_pos.le.trans hAu_ge
  let G := boundedSupportGaps P
  let F := G.restrict {i | i ≠ g}
  let s : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
  have hR_max := ae_abs_le_max_of_ae_mem_Icc hsupp
  have h4 := _root_.BerryEsseen.integrable_fourth_of_ae_abs_le hR_max
  have h5 := integrable_abs_pow_of_ae_abs_le hR_max 5
  have hsplit1 : G.J1 = G.charge1 g + ((F.restrict s).J1 + (F.restrict sᶜ).J1) :=
    split_tsum_central _ (G.summable_charge1 hP h4) g s
  have hsplit2 : G.J2 = G.charge2 g + ((F.restrict s).J2 + (F.restrict sᶜ).J2) :=
    split_tsum_central _ (G.summable_charge2 hP h5) g s
  have hcent_eq : ρ * G.charge1 g - G.charge2 g = m * centralGapG A B ρ := by
    simpa [G, GapFamily.charge1, GapFamily.charge2, GapFamily.tau, boundedSupportGaps, A, B, m] using
      (central_gap_J1_J2_eq hA_pos.le hB_pos.le hgap_meas ρ).2.2
  have hρ_nn : 0 ≤ ρ := hrl_nn.trans hρ_mem.1
  have hG_at_r : centralGapG A B ρ ≤ centralGapG Au ρ ρ :=
    centralGapG_le_at_r hA_pos.le hAu_ge hB_pos.le hρ_nn
  have hG_conv : centralGapG Au ρ ρ ≤ max (centralGapG Au rl rl) (centralGapG Au ru ru) := by
    by_cases hrl_ru : rl = ru
    · have hρ_eq : ρ = rl := le_antisymm (hρ_mem.2.trans_eq hrl_ru.symm) hρ_mem.1
      rw [hρ_eq]; exact le_max_left _ _
    · have hlt : rl < ru := lt_of_le_of_ne (hρ_mem.1.trans hρ_mem.2) hrl_ru
      set θ : ℝ := (ρ - rl) / (ru - rl)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hρ_mem.1) (sub_pos.mpr hlt).le
      have h1mθ0 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hρ_mem.2 rl)
        linarith
      have hcomb_ρ : (1 - θ) * rl + θ * ru = ρ := by
        dsimp [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hc := (convexOn_centralGapG_at_r hAu0).2 hrl_nn (hrl_nn.trans hlt.le) h1mθ0 hθ0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb_ρ] at hc
      have hmx1 := le_max_left (centralGapG Au rl rl) (centralGapG Au ru ru)
      have hmx2 := le_max_right (centralGapG Au rl rl) (centralGapG Au ru ru)
      nlinarith only [hc, hmx1, hmx2, hθ0, h1mθ0]
  have hG_max_nn : 0 ≤ max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
    (centralGapG_at_r_nonneg hAu0 hrl_nn).trans (le_max_left _ _)
  have hcent_bound : 3 * (ρ * G.charge1 g - G.charge2 g) ≤
      3 * mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) := by
    rw [hcent_eq]
    have h1 : m * centralGapG A B ρ ≤ m * max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
      mul_le_mul_of_nonneg_left (hG_at_r.trans hG_conv) hm_pos.le
    have h2 : m * max (centralGapG Au rl rl) (centralGapG Au ru ru) ≤
        mu * max (centralGapG Au rl rl) (centralGapG Au ru ru) :=
      mul_le_mul_of_nonneg_right hmu hG_max_nn
    linarith
  let G_pos := F.restrict s
  let G_neg := F.restrict sᶜ
  have hp_out : ρ * G_pos.J1 - G_pos.J2 ≤ ((max (ρ - B) 0) ^ 2 / 8) * centralTPos P B := by
    have hp1 : Tendsto (fun u : Finset s => ∑ i ∈ u, G_pos.charge1 i) atTop (𝓝 G_pos.J1) :=
      (G_pos.summable_charge1 hP h4).hasSum
    have hp2 : Tendsto (fun u : Finset s => ∑ i ∈ u, G_pos.charge2 i) atTop (𝓝 G_pos.J2) :=
      (G_pos.summable_charge2 hP h5).hasSum
    refine le_of_tendsto ((hp1.const_mul ρ).sub hp2) (Eventually.of_forall fun u => ?_)
    have hf := pos_outer_completed_square_finite hP hA_pos.le hB_pos.le hgap_meas
      (G_pos.toFinite u) (fun i => i.val.property)
    rwa [G_pos.gapJ1_toFinite, G_pos.gapJ2_toFinite] at hf
  have hn_out : ρ * G_neg.J1 - G_neg.J2 ≤ ((R_neg - rl) ^ 2 / 8) * centralTNeg P A := by
    have hn1 : Tendsto (fun u : Finset ↥(sᶜ) => ∑ j ∈ u, G_neg.charge1 j) atTop (𝓝 G_neg.J1) :=
      (G_neg.summable_charge1 hP h4).hasSum
    have hn2 : Tendsto (fun u : Finset ↥(sᶜ) => ∑ j ∈ u, G_neg.charge2 j) atTop (𝓝 G_neg.J2) :=
      (G_neg.summable_charge2 hP h5).hasSum
    refine le_of_tendsto ((hn1.const_mul ρ).sub hn2) (Eventually.of_forall fun u => ?_)
    have hf := neg_outer_completed_square_finite hP hA_pos.le hB_pos.le hgap_meas
      (G_neg.toFinite u) (fun j => by
        refine ⟨(boundedSupportGap_endpoints_of_ae_mem_Icc hsupp j.val.val.val).1, ?_⟩
        change G.v j.val.val.val ≤ -A
        rcases G.other_gap_side (fun k => k.left_lt_right) j.val.val.property with hh | hh
        · exact hh.trans_eq (neg_neg g.left).symm
        · exact False.elim (j.val.property hh)) hρ_mem.1
    rwa [G_neg.gapJ1_toFinite, G_neg.gapJ2_toFinite] at hf
  have hkp_le : (max (ρ - B) 0) ^ 2 ≤ (max (ru - Bl) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub hρ_mem.2 hBl_le) le_rfl) 2
  have hp_mul : (max (ρ - B) 0) ^ 2 * centralTPos P B ≤ (max (ru - Bl) 0) ^ 2 * centralTPos P B :=
    mul_le_mul_of_nonneg_right hkp_le hTp_nn
  change 3 * (ρ * G.J1 - G.J2) ≤ _
  rw [hsplit1, hsplit2]
  change 3 * (ρ * (G.charge1 g + (G_pos.J1 + G_neg.J1)) -
    (G.charge2 g + (G_pos.J2 + G_neg.J2))) ≤ _
  linarith [hcent_bound, hp_out, hn_out, hp_mul]

end BerryEsseen

end
