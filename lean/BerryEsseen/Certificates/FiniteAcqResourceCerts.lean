module

public import BerryEsseen.Certificates.FiniteAcqInitCerts
public import BerryEsseen.Certificates.FiniteCountCerts
public import BerryEsseen.Probability.Floor47CellEngine
public import BerryEsseen.Probability.Floor40CentralCoarse
public import BerryEsseen.Analysis.BetaMomentCap
import all BerryEsseen.Probability.Floor47CellEngine
import all BerryEsseen.Probability.Floor40CentralCoarse
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-! Soundness of panel contractions, coverage and the transfer to count bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

open Floor47CellEngine Floor40CentralCoarse Floor40LeftResources

/-! ## 1. Rational / `SInt` Cast Bridges, Conditional-Noise Support, and Unique Central Gap -/

theorem uratToRat_cast (u : URat) : (uratToRat u : ℝ) = u.toReal := by
  unfold uratToRat URat.toReal
  push_cast; rfl

theorem sratToRat_cast (s : SRat) : (sratToRat s : ℝ) = s.toReal := by
  unfold sratToRat SRat.toReal
  split_ifs <;> push_cast <;> rfl

theorem sintLeRat_sound {s : SInt} {q : ℚ} (h : sintLeRat s q = true) :
    s.toReal ≤ (q : ℝ) := by
  simp only [sintLeRat, decide_eq_true_eq] at h
  have hcast : ((s.toInt : ℚ) : ℝ) ≤ ((q * (prawitzGridScale : ℚ) : ℚ) : ℝ) :=
    (Rat.cast_le (K := ℝ)).2 h
  push_cast at hcast
  have hsc : (0 : ℝ) < (prawitzGridScale : ℝ) := by unfold prawitzGridScale; positivity
  unfold SInt.toReal
  exact (div_le_iff₀ hsc).2 hcast

/-- Conditional sign-noise support intervals from an a.e. closed interval `Icc (-L) U` and
a central support gap `g`. Retains atoms at `-L`, `U`, `g.left`, and `g.right`. -/
theorem signNoise_support_of_ae_mem_Icc {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {L U : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-L) U)
    (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right) :
    let p := (P (Ioi 0) : ℝ)
    let d := Mixture.signGap P
    let a₀ := p + g.left / d
    let a₁ := (1 - p) - g.right / d
    0 ≤ a₀ ∧ 0 ≤ a₁ ∧ a₀ + a₁ = 1 - (g.right - g.left) / d ∧
      (∀ᵐ u ∂Mixture.negativeSignNoise P, u ∈ Icc (-(L / d - p)) a₀) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, u ∈ Icc (-a₁) (U / d - (1 - p))) := by
  let p := (P (Ioi 0) : ℝ)
  let d := Mixture.signGap P
  let a₀ := p + g.left / d
  let a₁ := (1 - p) - g.right / d
  have hd : 0 < d := Mixture.signGap_pos hP
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using g.measure_gap)
  simp only [neg_neg] at hgap
  have hbase : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-L) U ∧ (x ≤ g.left ∨ g.right ≤ x) :=
    hsupp.and hgap
  have restrict_to (S : Set ℝ) (hS : P S ≠ 0) :
      ∀ᵐ x ∂(Mixture.partitionComponent P S : Measure ℝ),
        x ∈ Icc (-L) U ∧ (x ≤ g.left ∨ g.right ≤ x) := by
    rw [Mixture.partitionComponent_eq_inv_mass_smul P S hS]
    exact Measure.ae_smul_measure (ae_restrict_of_ae hbase) _
  have hc : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  have hb₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ∈ Icc (-(L / d - p)) a₀ := by
    unfold Mixture.negativeSignNoise Mixture.partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
    filter_upwards [restrict_to (Ioi 0)ᶜ hP.sign_partition_masses_ne_zero.2,
      Mixture.ae_mem_partitionComponent P (Ioi 0)ᶜ measurableSet_Ioi.compl
        hP.sign_partition_masses_ne_zero.2] with x hx hs
    have hx0 : x ≤ 0 := not_lt.mp hs
    have hxl := hx.2.resolve_right (not_le.mpr (hx0.trans_lt hgR))
    have haff : (x - Mixture.signCenter P) / d = x / d + p := by rw [hc]; field_simp; ring
    change (x - Mixture.signCenter P) / d ∈ Icc _ _
    rw [haff]
    have hm := div_le_div_of_nonneg_right hx.1.1 hd.le
    rw [neg_div] at hm
    exact ⟨by linarith only [hm], by dsimp [a₀]; linarith only [div_le_div_of_nonneg_right hxl hd.le]⟩
  have hb₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ∈ Icc (-a₁) (U / d - (1 - p)) := by
    unfold Mixture.positiveSignNoise Mixture.partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
    filter_upwards [restrict_to (Ioi 0) hP.sign_partition_masses_ne_zero.1,
      Mixture.ae_mem_partitionComponent P (Ioi 0) measurableSet_Ioi
        hP.sign_partition_masses_ne_zero.1] with x hx hs
    have hx0 : 0 < x := hs
    have hxr := hx.2.resolve_left (not_le.mpr (hgL.trans hx0))
    have haff : (x - (Mixture.signCenter P + d)) / d = x / d - (1 - p) := by
      rw [hc]; field_simp; ring
    change (x - (Mixture.signCenter P + d)) / d ∈ Icc _ _
    rw [haff]
    exact ⟨by dsimp [a₁]; linarith only [div_le_div_of_nonneg_right hxr hd.le],
      by linarith only [div_le_div_of_nonneg_right hx.1.2 hd.le]⟩
  have h₀ := integral_mono_ae (Mixture.signNoises_integrable hP).1 (integrable_const a₀)
    (hb₀.mono fun _ hx => hx.2)
  have h₁ := integral_mono_ae (integrable_const (-a₁)) (Mixture.signNoises_integrable hP).2
    (hb₁.mono fun _ hx => hx.1)
  rw [(Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at h₀
  rw [(Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at h₁
  exact ⟨h₀, by linarith only [h₁], by ring, hb₀, hb₁⟩

private theorem conditionalVariance_eq_budget_ratio {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    totalCondVariance P = Mixture.signNoiseBudget P /
      ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + Mixture.signNoiseBudget P) := by
  let p := (P (Ioi 0) : ℝ)
  have hq : (P (Ioi 0)ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hq' : (P (Ioi 0)ᶜ : ℝ) = 1 - p := by linarith only [hq]
  have hgap := Mixture.signGap_sq_mul_variance hP
  rw [hq'] at hgap
  have hv : 0 < p * (1 - p) + Mixture.signNoiseBudget P :=
    add_pos_of_pos_of_nonneg
      (mul_one_sub_pos_of_mem_Ioo hP.real_positive_weight_mem_Ioo)
      (Mixture.signNoiseBudget_nonneg P)
  rw [hP.totalCondVariance_eq_signGap_sq_mul_budget, eq_div_iff hv.ne']
  linear_combination (Mixture.signNoiseBudget P) * hgap

private theorem normInward_sum_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) :
    negNormInward P (-g.left) + posNormInward P g.right =
      1 - (g.right - g.left) / Mixture.signGap P := by
  unfold negNormInward posNormInward negCentralInward posCentralInward negSignMeanMag posSignMeanMag
  field_simp [(Mixture.signGap_pos hP).ne']; ring

private theorem unique_central_gap_of_defect_lt {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {D : ℚ}
    (hD : supportGapDefect P ≤ (D : ℝ))
    (hD_lt : D < (3162 / 1000 : ℚ) - 1) :
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  have hD_ltR : (D : ℝ) < (3162 / 1000 : ℝ) - 1 := by
    have hc := (Rat.cast_lt (K := ℝ)).2 hD_lt
    push_cast at hc; exact hc
  have hσ : (3162 / 1000 : ℝ) ≤ Real.sqrt 10 := by linarith only [certConstSqrt10_lower]
  have hσr := mul_le_mul_of_nonneg_left hP.thirdAbsoluteMoment_ge_one
    (by linarith only [hσ] : 0 ≤ Real.sqrt 10 - 1)
  exact hP.existsUnique_central_gap_of_small_supportGapDefect (by linarith only [hD, hD_ltR, hσ, hσr])

/-! ## 2. `FiniteGeomFrame` Soundness (`gapHi` Identity & Coupled / Uncoupled Steps) -/

def FiniteGeomEncloses (P : ProbabilityMeasure ℝ) (g : BoundedSupportGap P)
    (s : FiniteGeomFrame) : Prop :=
  totalCondVariance P ≤ (s.theta : ℝ) ∧
    negNormInward P (-g.left) + posNormInward P g.right ≤ (s.inward : ℝ) ∧
    (s.al : ℝ) ≤ -g.left ∧ (s.bl : ℝ) ≤ g.right

theorem finiteGeomFrame_last_valid {e : CentralGeomEnv} {rNeg rPos : ℚ} :
    ∀ (f : FiniteGeomFrame) (rest : List (FiniteGeomFrame × Bool)),
      FiniteGeomFrame.accepted e rNeg rPos f rest = true →
      (FiniteGeomFrame.last f rest).valid e rNeg rPos = true
  | f, [], h => h
  | _, (t, _) :: rest, h => by
      simp only [FiniteGeomFrame.accepted, Bool.and_eq_true] at h
      exact finiteGeomFrame_last_valid t rest h.2

private theorem finiteGeomFrame_gap {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {g : BoundedSupportGap P} (hL : g.left < 0) (hR : 0 < g.right)
    {e : CentralGeomEnv} (he : e.Valid = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (e.pl : ℝ) (e.pu : ℝ))
    {rNeg rPos : ℚ} {s : FiniteGeomFrame}
    (hs : s.valid e rNeg rPos = true) (hEnc : FiniteGeomEncloses P g s) :
    (s.gapLo : ℝ) ≤ Real.sqrt ((1 - (s.theta : ℝ)) / (e.vHi : ℝ)) ∧
    (s.gapLo : ℝ) ≤ Mixture.signGap P ∧
    (s.gapHi : ℝ) * ((e.pl : ℝ) - (s.inward : ℝ)) ≤ -g.left ∧
    (s.gapLo : ℝ) * (1 - (e.pu : ℝ) - (s.inward : ℝ)) ≤ g.right := by
  have hvmax := central_geom_variance_le he hp
  simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at he
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hs
  obtain ⟨hpl, _, hpu, _, _, _, _, _, _, _, _⟩ := he
  obtain ⟨_, hθ1, hin0, _, hgLo0, hgHi0, _, _, _, _, hsqLo, hgapHi_chk⟩ := hs
  let p := (P (Ioi 0) : ℝ)
  let d := Mixture.signGap P
  let a := negNormInward P (-g.left)
  let b := posNormInward P g.right
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by exact_mod_cast hpl : (0 : ℝ) < e.pl).trans_le hp.1,
      hp.2.trans_lt (by exact_mod_cast hpu)⟩
  have hpq := mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hsqLoR : (s.gapLo : ℝ) ^ 2 * (e.vHi : ℝ) ≤ 1 - (s.theta : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hsqLo
  have hθR : (s.theta : ℝ) < 1 := by exact_mod_cast hθ1
  have hgLoR : 0 < (s.gapLo : ℝ) := by exact_mod_cast hgLo0
  have hgHiR : 0 < (s.gapHi : ℝ) := by exact_mod_cast hgHi0
  have hin0R : 0 ≤ (s.inward : ℝ) := by exact_mod_cast hin0
  have hroot := (Real.le_sqrt hgLoR.le (div_nonneg (by linarith only [hθR]) (hpq.trans_le hvmax).le)).2
    ((le_div_iff₀ (hpq.trans_le hvmax)).2 hsqLoR)
  have hid := hP.one_sub_totalCondVariance_eq
  change 1 - totalCondVariance P = d ^ 2 * p * (1 - p) at hid
  have hprod := ((mul_le_mul_of_nonneg_left hvmax (sq_nonneg (s.gapLo : ℝ))).trans hsqLoR).trans
    (sub_le_sub_left hEnc.1 1)
  have hdsq := le_of_mul_le_mul_right
    (show (s.gapLo : ℝ) ^ 2 * (p * (1 - p)) ≤ d ^ 2 * (p * (1 - p)) by linarith only [hprod, hid])
    hpq
  have hd0 : 0 < d := Mixture.signGap_pos hP
  have hd := (sq_le_sq₀ hgLoR.le hd0.le).1 hdsq
  obtain ⟨_, _, ha, hb, _⟩ := hP.supportGapDefect_ge_joint_and_simultaneous g hL hR
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have ha' : d * (p - a) = -g.left := by
    have hd_ne : Mixture.signGap P ≠ 0 := hd0.ne'
    dsimp [d, p, a, negNormInward, negCentralInward, negSignMeanMag]
    field_simp [hd_ne]; ring
  have hb' : d * (1 - p - b) = g.right := by
    have hd_ne : Mixture.signGap P ≠ 0 := hd0.ne'
    dsimp [d, p, b, posNormInward, posCentralInward, posSignMeanMag]
    field_simp [hd_ne]; ring
  have hap : 0 ≤ p - a :=
    nonneg_of_mul_nonneg_right (show 0 ≤ d * (p - a) by rw [ha']; exact (neg_pos.mpr hL).le) hd0
  have hbp : 0 ≤ 1 - p - b :=
    nonneg_of_mul_nonneg_right (show 0 ≤ d * (1 - p - b) by rw [hb']; exact hR.le) hd0
  have hsum : a + b ≤ (s.inward : ℝ) := hEnc.2.1
  have hpos_bound : (s.gapLo : ℝ) * (1 - (e.pu : ℝ) - (s.inward : ℝ)) ≤ g.right :=
    (mul_le_mul_of_nonneg_left (by linarith only [hp.2, hsum, ha] :
      1 - (e.pu : ℝ) - s.inward ≤ 1 - p - b) hgLoR.le).trans
      ((mul_le_mul_of_nonneg_right hd hbp).trans_eq hb')
  refine ⟨hroot, hd, ?_, hpos_bound⟩
  by_cases hpu_half : e.pu ≤ 1 / 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half)] at hgapHi_chk
    rcases le_or_gt ((e.pl : ℝ) - (s.inward : ℝ)) 0 with hnp | hpos_pli
    · exact (mul_nonpos_of_nonneg_of_nonpos hgHiR.le hnp).trans (neg_pos.mpr hL).le
    · have hpuR : (e.pu : ℝ) ≤ 1 / 2 := by
        have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
        rw [← h12]; exact Rat.cast_le.mpr hpu_half
      have hsqHiR : (s.gapHi : ℝ) ^ 2 * ((e.pl : ℝ) * (1 - (e.pl : ℝ))) ≤ 1 - (s.theta : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hgapHi_chk
        push_cast at hc; exact hc
      have hhi_le_d : (s.gapHi : ℝ) ^ 2 * ((e.pl : ℝ) * (1 - (e.pl : ℝ))) ≤ d ^ 2 * (p * (1 - p)) := by
        have h1 := hsqHiR.trans (sub_le_sub_left hEnc.1 1)
        linarith only [h1, hid]
      set I : ℝ := (s.inward : ℝ)
      set plR : ℝ := (e.pl : ℝ)
      have hpoly_id : (p - I) ^ 2 * (plR * (1 - plR)) - (plR - I) ^ 2 * (p * (1 - p)) =
          (p - plR) * ((p * plR - I ^ 2) * (1 - p - plR) + p * plR * (p + plR - 2 * I)) := by ring
      have hppl_ge : I ^ 2 ≤ p * plR := by
        have hid2 : p * plR - I ^ 2 = (p - I) * plR + I * (plR - I) := by ring
        have h1 : 0 ≤ p - I := by linarith only [hp.1, hpos_pli]
        have h2 : 0 ≤ plR := by linarith only [hin0R, hpos_pli]
        nlinarith only [hid2, h1, h2, hin0R, hpos_pli]
      have hpoly_nn : 0 ≤ (p - I) ^ 2 * (plR * (1 - plR)) - (plR - I) ^ 2 * (p * (1 - p)) := by
        rw [hpoly_id]
        have h1 : 0 ≤ p - plR := sub_nonneg.mpr hp.1
        have h2 : 0 ≤ p * plR - I ^ 2 := sub_nonneg.mpr hppl_ge
        have h3 : 0 ≤ 1 - p - plR := by linarith only [hp.1, hp.2, hpuR]
        have h4 : 0 ≤ p * plR := mul_nonneg hp_ioo.1.le (by linarith only [hin0R, hpos_pli])
        have h5 : 0 ≤ p + plR - 2 * I := by linarith only [hp.1, hpos_pli]
        exact mul_nonneg h1 (add_nonneg (mul_nonneg h2 h3) (mul_nonneg h4 h5))
      have hmul1 := mul_le_mul_of_nonneg_left (sub_nonneg.mp hpoly_nn) (sq_nonneg (s.gapHi : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_right hhi_le_d (sq_nonneg (p - I))
      have hsq_cmp : ((s.gapHi : ℝ) * (plR - I)) ^ 2 * (p * (1 - p)) ≤
          (d * (p - I)) ^ 2 * (p * (1 - p)) := by
        calc ((s.gapHi : ℝ) * (plR - I)) ^ 2 * (p * (1 - p))
            = (s.gapHi : ℝ) ^ 2 * ((plR - I) ^ 2 * (p * (1 - p))) := by ring
          _ ≤ (s.gapHi : ℝ) ^ 2 * ((p - I) ^ 2 * (plR * (1 - plR))) := hmul1
          _ = ((s.gapHi : ℝ) ^ 2 * (plR * (1 - plR))) * (p - I) ^ 2 := by ring
          _ ≤ (d ^ 2 * (p * (1 - p))) * (p - I) ^ 2 := hmul2
          _ = (d * (p - I)) ^ 2 * (p * (1 - p)) := by ring
      have hsq_le := le_of_mul_le_mul_right hsq_cmp hpq
      have hlin_le : (s.gapHi : ℝ) * (plR - I) ≤ d * (p - I) :=
        (sq_le_sq₀ (mul_nonneg hgHiR.le hpos_pli.le)
          (mul_nonneg hd0.le (by linarith only [hp.1, hpos_pli]))).1 hsq_le
      have hpI_le : p - I ≤ p - a := by linarith only [hsum, hb]
      exact hlin_le.trans ((mul_le_mul_of_nonneg_left hpI_le hd0.le).trans_eq ha')
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half)] at hgapHi_chk
    rw [hgapHi_chk]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hp.1, hsum, hb] :
      (e.pl : ℝ) - s.inward ≤ p - a) hgLoR.le).trans
      ((mul_le_mul_of_nonneg_right hd hap).trans_eq ha')

private theorem finiteGeomFrame_step_sound {P : ProbabilityMeasure ℝ} {g : BoundedSupportGap P}
    (hP : StandardizedLaw P) (hL : g.left < 0) (hR : 0 < g.right)
    {e : CentralGeomEnv} (he : e.Valid = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (e.pl : ℝ) (e.pu : ℝ))
    (hD : supportGapDefect P ≤ (e.D : ℝ))
    {rNeg rPos : ℚ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNeg : ℝ)) (rPos : ℝ))
    {s t : FiniteGeomFrame} {useC : Bool}
    (hst : s.step e rNeg rPos t useC = true) (hEnc : FiniteGeomEncloses P g s) :
    FiniteGeomEncloses P g t := by
  have he_saved := he
  simp only [FiniteGeomFrame.step, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨hsV, _⟩, hth_ok⟩, hal, hbl, hi_pos, hI⟩ := hst
  obtain ⟨hroot, hd_lo, hneg_b, hpos_b⟩ := finiteGeomFrame_gap hP hL hR he_saved hp hsV hEnc
  have hsV' := hsV
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hsV'
  obtain ⟨_, hs_th1, _, hs_in1, hgLo0, _, hs_al0, hs_bl0, hrN0, hrP0, _, _⟩ := hsV'
  simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at he
  obtain ⟨hpl0, _, hpu1, _, _, _, _, _, _, hres0, _⟩ := he
  have hal_t : (t.al : ℝ) ≤ -g.left := by
    have halR : (t.al : ℝ) ≤ max (s.al : ℝ) ((s.gapHi : ℝ) * ((e.pl : ℝ) - (s.inward : ℝ))) := by
      simpa using (Rat.cast_le (K := ℝ)).2 hal
    exact halR.trans (max_le hEnc.2.2.1 hneg_b)
  have hbl_t : (t.bl : ℝ) ≤ g.right := by
    have hblR : (t.bl : ℝ) ≤ max (s.bl : ℝ) ((s.gapLo : ℝ) * (1 - (e.pu : ℝ) - (s.inward : ℝ))) := by
      simpa using (Rat.cast_le (K := ℝ)).2 hbl
    exact hblR.trans (max_le hEnc.2.2.2 hpos_b)
  let base : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (s.bl : ℝ))
    (3 * (3162277660 / 1000000000 + 3) * (s.al : ℝ))
  have hb : base ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEnc.2.2.2
        (by exact_mod_cast hs_bl0.le) (by positivity))
    · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEnc.2.2.1
        (by exact_mod_cast hs_al0.le) (by positivity))
  have hres0R : 0 ≤ (e.reserve : ℝ) := by exact_mod_cast hres0
  let iPrice : ℝ := 6 * (1 - (s.theta : ℝ)) * (s.gapLo : ℝ) * (1 - (s.inward : ℝ))
  let vPrice : ℝ := base - (3 / 2 : ℝ) * (e.reserve : ℝ)
  have hι : iPrice ≤ 6 * (1 - (s.theta : ℝ)) *
      Real.sqrt ((1 - (s.theta : ℝ)) / (e.vHi : ℝ)) * (1 - (s.inward : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by
      have : (s.theta : ℝ) < 1 := by exact_mod_cast hs_th1
      linarith only [this])) (by
      have : (s.inward : ℝ) ≤ 1 := by exact_mod_cast hs_in1
      linarith only [this])
  obtain ⟨ha0, hb0, _, _, hbudget⟩ := hP.linear_defect_budget_of_central_gap g hL hR hres0R
    (central_geom_reserve_le he_saved hp) (central_geom_variance_le he_saved hp)
    hEnc.2.1 (by exact_mod_cast hs_in1) (by exact_mod_cast hs_th1) hEnc.1 hb hι le_rfl
  change (e.reserve : ℝ) + iPrice * (negNormInward P (-g.left) + posNormInward P g.right) +
      vPrice * totalCondVariance P ≤ supportGapDefect P at hbudget
  have ha_sum0 : 0 ≤ negNormInward P (-g.left) + posNormInward P g.right := add_nonneg ha0 hb0
  have hi_posR : 0 < iPrice := by
    have h1 := (Rat.cast_lt (K := ℝ)).2 hi_pos
    push_cast at h1; exact h1
  have hIR : (e.D : ℝ) - e.reserve ≤ iPrice * t.inward := by
    have h1 := (Rat.cast_le (K := ℝ)).2 hI
    push_cast at h1; exact h1
  have hin_t : negNormInward P (-g.left) + posNormInward P g.right ≤ (t.inward : ℝ) := by
    cases useC
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth_ok
      have hv_posR : 0 < vPrice := by
        have h1 := (Rat.cast_lt (K := ℝ)).2 hth_ok.1; push_cast at h1; exact h1
      apply le_of_mul_le_mul_left (a := iPrice) _ hi_posR
      linarith only [hbudget, hD, hIR, mul_nonneg hv_posR.le (totalCondVariance_nonneg P)]
    · simp only [↓reduceIte, decide_eq_true_eq] at hth_ok
      have hv_posR : 0 < vPrice := by
        have h1 := (Rat.cast_lt (K := ℝ)).2 hth_ok.2.1; push_cast at h1; exact h1
      apply le_of_mul_le_mul_left (a := iPrice) _ hi_posR
      linarith only [hbudget, hD, hIR, mul_nonneg hv_posR.le (totalCondVariance_nonneg P)]
  refine ⟨?_, hin_t, hal_t, hbl_t⟩
  cases useC
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hth_ok
    have hv_posR : 0 < vPrice := by
      have h1 := (Rat.cast_lt (K := ℝ)).2 hth_ok.1; push_cast at h1; exact h1
    have hTR : (e.D : ℝ) - e.reserve ≤ vPrice * t.theta := by
      have h1 := (Rat.cast_le (K := ℝ)).2 hth_ok.2; push_cast at h1; exact h1
    apply le_of_mul_le_mul_left (a := vPrice) _ hv_posR
    linarith only [hbudget, hD, hTR, mul_nonneg hi_posR.le ha_sum0]
  · simp only [↓reduceIte, decide_eq_true_eq] at hth_ok
    obtain ⟨_, hv_pos, ho0_pos, ho1_pos, hBg_pos, hres_le_D, hratio_le⟩ := hth_ok
    have hv_posR : 0 < vPrice := by
      have h1 := (Rat.cast_lt (K := ℝ)).2 hv_pos; push_cast at h1; exact h1
    let p := (P (Ioi 0) : ℝ)
    let d := Mixture.signGap P
    let sAct := Mixture.signNoiseBudget P
    have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
    have hd_pos : 0 < d := Mixture.signGap_pos hP
    have hgLoR : 0 < (s.gapLo : ℝ) := by exact_mod_cast hgLo0
    obtain ⟨hna0, hna1, hna_eq, hno0, hno1⟩ := signNoise_support_of_ae_mem_Icc hP hsupp g hL hR
    let o0R : ℝ := (rNeg : ℝ) / (s.gapLo : ℝ) - (e.pl : ℝ)
    let o1R : ℝ := (rPos : ℝ) / (s.gapLo : ℝ) - (1 - (e.pu : ℝ))
    let BgR : ℝ := max o0R o1R * max (e.pu : ℝ) (1 - (e.pl : ℝ))
    have ho0R_pos : 0 < o0R := by
      have h1 := (Rat.cast_lt (K := ℝ)).2 ho0_pos; push_cast at h1; exact h1
    have ho1R_pos : 0 < o1R := by
      have h1 := (Rat.cast_lt (K := ℝ)).2 ho1_pos; push_cast at h1; exact h1
    have hBgR_pos : 0 < BgR := by
      have h1 := (Rat.cast_lt (K := ℝ)).2 hBg_pos; push_cast at h1; exact h1
    have ho0_ge : (rNeg : ℝ) / d - p ≤ o0R := by
      have hdiv := div_le_div_of_nonneg_left (by exact_mod_cast hrN0.le : (0 : ℝ) ≤ rNeg) hgLoR hd_lo
      dsimp [o0R]; linarith only [hdiv, hp.1]
    have ho1_ge : (rPos : ℝ) / d - (1 - p) ≤ o1R := by
      have hdiv := div_le_div_of_nonneg_left (by exact_mod_cast hrP0.le : (0 : ℝ) ≤ rPos) hgLoR hd_lo
      dsimp [o1R]; linarith only [hdiv, hp.2]
    have hm_strip : max o0R o1R ≥ 0 := ho0R_pos.le.trans (le_max_left _ _)
    have hno0' : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ∈ Icc (-max o0R o1R) (p + g.left / d) :=
      hno0.mono fun u hu => ⟨by linarith only [hu.1, ho0_ge, le_max_left o0R o1R], hu.2⟩
    have hno1' : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ∈ Icc (-((1 - p) - g.right / d)) (max o0R o1R) :=
      hno1.mono fun u hu => ⟨hu.1, hu.2.trans (ho1_ge.trans (le_max_right o0R o1R))⟩
    have hsAct_Bg : sAct ≤ BgR * (negNormInward P (-g.left) + posNormInward P g.right) := by
      rw [normInward_sum_eq hP g, ← hna_eq]
      apply hP.signNoiseBudget_le_mul_inward hm_strip hna0 hna1 hm_strip hno0' hno1'
      have hmass : (P (Ioi 0)ᶜ : ℝ) + p = 1 := by
        dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
      dsimp [BgR]; rw [mul_comm (max o0R o1R)]
      exact max_le
        (mul_le_mul_of_nonneg_right ((by linarith only [hmass, hp.1] : (P (Ioi 0)ᶜ : ℝ) ≤ 1 - e.pl).trans
          (le_max_right _ _)) hm_strip)
        (mul_le_mul_of_nonneg_right (hp.2.trans (le_max_left _ _)) hm_strip)
    have hip_bound : (iPrice / BgR) * sAct ≤
        iPrice * (negNormInward P (-g.left) + posNormInward P g.right) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hBgR_pos]
      have hm := mul_le_mul_of_nonneg_left hsAct_Bg hi_posR.le
      linarith only [hm, show iPrice * (BgR * (negNormInward P (-g.left) + posNormInward P g.right)) =
        iPrice * (negNormInward P (-g.left) + posNormInward P g.right) * BgR by ring]
    have hvmax := central_geom_variance_le he_saved hp
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by exact_mod_cast hpl0 : (0 : ℝ) < e.pl).trans_le hp.1,
        hp.2.trans_lt (by exact_mod_cast hpu1)⟩
    have hpq : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp_ioo
    have hvHi_pos : 0 < (e.vHi : ℝ) := hpq.trans_le hvmax
    have hθ_ratio := conditionalVariance_eq_budget_ratio hP
    have hden_ne : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + Mixture.signNoiseBudget P ≠ 0 :=
      (add_pos_of_pos_of_nonneg hpq hsAct_nn).ne'
    have hpq_ne : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) ≠ 0 := hpq.ne'
    have h1m_th : 1 - totalCondVariance P = p * (1 - p) / (p * (1 - p) + sAct) := by
      rw [hθ_ratio]; dsimp only [p, sAct]; field_simp [hden_ne]; ring
    have hvp_bound : (vPrice * (1 - (s.theta : ℝ)) / (e.vHi : ℝ)) * sAct ≤
        vPrice * totalCondVariance P := by
      have h1ms_pos : 0 < 1 - (s.theta : ℝ) := by
        have : (s.theta : ℝ) < 1 := by exact_mod_cast hs_th1
        linarith only [this]
      have hstep1 : (1 - (s.theta : ℝ)) / (e.vHi : ℝ) ≤ (1 - totalCondVariance P) / (p * (1 - p)) :=
        (div_le_div_of_nonneg_left h1ms_pos.le hpq hvmax).trans
          (div_le_div_of_nonneg_right (sub_le_sub_left hEnc.1 1) hpq.le)
      have hstep2 : (1 - totalCondVariance P) / (p * (1 - p)) = 1 / (p * (1 - p) + sAct) := by
        rw [h1m_th, div_div, mul_comm _ (p * (1 - p)), ← div_div, div_self hpq.ne']
      rw [hstep2] at hstep1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 hv_posR.le) hsAct_nn
      rw [hθ_ratio]
      linarith only [hm, show vPrice * ((1 - (s.theta : ℝ)) / (e.vHi : ℝ)) * sAct =
        (vPrice * (1 - (s.theta : ℝ)) / (e.vHi : ℝ)) * sAct by ring,
        show vPrice * (1 / (p * (1 - p) + sAct)) * sAct =
        vPrice * (sAct / (p * (1 - p) + sAct)) by ring]
    let denR : ℝ := iPrice / BgR + vPrice * (1 - (s.theta : ℝ)) / (e.vHi : ℝ)
    have hdenR_pos : 0 < denR := by
      have : 0 < 1 - (s.theta : ℝ) := by
        have : (s.theta : ℝ) < 1 := by exact_mod_cast hs_th1
        linarith only [this]
      dsimp [denR]; positivity
    let sNewR : ℝ := ((e.D : ℝ) - (e.reserve : ℝ)) / denR
    have hsAct_le_sNew : sAct ≤ sNewR := by
      rw [le_div_iff₀ hdenR_pos]
      dsimp [denR]
      linarith only [hip_bound, hvp_bound, hbudget, hD]
    have hsNew_nn : 0 ≤ sNewR := hsAct_nn.trans hsAct_le_sNew
    let sLoR : ℝ := min ((e.pl : ℝ) * (1 - (e.pl : ℝ))) ((e.pu : ℝ) * (1 - (e.pu : ℝ)))
    have hsLo_le_pq : sLoR ≤ p * (1 - p) := (rightExclusion_mul_one_sub_bounds hp).1
    have hsLo_pos : 0 < sLoR := by
      have hplR : (0 : ℝ) < e.pl := by exact_mod_cast hpl0
      have hpu1R : (e.pu : ℝ) < 1 := by exact_mod_cast hpu1
      have hpluR : (e.pl : ℝ) ≤ e.pu := hp.1.trans hp.2
      exact lt_min (mul_pos hplR (by linarith only [hpluR, hpu1R]))
        (mul_pos (hplR.trans_le hpluR) (sub_pos.mpr hpu1R))
    have hmon_ratio : sAct / (p * (1 - p) + sAct) ≤ sNewR / (sLoR + sNewR) := by
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hpq hsAct_nn)
        (add_pos_of_pos_of_nonneg hsLo_pos hsNew_nn)]
      have hid_r : sNewR * (p * (1 - p) + sAct) - sAct * (sLoR + sNewR) =
          sNewR * (p * (1 - p) - sLoR) + sLoR * (sNewR - sAct) := by ring
      have hnn_r : 0 ≤ sNewR * (p * (1 - p) - sLoR) + sLoR * (sNewR - sAct) :=
        add_nonneg (mul_nonneg hsNew_nn (sub_nonneg.mpr hsLo_le_pq))
          (mul_nonneg hsLo_pos.le (sub_nonneg.mpr hsAct_le_sNew))
      linarith only [hid_r, hnn_r]
    have hrat_cast : sNewR / (sLoR + sNewR) ≤ (t.theta : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).2 hratio_le
      dsimp only [sNewR, denR, sLoR, iPrice, vPrice, base, BgR, o0R, o1R]
      push_cast at hc; exact hc
    rw [hθ_ratio]
    exact hmon_ratio.trans hrat_cast

theorem finiteGeomFrame_accepted_sound {P : ProbabilityMeasure ℝ} {g : BoundedSupportGap P}
    (hP : StandardizedLaw P) (hL : g.left < 0) (hR : 0 < g.right)
    {e : CentralGeomEnv} (he : e.Valid = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (e.pl : ℝ) (e.pu : ℝ))
    (hD : supportGapDefect P ≤ (e.D : ℝ))
    {rNeg rPos : ℚ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNeg : ℝ)) (rPos : ℝ)) :
    ∀ (f : FiniteGeomFrame) (rest : List (FiniteGeomFrame × Bool)),
      FiniteGeomFrame.accepted e rNeg rPos f rest = true →
      FiniteGeomEncloses P g f →
      FiniteGeomEncloses P g (FiniteGeomFrame.last f rest)
  | f, [], _, hE => hE
  | f, (t, useC) :: rest, hacc, hE => by
      simp only [FiniteGeomFrame.accepted, Bool.and_eq_true] at hacc
      exact finiteGeomFrame_accepted_sound hP hL hR he hp hD hsupp t rest hacc.2
        (finiteGeomFrame_step_sound hP hL hR he hp hD hsupp hacc.1 hE)

private theorem finite_f0_encloses {P : ProbabilityMeasure ℝ} {g : BoundedSupportGap P}
    (hP : StandardizedLaw P) (hL : g.left < 0) (hR : 0 < g.right)
    {e : CentralGeomEnv} (he : e.Valid = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (e.pl : ℝ) (e.pu : ℝ))
    (hD : supportGapDefect P ≤ (e.D : ℝ))
    {f0 : FiniteGeomFrame}
    (hal0 : 0 < f0.al) (hbl0 : 0 < f0.bl)
    (hal : (f0.al : ℝ) ≤ -g.left) (hbl : (f0.bl : ℝ) ≤ g.right)
    (hv0 : 0 < min (3 * (3162277660 / 1000000000 + 1) * f0.bl)
        (3 * (3162277660 / 1000000000 + 3) * f0.al) - (3 / 2 : ℚ) * e.reserve)
    (hth0 : e.D - e.reserve ≤ (min (3 * (3162277660 / 1000000000 + 1) * f0.bl)
        (3 * (3162277660 / 1000000000 + 3) * f0.al) - (3 / 2 : ℚ) * e.reserve) * f0.theta)
    (hin0 : f0.inward = 1 ∨ e.D ≤ 4 * min f0.al f0.bl * f0.inward) :
    FiniteGeomEncloses P g f0 := by
  have he_saved := he
  simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at he
  have hres0R : 0 ≤ (e.reserve : ℝ) := by exact_mod_cast he.2.2.2.2.2.2.2.2.2.1
  let base0 : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (f0.bl : ℝ))
    (3 * (3162277660 / 1000000000 + 3) * (f0.al : ℝ))
  have hb0 : base0 ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hbl
        (by exact_mod_cast hbl0.le : (0 : ℝ) ≤ f0.bl)
        (by positivity))
    · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hal
        (by exact_mod_cast hal0.le) (by positivity))
  have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
    rw [normInward_sum_eq hP g]
    have hdiv_nn : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
      div_nonneg (sub_nonneg.mpr (hL.trans hR).le) (Mixture.signGap_pos hP).le
    linarith only [hdiv_nn]
  let vPrice0 : ℝ := base0 - (3 / 2 : ℝ) * (e.reserve : ℝ)
  have hv0R : 0 < vPrice0 := by
    have hc := (Rat.cast_lt (K := ℝ)).2 hv0; push_cast at hc; exact hc
  have hth0R : (e.D : ℝ) - e.reserve ≤ vPrice0 * f0.theta := by
    have hc := (Rat.cast_le (K := ℝ)).2 hth0; push_cast at hc; exact hc
  obtain ⟨_, _, _, _, hbud0⟩ := hP.linear_defect_budget_of_central_gap g hL hR
    (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := vPrice0)
    hres0R (central_geom_reserve_le he_saved hp) (central_geom_variance_le he_saved hp)
    ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hb0 (by norm_num) le_rfl
  have hθ_enc : totalCondVariance P ≤ (f0.theta : ℝ) := by
    apply le_of_mul_le_mul_left (a := vPrice0) _ hv0R
    linarith only [hbud0, hD, hth0R]
  have hin_enc : negNormInward P (-g.left) + posNormInward P g.right ≤ (f0.inward : ℝ) := by
    rcases hin0 with heq1 | h4min
    · rw [heq1, Rat.cast_one]; exact ha_le1
    · let rMin : ℝ := min (f0.al : ℝ) (f0.bl : ℝ)
      have hrMin_pos : 0 < rMin := lt_min (by exact_mod_cast hal0) (by exact_mod_cast hbl0)
      have hfrac := hP.central_gap_inward_fraction_price g hL hR hrMin_pos.le
        ((min_le_left _ _).trans hal) ((min_le_right _ _).trans hbl)
      rw [← normInward_sum_eq hP g] at hfrac
      have h4R : (e.D : ℝ) ≤ 4 * rMin * (f0.inward : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 h4min; push_cast at hc; exact hc
      apply le_of_mul_le_mul_left (a := 4 * rMin) _ (by positivity)
      linarith only [hfrac, hD, h4R]
  exact ⟨hθ_enc, hin_enc, hal, hbl⟩

/-! ## 3. `finiteConstATight`, `FinitePanelStep.moment`, and `checkPanelFourierMode_sound` -/

def finiteConstATight (c : Floor47Cell) (s : CentralSqrtCert) (m : CentralMomentCell)
    (P0 : ℚ) (ρ : ℝ) : ℝ :=
  let sm1 : ℝ := 3162277660 / 1000000000 - 1
  let sp1 : ℝ := 3162277660 / 1000000000 + 1
  let outer : ℝ := (3 / 8 : ℝ) *
    (max 0 (ρ - (c.bl : ℝ)) ^ 2 * min ((c.D : ℝ) / 2) ((m.dout : ℝ) / sm1) +
      ((c.R : ℝ) - ρ) ^ 2 * min ((c.D : ℝ) / sp1) ((m.dout : ℝ) / sp1))
  let wLo : ℝ := (3 + 3162277660 / 1000000000 : ℝ) * ρ / 2 + (m.gl : ℝ) - (c.D : ℝ) / 2
  let wHi : ℝ := (3 + 3162277661 / 1000000000 : ℝ) * ρ / 2 + (m.gu : ℝ) - (P0 : ℝ) / 2
  let lead : ℝ := jointProductUpper (m.betaLo : ℝ) (m.betaHi : ℝ) wLo wHi
  lead +
    3 * centralEnvelopeG (c.al : ℝ) (s.vNeg : ℝ) (c.bl : ℝ) (s.vPos : ℝ) (m.ml : ℝ) (m.mu : ℝ) ρ +
    outer + ρ ^ 3 / 4 - ρ / 2 -
    signedCellDefectLower (m.rmin : ℝ) (m.Rho : ℝ) (m.betaLo : ℝ) (m.betaHi : ℝ)
      (m.gl : ℝ) (m.gu : ℝ) ^ 2 / 4

private theorem finiteConstATight_le_cast (c : Floor47Cell) (s : CentralSqrtCert)
    (m : CentralMomentCell) (P0 ρ : ℚ) :
    finiteConstATight c s m P0 (ρ : ℝ) ≤ (finiteConstATightQ c s m P0 ρ : ℝ) := by
  unfold finiteConstATight finiteConstATightQ
  have hG := centralEnvelopeG_le_cast c.al s.vNeg c.bl s.vPos m.ml m.mu ρ
  have hj := jointProductUpperQ_cast m.betaLo m.betaHi
    ((3 + 3162277660 / 1000000000) * ρ / 2 + m.gl - c.D / 2)
    ((3 + 3162277661 / 1000000000) * ρ / 2 + m.gu - P0 / 2)
  have hs := signedCellDefectLowerQ_cast m.rmin m.Rho m.betaLo m.betaHi m.gl m.gu
  push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] at hj ⊢
  rw [hj, hs]; linarith only [hG]

/-- The positive part is convex, and squaring is increasing and convex on the positive ray. -/
private theorem convex_max_zero_sub_sq {a b x y bl : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max 0 (a * x + b * y - bl) ^ 2 ≤ a * max 0 (x - bl) ^ 2 + b * max 0 (y - bl) ^ 2 := by
  have hlin : max 0 (a * x + b * y - bl) ≤ a * max 0 (x - bl) + b * max 0 (y - bl) := by
    refine max_le (by positivity) ?_
    have hx := le_max_right (0 : ℝ) (x - bl)
    have hy := le_max_right (0 : ℝ) (y - bl)
    calc a * x + b * y - bl = a * x + b * y - (a + b) * bl := by rw [hab, one_mul]
      _ = a * (x - bl) + b * (y - bl) := by ring
      _ ≤ a * max 0 (x - bl) + b * max 0 (y - bl) := by gcongr
  have hsq : max 0 (a * x + b * y - bl) ^ 2 ≤ (a * max 0 (x - bl) + b * max 0 (y - bl)) ^ 2 :=
    (sq_le_sq₀ (le_max_left _ _) (by positivity)).2 hlin
  refine hsq.trans ?_
  have hx : max 0 (x - bl) ∈ Ici (0 : ℝ) := le_max_left _ _
  have hy : max 0 (y - bl) ∈ Ici (0 : ℝ) := le_max_left _ _
  simpa only [smul_eq_mul] using (convexOn_pow 2).2 hx hy ha hb hab

private theorem finiteConstATight_convexOn (c : Floor47Cell) (s : CentralSqrtCert)
    (m : CentralMomentCell) (P0 : ℚ) (hD0 : 0 ≤ (c.D : ℝ)) (hdout0 : 0 ≤ (m.dout : ℝ)) :
    ConvexOn ℝ (Ici (0 : ℝ)) (finiteConstATight c s m P0) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hG := (convexOn_centralEnvelopeG (c.al : ℝ) (s.vNeg : ℝ) (c.bl : ℝ) (s.vPos : ℝ)
    (m.ml : ℝ) (m.mu : ℝ)).2 (mem_univ x) (mem_univ y) ha hb hab
  have h3 := (convexOn_pow 3).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hG h3 ⊢
  set sm1 : ℝ := 3162277660 / 1000000000 - 1
  set sp1 : ℝ := 3162277660 / 1000000000 + 1
  have hconv_pos := convex_max_zero_sub_sq (x := x) (y := y) (bl := (c.bl : ℝ)) ha hb hab
  have hsq_conv : ((c.R : ℝ) - (a * x + b * y)) ^ 2 ≤
      a * ((c.R : ℝ) - x) ^ 2 + b * ((c.R : ℝ) - y) ^ 2 := by
    have hid : a * ((c.R : ℝ) - x) ^ 2 + b * ((c.R : ℝ) - y) ^ 2 -
        ((c.R : ℝ) - (a * x + b * y)) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * ((c.R : ℝ) - x) ^ 2 + b * ((c.R : ℝ) - y) ^ 2 - ((c.R : ℝ) - (a * x + b * y)) ^ 2
          = (a + b) * (a * ((c.R : ℝ) - x) ^ 2 + b * ((c.R : ℝ) - y) ^ 2) -
            ((a + b) * (c.R : ℝ) - (a * x + b * y)) ^ 2 := by rw [hab, one_mul, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith only [hid, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hc1 : 0 ≤ (3 / 8 : ℝ) * min ((c.D : ℝ) / 2) ((m.dout : ℝ) / sm1) := by
    have : 0 < sm1 := by dsimp [sm1]; norm_num
    positivity
  have hc2 : 0 ≤ (3 / 8 : ℝ) * min ((c.D : ℝ) / sp1) ((m.dout : ℝ) / sp1) := by
    have : 0 < sp1 := by dsimp [sp1]; norm_num
    positivity
  have ho1 := mul_le_mul_of_nonneg_left hconv_pos hc1
  have ho2 := mul_le_mul_of_nonneg_left hsq_conv hc2
  let wLo (z : ℝ) : ℝ := (3 + 3162277660 / 1000000000 : ℝ) * z / 2 + (m.gl : ℝ) - (c.D : ℝ) / 2
  let wHi (z : ℝ) : ℝ := (3 + 3162277661 / 1000000000 : ℝ) * z / 2 + (m.gu : ℝ) - (P0 : ℝ) / 2
  let jpu (z : ℝ) : ℝ := jointProductUpper (m.betaLo : ℝ) (m.betaHi : ℝ) (wLo z) (wHi z)
  have hwLo_aff : wLo (a * x + b * y) = a * wLo x + b * wLo y := by
    calc wLo (a * x + b * y)
        = (3 + 3162277660 / 1000000000 : ℝ) * (a * x + b * y) / 2 +
            (a + b) * ((m.gl : ℝ) - (c.D : ℝ) / 2) := by dsimp [wLo]; rw [hab]; ring
      _ = a * wLo x + b * wLo y := by dsimp [wLo]; ring
  have hwHi_aff : wHi (a * x + b * y) = a * wHi x + b * wHi y := by
    calc wHi (a * x + b * y)
        = (3 + 3162277661 / 1000000000 : ℝ) * (a * x + b * y) / 2 +
            (a + b) * ((m.gu : ℝ) - (P0 : ℝ) / 2) := by dsimp [wHi]; rw [hab]; ring
      _ = a * wHi x + b * wHi y := by dsimp [wHi]; ring
  have hjpu_conv : jpu (a * x + b * y) ≤ a * jpu x + b * jpu y := by
    dsimp only [jpu]; unfold jointProductUpper
    rw [hwLo_aff, hwHi_aff]
    have hll : (m.betaLo : ℝ) * (a * wLo x + b * wLo y) ≤ a * jpu x + b * jpu y := by
      have h1 : (m.betaLo : ℝ) * wLo x ≤ jpu x := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : (m.betaLo : ℝ) * wLo y ≤ jpu y := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        show (m.betaLo : ℝ) * (a * wLo x + b * wLo y) =
          a * ((m.betaLo : ℝ) * wLo x) + b * ((m.betaLo : ℝ) * wLo y) by ring]
    have hlh : (m.betaLo : ℝ) * (a * wHi x + b * wHi y) ≤ a * jpu x + b * jpu y := by
      have h1 : (m.betaLo : ℝ) * wHi x ≤ jpu x := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : (m.betaLo : ℝ) * wHi y ≤ jpu y := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        show (m.betaLo : ℝ) * (a * wHi x + b * wHi y) =
          a * ((m.betaLo : ℝ) * wHi x) + b * ((m.betaLo : ℝ) * wHi y) by ring]
    have hhl : (m.betaHi : ℝ) * (a * wLo x + b * wLo y) ≤ a * jpu x + b * jpu y := by
      have h1 : (m.betaHi : ℝ) * wLo x ≤ jpu x := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : (m.betaHi : ℝ) * wLo y ≤ jpu y := (le_max_left _ _).trans (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        show (m.betaHi : ℝ) * (a * wLo x + b * wLo y) =
          a * ((m.betaHi : ℝ) * wLo x) + b * ((m.betaHi : ℝ) * wLo y) by ring]
    have hhh : (m.betaHi : ℝ) * (a * wHi x + b * wHi y) ≤ a * jpu x + b * jpu y := by
      have h1 : (m.betaHi : ℝ) * wHi x ≤ jpu x := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : (m.betaHi : ℝ) * wHi y ≤ jpu y := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        show (m.betaHi : ℝ) * (a * wHi x + b * wHi y) =
          a * ((m.betaHi : ℝ) * wHi x) + b * ((m.betaHi : ℝ) * wHi y) by ring]
    exact max_le (max_le hll hlh) (max_le hhl hhh)
  set C0 := signedCellDefectLower (m.rmin : ℝ) (m.Rho : ℝ) (m.betaLo : ℝ) (m.betaHi : ℝ)
    (m.gl : ℝ) (m.gu : ℝ) ^ 2 / 4
  have hC0 : C0 = a * C0 + b * C0 := by rw [← add_mul, hab, one_mul]
  have hlin : -(a * x + b * y) / 2 = a * (-x / 2) + b * (-y / 2) := by ring
  unfold finiteConstATight
  dsimp only [jpu, wLo, wHi, C0, sm1, sp1] at hjpu_conv hC0 ho1 ho2 ⊢
  linarith only [hjpu_conv, hG, h3, ho1, ho2, hC0, hlin]

private theorem finiteConstATight_bound {c : Floor47Cell} {s : CentralSqrtCert}
    {m : CentralMomentCell} {P0 : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt c s = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hP0 : (P0 : ℝ) ≤ supportGapDefect P)
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right)
    (hm : MomentEnclosesAt m P)
    (hrmin1 : 1 ≤ m.rmin)
    (hm_dout : m.dout = (momentCellAt c s).dout) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      finiteConstATight c s m P0 (thirdAbsoluteMoment P) := by
  have hR0 : 0 ≤ (c.R : ℝ) := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hs
    exact_mod_cast (by linarith only [hs.2.2.1] : (0 : ℚ) ≤ c.R)
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  obtain ⟨hA_le, hB_le, hdout_le⟩ :=
    gap_endpoints_and_charge_at hP hs hp hD hθ_act g hgL hgR hAg hBg
  rw [← hm_dout] at hdout_le
  have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hA_mem : -g.left ∈ Icc (c.al : ℝ) (s.vNeg : ℝ) := ⟨hAg, hA_le⟩
  have hB_mem : g.right ∈ Icc (c.bl : ℝ) (s.vPos : ℝ) := ⟨hBg, hB_le⟩
  let G := boundedSupportGaps P
  let F := G.restrict {i | i ≠ g}
  let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
  have hsplit1 : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
    split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
  have hsplit2 : G.J2 = G.charge2 g + ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2) :=
    split_gap_sum G.charge2 (G.summable_charge2 hP h5) g s_pos
  have hcent_eq : thirdAbsoluteMoment P * G.charge1 g - G.charge2 g =
      halfAbsMean P * centralGapG (-g.left) g.right (thirdAbsoluteMoment P) := by
    simpa [G, GapFamily.charge1, GapFamily.charge2, GapFamily.tau, boundedSupportGaps] using
      (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).2.2
  have hcent_le : 3 * (thirdAbsoluteMoment P * G.charge1 g - G.charge2 g) ≤
      3 * centralEnvelopeG (c.al : ℝ) (s.vNeg : ℝ) (c.bl : ℝ) (s.vPos : ℝ)
        (m.ml : ℝ) (m.mu : ℝ) (thirdAbsoluteMoment P) := by
    rw [hcent_eq]
    exact mul_le_mul_of_nonneg_left
      (centralGapG_mul_le_centralEnvelopeG hA_mem hB_mem hm.halfAbs (thirdAbsoluteMoment P))
      (by norm_num)
  have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
    fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
  have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
      (F.restrict s_posᶜ).v i ≤ g.left := by
    intro i
    refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
    rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
    · exact hh
    · exact False.elim (i.property hh)
  have hout := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
    (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
  dsimp only at hout
  have hmax_sq : max (thirdAbsoluteMoment P - g.right) 0 ^ 2 ≤
      max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) ^ 2 := by
    have h1 : max (thirdAbsoluteMoment P - g.right) 0 ≤ max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) :=
      max_le (by linarith only [hBg, le_max_right (0 : ℝ) (thirdAbsoluteMoment P - (c.bl : ℝ))])
        (le_max_left _ _)
    exact (sq_le_sq₀ (le_max_right _ _) (le_max_left _ _)).2 h1
  have houter_le : 3 * (thirdAbsoluteMoment P * ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) -
        ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2)) ≤
      (3 / 8 : ℝ) * (max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) ^ 2 *
          min ((c.D : ℝ) / 2) ((m.dout : ℝ) / (3162277660 / 1000000000 - 1)) +
        ((c.R : ℝ) - thirdAbsoluteMoment P) ^ 2 *
          min ((c.D : ℝ) / (3162277660 / 1000000000 + 1))
            ((m.dout : ℝ) / (3162277660 / 1000000000 + 1))) := by
    have hcD0 : 0 ≤ (c.D : ℝ) := hP.supportGapDefect_nonneg.trans hD
    have hm_dout0 : 0 ≤ (m.dout : ℝ) := by
      have hgm := hP.central_gap_moment_bounds hA0 hgR.le (measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas)
      have hσ : (1 : ℝ) ≤ Real.sqrt 10 := by linarith only [certConstSqrt10_lower]
      exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hσ) hgm.2.2.1)
        (mul_nonneg (by positivity) hgm.2.2.2.1)).trans hdout_le
    have hm1 := mul_le_mul_of_nonneg_right hmax_sq (by
      have : (0 : ℝ) < 3162277660 / 1000000000 - 1 := by norm_num
      positivity : 0 ≤ min ((c.D : ℝ) / 2) ((m.dout : ℝ) / (3162277660 / 1000000000 - 1)))
    linarith only [hout.2, hm1]
  have hkq := hP.neg_kqMoment_le_max_cubicLoss h5
  have hdef_id : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * signedSecondMoment P * thirdSignedMoment P / 2 =
      signedSecondMoment P *
        ((3 + Real.sqrt 10) * thirdAbsoluteMoment P / 2 + thirdSignedMoment P -
          supportGapDefect P / 2) := by
    have hd_def : supportGapDefect P =
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
    rw [hd_def]; ring
  set wAct := (3 + Real.sqrt 10) * thirdAbsoluteMoment P / 2 + thirdSignedMoment P -
    supportGapDefect P / 2
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hw_lo : (3 + 3162277660 / 1000000000 : ℝ) * thirdAbsoluteMoment P / 2 +
      (m.gl : ℝ) - (c.D : ℝ) / 2 ≤ wAct := by
    have hm_s := mul_le_mul_of_nonneg_right
      (by linarith only [certConstSqrt10_lower] : (3 + 3162277660 / 1000000000 : ℝ) ≤ 3 + Real.sqrt 10)
      hρ_nn
    dsimp [wAct]; linarith only [hm_s, hm.gamma.1, hD]
  have hw_hi : wAct ≤ (3 + 3162277661 / 1000000000 : ℝ) * thirdAbsoluteMoment P / 2 +
      (m.gu : ℝ) - (P0 : ℝ) / 2 := by
    have hm_s := mul_le_mul_of_nonneg_right
      (by linarith only [certConstSqrt10_upper] : 3 + Real.sqrt 10 ≤ (3 + 3162277661 / 1000000000 : ℝ))
      hρ_nn
    dsimp [wAct]; linarith only [hm_s, hm.gamma.2, hP0]
  have hlead := mul_le_jointProductUpper hm.beta.1 hm.beta.2 hw_lo hw_hi
  have hrmin_nn : 0 ≤ (m.rmin : ℝ) := by exact_mod_cast (by linarith only [hrmin1] : (0 : ℚ) ≤ m.rmin)
  have hloss := hP.signedCellDefect_sq_div_four_le_loss hrmin_nn hm.rho hm.beta hm.gamma
  have hJ1_eq : supportGapJ1 P = G.J1 := rfl
  have hJ2_eq : supportGapJ2 P = G.J2 := rfl
  have hcomb : 3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P =
      3 * (thirdAbsoluteMoment P * G.charge1 g - G.charge2 g) +
        3 * (thirdAbsoluteMoment P * ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) -
          ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2)) := by
    rw [hJ1_eq, hJ2_eq, hsplit1, hsplit2]; ring
  unfold finiteConstATight
  linarith only [hdef_id, hlead, hcent_le, houter_le, hcomb, hkq, hloss]

private theorem cell_P0_le_defect {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt c s = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right) :
    let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
      (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
    (((6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi * dist ^ 2 : ℚ) : ℝ) ≤
      supportGapDefect P := by
  dsimp only
  simp only [sqrtValidAt, decide_eq_true_eq] at hs
  obtain ⟨_, hsHi_eq, _, _, _, _, _, _, _, hθ13, _, _, _,
    _, _, hsHi0, hsHi_sq, _, _, _, _, _, _, hth32_0, hth32_sq, _, _, _, _⟩ := hs
  let p := (P (Ioi 0) : ℝ)
  have hθ1R : (c.theta : ℝ) ≤ 1 :=
    (by simpa using (Rat.cast_le (K := ℝ)).2 hθ13 : (c.theta : ℝ) ≤ 1 / 3).trans (by norm_num)
  have hs_le_real := rightExclusion_mul_one_sub_bounds hp
  have hs_le_hi : p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1, h2⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1), Rat.cast_le.mp (by rw [h12]; exact h2)⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]
        norm_num
    rw [h2]; exact hs_le_real.2
  have hsqrtHi_le : Real.sqrt (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hsHi0.le)).2 (by exact_mod_cast hsHi_sq)
  have hstar : (4 - 3162277661 / 1000000000 : ℝ) / 2 ≤ pstar ∧
      pstar ≤ (4 - 3162277660 / 1000000000 : ℝ) / 2 := by
    unfold pstar; constructor <;> linarith only [certConstSqrt10_lower, certConstSqrt10_upper]
  let distR : ℝ := max 0 (max ((4 - (3162277661 / 1000000000 : ℝ)) / 2 - (c.pu : ℝ))
    ((c.pl : ℝ) - (4 - (3162277660 / 1000000000 : ℝ)) / 2))
  have hdist_le : distR ≤ |p - pstar| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · linarith only [hstar.1, hp.2, neg_le_abs (p - pstar)]
    · linarith only [hstar.2, hp.1, le_abs_self (p - pstar)]
  have hθ32_r : (s.thetaThreeHalves : ℝ) ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) := by
    have hsq : (s.thetaThreeHalves : ℝ) ^ 2 ≤ (1 - (c.theta : ℝ)) ^ 3 := by exact_mod_cast hth32_sq
    have h1mc : 0 ≤ 1 - (c.theta : ℝ) := by linarith only [hθ1R]
    have hr := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - (c.theta : ℝ)) 3,
      ← Real.rpow_mul h1mc, show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num] at hr
  have hP0_le := bernoulli_reserve_with_theta_le hP hθ_act hθ1R hs_le_hi
    (by exact_mod_cast hsHi0) hsqrtHi_le (by exact_mod_cast hth32_0) hθ32_r
    (le_max_left _ _) hdist_le
  rw [rpow_three_halves_eq_mul_sqrt (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)] at hP0_le
  have h0 := (hP.residual_defect_budget_of_central_gap g (neg_pos.mpr hgL) hgR le_rfl le_rfl
    hP0_le le_rfl).2.2
  push_cast
  linarith only [h0]

private theorem finitePanelStep_moment_encloses {st : FinitePanelStep}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt st.cell st.sqrtCert = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (st.Rmax : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hD : supportGapDefect P ≤ (st.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (st.lastFrame.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (st.lastFrame.al : ℝ) ≤ -g.left ∧ (st.lastFrame.bl : ℝ) ≤ g.right)
    (hrlBox : (st.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st.ruBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st.etacBox : ℝ)) :
    MomentEnclosesAt st.moment P := by
  have hm0 := momentCellAt_encloses hP hs hS hp hD hθ_act hgap
  let c := st.cell
  let s := st.sqrtCert
  let m0 := momentCellAt c s
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  have hrho_lo : (st.moment.rmin : ℝ) ≤ thirdAbsoluteMoment P := by
    have : st.moment.rmin = max m0.rmin st.rlBox := rfl
    rw [this, Rat.cast_max]; exact max_le hm0.rho.1 hrlBox
  have hrho_hi : thirdAbsoluteMoment P ≤ (st.moment.Rho : ℝ) := by
    have : st.moment.Rho = min m0.Rho st.ruBox := rfl
    rw [this, Rat.cast_min]; exact le_min hm0.rho.2 hruBox
  have hM : fourthMoment P ≤ (st.moment.M : ℝ) := by
    have : st.moment.M = min m0.M st.McBox := rfl
    rw [this, Rat.cast_min]; exact le_min hm0.fourth hMcBox
  have hgl : (st.moment.gl : ℝ) ≤ thirdSignedMoment P := by
    have : st.moment.gl = max m0.gl ((316 / 100 : ℚ) * st.moment.rmin - 3 - st.D) := rfl
    rw [this, Rat.cast_max]
    refine max_le hm0.gamma.1 ?_
    have hdef : supportGapDefect P =
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
    have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
      hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
    have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
      (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
    have hrmin_nn : 0 ≤ (st.moment.rmin : ℝ) := by
      have hm0_1 : (1 : ℚ) ≤ m0.rmin := le_max_left _ _
      have h1 : (1 : ℝ) ≤ (m0.rmin : ℝ) := by exact_mod_cast hm0_1
      have h2 : (m0.rmin : ℝ) ≤ (st.moment.rmin : ℝ) := by
        have heq : st.moment.rmin = max m0.rmin st.rlBox := rfl
        rw [heq, Rat.cast_max]; exact le_max_left _ _
      linarith only [h1, h2]
    have hrho_mul := mul_le_mul hsq10 hrho_lo hrmin_nn (Real.sqrt_nonneg _)
    push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
  have hgu : thirdSignedMoment P ≤ (st.moment.gu : ℝ) := by
    have : st.moment.gu = min m0.gu st.moment.Rho := rfl
    rw [this, Rat.cast_min]
    exact le_min hm0.gamma.2
      ((le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hrho_hi))
  have habs_g : |thirdSignedMoment P| ≤ (st.moment.g : ℝ) := by
    have : st.moment.g = max (-st.moment.gl) st.moment.gu := rfl
    rw [this, Rat.cast_max, Rat.cast_neg]
    exact abs_le.mpr
      ⟨by linarith only [hgl, le_max_left (-(st.moment.gl : ℝ)) (st.moment.gu : ℝ)],
       hgu.trans (le_max_right _ _)⟩
  have heta : fifthAbsoluteMoment P ≤ (st.moment.eta : ℝ) := by
    have : st.moment.eta = min m0.eta (min st.etacBox (st.Rmax * st.moment.M)) := rfl
    rw [this, Rat.cast_min, Rat.cast_min]
    refine le_min hm0.fifth (le_min hetacBox ?_)
    have hR0 : 0 ≤ (st.Rmax : ℝ) := by
      simp only [sqrtValidAt, decide_eq_true_eq] at hs
      exact_mod_cast (by linarith only [hs.2.2.1] : (0 : ℚ) ≤ c.R)
    have h5_le_4 : fifthAbsoluteMoment P ≤ (st.Rmax : ℝ) * fourthMoment P := by
      unfold fifthAbsoluteMoment fourthMoment
      rw [← integral_const_mul]
      refine integral_mono_ae h5 (h4.const_mul _) ?_
      filter_upwards [hS] with x hx
      have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
      rw [hx5]; exact mul_le_mul_of_nonneg_right hx (by positivity)
    push_cast; exact h5_le_4.trans (mul_le_mul_of_nonneg_left hM hR0)
  have homega : supportGapOmega P ∈ Icc (st.moment.ulo : ℝ) (st.moment.uhi : ℝ) := by
    let gammaLQ : ℚ := max 0 (max st.moment.gl (-st.moment.gu))
    have h4_ge_gl : 1 + (gammaLQ : ℝ) ^ 2 ≤ fourthMoment P := by
      have hpear := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
      have hγL_abs : (gammaLQ : ℝ) ≤ |thirdSignedMoment P| := by
        dsimp only [gammaLQ]; push_cast
        exact max_le (abs_nonneg _)
          (max_le (hgl.trans (le_abs_self _)) ((neg_le_neg hgu).trans (neg_le_abs _)))
      have hγL_nn : 0 ≤ (gammaLQ : ℝ) := by dsimp only [gammaLQ]; push_cast; exact le_max_left _ _
      have hsq : (gammaLQ : ℝ) ^ 2 ≤ thirdSignedMoment P ^ 2 := by
        rw [← sq_abs (thirdSignedMoment P)]
        exact (sq_le_sq₀ hγL_nn (abs_nonneg _)).2 hγL_abs
      linarith only [hpear, hsq]
    have h4_ge_rmin : (st.moment.rmin : ℝ) ^ 2 ≤ fourthMoment P := by
      have hrmin_nn : 0 ≤ (st.moment.rmin : ℝ) := by
        have hm0_1 : (1 : ℚ) ≤ m0.rmin := le_max_left _ _
        have h1 : (1 : ℝ) ≤ (m0.rmin : ℝ) := by exact_mod_cast hm0_1
        have h2 : (m0.rmin : ℝ) ≤ (st.moment.rmin : ℝ) := by
          have heq : st.moment.rmin = max m0.rmin st.rlBox := rfl
          rw [heq, Rat.cast_max]; exact le_max_left _ _
        linarith only [h1, h2]
      have hsq : (st.moment.rmin : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
        (sq_le_sq₀ hrmin_nn hP.thirdAbsoluteMoment_pos.le).2 hrho_lo
      linarith only [hsq, hP.fourthMoment_sub_rho_sq_nonneg h4]
    have hm4_lo : ((max (st.moment.rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) ≤ fourthMoment P := by
      push_cast; exact max_le h4_ge_rmin h4_ge_gl
    -- Direct `j1Lo ≤ supportGapJ1 P ≤ j1Hi` proof matching `momentCellAt`:
    have hs_saved := hs
    simp only [sqrtValidAt, decide_eq_true_eq] at hs
    obtain ⟨_, _, hR2, _, _, _, _, _, _, _, hal0, hbl0, _,
      _, _, hsHi0, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
    have hR0 : 0 ≤ (c.R : ℝ) := by exact_mod_cast (by linarith only [hR2] : (0 : ℚ) ≤ c.R)
    obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
    obtain ⟨g_m, _, _, _, _, _⟩ := hm0.gap
    obtain ⟨hA_le, hB_le, hdout_le⟩ :=
      gap_endpoints_and_charge_at hP hs_saved hp hD hθ_act g hgL hgR hAg hBg
    have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
    have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
      simpa only [neg_neg] using g.measure_gap
    let G := boundedSupportGaps P
    let F := G.restrict {i | i ≠ g}
    let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
    have hsplit_sum : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
      split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
    have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
      fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
    have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
        (F.restrict s_posᶜ).v i ≤ g.left := by
      intro i
      refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
      rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
      · exact hh
      · exact False.elim (i.property hh)
    have hout_charge := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
      (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
    dsimp only at hout_charge
    have hcent_eq : G.charge1 g = halfAbsMean P * centralGapP1 (-g.left) g.right := by
      simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
        (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).1
    have halR : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
    have hblR : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
    have hP1_lo := centralGapP1_ge_rect_min halR hblR ⟨hAg, hA_le⟩ ⟨hBg, hB_le⟩
    have hP1_hi := centralGapP1_le_clipped_max halR hblR ⟨hAg, hA_le⟩ ⟨hBg, hB_le⟩
    let p1 (A B : ℚ) : ℚ := B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6
    have hp1_eq : ∀ A B : ℚ, ((p1 A B : ℚ) : ℝ) = centralGapP1 (A : ℝ) (B : ℝ) := by
      intro A B; dsimp only [p1]; unfold centralGapP1; push_cast; ring
    let j1_c_loQ : ℚ := min (p1 c.al c.bl) (p1 s.vNeg c.bl)
    let j1_c_hiQ : ℚ := p1 (min (max s.vPos c.al) s.vNeg) s.vPos
    have hj1c_lo : (j1_c_loQ : ℝ) ≤ centralGapP1 (-g.left) g.right := by
      dsimp only [j1_c_loQ]; rw [Rat.cast_min, hp1_eq, hp1_eq]; exact hP1_lo
    have hj1c_hi : centralGapP1 (-g.left) g.right ≤ (j1_c_hiQ : ℝ) := by
      dsimp only [j1_c_hiQ]
      have : ((min (max s.vPos c.al) s.vNeg : ℚ) : ℝ) = min (max (s.vPos : ℝ) c.al) s.vNeg := by
        push_cast only [Rat.cast_min, Rat.cast_max]
      rw [hp1_eq, this]; exact hP1_hi
    have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
    have hcent_lo : min ((m0.ml : ℝ) * j1_c_loQ) ((m0.mu : ℝ) * j1_c_loQ) ≤ G.charge1 g := by
      rw [hcent_eq]
      rcases le_total 0 (j1_c_loQ : ℝ) with hc0 | hc0
      · exact (min_le_left _ _).trans (mul_le_mul hm0.halfAbs.1 hj1c_lo hc0 hm_nn)
      · exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_right hm0.halfAbs.2 hc0).trans
            (mul_le_mul_of_nonneg_left hj1c_lo hm_nn))
    have hcent_hi : G.charge1 g ≤ max 0 ((m0.mu : ℝ) * j1_c_hiQ) := by
      rw [hcent_eq]
      rcases le_total 0 (centralGapP1 (-g.left) g.right) with hp10 | hp10
      · exact (mul_le_mul hm0.halfAbs.2 hj1c_hi hp10
          (by exact_mod_cast hsHi0.le)).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hm_nn hp10).trans (le_max_left _ _)
    have hJ1_def : supportGapJ1 P = G.J1 := rfl
    have hJ1_bd := hP.supportGapJ1_bounds h4
    let j1LoQ : ℚ := m0.ulo - (max (m0.rmin ^ 2) (1 + (max 0 (max m0.gl (-m0.gu))) ^ 2) - 3) / 6
    let j1HiQ : ℚ := m0.uhi - (m0.M - 3) / 6
    have hj1Lo_eq : j1LoQ = max (-m0.M / 6)
        (min (m0.ml * j1_c_loQ) (m0.mu * j1_c_loQ) -
          min ((c.R / 4) * c.D) ((c.R / 2) * m0.dout / (3162277660 / 1000000000 + 1))) := by
      dsimp only [j1LoQ, m0, momentCellAt, p1, j1_c_loQ]; ring
    have hj1Hi_eq : j1HiQ = min (m0.M / 2)
        (max 0 (m0.mu * j1_c_hiQ) +
          min ((c.R / 4) * c.D) ((c.R / 2) * m0.dout / (3162277660 / 1000000000 - 1))) := by
      dsimp only [j1HiQ, m0, momentCellAt, p1, j1_c_hiQ]; ring
    have hJ1_lo0 : (j1LoQ : ℝ) ≤ supportGapJ1 P := by
      rw [hj1Lo_eq]
      push_cast only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_neg, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
      refine max_le (by linarith only [hJ1_bd.1, hm0.fourth]) ?_
      rw [hJ1_def, hsplit_sum]
      have hmin_lo : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          ((m0.dout : ℝ) / (3162277660 / 1000000000 + 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * (m0.dout : ℝ) / (3162277660 / 1000000000 + 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      dsimp only [m0, c, FinitePanelStep.cell] at hcent_lo hmin_lo hout_charge ⊢
      linarith only [hcent_lo, hout_charge.1.1, hmin_lo]
    have hJ1_hi0 : supportGapJ1 P ≤ (j1HiQ : ℝ) := by
      rw [hj1Hi_eq]
      push_cast only [Rat.cast_min, Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
        Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      refine le_min (by linarith only [hJ1_bd.2, hm0.fourth]) ?_
      rw [hJ1_def, hsplit_sum]
      have hmin_hi : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          ((m0.dout : ℝ) / (3162277660 / 1000000000 - 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * (m0.dout : ℝ) / (3162277660 / 1000000000 - 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      dsimp only [m0, c, FinitePanelStep.cell] at hcent_hi hmin_hi hout_charge ⊢
      linarith only [hcent_hi, hout_charge.1.2, hmin_hi]
    have hO_eq : supportGapOmega P = supportGapJ1 P + (fourthMoment P - 3) / 6 := rfl
    have hulo_def : st.moment.ulo = max (-st.moment.M / 6) j1LoQ +
        (max (st.moment.rmin ^ 2) (1 + gammaLQ ^ 2) - 3) / 6 := rfl
    have huhi_def : st.moment.uhi = min (st.moment.M / 2) j1HiQ + (st.moment.M - 3) / 6 := rfl
    rw [hO_eq, hulo_def, huhi_def]
    have hJ1_lo' : ((max (-st.moment.M / 6) j1LoQ : ℚ) : ℝ) ≤ supportGapJ1 P := by
      rw [Rat.cast_max]; exact max_le (by push_cast; linarith only [hJ1_bd.1, hM]) hJ1_lo0
    have hJ1_hi' : supportGapJ1 P ≤ ((min (st.moment.M / 2) j1HiQ : ℚ) : ℝ) := by
      rw [Rat.cast_min]; exact le_min (by push_cast; linarith only [hJ1_bd.2, hM]) hJ1_hi0
    constructor
    · rw [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
      linarith only [hJ1_lo', hm4_lo]
    · rw [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
      linarith only [hJ1_hi', hM]
  exact {
    rho := ⟨hrho_lo, hrho_hi⟩
    beta := hm0.beta
    fourth := hM
    gamma := ⟨hgl, hgu⟩
    abs_gamma := habs_g
    fifth := heta
    omega := homega
    halfAbs := hm0.halfAbs
    gap := hm0.gap
  }

/-- Soundness of `checkPanelFourierModeWithHCap` across both `.paired` and `.unpaired` modes for `n ≥ N`. -/
theorem checkPanelFourierModeWithHCap_sound {N n : Nat} {R M eta gl gu twoSLo gapSum kF sF : ℚ}
    {hcCapOpt : Option URat} {mode : FinitePanelFourierMode}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) (H : ℝ)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (R : ℝ))
    (hM : fourthMoment P ≤ (M : ℝ))
    (heta : fifthAbsoluteMoment P ≤ (eta : ℝ))
    (hγ : thirdSignedMoment P ∈ Icc (gl : ℝ) (gu : ℝ))
    (htwoS : (twoSLo : ℝ) ≤ 2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)))
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hgapSum : (gapSum : ℝ) ≤ -g.left + g.right)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hchk : checkPanelFourierModeWithHCap N R M eta gl gu twoSLo gapSum kF sF hcCapOpt mode = true) :
    0 ≤ (sF : ℝ) ∧ |fourierRemainderE P n H| ≤ (kF : ℝ) + (sF : ℝ) * |H| := by
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using g.measure_gap)
  cases mode with
  | paired Rmax Mc etac glU guU alpha dPair =>
    unfold checkPanelFourierModeWithHCap at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc_pos, hRm_p⟩, hMc_p⟩, het_p⟩, hgl_v⟩, hgu_v⟩, hal_p⟩, hdp_p⟩, hdec⟩, hpf_m⟩ := hchk
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hR_le, hM_le, heta_le, hgl_le, hgu_le, hal_le, hdp_le⟩ := hdec
    cases hpf : pairedFourierDIWithHCap N (DInterval.ofURat Rmax)
        (DInterval.ofURat Mc).hi (DInterval.ofURat etac).hi
        (DInterval.ofSRat glU).lo (DInterval.ofSRat guU).hi
        (DInterval.ofURat alpha).lo (DInterval.ofURat dPair).lo
        (hcCapSOptOf hcCapOpt) with
    | none => rw [hpf] at hpf_m; cases hpf_m
    | some pfPair =>
      rcases pfPair with ⟨kfS, sfS⟩
      rw [hpf, Bool.and_eq_true] at hpf_m
      have hkf_le := sintLeRat_sound hpf_m.1
      have hsf_le := sintLeRat_sound hpf_m.2
      have hRm_v := URat.valid_of_pos hRm_p
      have hMc_v := URat.valid_of_pos hMc_p
      have het_v := URat.valid_of_pos het_p
      have hal_v := URat.valid_of_pos hal_p
      have hdp_v := URat.valid_of_pos hdp_p
      have hS_rm : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rmax.toReal := by
        have hRR : (R : ℝ) ≤ Rmax.toReal := by rw [← uratToRat_cast]; exact_mod_cast hR_le
        exact hS.mono fun _ hx => hx.trans hRR
      have hM_mc : fourthMoment P ≤ (DInterval.ofURat Mc).hi.toReal :=
        (hM.trans (by rw [← uratToRat_cast]; exact_mod_cast hM_le)).trans
          (DInterval.mem_ofURat hMc_v).2
      have het_hi : fifthAbsoluteMoment P ≤ (DInterval.ofURat etac).hi.toReal :=
        (heta.trans (by rw [← uratToRat_cast]; exact_mod_cast heta_le)).trans
          (DInterval.mem_ofURat het_v).2
      have hγ_box : thirdSignedMoment P ∈
          Icc (DInterval.ofSRat glU).lo.toReal (DInterval.ofSRat guU).hi.toReal :=
        ⟨(DInterval.mem_ofSRat hgl_v).1.trans
          ((by rw [← sratToRat_cast]; exact_mod_cast hgl_le : glU.toReal ≤ (gl : ℝ)).trans hγ.1),
         hγ.2.trans ((by rw [← sratToRat_cast]; exact_mod_cast hgu_le : (gu : ℝ) ≤ guU.toReal).trans
          (DInterval.mem_ofSRat hgu_v).2)⟩
      have hal_lo : (DInterval.ofURat alpha).lo.toReal ≤
          2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) :=
        (DInterval.mem_ofURat hal_v).1.trans
          ((by rw [← uratToRat_cast]; exact_mod_cast hal_le : alpha.toReal ≤ (twoSLo : ℝ)).trans htwoS)
      have hdp_lo : (DInterval.ofURat dPair).lo.toReal ≤ -g.left + g.right :=
        (DInterval.mem_ofURat hdp_v).1.trans
          ((by rw [← uratToRat_cast]; exact_mod_cast hdp_le : dPair.toReal ≤ (gapSum : ℝ)).trans hgapSum)
      obtain ⟨_, hsf0, hrem⟩ := pairedFourierDIWithHCap_sound hP hNn H (DInterval.mem_ofURat hRm_v) hS_rm
        (neg_pos.mpr hgL) hgR hgap_ae hM_mc het_hi hγ_box hal_lo hdp_lo
        (hcCapSSound_of_hcCapSound hhc_pos hhc_cap) hpf
      exact ⟨hsf0.trans hsf_le, hrem.trans (add_le_add hkf_le (mul_le_mul_of_nonneg_right hsf_le (abs_nonneg H)))⟩
  | unpaired Rmax Mc gU etac alpha dPair =>
    unfold checkPanelFourierModeWithHCap at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhc_pos, hRm_p⟩, hMc_p⟩, hgU_v⟩, het_p⟩, hal_p⟩, hdp_p⟩, hdec⟩, hrest⟩ := hchk
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hR_le, hM_le, hg_le, heta_le, hal_le, hdp_le⟩ := hdec
    cases h6 : sixthDI N (DInterval.ofURat Rmax) (DInterval.ofURat Mc)
        (DInterval.ofURat gU) (DInterval.ofURat etac) with
    | none => rw [h6] at hrest; cases hrest
    | some lTriple =>
    cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | none => rw [h6, hsqN] at hrest; cases hrest
    | some sqrtNI =>
      rcases lTriple with ⟨l0Hi, lhHi, l2Hi⟩
      rw [h6, hsqN] at hrest
      let aI := DInterval.ofURat alpha
      have hrest := letFun_eq_elim hrest
      cases ha_pg : aI.posGuard with
      | false => rw [ha_pg] at hrest; cases hrest
      | true =>
      rw [ha_pg] at hrest
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      let mI := DInterval.divPos (DInterval.ofNat 2) aI
      have hrest := letFun_eq_elim hrest
      cases hhc : highBestDI false N (DInterval.ofURat Mc) (ptFA aI.lo)
          (ptFA (DInterval.ofURat dPair).lo) (ptFA mI.hi) windowPoolURats with
      | none => rw [hhc] at hrest; cases hrest
      | some hcHi =>
        rw [hhc] at hrest
        have hrest := letFun_eq_elim (letFun_eq_elim hrest)
        rw [Bool.and_eq_true] at hrest
        have hkf_le := sintLeRat_sound hrest.1
        have hsf_le := sintLeRat_sound hrest.2
        have hRm_v := URat.valid_of_pos hRm_p
        have hMc_v := URat.valid_of_pos hMc_p
        have het_v := URat.valid_of_pos het_p
        have hal_v := URat.valid_of_pos hal_p
        have hdp_v := URat.valid_of_pos hdp_p
        have hS_rm : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rmax.toReal := by
          have hRR : (R : ℝ) ≤ Rmax.toReal := by rw [← uratToRat_cast]; exact_mod_cast hR_le
          exact hS.mono fun _ hx => hx.trans hRR
        have hM_mc : fourthMoment P ≤ Mc.toReal :=
          hM.trans (by rw [← uratToRat_cast]; exact_mod_cast hM_le)
        have het_mc : fifthAbsoluteMoment P ≤ etac.toReal :=
          heta.trans (by rw [← uratToRat_cast]; exact_mod_cast heta_le)
        have hg_abs : |thirdSignedMoment P| ≤ gU.toReal := by
          have habs_glgu : |thirdSignedMoment P| ≤ max (-(gl : ℝ)) (gu : ℝ) :=
            abs_le.mpr ⟨by linarith only [hγ.1, le_max_left (-(gl : ℝ)) (gu : ℝ)],
              hγ.2.trans (le_max_right _ _)⟩
          have hgR : max (-(gl : ℝ)) (gu : ℝ) ≤ gU.toReal := by
            rw [← uratToRat_cast]; exact_mod_cast hg_le
          exact habs_glgu.trans hgR
        obtain ⟨hN2, hg37, _, hlh_nn, _,
          A_v, Z_v, M6_v, c0_v, c1_v, a0_v, b0_v,
          hA_v, hZ_v, hM6_v, hc0_v, hc1_v, ha0_pos, ha0_v,
          hb0_pos, hb0_v, hl0_v, hlh_v, hl2_v⟩ :=
          sixthDI_sound hP hS_rm hM_mc hg_abs het_mc
            (DInterval.mem_ofURat hRm_v) (DInterval.mem_ofURat hMc_v)
            (DInterval.mem_ofURat hgU_v) (DInterval.mem_ofURat het_v) h6
        have hN_nat : 2 < N := by exact_mod_cast hN2
        have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < N) hNn
        have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
        have ha_lo_pos := (DInterval.posGuard_iff aI).mp ha_pg
        have ha_lo_le : aI.lo.toReal ≤
            2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) :=
          (DInterval.mem_ofURat hal_v).1.trans
            ((by rw [← uratToRat_cast]; exact_mod_cast hal_le : alpha.toReal ≤ (twoSLo : ℝ)).trans htwoS)
        have h0_atom := no_zero_atom_of_central_gap (neg_pos.mpr hgL) hgR hgap_ae
        obtain ⟨hmass_o, _, hcond_o⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0_atom
        have hd_ae_o : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0},
            (DInterval.ofURat dPair).lo.toReal ≤ |p.1 - p.2| := by
          have hdp_lo : (DInterval.ofURat dPair).lo.toReal ≤ -g.left + g.right :=
            (DInterval.mem_ofURat hdp_v).1.trans
              ((by rw [← uratToRat_cast]; exact_mod_cast hdp_le : dPair.toReal ≤ (gapSum : ℝ)).trans hgapSum)
          exact (ae_dist_ge_of_central_gap_strict_oppSign (neg_pos.mpr hgL).le hgR.le hgap_ae).mono
            fun _ hp => hdp_lo.trans hp
        have hmI_mem := DInterval.mem_divPos ha_pg (DInterval.mem_ofNat 2) (DInterval.mem_ofURat hal_v)
        push_cast at hmI_mem
        have hmE_o : pairCondSqDist P {p : ℝ × ℝ | p.1 * p.2 < 0} ≤ mI.hi.toReal := by
          rw [hcond_o]
          have h1 := hP.oppSign_pairCondSqDist_le_two_div (ha_lo_pos.trans_le (DInterval.mem_ofURat hal_v).1)
            ((by rw [← uratToRat_cast]; exact_mod_cast hal_le : alpha.toReal ≤ (twoSLo : ℝ)).trans htwoS)
          exact h1.trans hmI_mem.2
        obtain ⟨_, _, vG, _, hvG_le, _, _, _, hd_p, _, hr0, hr14,
          hg1_g, hg3_g, hg5_g, hg6_g, hg1_opt_g, href_g⟩ :=
          highBestDI_sound (DInterval.mem_ofURat hMc_v) (ptFA_mem aI.lo)
            (ptFA_mem (DInterval.ofURat dPair).lo) (ptFA_mem mI.hi) hhc
        have hhc_raw : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal := by
          rcases href_g with ⟨hg4_g, _, hv_ref⟩ | ⟨_, _, hv_bas⟩
          · exact (hP.sqrt_mul_fourierHighIntegral_le_refined_floor
              (integrable_fourth_of_ae_abs_le hS_rm) hM_mc
              measurableSet_strict_oppSign ha_lo_pos (ha_lo_le.trans_eq hmass_o.symm)
              hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g
              hg1_opt_g hg4_g).trans (hv_ref.trans hvG_le)
          · exact (hP.sqrt_mul_fourierHighIntegral_le_basic_floor
              (integrable_fourth_of_ae_abs_le hS_rm) hM_mc
              measurableSet_strict_oppSign ha_lo_pos (ha_lo_le.trans_eq hmass_o.symm)
              hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g).trans
              (hv_bas.trans hvG_le)
        obtain ⟨hhc_bound, hhc_nn⟩ := capSIntOpt_high_sound hhc_raw
          (hcCapSSound_of_hcCapSound hhc_pos hhc_cap)
        obtain ⟨hsqN_mem, hsqN_pg, _⟩ :=
          DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
        have hsqN_lo_pos := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
        have h1625_mem : (DInterval.ofURat ⟨16, 25⟩).mem (16 / 25 : ℝ) := by
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨16, 25⟩) (by decide)
        have h6_int := integrable_sixth_of_ae_abs_le hS_rm
        have hlow := hP.fourierLowIntegral_le_uniform_triangle h6_int
          hN2 hNn_real H hA_v hZ_v hM_mc hM6_v hg_abs hg37
          hc0_v hc1_v ha0_pos ha0_v hb0_pos hb0_v
        have h2pi_le : 2 / Real.pi ≤ 16 / 25 :=
          two_div_pi_lt_sixteen_div_twenty_five.le
        have hlin_cap := fourier_remainder_linear_cap
          (hP.abs_fourierRemainderE_le_of_low_high hn_pos H hlow hhc_bound)
          h2pi_le hNR_pos hNn_real
          (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_v hc1_v
            ((abs_nonneg _).trans hZ_v) ((abs_nonneg _).trans hA_v)
            ((abs_nonneg _).trans hg_abs))
          hhc_nn
          (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
            gU.toReal ha0_pos hb0_pos)
          (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_v
            ((abs_nonneg _).trans hA_v) gU.toReal)
        have hkf_di := (DInterval.mem_mul h1625_mem
          (DInterval.mem_add (ptFA_mem (SInt.add l0Hi (capSIntOpt hcHi (hcCapSOptOf hcCapOpt))))
            (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA sqrtNI.lo)).mpr hsqN_lo_pos)
              (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
        rw [SInt.toReal_add] at hkf_di
        have hsl_di := (DInterval.mem_mul h1625_mem (ptFA_mem lhHi)).2
        have hl2_div : pairedLowL2 A_v Z_v M6_v gU.toReal a0_v b0_v /
            Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
          (div_le_div_of_nonneg_left
            (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
              gU.toReal ha0_pos hb0_pos)
            hsqN_lo_pos hsqN_mem.1).trans
            (div_le_div_of_nonneg_right hl2_v hsqN_lo_pos.le)
        have hkf_step : (sF : ℝ) ≤ sF ∧
            (16 / 25 : ℝ) *
              (triangleLowL0 c0_v c1_v Z_v A_v gU.toReal +
                (capSIntOpt hcHi (hcCapSOptOf hcCapOpt)).toReal +
                pairedLowL2 A_v Z_v M6_v gU.toReal a0_v b0_v / Real.sqrt (N : ℝ)) ≤
              (kF : ℝ) :=
          ⟨le_rfl, ((mul_le_mul_of_nonneg_left
            (by linarith only [hl0_v, hl2_div])
            (by norm_num : (0 : ℝ) ≤ 16 / 25)).trans hkf_di).trans hkf_le⟩
        have hsl_step : (16 / 25 : ℝ) * triangleLowLH c0_v A_v gU.toReal ≤ (sF : ℝ) :=
          ((mul_le_mul_of_nonneg_left hlh_v (by norm_num)).trans hsl_di).trans hsf_le
        have hsl_nn : 0 ≤ (sF : ℝ) :=
          ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 25) hlh_nn).trans hsl_di).trans hsf_le
        exact ⟨hsl_nn, by linarith only [hlin_cap, hkf_step.2, mul_le_mul_of_nonneg_right hsl_step (abs_nonneg H)]⟩

/-- Soundness of `checkPanelFourierMode` across both `.paired` and `.unpaired` modes for `n ≥ N`. -/
theorem checkPanelFourierMode_sound {N n : Nat} {R M eta gl gu twoSLo gapSum kF sF : ℚ}
    {mode : FinitePanelFourierMode}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) (H : ℝ)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (R : ℝ))
    (hM : fourthMoment P ≤ (M : ℝ))
    (heta : fifthAbsoluteMoment P ≤ (eta : ℝ))
    (hγ : thirdSignedMoment P ∈ Icc (gl : ℝ) (gu : ℝ))
    (htwoS : (twoSLo : ℝ) ≤ 2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)))
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hgapSum : (gapSum : ℝ) ≤ -g.left + g.right)
    (hchk : checkPanelFourierMode N R M eta gl gu twoSLo gapSum kF sF mode = true) :
    0 ≤ (sF : ℝ) ∧ |fourierRemainderE P n H| ≤ (kF : ℝ) + (sF : ℝ) * |H| :=
  checkPanelFourierModeWithHCap_sound (hcCapOpt := none) hP hNn H hS hM heta hγ htwoS hgL hgR hgapSum trivial hchk

/-! ## 4. `FiniteQuickExcludeCert` Soundness & Unified 4-Corner Bilinear-Rebate Lemma -/

theorem finiteQuickExcludeCert_sound {alInit blInit : ℚ} {qe : FiniteQuickExcludeCert}
    (hqe : qe.valid alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : qe.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + (qe.K : ℝ) / (qe.N : ℝ) ≤ optimalConstant n)
    (hc_cap : optimalConstant n ≤ (qe.cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (qe.pl : ℝ) (qe.pu : ℝ))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(qe.rNeg : ℝ)) (qe.rPos : ℝ))
    (hD : supportGapDefect P ≤ (qe.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (qe.raw : ℝ))
    (hrl : (qe.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hru : thirdAbsoluteMoment P ≤ (qe.ruBox : ℝ))
    (hMc : fourthMoment P ≤ (qe.McBox : ℝ))
    (hgap_init : 0 < alInit ∨ 0 < blInit →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    False := by
  unfold FiniteQuickExcludeCert.valid at hqe
  simp only [Bool.and_eq_true] at hqe
  obtain ⟨⟨henvV, hhdr⟩, hfBody⟩ := hqe
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨hN25, _, _, _, _, hD_lt, hpl_eq, hpu_eq, hD_eq, _, _, hrawN⟩ := hhdr
  have hp_env : (P (Ioi 0) : ℝ) ∈ Icc (qe.env.pl : ℝ) (qe.env.pu : ℝ) := by
    rw [hpl_eq, hpu_eq]; exact hp
  have hD_env : supportGapDefect P ≤ (qe.env.D : ℝ) := by rw [hD_eq]; exact hD
  have hres0R : 0 ≤ (qe.env.reserve : ℝ) := by
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    exact_mod_cast henvV.2.2.2.2.2.2.2.2.2.1
  cases hfOpt_eq : qe.fOpt with
  | none =>
    rw [hfOpt_eq] at hfBody
    have hfBody := letFun_eq_elim hfBody
    rw [decide_eq_true_eq] at hfBody
    obtain ⟨halI0, hblI0, hbase_ge, hD_lt_res⟩ := hfBody
    obtain ⟨g, hL, hR, hal_g, hbl_g⟩ := hgap_init (Or.inl halI0)
    have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
      rw [normInward_sum_eq hP g]
      have : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
        div_nonneg (sub_nonneg.mpr (hL.trans hR).le) (Mixture.signGap_pos hP).le
      linarith only [this]
    let base0 : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (blInit : ℝ))
      (3 * (3162277660 / 1000000000 + 3) * (alInit : ℝ))
    have hb0 : base0 ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
      refine le_min ?_ ?_
      · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hbl_g
          (by exact_mod_cast hblI0.le) (by positivity))
      · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hal_g
          (by exact_mod_cast halI0.le) (by positivity))
    have hvp0_nn : 0 ≤ base0 - (3 / 2 : ℝ) * (qe.env.reserve : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).2 hbase_ge; push_cast at hc
      dsimp only [base0]; linarith only [hc]
    obtain ⟨_, _, _, _, hbud0⟩ := hP.linear_defect_budget_of_central_gap g hL hR
      (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := base0 - (3 / 2 : ℝ) * qe.env.reserve)
      hres0R (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
      ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hb0 (by norm_num) le_rfl
    have hltR : (qe.D : ℝ) < (qe.env.reserve : ℝ) := (Rat.cast_lt (K := ℝ)).2 hD_lt_res
    linarith only [hbud0, hD, hltR, mul_nonneg hvp0_nn (totalCondVariance_nonneg P)]
  | some triple =>
    rcases triple with ⟨f0, fRest, sqC⟩
    rw [hfOpt_eq] at hfBody
    have hfBody := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
      (letFun_eq_elim (letFun_eq_elim hfBody)))))
    simp only [Bool.and_eq_true] at hfBody
    obtain ⟨⟨hf0_dec, hacc⟩, hor_excl⟩ := hfBody
    rw [decide_eq_true_eq] at hf0_dec
    obtain ⟨hf0_al0, hf0_alI, hf0_bl0, hf0_blI, hv0, hth0, hin0⟩ := hf0_dec
    obtain ⟨g, hL, hR, hal_g, hbl_g⟩ := hgap_init (Or.inl (lt_of_lt_of_le hf0_al0 hf0_alI))
    have hEnc0 := finite_f0_encloses hP hL hR henvV hp_env hD_env
      hf0_al0 hf0_bl0
      ((by exact_mod_cast hf0_alI : (f0.al : ℝ) ≤ alInit).trans hal_g)
      ((by exact_mod_cast hf0_blI : (f0.bl : ℝ) ≤ blInit).trans hbl_g)
      hv0 (by rwa [hD_eq]) (by rwa [hD_eq])
    have hEncL := finiteGeomFrame_accepted_sound hP hL hR henvV hp_env hD_env hsupp f0 fRest hacc hEnc0
    have hlastV := finiteGeomFrame_last_valid f0 fRest hacc
    simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
    let last := FiniteGeomFrame.last f0 fRest
    simp only [Bool.or_eq_true] at hor_excl
    rcases hor_excl with ((hres_ex | hvN_ex) | hvP_ex) | hm_ex
    · rw [decide_eq_true_eq] at hres_ex
      let baseL : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
        (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ))
      have hbL : baseL ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
        refine le_min ?_ ?_
        · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.2
            (by exact_mod_cast hlastV.2.2.2.2.2.2.2.1.le) (by positivity))
        · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.1
            (by exact_mod_cast hlastV.2.2.2.2.2.2.1.le) (by positivity))
      have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
        rw [normInward_sum_eq hP g]
        have : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
          div_nonneg (sub_nonneg.mpr (hL.trans hR).le) (Mixture.signGap_pos hP).le
        linarith only [this]
      have hvpL_nn : 0 ≤ baseL - (3 / 2 : ℝ) * (qe.env.reserve : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hres_ex.1; push_cast at hc
        dsimp only [baseL, last]; linarith only [hc]
      obtain ⟨_, _, _, _, hbudL⟩ := hP.linear_defect_budget_of_central_gap g hL hR
        (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := baseL - (3 / 2 : ℝ) * qe.env.reserve)
        hres0R (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
        ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hbL (by norm_num) le_rfl
      have hltR : (qe.D : ℝ) < (qe.env.reserve : ℝ) := (Rat.cast_lt (K := ℝ)).2 hres_ex.2
      linarith only [hbudL, hD, hltR, mul_nonneg hvpL_nn (totalCondVariance_nonneg P)]
    · rw [decide_eq_true_eq] at hvN_ex
      simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
      have hplR : (0 : ℝ) < qe.pl := by rw [← hpl_eq]; exact_mod_cast henvV.1
      have hpu1R : (qe.pu : ℝ) < 1 := by rw [← hpu_eq]; exact_mod_cast henvV.2.2.1
      have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
        simpa only [neg_neg] using g.measure_gap
      obtain ⟨_, _, hlu⟩ := hP.central_gap_endpoint_bounds (neg_nonneg.mpr hL.le) hR.le hgap_meas
      have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc (qe.pl : ℝ) (qe.pu : ℝ) := by
        rw [← probMeasure_coe_eq_measureReal]; exact hp
      have hA_end := (hlu (qe.pl : ℝ) (qe.pu : ℝ) hplR hpu1R hp_real).2 (Or.inr hR)
      have hvNeg_r : Real.sqrt ((qe.pu : ℝ) / (1 - qe.pu)) ≤ (sqC.vNeg : ℝ) :=
        (Real.sqrt_le_left (by exact_mod_cast hvN_ex.2.1)).2
          (by have hc := (Rat.cast_le (K := ℝ)).2 hvN_ex.2.2; push_cast at hc ⊢; exact hc)
      have hgt : (sqC.vNeg : ℝ) < (last.al : ℝ) := (Rat.cast_lt (K := ℝ)).2 hvN_ex.1
      linarith only [hEncL.2.2.1, hA_end, hvNeg_r, hgt]
    · rw [decide_eq_true_eq] at hvP_ex
      simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
      have hplR : (0 : ℝ) < qe.pl := by rw [← hpl_eq]; exact_mod_cast henvV.1
      have hpu1R : (qe.pu : ℝ) < 1 := by rw [← hpu_eq]; exact_mod_cast henvV.2.2.1
      have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
        simpa only [neg_neg] using g.measure_gap
      obtain ⟨_, _, hlu⟩ := hP.central_gap_endpoint_bounds (neg_nonneg.mpr hL.le) hR.le hgap_meas
      have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc (qe.pl : ℝ) (qe.pu : ℝ) := by
        rw [← probMeasure_coe_eq_measureReal]; exact hp
      have hB_end := (hlu (qe.pl : ℝ) (qe.pu : ℝ) hplR hpu1R hp_real).1
      have hvPos_r : Real.sqrt ((1 - (qe.pl : ℝ)) / qe.pl) ≤ (sqC.vPos : ℝ) :=
        (Real.sqrt_le_left (by exact_mod_cast hvP_ex.2.1)).2
          (by have hc := (Rat.cast_le (K := ℝ)).2 hvP_ex.2.2; push_cast at hc ⊢; exact hc)
      have hgt : (sqC.vPos : ℝ) < (last.bl : ℝ) := (Rat.cast_lt (K := ℝ)).2 hvP_ex.1
      linarith only [hEncL.2.2.2, hB_end, hvPos_r, hgt]
    · simp only [Bool.and_eq_true] at hm_ex
      obtain ⟨⟨hsV, _⟩, h5_ex⟩ := hm_ex
      let cell : Floor47Cell := ⟨qe.pl, qe.pu, qe.D, last.theta, last.al, last.bl, max qe.rNeg qe.rPos⟩
      have hS_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (cell.R : ℝ) := by
        have hcast : (cell.R : ℝ) = max (qe.rNeg : ℝ) (qe.rPos : ℝ) := by
          dsimp [cell]; exact Rat.cast_max _ _
        rw [hcast]; exact ae_abs_le_max_of_ae_mem_Icc hsupp
      have hm0 := momentCellAt_encloses hP hsV hS_sym hp hD hEncL.1
        ⟨g, hL, hR, hEncL.2.2.1, hEncL.2.2.2⟩
      have hP0_le := cell_P0_le_defect hP hsV hp hEncL.1 g hL hR
      have h5_ex := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
        (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
          (letFun_eq_elim (letFun_eq_elim h5_ex)))))))))))
      rw [decide_eq_true_eq] at h5_ex
      let m0 := momentCellAt cell sqC
      let rmin := max m0.rmin qe.rlBox
      let Rho := min m0.Rho qe.ruBox
      let M := min m0.M qe.McBox
      let gl := max m0.gl ((316 / 100 : ℚ) * rmin - 3 - qe.D)
      let gu := min m0.gu Rho
      have hrho_lo : (rmin : ℝ) ≤ thirdAbsoluteMoment P := by
        dsimp [rmin]; rw [Rat.cast_max]; exact max_le hm0.rho.1 hrl
      have hrho_hi : thirdAbsoluteMoment P ≤ (Rho : ℝ) := by
        dsimp [Rho]; rw [Rat.cast_min]; exact le_min hm0.rho.2 hru
      have hM_le : fourthMoment P ≤ (M : ℝ) := by
        dsimp [M]; rw [Rat.cast_min]; exact le_min hm0.fourth hMc
      have hrmin1 : (1 : ℝ) ≤ (rmin : ℝ) := by
        dsimp [rmin]; rw [Rat.cast_max]
        exact (by exact_mod_cast (le_max_left 1 _ : (1 : ℚ) ≤ m0.rmin) : (1 : ℝ) ≤ m0.rmin).trans
          (le_max_left _ _)
      have hgl_le : (gl : ℝ) ≤ thirdSignedMoment P := by
        dsimp [gl]; rw [Rat.cast_max]; refine max_le hm0.gamma.1 ?_
        have hdef : supportGapDefect P =
            (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
        have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
          hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
        have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
          (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
        have hrho_mul := mul_le_mul hsq10 hrho_lo (by linarith only [hrmin1]) (Real.sqrt_nonneg _)
        push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
      have hgu_le : thirdSignedMoment P ≤ (gu : ℝ) := by
        dsimp [gu]; rw [Rat.cast_min]
        exact le_min hm0.gamma.2
          ((le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hrho_hi))
      rcases h5_ex with hDp0 | hRho_lt | hgu_lt | hM_lt | hc1_lt
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hDp0
        linarith only [hD, hP0_le, hlt]
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hRho_lt
        linarith only [hrho_lo, hrho_hi, hlt]
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hgu_lt
        dsimp only [gl, gu, Rho, rmin, m0] at hgl_le hgu_le
        linarith only [hgl_le, hgu_le, hlt]
      · have h4 := integrable_fourth_of_ae_abs_le hS_sym
        let gammaLQ : ℚ := max 0 (max gl (-gu))
        have hpear := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
        have hγL_abs : (gammaLQ : ℝ) ≤ |thirdSignedMoment P| := by
          dsimp [gammaLQ]; push_cast
          exact max_le (abs_nonneg _)
            (max_le (hgl_le.trans (le_abs_self _)) ((neg_le_neg hgu_le).trans (neg_le_abs _)))
        have hsq1 : (gammaLQ : ℝ) ^ 2 ≤ thirdSignedMoment P ^ 2 := by
          rw [← sq_abs (thirdSignedMoment P)]
          exact (sq_le_sq₀ (by dsimp [gammaLQ]; push_cast; exact le_max_left _ _) (abs_nonneg _)).2 hγL_abs
        have hsq2 : (rmin : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
          (sq_le_sq₀ (by linarith only [hrmin1]) hP.thirdAbsoluteMoment_pos.le).2 hrho_lo
        have hm4_lo : ((max (rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) ≤ fourthMoment P := by
          push_cast
          exact max_le (by linarith only [hsq2, hP.fourthMoment_sub_rho_sq_nonneg h4])
            (by linarith only [hpear, hsq1])
        have hlt := (Rat.cast_lt (K := ℝ)).2 hM_lt
        dsimp only [M, gammaLQ, gl, gu, Rho, rmin, m0] at hm4_lo hM_le
        linarith only [hm4_lo, hM_le, hlt]
      · have hrN_R : (qe.raw : ℝ) ≤ (2 / 5 : ℝ) * (qe.N : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).2 hrawN; push_cast at hc; exact hc
        obtain ⟨hc_mem, _⟩ := density_and_score_at hP (by omega : 0 < qe.N) hNn H hatt hc_ce
          hrN_R (by linarith only [hrmin1]) hrho_lo hraw
        have hc0_le : ((4097 / 10000 + qe.K / (qe.N : ℚ) : ℚ) : ℝ) ≤ optimalConstant n := by
          push_cast; linarith only [certConstCE_lower, hc_lo_K]
        have hc1_ge : optimalConstant n ≤
            ((min qe.cap (40974 / 100000 + qe.raw / ((qe.N : ℚ) * rmin)) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min hc_cap ?_
          push_cast; exact hc_mem.2
        have hlt := (Rat.cast_lt (K := ℝ)).2 hc1_lt
        linarith only [hc0_le, hc1_ge, hlt]

/-- Generic 4-corner `(c, r)` maximization on `[c₀, c₁] × [r₀, r₁]` with an affine-in-`c`,
linear-in-`r` rebate `(α₀ + α₁ * c') * r'` subtracted. -/
private theorem four_corner_bilinear_with_rebate_le_max
    {A B : ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    {c₀ c c₁ r₀ r r₁ K_F s_F v α₀ α₁ qA qB qC : ℝ}
    (hc₀_nn : 0 ≤ c₀) (hc₀ : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : r₀ ≤ r) (hr₁ : r ≤ r₁)
    (hA_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → A ((1 - t) * r₀ + t * r₁) ≤ (1 - t) * A r₀ + t * A r₁)
    (hB_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → B ((1 - t) * c₀ + t * c₁) ≤ (1 - t) * B c₀ + t * B c₁)
    (hQ_aff_c : ∀ r' t : ℝ, Q ((1 - t) * c₀ + t * c₁) r' = (1 - t) * Q c₀ r' + t * Q c₁ r')
    (hQ_conc_r : ∀ c' t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * Q c' r₀ + t * Q c' r₁ ≤ Q c' ((1 - t) * r₀ + t * r₁))
    (hv : 0 ≤ v) :
    let val := fun c' r' =>
      (K_F + c' * A r' - (α₀ + α₁ * c') * r' - qA) + (B c' + s_F - qB) * v - (Q c' r' - qC) * v ^ 2
    val c r ≤ max (max (val c₀ r₀) (val c₀ r₁)) (max (val c₁ r₀) (val c₁ r₁)) := by
  dsimp only
  set val := fun c' r' =>
    (K_F + c' * A r' - (α₀ + α₁ * c') * r' - qA) + (B c' + s_F - qB) * v - (Q c' r' - qC) * v ^ 2
  have hc_nn : 0 ≤ c := hc₀_nn.trans hc₀
  have hr_step : val c r ≤ max (val c r₀) (val c r₁) := by
    rcases eq_or_lt_of_le (hr₀.trans hr₁) with hreq | hrlt
    · have hrr : r = r₀ := by linarith only [hr₀, hr₁, hreq]
      rw [hrr]; exact le_max_left _ _
    · set t := (r - r₀) / (r₁ - r₀)
      have hden : 0 < r₁ - r₀ := sub_pos.mpr hrlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr₀) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hr₁])
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hr_comb : (1 - t) * r₀ + t * r₁ = r := by dsimp [t]; field_simp [hden.ne']; ring
      have hA := hA_conv t ht0 ht1
      have hQ := hQ_conc_r c t ht0 ht1
      rw [hr_comb] at hA hQ
      have hcA : c * A r ≤ c * ((1 - t) * A r₀ + t * A r₁) := mul_le_mul_of_nonneg_left hA hc_nn
      have hQv : ((1 - t) * Q c r₀ + t * Q c r₁) * v ^ 2 ≤ Q c r * v ^ 2 :=
        mul_le_mul_of_nonneg_right hQ (sq_nonneg v)
      have hid : val c r ≤ (1 - t) * val c r₀ + t * val c r₁ := by
        dsimp [val]
        have hreb : (α₀ + α₁ * c) * r =
            (1 - t) * ((α₀ + α₁ * c) * r₀) + t * ((α₀ + α₁ * c) * r₁) := by
          rw [← hr_comb]; ring
        have hconst : (K_F - qA + (B c + s_F - qB) * v + qC * v ^ 2) =
            (1 - t) * (K_F - qA + (B c + s_F - qB) * v + qC * v ^ 2) +
              t * (K_F - qA + (B c + s_F - qB) * v + qC * v ^ 2) := by ring
        linarith only [hcA, hQv, hreb, hconst]
      have hmax : (1 - t) * val c r₀ + t * val c r₁ ≤ max (val c r₀) (val c r₁) := by
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (val c r₀) (val c r₁)) h1t
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (val c r₀) (val c r₁)) ht0
        linarith only [h1, h2]
      exact hid.trans hmax
  have hc_step : ∀ r' : ℝ, val c r' ≤ max (val c₀ r') (val c₁ r') := by
    intro r'
    rcases eq_or_lt_of_le (hc₀.trans hc₁) with hceq | hclt
    · have hcc : c = c₀ := by linarith only [hc₀, hc₁, hceq]
      rw [hcc]; exact le_max_left _ _
    · set t := (c - c₀) / (c₁ - c₀)
      have hden : 0 < c₁ - c₀ := sub_pos.mpr hclt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc₀) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hc₁])
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hc_comb : (1 - t) * c₀ + t * c₁ = c := by dsimp [t]; field_simp [hden.ne']; ring
      have hB := hB_conv t ht0 ht1
      have hQ := hQ_aff_c r' t
      rw [hc_comb] at hB hQ
      have hBv : B c * v ≤ ((1 - t) * B c₀ + t * B c₁) * v := mul_le_mul_of_nonneg_right hB hv
      have hid : val c r' ≤ (1 - t) * val c₀ r' + t * val c₁ r' := by
        dsimp [val]
        have hca : c * A r' - (α₀ + α₁ * c) * r' =
            (1 - t) * (c₀ * A r' - (α₀ + α₁ * c₀) * r') +
              t * (c₁ * A r' - (α₀ + α₁ * c₁) * r') := by rw [← hc_comb]; ring
        have hQv : Q c r' * v ^ 2 = (1 - t) * (Q c₀ r' * v ^ 2) + t * (Q c₁ r' * v ^ 2) := by
          rw [hQ]; ring
        have hconst : (K_F - qA + (s_F - qB) * v + qC * v ^ 2) =
            (1 - t) * (K_F - qA + (s_F - qB) * v + qC * v ^ 2) +
              t * (K_F - qA + (s_F - qB) * v + qC * v ^ 2) := by ring
        linarith only [hca, hBv, hQv, hconst]
      have hmax : (1 - t) * val c₀ r' + t * val c₁ r' ≤ max (val c₀ r') (val c₁ r') := by
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (val c₀ r') (val c₁ r')) h1t
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (val c₀ r') (val c₁ r')) ht0
        linarith only [h1, h2]
      exact hid.trans hmax
  exact hr_step.trans (max_le
    ((hc_step r₀).trans (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))))
    ((hc_step r₁).trans (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-- Exact upper bound of `maxQuadDiffOnIccZero dA df dQ U` on `[0, U]` regardless of the sign of `dQ`. -/
theorem maxQuadDiffOnIccZero_sound (dA df dQ U : ℚ) {v : ℝ}
    (hv0 : 0 ≤ v) (hvU : v ≤ (U : ℝ)) :
    (dA : ℝ) + (df : ℝ) * v - (dQ : ℝ) * v ^ 2 ≤ (maxQuadDiffOnIccZero dA df dQ U : ℝ) := by
  unfold maxQuadDiffOnIccZero
  let endMax : ℚ := max dA (dA + df * U - dQ * U ^ 2)
  have hend_le : ∀ {z : ℝ}, z ≤ (endMax : ℝ) →
      z ≤ ((if 0 < dQ then
        let vStar := df / (2 * dQ)
        if 0 < vStar ∧ vStar < U then max endMax (dA + df * vStar - dQ * vStar ^ 2)
        else endMax else endMax : ℚ) : ℝ) := by
    intro z hz
    dsimp only
    split_ifs
    · rw [Rat.cast_max]; exact hz.trans (le_max_left _ _)
    · exact hz
    · exact hz
  by_cases hdQ_pos : 0 < dQ
  · have hdQR : 0 < (dQ : ℝ) := by exact_mod_cast hdQ_pos
    let vStar : ℚ := df / (2 * dQ)
    by_cases hmid : 0 < vStar ∧ vStar < U
    · dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hdQ_pos),
        ite_eq_left_of_eq_true _ _ (eq_true hmid), Rat.cast_max]
      refine le_trans ?_ (le_max_right _ _)
      have hid : (dA : ℝ) + (df : ℝ) * (vStar : ℝ) - (dQ : ℝ) * (vStar : ℝ) ^ 2 -
          ((dA : ℝ) + (df : ℝ) * v - (dQ : ℝ) * v ^ 2) =
          (dQ : ℝ) * (v - (vStar : ℝ)) ^ 2 := by
        dsimp [vStar]; push_cast; field_simp [hdQR.ne']; ring
      dsimp only [vStar] at hid ⊢
      push_cast at hid ⊢
      linarith only [hid, mul_nonneg hdQR.le (sq_nonneg (v - (df : ℝ) / (2 * (dQ : ℝ))))]
    · apply hend_le
      dsimp [endMax]; rw [Rat.cast_max]; push_cast
      by_cases hvS0 : vStar ≤ 0
      · have hdf_np : (df : ℝ) ≤ 0 := by
          have hvSR : (vStar : ℝ) ≤ 0 := by exact_mod_cast hvS0
          have hmul := mul_nonpos_of_nonpos_of_nonneg hvSR (by positivity : (0 : ℝ) ≤ 2 * dQ)
          have heq : (vStar : ℝ) * (2 * (dQ : ℝ)) = (df : ℝ) := by
            dsimp [vStar]; push_cast; field_simp [hdQR.ne']
          linarith only [hmul, heq]
        refine le_trans ?_ (le_max_left _ _)
        nlinarith only [hv0, hdf_np, mul_nonneg hdQR.le (sq_nonneg v)]
      · have hvSU : U ≤ vStar := not_lt.mp fun hlt => hmid ⟨not_le.mp hvS0, hlt⟩
        have hdf_ge : 2 * (dQ : ℝ) * (U : ℝ) ≤ (df : ℝ) := by
          have hvSR : (U : ℝ) ≤ (vStar : ℝ) := by exact_mod_cast hvSU
          have hmul := mul_le_mul_of_nonneg_right hvSR (by positivity : (0 : ℝ) ≤ 2 * dQ)
          have heq : (vStar : ℝ) * (2 * (dQ : ℝ)) = (df : ℝ) := by
            dsimp [vStar]; push_cast; field_simp [hdQR.ne']
          linarith only [hmul, heq]
        refine le_trans ?_ (le_max_right _ _)
        have hid : ((dA : ℝ) + (df : ℝ) * (U : ℝ) - (dQ : ℝ) * (U : ℝ) ^ 2) -
            ((dA : ℝ) + (df : ℝ) * v - (dQ : ℝ) * v ^ 2) =
            ((U : ℝ) - v) * ((df : ℝ) - (dQ : ℝ) * ((U : ℝ) + v)) := by ring
        have hfac : 0 ≤ (df : ℝ) - (dQ : ℝ) * ((U : ℝ) + v) := by nlinarith only [hdf_ge, hdQR, hvU]
        linarith only [hid, mul_nonneg (sub_nonneg.mpr hvU) hfac]
  · apply hend_le
    dsimp [endMax]; rw [Rat.cast_max]; push_cast
    have hdQR : (dQ : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hdQ_pos)
    rcases eq_or_lt_of_le (hv0.trans hvU) with hU0 | hU_pos
    · have hvz : v = 0 := by linarith only [hv0, hvU, hU0]
      rw [hvz]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
      exact le_max_left _ _
    · set t := v / (U : ℝ)
      have ht0 : 0 ≤ t := div_nonneg hv0 hU_pos.le
      have ht1 : t ≤ 1 := (div_le_one hU_pos).mpr hvU
      have hv_eq : v = t * (U : ℝ) := by dsimp [t]; field_simp [hU_pos.ne']
      have hconv : (dA : ℝ) + (df : ℝ) * v - (dQ : ℝ) * v ^ 2 ≤
          (1 - t) * (dA : ℝ) + t * ((dA : ℝ) + (df : ℝ) * (U : ℝ) - (dQ : ℝ) * (U : ℝ) ^ 2) := by
        have hid : ((1 - t) * (dA : ℝ) + t * ((dA : ℝ) + (df : ℝ) * (U : ℝ) - (dQ : ℝ) * (U : ℝ) ^ 2)) -
            ((dA : ℝ) + (df : ℝ) * v - (dQ : ℝ) * v ^ 2) =
            (-(dQ : ℝ)) * t * (1 - t) * (U : ℝ) ^ 2 := by rw [hv_eq]; ring
        have hnn : 0 ≤ (-(dQ : ℝ)) * t * (1 - t) * (U : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hdQR) ht0) (sub_nonneg.mpr ht1)) (sq_nonneg _)
        linarith only [hid, hnn]
      have hm1 := mul_le_mul_of_nonneg_left
        (le_max_left (dA : ℝ) ((dA : ℝ) + (df : ℝ) * (U : ℝ) - (dQ : ℝ) * (U : ℝ) ^ 2))
        (sub_nonneg.mpr ht1)
      have hm2 := mul_le_mul_of_nonneg_left
        (le_max_right (dA : ℝ) ((dA : ℝ) + (df : ℝ) * (U : ℝ) - (dQ : ℝ) * (U : ℝ) ^ 2)) ht0
      linarith only [hconv, hm1, hm2]

/-! ## 5. `FinitePanelStep` Soundness & All Four `FinitePanelOutcome` Soundness Theorems -/

def cornerQuadAt (st : FinitePanelStep) (pos : Bool) (c' r' : ℚ) (v : ℝ) : ℝ :=
  let m := st.moment
  let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let A_Q := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
  let Qex_Q := centralCurvatureNoExtraQ m phiLo c' r' + extraPhaseCurvatureAtQ st.raw st.N st.D r'
  let B_Q := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF pos c'
  let reb_Q := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
  ((A_Q - reb_Q : ℚ) : ℝ) + (B_Q : ℝ) * v - (Qex_Q : ℝ) * v ^ 2

private theorem list_max_cornerQuad (st : FinitePanelStep) (pos : Bool) (v : ℝ) :
    ∀ cs : List (ℚ × ℚ), ∃ M : ℝ, (∀ cr ∈ cs, cornerQuadAt st pos cr.1 cr.2 v ≤ M) ∧
      (cs ≠ [] → ∃ cr ∈ cs, M = cornerQuadAt st pos cr.1 cr.2 v)
  | [] => ⟨0, fun _ h => False.elim (List.not_mem_nil h), fun h => False.elim (h rfl)⟩
  | [cr] => ⟨cornerQuadAt st pos cr.1 cr.2 v,
      fun _ h => by rcases List.mem_singleton.mp h with rfl; exact le_rfl,
      fun _ => ⟨cr, List.mem_singleton_self _, rfl⟩⟩
  | cr :: cr2 :: rest => by
      obtain ⟨M', hle', hex'⟩ := list_max_cornerQuad st pos v (cr2 :: rest)
      obtain ⟨cr_m, hm_mem, rfl⟩ := hex' (List.cons_ne_nil _ _)
      rcases le_total (cornerQuadAt st pos cr.1 cr.2 v) (cornerQuadAt st pos cr_m.1 cr_m.2 v) with h | h
      · refine ⟨cornerQuadAt st pos cr_m.1 cr_m.2 v, fun x hx => ?_,
          fun _ => ⟨cr_m, List.mem_cons_of_mem _ hm_mem, rfl⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hle' x hx'
      · refine ⟨cornerQuadAt st pos cr.1 cr.2 v, fun x hx => ?_,
          fun _ => ⟨cr, List.mem_cons_self, rfl⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (hle' x hx').trans h

private theorem panelStep_corner_unpack (st : FinitePanelStep) (H : ℝ)
    {m : CentralMomentCell} (hm_eq : st.moment = m)
    {c' r' : ℚ} (hc'0 : 0 ≤ (c' : ℝ))
    (hdec : (let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
       let Qno := centralCurvatureNoExtraQ m ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) c' r'
       let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
       let Bp := centralLinearQ m st.kNegCap st.kPosCap ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF true c'
       let Bn := centralLinearQ m st.kNegCap st.kPosCap ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF false c'
       let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
       decide (0 < Qno ∧ 0 < Qex ∧
         A + Bp ^ 2 / (4 * Qno) ≤ st.rawNext ∧
         A + Bn ^ 2 / (4 * Qno) ≤ st.rawNext ∧
         A - reb + Bp ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext ∧
         A - reb + Bn ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext)) = true)
    (pos : Bool) :
    let φ_lo : ℝ := (39886 / 100000 : ℝ) * (1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)))
    (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) +
      (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ)) * |H| -
      centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) * |H| ^ 2 ≤ (st.rawNext : ℝ) ∧
    cornerQuadAt st pos c' r' |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) ∧
    (∀ α₀ α₁ : ℝ, (max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000))) * (r' : ℝ) ≤
        (α₀ + α₁ * (c' : ℝ)) * (r' : ℝ) →
      (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) -
        (α₀ + α₁ * (c' : ℝ)) * (r' : ℝ) +
        (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ)) * |H| -
        (centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) +
          extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (r' : ℝ)) * |H| ^ 2 ≤
        cornerQuadAt st pos c' r' |H|) := by
  dsimp only at hdec ⊢
  rw [decide_eq_true_eq] at hdec
  obtain ⟨hQn0, hQe0, hrp, hrn, hwp, hwn⟩ := hdec
  let φ_lo : ℝ := (39886 / 100000 : ℝ) * (1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)))
  let phiQ := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let Qno_Q := centralCurvatureNoExtraQ m phiQ c' r'
  let Qex_Q := Qno_Q + extraPhaseCurvatureAtQ st.raw st.N st.D r'
  let A_Q := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
  let reb_Q := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
  have hQn_eq : (Qno_Q : ℝ) = centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) := by
    dsimp only [Qno_Q, phiQ, φ_lo]; unfold centralCurvatureNoExtraQ centralCurvatureNoExtra
    push_cast; rfl
  have hQe_eq : (Qex_Q : ℝ) =
      centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) +
        extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (r' : ℝ) := by
    dsimp only [Qex_Q, Qno_Q, phiQ, φ_lo]
    unfold centralCurvatureNoExtraQ extraPhaseCurvatureAtQ centralCurvatureNoExtra extraPhaseCurvature
    push_cast; rfl
  have hB_eq : (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) =
      centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ) := by
    cases pos
    · unfold centralLinearQ centralSignedLinear; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [phiQ, φ_lo]; push_cast; ring
    · unfold centralLinearQ centralSignedLinear; simp only [↓reduceIte]
      dsimp only [phiQ, φ_lo]; push_cast; ring
  have hA_le : (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) ≤ (A_Q : ℝ) := by
    dsimp only [A_Q]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (finiteConstATight_le_cast st.cell st.sqrtCert m st.P0 r') hc'0)
  have hreb_eq : (reb_Q : ℝ) = max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) := by
    dsimp only [reb_Q]; push_cast; rfl
  have hQnR : 0 < (Qno_Q : ℝ) := by dsimp only [Qno_Q, phiQ]; exact_mod_cast hQn0
  have hQeR : 0 < (Qex_Q : ℝ) := by dsimp only [Qex_Q, Qno_Q, phiQ]; exact_mod_cast hQe0
  have quad_peak {A' B' Q' M' : ℝ} (hQp : 0 < Q') (hcap : A' + B' ^ 2 / (4 * Q') ≤ M') :
      A' + B' * |H| - Q' * |H| ^ 2 ≤ M' := by
    have hsq : 0 ≤ (2 * Q' * |H| - B') ^ 2 / (4 * Q') := div_nonneg (sq_nonneg _) (by positivity)
    have hid : A' + B' * |H| - Q' * |H| ^ 2 =
        (A' + B' ^ 2 / (4 * Q')) - (2 * Q' * |H| - B') ^ 2 / (4 * Q') := by field_simp [hQp.ne']; ring
    linarith only [hid, hsq, hcap]
  have hraw_pk : (A_Q : ℝ) + (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) ^ 2 /
      (4 * (Qno_Q : ℝ)) ≤ (st.rawNext : ℝ) := by
    dsimp only [A_Q, Qno_Q, phiQ]
    cases pos
    · exact_mod_cast hrn
    · exact_mod_cast hrp
  have hW_pk : ((A_Q - reb_Q : ℚ) : ℝ) + (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) ^ 2 /
      (4 * (Qex_Q : ℝ)) ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) := by
    dsimp only [A_Q, reb_Q, Qex_Q, Qno_Q, phiQ]
    cases pos
    · have hc := (Rat.cast_le (K := ℝ)).2 hwn; push_cast at hc ⊢; exact hc
    · have hc := (Rat.cast_le (K := ℝ)).2 hwp; push_cast at hc ⊢; exact hc
  refine ⟨?_, ?_, ?_⟩
  · have hpk := quad_peak hQnR hraw_pk
    rw [hQn_eq, hB_eq] at hpk
    dsimp only [φ_lo] at hpk hA_le ⊢
    linarith only [hA_le, hpk]
  · unfold cornerQuadAt; dsimp only; rw [hm_eq]; exact quad_peak hQeR hW_pk
  · intro α₀ α₁ hreb_le
    unfold cornerQuadAt; dsimp only; rw [hm_eq]
    dsimp only [φ_lo, phiQ, A_Q, Qno_Q, Qex_Q, reb_Q] at hQe_eq hB_eq hA_le hreb_eq ⊢
    rw [Rat.cast_sub, ← hQe_eq, ← hB_eq, hreb_eq]
    linarith only [hA_le, hreb_le]

private theorem centralSignedLinear_affine_c (m : CentralMomentCell) (kn kp ph : ℝ)
    (pos : Bool) (cL cR t : ℝ) :
    centralSignedLinear m kn kp ph pos ((1 - t) * cL + t * cR) ≤
      (1 - t) * centralSignedLinear m kn kp ph pos cL +
        t * centralSignedLinear m kn kp ph pos cR := by
  unfold centralSignedLinear; split_ifs <;> exact le_of_eq (by ring)

private theorem centralCurvatureNoExtra_aff_c (m : CentralMomentCell) (ph cL cR r' t : ℝ) :
    centralCurvatureNoExtra m ph ((1 - t) * cL + t * cR) r' =
      (1 - t) * centralCurvatureNoExtra m ph cL r' +
        t * centralCurvatureNoExtra m ph cR r' := by
  unfold centralCurvatureNoExtra; ring

private theorem centralCurvatureNoExtra_aff_r (m : CentralMomentCell) (ph c' r0 r1 t : ℝ) :
    (1 - t) * centralCurvatureNoExtra m ph c' r0 +
      t * centralCurvatureNoExtra m ph c' r1 ≤
      centralCurvatureNoExtra m ph c' ((1 - t) * r0 + t * r1) := by
  unfold centralCurvatureNoExtra; exact le_of_eq (by ring)

private theorem qex_aff_c (m : CentralMomentCell) (ph raw N D cL cR r' t : ℝ) :
    centralCurvatureNoExtra m ph ((1 - t) * cL + t * cR) r' + extraPhaseCurvature raw N D r' =
      (1 - t) * (centralCurvatureNoExtra m ph cL r' + extraPhaseCurvature raw N D r') +
        t * (centralCurvatureNoExtra m ph cR r' + extraPhaseCurvature raw N D r') := by
  unfold centralCurvatureNoExtra extraPhaseCurvature; ring

private theorem qex_aff_r (m : CentralMomentCell) (ph raw N D c' r0 r1 t : ℝ) :
    (1 - t) * (centralCurvatureNoExtra m ph c' r0 + extraPhaseCurvature raw N D r0) +
      t * (centralCurvatureNoExtra m ph c' r1 + extraPhaseCurvature raw N D r1) ≤
      centralCurvatureNoExtra m ph c' ((1 - t) * r0 + t * r1) +
        extraPhaseCurvature raw N D ((1 - t) * r0 + t * r1) := by
  unfold centralCurvatureNoExtra extraPhaseCurvature; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
/-- Complete soundness of a single `FinitePanelStep` with optional HIGH cap `hcCapOpt`. -/
theorem finitePanelStep_validWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {alInit blInit : ℚ} {st : FinitePanelStep}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hst : st.validWithHCap tbl cRay S e q hcCapOpt alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : st.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (st.K : ℝ) / (st.N : ℝ) ≤ optimalConstant n)
    (hK_exc : (st.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (st.cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNeg : ℝ)) (st.rPos : ℝ))
    (hD : supportGapDefect P ≤ (st.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (st.raw : ℝ))
    (hrlBox : (st.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st.ruBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st.etacBox : ℝ))
    (hgap_init : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
    (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ)) ∧
    MomentEnclosesAt st.moment P ∧
    (∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      FiniteGeomEncloses P g st.lastFrame ∧
      max (alInit : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left ∧
      max (blInit : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right) ∧
    (∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ corners,
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H|) := by
  dsimp only
  unfold FinitePanelStep.validWithHCap FinitePanelStep.cornersCheck at hst
  generalize hm0_gen : momentCellAt st.cell st.sqrtCert = m0_val at hst
  generalize hm_gen : st.moment = m at hst ⊢
  have hm_dout_eq : m.dout = (momentCellAt st.cell st.sqrtCert).dout := by
    rw [← hm_gen]; rfl
  have hc1_eq : st.c1 = min st.cap (40974 / 100000 + st.raw / ((st.N : ℚ) * m.rmin)) := by
    unfold FinitePanelStep.c1; rw [hm_gen]
  simp only [Bool.and_eq_true] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, hkOk⟩, hfMode⟩, hrayN⟩, hrayP⟩, hcc⟩ := hst
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨hN25, hK0, _, _, _, hD_lt, hpl_eq, hpu_eq, hD_eq,
    hf0_al0, hf0_alI, hf0_bl0, hf0_blI, hv0, hth0, hin0, _, _, _⟩ := hhdr
  rw [decide_eq_true_eq] at hchecks
  obtain ⟨hθ13, hrmin1, _, _, _, _, _, hc0_le_c1, _, _, hrawN, hqex_pos⟩ := hchecks
  have hsV : sqrtValidAt st.cell st.sqrtCert = true := by
    have : { st.cell with theta := min st.lastFrame.theta (1 / 3) } = st.cell := by
      dsimp [FinitePanelStep.cell]; rw [min_eq_left hθ13]
    rwa [this] at hsV_min
  obtain ⟨g, hgL, hgR, hal_g, hbl_g⟩ := hgap_init
  have hp_env : (P (Ioi 0) : ℝ) ∈ Icc (st.env.pl : ℝ) (st.env.pu : ℝ) := by
    rw [hpl_eq, hpu_eq]; exact hp
  have hD_env : supportGapDefect P ≤ (st.env.D : ℝ) := by rw [hD_eq]; exact hD
  have hEnc0 := finite_f0_encloses hP hgL hgR henvV hp_env hD_env
    hf0_al0 hf0_bl0
    ((by exact_mod_cast hf0_alI : (st.f0.al : ℝ) ≤ alInit).trans hal_g)
    ((by exact_mod_cast hf0_blI : (st.f0.bl : ℝ) ≤ blInit).trans hbl_g)
    hv0 (by rwa [hD_eq]) (by rwa [hD_eq])
  have hEncL := finiteGeomFrame_accepted_sound hP hgL hgR henvV hp_env hD_env hsupp
    st.f0 st.fRest hacc hEnc0
  have hlastV := finiteGeomFrame_last_valid st.f0 st.fRest hacc
  have hS_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (st.Rmax : ℝ) := by
    have hcast : (st.Rmax : ℝ) = max (st.rNeg : ℝ) (st.rPos : ℝ) := Rat.cast_max _ _
    rw [hcast]; exact ae_abs_le_max_of_ae_mem_Icc hsupp
  have hm := finitePanelStep_moment_encloses hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hrlBox hruBox hMcBox hetacBox
  rw [hm_gen] at hm
  have hm0 := momentCellAt_encloses hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩
  -- `K₁` enclosure:
  simp only [hθ13, ↓reduceIte, decide_eq_true_eq] at hkOk
  rw [← hm0_gen] at hkOk
  have hsHi_le_vHi : st.sqrtCert.sHi ≤ st.env.vHi := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    rw [hsV.2.1]; dsimp [FinitePanelStep.cell]
    simp only [← hpl_eq, ← hpu_eq]
    refine max_le henvV.2.2.2.2.1 (max_le henvV.2.2.2.2.2.1 ?_)
    split_ifs with hmid
    · have h4 := henvV.2.2.2.2.2.2.1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmid)] at h4
      exact h4
    · have h0 : (0 : ℚ) ≤ st.env.pl * (1 - st.env.pl) :=
        mul_nonneg henvV.1.le (by linarith [henvV.2.1, henvV.2.2.1])
      exact h0.trans henvV.2.2.2.2.1
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
  have hgLo_sHi : st.lastFrame.gapLo ^ 2 * st.sqrtCert.sHi ≤ 1 - st.lastFrame.theta :=
    (mul_le_mul_of_nonneg_left hsHi_le_vHi (sq_nonneg _)).trans hlastV.2.2.2.2.2.2.2.2.2.2.1
  have hk1 := k1Moment_enclosure_at hP hsV ⟨hlastV.2.2.2.2.1, hgLo_sHi⟩ hkOk hS_sym hp hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hm0
  -- Fourier enclosure:
  have hsLo_eq : st.sqrtCert.sLo = min (st.pl * (1 - st.pl)) (st.pu * (1 - st.pu)) := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV; exact hsV.1
  have htwoS_le : ((2 * st.sqrtCert.sLo : ℚ) : ℝ) ≤
      2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) := by
    rw [← probMeasure_coe_eq_measureReal]
    have hps := (rightExclusion_mul_one_sub_bounds hp).1
    have h1 : (st.sqrtCert.sLo : ℝ) = min ((st.pl : ℝ) * (1 - (st.pl : ℝ))) ((st.pu : ℝ) * (1 - (st.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    push_cast; linarith only [h1, hps]
  have hgapSum : ((st.lastFrame.al + st.lastFrame.bl : ℚ) : ℝ) ≤ -g.left + g.right := by
    dsimp only [FinitePanelStep.lastFrame]; push_cast; linarith only [hEncL.2.2.1, hEncL.2.2.2]
  obtain ⟨_, hE⟩ := checkPanelFourierModeWithHCap_sound hP hNn H hS_sym hm.fourth hm.fifth hm.gamma
    htwoS_le hgL hgR hgapSum hhc_cap hfMode
  -- Score & density enclosure:
  have hN0 : 0 < st.N := by omega
  have hrN_R : (st.raw : ℝ) ≤ (2 / 5 : ℝ) * (st.N : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).2 hrawN; push_cast at hc; exact hc
  have hrmin_pos : 0 < (m.rmin : ℝ) := by exact_mod_cast (by linarith only [hrmin1] : (0 : ℚ) < m.rmin)
  obtain ⟨hc_mem_raw, hφ⟩ := density_and_score_at hP hN0 hNn H hatt hc_ce hrN_R hrmin_pos hm.rho.1 hraw
  have hc0_le : (st.c0 : ℝ) ≤ optimalConstant n := by
    unfold FinitePanelStep.c0; push_cast; linarith only [certConstCE_lower, hc_lo_K]
  have hc1_ge : optimalConstant n ≤ (st.c1 : ℝ) := by
    rw [hc1_eq, Rat.cast_min]
    refine le_min hc_cap ?_; push_cast; exact hc_mem_raw.2
  have hc0_nn : 0 ≤ (st.c0 : ℝ) := by
    unfold FinitePanelStep.c0; push_cast
    have : 0 ≤ (st.K : ℝ) / (st.N : ℝ) := div_nonneg (by exact_mod_cast hK0) (by positivity)
    linarith only [this]
  have hc_nn : 0 ≤ optimalConstant n := hc0_nn.trans hc0_le
  -- `P0 ≤ supportGapDefect P` and `finiteConstATight` bound:
  have hP0_le : (st.P0 : ℝ) ≤ supportGapDefect P := by
    have hcell := cell_P0_le_defect hP hsV hp hEncL.1 g hgL hgR
    dsimp only [FinitePanelStep.cell] at hcell
    unfold FinitePanelStep.P0
    exact hcell
  have hA_bound := finiteConstATight_bound hP hsV hS_sym hp hP0_le hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hm hrmin1 hm_dout_eq
  let φ_lo : ℝ := (39886 / 100000 : ℝ) * (1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)))
  have hφ_nn : 0 ≤ φ_lo := by
    dsimp [φ_lo]
    exact mul_nonneg (by norm_num) (by rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hrN_R])
  have hrem_env : ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      conservationRemainder P n H (optimalConstant n) ≤
        (st.kF : ℝ) + optimalConstant n * finiteConstATight st.cell st.sqrtCert m st.P0 (thirdAbsoluteMoment P) +
          (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (optimalConstant n) + (st.sF : ℝ)) *
            |H| -
          centralCurvatureNoExtra m φ_lo (optimalConstant n) (thirdAbsoluteMoment P) * H ^ 2 := by
    intro pos hray
    have hA_c := mul_le_mul_of_nonneg_left hA_bound hc_nn
    have hE_le := (le_abs_self _).trans hE
    set φ : ℝ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
    have hφ_lo : φ_lo ≤ φ := hφ.1
    have hφ0 : 0 ≤ φ := hφ_nn.trans hφ_lo
    have hcurv : centralCurvatureNoExtra m φ_lo (optimalConstant n) (thirdAbsoluteMoment P) * H ^ 2 ≤
        H ^ 2 * (optimalConstant n * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) := by
      have h1 : φ * (m.gl : ℝ) / 2 ≤ φ * thirdSignedMoment P / 2 := by
        have := mul_le_mul_of_nonneg_left hm.gamma.1 hφ0; linarith only [this]
      have h2 : min ((1 / 2 : ℝ) * φ_lo * (m.gl : ℝ)) ((1 / 5 : ℝ) * (m.gl : ℝ)) ≤ φ * (m.gl : ℝ) / 2 := by
        rcases le_total 0 (m.gl : ℝ) with hgl | hgl
        · exact (min_le_left _ _).trans (by have := mul_le_mul_of_nonneg_right hφ_lo hgl; linarith only [this])
        · exact (min_le_right _ _).trans (by have := mul_le_mul_of_nonpos_right hφ.2 hgl; linarith only [this])
      have hm_sq := mul_le_mul_of_nonneg_right (h2.trans h1) (sq_nonneg H)
      unfold centralCurvatureNoExtra; linarith only [hm_sq]
    have hlin : H * (optimalConstant n * k1Moment P + φ * supportGapOmega P) ≤
        centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (optimalConstant n) * |H| := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hray
        rw [abs_of_nonpos hray]; unfold centralSignedLinear; simp only [Bool.false_eq_true, ↓reduceIte]
        have hck : -(optimalConstant n * k1Moment P) ≤ optimalConstant n * (st.kNegCap : ℝ) := by
          have := mul_le_mul_of_nonneg_left (by linarith only [hk1.1] : -k1Moment P ≤ (st.kNegCap : ℝ)) hc_nn
          linarith only [this]
        have ho_neg : φ * (-supportGapOmega P) ≤
            max (-(φ_lo * (m.ulo : ℝ))) (-((2 / 5 : ℝ) * (m.ulo : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hm.omega.1) hφ0
          have h2 : φ * (-(m.ulo : ℝ)) ≤ max (-(φ_lo * (m.ulo : ℝ))) (-((2 / 5 : ℝ) * (m.ulo : ℝ))) := by
            rcases le_total 0 (-(m.ulo : ℝ)) with hu | hu
            · exact (mul_le_mul_of_nonneg_right hφ.2 hu).trans (by
                have := le_max_right (-(φ_lo * (m.ulo : ℝ))) (-((2 / 5 : ℝ) * (m.ulo : ℝ))); linarith only [this])
            · exact (mul_le_mul_of_nonpos_right hφ_lo hu).trans (by
                have := le_max_left (-(φ_lo * (m.ulo : ℝ))) (-((2 / 5 : ℝ) * (m.ulo : ℝ))); linarith only [this])
          exact h1.trans h2
        linarith only [mul_le_mul_of_nonneg_right (add_le_add hck ho_neg) (neg_nonneg.mpr hray)]
      · simp only [↓reduceIte] at hray
        rw [abs_of_nonneg hray]; unfold centralSignedLinear; simp only [↓reduceIte]
        have hk_pos := mul_le_mul_of_nonneg_left hk1.2 hc_nn
        have ho_pos : φ * supportGapOmega P ≤ max (φ_lo * (m.uhi : ℝ)) ((2 / 5 : ℝ) * (m.uhi : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hm.omega.2 hφ0
          have h2 : φ * (m.uhi : ℝ) ≤ max (φ_lo * (m.uhi : ℝ)) ((2 / 5 : ℝ) * (m.uhi : ℝ)) := by
            rcases le_total 0 (m.uhi : ℝ) with hu | hu
            · exact (mul_le_mul_of_nonneg_right hφ.2 hu).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonpos_right hφ_lo hu).trans (le_max_left _ _)
          exact h1.trans h2
        linarith only [mul_le_mul_of_nonneg_right (add_le_add hk_pos ho_pos) hray]
    unfold conservationRemainder
    change optimalConstant n * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
      H * (optimalConstant n * k1Moment P + φ * supportGapOmega P) -
      H ^ 2 * (optimalConstant n * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) +
      fourierRemainderE P n H ≤ _
    linarith only [hA_c, hE_le, hcurv, hlin]
  -- Extra phase curvature & conservation budget:
  have hqex_rmin_pos : 0 < extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (m.rmin : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).2 hqex_pos
    unfold extraPhaseCurvatureAtQ at hc; unfold extraPhaseCurvature
    push_cast at hc ⊢; exact hc
  have hqex_act_pos : 0 < extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (thirdAbsoluteMoment P) := by
    have h1m_nn : 0 ≤ 1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hrN_R]
    have hmono : extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (m.rmin : ℝ) ≤
        extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (thirdAbsoluteMoment P) := by
      unfold extraPhaseCurvature
      exact mul_le_mul_of_nonneg_left (by linarith only [hm.rho.1]) (by positivity)
    exact lt_of_lt_of_le hqex_rmin_pos hmono
  have hbud := conservation_refined_budget_of_defect_le hP n (by omega) H hatt hc_ce
    (Nat.cast_pos.mpr hN0) (Nat.cast_le.mpr hNn) hraw hrN_R hD hqex_act_pos
  have ht3_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)) (hP.contactGapL_nonneg n H)
  -- Convexity / concavity properties for `four_corner_bilinear_with_rebate_le_max`:
  have hD0 : 0 ≤ (st.cell.D : ℝ) := hP.supportGapDefect_nonneg.trans hD
  have hm_dout0 : 0 ≤ (m.dout : ℝ) := by
    rw [hm_dout_eq]
    have hq : 0 ≤ (momentCellAt st.cell st.sqrtCert).dout :=
      mul_nonneg (le_max_left _ _) ((by norm_num : (0 : ℚ) ≤ 1).trans (le_max_left _ _))
    exact_mod_cast hq
  have hA_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      finiteConstATight st.cell st.sqrtCert m st.P0 ((1 - t) * (m.rmin : ℝ) + t * (m.Rho : ℝ)) ≤
        (1 - t) * finiteConstATight st.cell st.sqrtCert m st.P0 (m.rmin : ℝ) +
          t * finiteConstATight st.cell st.sqrtCert m st.P0 (m.Rho : ℝ) := by
    intro t ht0 ht1
    simpa [smul_eq_mul] using
      (finiteConstATight_convexOn st.cell st.sqrtCert m st.P0 hD0 hm_dout0).2
        hrmin_pos.le (hrmin_pos.le.trans (hm.rho.1.trans hm.rho.2)) (sub_nonneg.mpr ht1) ht0 (by ring)
  let Qex_fun (c' r' : ℝ) : ℝ :=
    centralCurvatureNoExtra m φ_lo c' r' + extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) r'
  -- Evaluate on `[c0, c1]` or `[c0, cSplit] ∪ [cSplit, c1]`:
  have hsubrect : ∀ (cL cR : ℚ) (α₀ α₁ : ℝ),
      0 ≤ (cL : ℝ) → (cL : ℝ) ≤ optimalConstant n → optimalConstant n ≤ (cR : ℝ) →
      (α₀ + α₁ * optimalConstant n) * thirdAbsoluteMoment P ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P →
      (∀ c' ∈ ([cL, cR] : List ℚ), ∀ r' ∈ ([m.rmin, m.Rho] : List ℚ),
        max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) ≤
          (α₀ + α₁ * (c' : ℝ)) * (r' : ℝ)) →
      cL ∈ st.cCorners → cR ∈ st.cCorners →
      ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
        conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
        ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)]),
          cornerQuadAt st pos cr.1 cr.2 |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) ∧
          (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H| := by
    intro cL cR α₀ α₁ hcL0 hcL hcR haff_exc hreb_corners hcL_mem hcR_mem pos hray
    have hall := List.all_eq_true.mp hcc
    have hL_pair := (Bool.and_eq_true _ _).mp (hall cL hcL_mem)
    have hR_pair := (Bool.and_eq_true _ _).mp (hall cR hcR_mem)
    have hcR0 : 0 ≤ (cR : ℝ) := hcL0.trans (hcL.trans hcR)
    have hu00 := panelStep_corner_unpack st H hm_gen hcL0 hL_pair.1 pos
    have hu01 := panelStep_corner_unpack st H hm_gen hcL0 hL_pair.2 pos
    have hu10 := panelStep_corner_unpack st H hm_gen hcR0 hR_pair.1 pos
    have hu11 := panelStep_corner_unpack st H hm_gen hcR0 hR_pair.2 pos
    dsimp only at hu00 hu01 hu10 hu11
    have hB_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos
            ((1 - t) * (cL : ℝ) + t * (cR : ℝ)) ≤
          (1 - t) * centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (cL : ℝ) +
            t * centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (cR : ℝ) :=
      fun t _ _ => centralSignedLinear_affine_c m _ _ _ pos _ _ t
    have hrem := hrem_env pos hray
    have h4c_raw := four_corner_bilinear_with_rebate_le_max
      (A := finiteConstATight st.cell st.sqrtCert m st.P0)
      (B := centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos)
      (Q := centralCurvatureNoExtra m φ_lo)
      (K_F := (st.kF : ℝ)) (s_F := (st.sF : ℝ))
      (c₀ := (cL : ℝ)) (c := optimalConstant n) (c₁ := (cR : ℝ))
      (r₀ := (m.rmin : ℝ)) (r := thirdAbsoluteMoment P) (r₁ := (m.Rho : ℝ))
      (v := |H|) (α₀ := 0) (α₁ := 0) (qA := 0) (qB := 0) (qC := 0)
      hcL0 hcL hcR hm.rho.1 hm.rho.2
      hA_conv hB_conv
      (fun r' t => centralCurvatureNoExtra_aff_c m _ _ _ r' t)
      (fun c' t _ _ => centralCurvatureNoExtra_aff_r m _ c' _ _ t)
      (abs_nonneg H)
    dsimp only at h4c_raw
    have hraw_cap : conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) := by
      have hrem_abs := hrem; rw [← sq_abs H] at hrem_abs
      dsimp only [φ_lo] at hrem_abs h4c_raw hu00 hu01 hu10 hu11
      refine (le_trans (by linarith only [hrem_abs]) h4c_raw).trans (max_le (max_le ?_ ?_) (max_le ?_ ?_))
      · linarith only [hu00.1]
      · linarith only [hu01.1]
      · linarith only [hu10.1]
      · linarith only [hu11.1]
    have hD_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
        ((st.kF : ℝ) + optimalConstant n * finiteConstATight st.cell st.sqrtCert m st.P0 (thirdAbsoluteMoment P) -
          (α₀ + α₁ * optimalConstant n) * thirdAbsoluteMoment P - 0) +
          (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (optimalConstant n) + (st.sF : ℝ) - 0) *
            |H| -
          (Qex_fun (optimalConstant n) (thirdAbsoluteMoment P) - 0) * |H| ^ 2 := by
      rw [sq_abs H]; dsimp only [Qex_fun, φ_lo] at hrem ⊢; linarith only [hbud, haff_exc, ht3_nn, hrem]
    have h4c_W := four_corner_bilinear_with_rebate_le_max
      (A := finiteConstATight st.cell st.sqrtCert m st.P0)
      (B := centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos)
      (Q := Qex_fun)
      (K_F := (st.kF : ℝ)) (s_F := (st.sF : ℝ))
      (c₀ := (cL : ℝ)) (c := optimalConstant n) (c₁ := (cR : ℝ))
      (r₀ := (m.rmin : ℝ)) (r := thirdAbsoluteMoment P) (r₁ := (m.Rho : ℝ))
      (v := |H|) (α₀ := α₀) (α₁ := α₁) (qA := 0) (qB := 0) (qC := 0)
      hcL0 hcL hcR hm.rho.1 hm.rho.2
      hA_conv hB_conv
      (fun r' t => qex_aff_c m _ _ _ _ _ _ r' t)
      (fun c' t _ _ => qex_aff_r m _ _ _ _ c' _ _ t)
      (abs_nonneg H)
    dsimp only at h4c_W
    have h4_le_cq : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
        max (max (cornerQuadAt st pos cL m.rmin |H|) (cornerQuadAt st pos cL m.Rho |H|))
            (max (cornerQuadAt st pos cR m.rmin |H|) (cornerQuadAt st pos cR m.Rho |H|)) := by
      dsimp only [Qex_fun, φ_lo] at hD_le h4c_W hu00 hu01 hu10 hu11 ⊢
      simp only [sub_zero] at hD_le h4c_W
      refine (hD_le.trans h4c_W).trans (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
      · exact hu00.2.2 α₀ α₁ (hreb_corners cL (by simp) m.rmin (by simp))
      · exact hu01.2.2 α₀ α₁ (hreb_corners cL (by simp) m.Rho (by simp))
      · exact hu10.2.2 α₀ α₁ (hreb_corners cR (by simp) m.rmin (by simp))
      · exact hu11.2.2 α₀ α₁ (hreb_corners cR (by simp) m.Rho (by simp))
    obtain ⟨M_c, hM_le_all, hM_ex⟩ := list_max_cornerQuad st pos |H|
      [(cL, m.rmin), (cL, m.Rho), (cR, m.rmin), (cR, m.Rho)]
    obtain ⟨cr, hcr_4, hM_eq⟩ := hM_ex (by simp)
    have hmax4_le_M : max (max (cornerQuadAt st pos cL m.rmin |H|) (cornerQuadAt st pos cL m.Rho |H|))
        (max (cornerQuadAt st pos cR m.rmin |H|) (cornerQuadAt st pos cR m.Rho |H|)) ≤ M_c :=
      max_le (max_le (hM_le_all (cL, m.rmin) (by simp)) (hM_le_all (cL, m.Rho) (by simp)))
        (max_le (hM_le_all (cR, m.rmin) (by simp)) (hM_le_all (cR, m.Rho) (by simp)))
    have hcr_in_corners : cr ∈ st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)]) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_4
      rcases hcr_4 with rfl | rfl | rfl | rfl
      · exact List.mem_flatMap.mpr ⟨cL, hcL_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cL, hcL_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cR, hcR_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cR, hcR_mem, by simp⟩
    have hcr_W : cornerQuadAt st pos cr.1 cr.2 |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_4
      rcases hcr_4 with rfl | rfl | rfl | rfl
      · exact hu00.2.1
      · exact hu01.2.1
      · exact hu10.2.1
      · exact hu11.2.1
    rw [hM_eq] at hmax4_le_M
    exact ⟨hraw_cap, cr, hcr_in_corners, hcr_W, h4_le_cq.trans hmax4_le_M⟩
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have haff_K : ((st.K : ℝ) + 0 * optimalConstant n) * thirdAbsoluteMoment P ≤
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    rw [zero_mul, add_zero]; exact mul_le_mul_of_nonneg_right hK_exc hρ_nn
  have haff_N : (st.cSplit : ℝ) ≤ optimalConstant n →
      (-((st.N : ℝ) * (40974 / 100000 : ℝ)) + (st.N : ℝ) * optimalConstant n) * thirdAbsoluteMoment P ≤
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    intro hsp_le
    have hC_ge : (40974 / 100000 : ℝ) ≤ optimalConstant n := by
      unfold FinitePanelStep.cSplit at hsp_le; push_cast at hsp_le
      have : 0 ≤ (st.K : ℝ) / (st.N : ℝ) := div_nonneg (by exact_mod_cast hK0) (by positivity)
      linarith only [hsp_le, this]
    have h1 : (st.N : ℝ) * (optimalConstant n - 40974 / 100000) ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) (sub_nonneg.mpr hC_ge)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [certConstCE_upper]) (Nat.cast_nonneg n))
    have h2 := mul_le_mul_of_nonneg_right h1 hρ_nn
    linarith only [h2]
  have hr_mem_nn : ∀ r' ∈ ([m.rmin, m.Rho] : List ℚ), 0 ≤ (r' : ℝ) := by
    intro r' hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hrmin_pos.le
    · exact hrmin_pos.le.trans (hm.rho.1.trans hm.rho.2)
  have hK_reb : ∀ {cL cR : ℚ}, cR ≤ st.cSplit → cL ≤ cR →
      ∀ c' ∈ ([cL, cR] : List ℚ), ∀ r' ∈ ([m.rmin, m.Rho] : List ℚ),
        max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) ≤
          ((st.K : ℝ) + 0 * (c' : ℝ)) * (r' : ℝ) := by
    intro cL cR hcR_sp hcLR c' hc' r' hr'
    rw [zero_mul, add_zero]
    have hc'_sp : (c' : ℝ) ≤ (st.cSplit : ℝ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact_mod_cast (hcLR.trans hcR_sp)
      · exact_mod_cast hcR_sp
    have hle_K : (st.N : ℝ) * ((c' : ℝ) - 40974 / 100000) ≤ (st.K : ℝ) := by
      unfold FinitePanelStep.cSplit at hc'_sp; push_cast at hc'_sp
      have hNR : (0 : ℝ) < st.N := Nat.cast_pos.mpr hN0
      have hm := mul_le_mul_of_nonneg_left
        (by linarith only [hc'_sp] : (c' : ℝ) - 40974 / 100000 ≤ (st.K : ℝ) / (st.N : ℝ)) hNR.le
      have hid : (st.N : ℝ) * ((st.K : ℝ) / (st.N : ℝ)) = (st.K : ℝ) := mul_div_cancel₀ _ hNR.ne'
      linarith only [hm, hid]
    rw [max_eq_left hle_K]
  have hN_reb : ∀ {cL cR : ℚ}, st.cSplit ≤ cL → cL ≤ cR →
      ∀ c' ∈ ([cL, cR] : List ℚ), ∀ r' ∈ ([m.rmin, m.Rho] : List ℚ),
        max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) ≤
          (-((st.N : ℝ) * (40974 / 100000 : ℝ)) + (st.N : ℝ) * (c' : ℝ)) * (r' : ℝ) := by
    intro cL cR hsp_cL hcLR c' hc' r' hr'
    have hsp_c' : (st.cSplit : ℝ) ≤ (c' : ℝ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact_mod_cast hsp_cL
      · exact_mod_cast (hsp_cL.trans hcLR)
    have hge_K : (st.K : ℝ) ≤ (st.N : ℝ) * ((c' : ℝ) - 40974 / 100000) := by
      unfold FinitePanelStep.cSplit at hsp_c'; push_cast at hsp_c'
      have hNR : (0 : ℝ) < st.N := Nat.cast_pos.mpr hN0
      have hm := mul_le_mul_of_nonneg_left
        (by linarith only [hsp_c'] : (st.K : ℝ) / (st.N : ℝ) ≤ (c' : ℝ) - 40974 / 100000) hNR.le
      have hid : (st.N : ℝ) * ((st.K : ℝ) / (st.N : ℝ)) = (st.K : ℝ) := mul_div_cancel₀ _ hNR.ne'
      linarith only [hm, hid]
    rw [max_eq_right hge_K]; exact le_of_eq (by ring)
  have hbranch : ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
      (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) ∧
      ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)]),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H| := by
    intro pos hray
    by_cases hsp_mid : st.c0 < st.cSplit ∧ st.cSplit < st.c1
    · have hcc_eq : st.cCorners = [st.c0, st.cSplit, st.c1] := by
        unfold FinitePanelStep.cCorners; simp [hsp_mid]
      rcases le_total (optimalConstant n) (st.cSplit : ℝ) with hle_sp | hge_sp
      · obtain ⟨hr1, cr, hcr_m, hcr_W, hcr_D⟩ := hsubrect st.c0 st.cSplit (st.K : ℝ) 0
          hc0_nn hc0_le hle_sp haff_K (hK_reb le_rfl hsp_mid.1.le)
          (by rw [hcc_eq]; simp) (by rw [hcc_eq]; simp) pos hray
        exact ⟨hr1, by linarith only [hcr_D, hcr_W], cr, hcr_m, hcr_D⟩
      · have hsp_nn : 0 ≤ (st.cSplit : ℝ) := hc0_nn.trans ((by exact_mod_cast hsp_mid.1.le))
        obtain ⟨hr1, cr, hcr_m, hcr_W, hcr_D⟩ := hsubrect st.cSplit st.c1
          (-((st.N : ℝ) * (40974 / 100000 : ℝ))) (st.N : ℝ)
          hsp_nn hge_sp hc1_ge (haff_N hge_sp) (hN_reb le_rfl hsp_mid.2.le)
          (by rw [hcc_eq]; simp) (by rw [hcc_eq]; simp) pos hray
        exact ⟨hr1, by linarith only [hcr_D, hcr_W], cr, hcr_m, hcr_D⟩
    · have hcc_eq : st.cCorners = [st.c0, st.c1] := by
        unfold FinitePanelStep.cCorners; simp [hsp_mid]
      have hout : st.cSplit ≤ st.c0 ∨ st.c1 ≤ st.cSplit := by
        by_contra h; push Not at h; exact hsp_mid ⟨h.1, h.2⟩
      rcases hout with hsp_c0 | hc1_sp
      · have hsp_C : (st.cSplit : ℝ) ≤ optimalConstant n :=
          (by exact_mod_cast hsp_c0 : (st.cSplit : ℝ) ≤ st.c0).trans hc0_le
        obtain ⟨hr1, cr, hcr_m, hcr_W, hcr_D⟩ := hsubrect st.c0 st.c1
          (-((st.N : ℝ) * (40974 / 100000 : ℝ))) (st.N : ℝ)
          hc0_nn hc0_le hc1_ge (haff_N hsp_C) (hN_reb hsp_c0 hc0_le_c1)
          (by rw [hcc_eq]; simp) (by rw [hcc_eq]; simp) pos hray
        exact ⟨hr1, by linarith only [hcr_D, hcr_W], cr, hcr_m, hcr_D⟩
      · obtain ⟨hr1, cr, hcr_m, hcr_W, hcr_D⟩ := hsubrect st.c0 st.c1 (st.K : ℝ) 0
          hc0_nn hc0_le hc1_ge haff_K (hK_reb hc1_sp hc0_le_c1)
          (by rw [hcc_eq]; simp) (by rw [hcc_eq]; simp) pos hray
        exact ⟨hr1, by linarith only [hcr_D, hcr_W], cr, hcr_m, hcr_D⟩
  have hmain : conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
      (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) := by
    rcases le_total 0 H with hHp | hHn
    · obtain ⟨hr1, hw1, _⟩ := hbranch true hHp; exact ⟨hr1, hw1⟩
    · obtain ⟨hr1, hw1, _⟩ := hbranch false hHn; exact ⟨hr1, hw1⟩
  -- Support ray contraction:
  have hsupp_next : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ) := by
    have hneg_ae : ∀ᵐ x ∂(P : Measure ℝ), -(st.rNegNext : ℝ) ≤ x := by
      unfold FinitePanelStep.rNegNext
      cases hrN_eq : st.rNegNext40 with
      | none => exact hsupp.mono fun _ hx => hx.1
      | some trip =>
        rcases trip with ⟨R40, rhoU, bNegU⟩
        rw [hrN_eq] at hrayN
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayN
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbNeg_or⟩, hray_ok⟩ := hrayN
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : -signedSecondMoment P ≤ bNegU.toReal := by
          rcases hbNeg_or with hbNeg_le | ⟨hb0, hb1, hgap_q⟩
          · exact (neg_le_neg hm.beta.1).trans (by rw [← sratToRat_cast]; exact_mod_cast hbNeg_le)
          · have hb0R : 0 < bNegU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
            have hb1R : bNegU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
            have hgapR : rhoU.toReal ^ 2 * (1 - bNegU.toReal ^ 2) < (1 + bNegU.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hP.abs_signedSecondMoment_lt_of_rho_le hρ_le_rU ⟨hb0R.le, hb1R⟩ hgapR
            exact (neg_lt.mp (abs_lt.mp habs).1).le
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayNegWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    have hpos_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ (st.rPosNext : ℝ) := by
      unfold FinitePanelStep.rPosNext
      cases hrP_eq : st.rPosNext40 with
      | none => exact hsupp.mono fun _ hx => hx.2
      | some trip =>
        rcases trip with ⟨R40, rhoU, bPosU⟩
        rw [hrP_eq] at hrayP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayP
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbPos_or⟩, hray_ok⟩ := hrayP
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : signedSecondMoment P ≤ bPosU.toReal := by
          rcases hbPos_or with hbPos_le | ⟨hb0, hb1, hgap_q⟩
          · exact hm.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbPos_le)
          · have hb0R : 0 < bPosU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
            have hb1R : bPosU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
            have hgapR : rhoU.toReal ^ 2 * (1 - bPosU.toReal ^ 2) < (1 + bPosU.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hP.abs_signedSecondMoment_lt_of_rho_le hρ_le_rU ⟨hb0R.le, hb1R⟩ hgapR
            exact (abs_lt.mp habs).2.le
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayPosWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    exact hneg_ae.and hpos_ae
  exact ⟨hmain.1, hmain.2, hsupp_next, hm,
    ⟨g, hgL, hgR, hEncL, max_le hal_g hEncL.2.2.1, max_le hbl_g hEncL.2.2.2⟩,
    fun pos hray => (hbranch pos hray).2.2⟩

/-- Complete soundness of a single `FinitePanelStep`. -/
theorem finitePanelStep_valid_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {alInit blInit : ℚ} {st : FinitePanelStep}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hst : st.valid tbl cRay S e q alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : st.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (st.K : ℝ) / (st.N : ℝ) ≤ optimalConstant n)
    (hK_exc : (st.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (st.cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNeg : ℝ)) (st.rPos : ℝ))
    (hD : supportGapDefect P ≤ (st.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (st.raw : ℝ))
    (hrlBox : (st.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st.ruBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st.etacBox : ℝ))
    (hgap_init : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
    (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ)) ∧
    MomentEnclosesAt st.moment P ∧
    (∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      FiniteGeomEncloses P g st.lastFrame ∧
      max (alInit : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left ∧
      max (blInit : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right) ∧
    (∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ corners,
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H|) :=
  finitePanelStep_validWithHCap_sound (hcCapOpt := none) htbl hscale hst hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
    hc_lo_K hK_exc hc_cap trivial hp hsupp hD hraw hrlBox hruBox hMcBox hetacBox hgap_init

/-- Soundness of `checkSignedThresholdGates`: certifies `-(Hminus : ℝ) ≤ H ∧ H ≤ (Hplus : ℝ)`. -/
private theorem checkSignedThresholdGates_sound {st : FinitePanelStep} {Hminus Hplus : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : st.N ≤ n) {H : ℝ}
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (henvV : st.env.Valid = true)
    (hp_env : (P (Ioi 0) : ℝ) ∈ Icc (st.env.pl : ℝ) (st.env.pu : ℝ))
    (hlastV : st.lastFrame.valid st.env st.rNeg st.rPos = true)
    (hEncL : FiniteGeomEncloses P g st.lastFrame)
    (hbase_ge : (3 / 2 : ℚ) * st.env.reserve ≤
      min (3 * (3162277660 / 1000000000 + 1) * st.lastFrame.bl)
          (3 * (3162277660 / 1000000000 + 3) * st.lastFrame.al))
    (hcc : st.cornersCheck = true)
    (hgates : checkSignedThresholdGates st Hminus Hplus = true)
    (hcorner_env : ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)]),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H|) :
    -(Hminus : ℝ) ≤ H ∧ H ≤ (Hplus : ℝ) := by
  -- First prove `(st.env.reserve : ℝ) ≤ supportGapDefect P`:
  have hres0R : 0 ≤ (st.env.reserve : ℝ) := by
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    exact_mod_cast henvV.2.2.2.2.2.2.2.2.2.1
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
  let baseR : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (st.lastFrame.bl : ℝ))
    (3 * (3162277660 / 1000000000 + 3) * (st.lastFrame.al : ℝ))
  have hbR : baseR ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.2
        (by exact_mod_cast hlastV.2.2.2.2.2.2.2.1.le) (by positivity))
    · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.1
        (by exact_mod_cast hlastV.2.2.2.2.2.2.1.le) (by positivity))
  have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
    rw [normInward_sum_eq hP g]
    have : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
      div_nonneg (sub_nonneg.mpr (hgL.trans hgR).le) (Mixture.signGap_pos hP).le
    linarith only [this]
  have hvp_nn : 0 ≤ baseR - (3 / 2 : ℝ) * (st.env.reserve : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).2 hbase_ge; push_cast at hc
    dsimp only [baseR]; linarith only [hc]
  obtain ⟨_, _, _, _, hbud_res⟩ := hP.linear_defect_budget_of_central_gap g hgL hgR
    (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := baseR - (3 / 2 : ℝ) * st.env.reserve)
    hres0R (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
    ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hbR (by norm_num) le_rfl
  have hres_le_D : (st.env.reserve : ℝ) ≤ supportGapDefect P := by
    linarith only [hbud_res, mul_nonneg hvp_nn (totalCondVariance_nonneg P)]
  have rhs_le : ((997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve : ℝ) ≤
      (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
    push_cast
    have hm1 := mul_le_mul (Nat.cast_le.mpr hNn) hres_le_D hres0R (Nat.cast_nonneg n)
    linarith only [hm1]
  unfold checkSignedThresholdGates at hgates
  unfold FinitePanelStep.cornersCheck at hcc
  have hall_g := List.all_eq_true.mp hgates
  have hall_c := List.all_eq_true.mp hcc
  have hc0_mem : st.c0 ∈ st.cCorners := by unfold FinitePanelStep.cCorners; split_ifs <;> simp
  have hg0_pair := (Bool.and_eq_true _ _).mp (hall_g st.c0 hc0_mem)
  have hg0_1 := hg0_pair.1; dsimp only at hg0_1; rw [decide_eq_true_eq] at hg0_1
  have hHp0R : 0 ≤ (Hplus : ℝ) := by exact_mod_cast hg0_1.1
  have hHm0R : 0 ≤ (Hminus : ℝ) := by exact_mod_cast hg0_1.2.1
  constructor
  · by_contra hlt_neg
    have hH_neg : H < -(Hminus : ℝ) := not_le.mp hlt_neg
    have hH_le0 : H ≤ 0 := by linarith only [hH_neg, hHm0R]
    obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env false
      (show (if false then 0 ≤ H else H ≤ 0) by simp only [Bool.false_eq_true, ↓reduceIte]; exact hH_le0)
    rcases List.mem_flatMap.mp hcr_mem with ⟨c', hc'_mem, hcr_two⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_two
    have hg_pair := (Bool.and_eq_true _ _).mp (hall_g c' hc'_mem)
    have hc_pair := (Bool.and_eq_true _ _).mp (hall_c c' hc'_mem)
    have h_one_g : (let m := st.moment
        let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
        let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve
        let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert m st.P0 cr.2
        let Qex := centralCurvatureNoExtraQ m phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
        let Bn := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF false cr.1
        let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
        0 < Qex ∧ 0 ≤ Hminus ∧ Bn ≤ 2 * Qex * Hminus ∧
          A - reb + Bn * Hminus - Qex * Hminus ^ 2 < rhs) := by
      rcases hcr_two with rfl | rfl
      · have g1 := hg_pair.1; dsimp only at g1; rw [decide_eq_true_eq] at g1
        have c1 := hc_pair.1; dsimp only at c1; rw [decide_eq_true_eq] at c1
        dsimp only; exact ⟨c1.2.1, g1.2.1, g1.2.2.2.2.1, g1.2.2.2.2.2⟩
      · have g2 := hg_pair.2; dsimp only at g2; rw [decide_eq_true_eq] at g2
        have c2 := hc_pair.2; dsimp only at c2; rw [decide_eq_true_eq] at c2
        dsimp only; exact ⟨c2.2.1, g2.2.1, g2.2.2.2.2.1, g2.2.2.2.2.2⟩
    dsimp only at h_one_g
    obtain ⟨hQe0, hHm0, hBn_slope, hval_lt⟩ := h_one_g
    have hHm0R : 0 ≤ (Hminus : ℝ) := by exact_mod_cast hHm0
    have habs_gt : (Hminus : ℝ) < |H| := by
      rw [abs_of_nonpos (by linarith only [hH_neg, hHm0R])]; linarith only [hH_neg]
    unfold cornerQuadAt at hcr_D
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2
    let Qex := centralCurvatureNoExtraQ st.moment phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
    let Bn := centralLinearQ st.moment st.kNegCap st.kPosCap phiLo st.sF false cr.1
    let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
    have hQeR : 0 < (Qex : ℝ) := by dsimp only [Qex, phiLo]; exact_mod_cast hQe0
    have hBnR : (Bn : ℝ) ≤ 2 * (Qex : ℝ) * (Hminus : ℝ) := by
      dsimp only [Bn, Qex, phiLo]
      have hc := (Rat.cast_le (K := ℝ)).2 hBn_slope; push_cast at hc ⊢; exact hc
    have hvalR : ((A - reb : ℚ) : ℝ) + (Bn : ℝ) * (Hminus : ℝ) - (Qex : ℝ) * (Hminus : ℝ) ^ 2 <
        ((997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve : ℝ) := by
      dsimp only [A, reb, Bn, Qex, phiLo]
      have hc := (Rat.cast_lt (K := ℝ)).2 hval_lt; push_cast at hc ⊢; exact hc
    have hdec_quad : (((A - reb : ℚ) : ℝ) + (Bn : ℝ) * (Hminus : ℝ) - (Qex : ℝ) * (Hminus : ℝ) ^ 2) -
        (((A - reb : ℚ) : ℝ) + (Bn : ℝ) * |H| - (Qex : ℝ) * |H| ^ 2) =
        (|H| - (Hminus : ℝ)) * ((Qex : ℝ) * (|H| + (Hminus : ℝ)) - (Bn : ℝ)) := by ring
    have hfac_nn : 0 ≤ (Qex : ℝ) * (|H| + (Hminus : ℝ)) - (Bn : ℝ) := by
      nlinarith only [hQeR, habs_gt, hBnR]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr habs_gt.le) hfac_nn
    dsimp only [A, reb, Bn, Qex, phiLo] at hvalR hdec_quad hprod_nn hcr_D
    linarith only [hcr_D, rhs_le, hvalR, hdec_quad, hprod_nn]
  · by_contra hgt_pos
    have hH_pos : (Hplus : ℝ) < H := not_le.mp hgt_pos
    obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env true (hHp0R.trans hH_pos.le)
    rcases List.mem_flatMap.mp hcr_mem with ⟨c', hc'_mem, hcr_two⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_two
    have hg_pair := (Bool.and_eq_true _ _).mp (hall_g c' hc'_mem)
    have hc_pair := (Bool.and_eq_true _ _).mp (hall_c c' hc'_mem)
    have h_one_g : (let m := st.moment
        let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
        let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve
        let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert m st.P0 cr.2
        let Qex := centralCurvatureNoExtraQ m phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
        let Bp := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF true cr.1
        let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
        0 < Qex ∧ Bp ≤ 2 * Qex * Hplus ∧
          A - reb + Bp * Hplus - Qex * Hplus ^ 2 < rhs) := by
      rcases hcr_two with rfl | rfl
      · have g1 := hg_pair.1; dsimp only at g1; rw [decide_eq_true_eq] at g1
        have c1 := hc_pair.1; dsimp only at c1; rw [decide_eq_true_eq] at c1
        dsimp only; exact ⟨c1.2.1, g1.2.2.1, g1.2.2.2.1⟩
      · have g2 := hg_pair.2; dsimp only at g2; rw [decide_eq_true_eq] at g2
        have c2 := hc_pair.2; dsimp only at c2; rw [decide_eq_true_eq] at c2
        dsimp only; exact ⟨c2.2.1, g2.2.2.1, g2.2.2.2.1⟩
    dsimp only at h_one_g
    obtain ⟨hQe0, hBp_slope, hval_lt⟩ := h_one_g
    have habs_gt : (Hplus : ℝ) < |H| := by
      rw [abs_of_nonneg (hHp0R.trans hH_pos.le)]; exact hH_pos
    unfold cornerQuadAt at hcr_D
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2
    let Qex := centralCurvatureNoExtraQ st.moment phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
    let Bp := centralLinearQ st.moment st.kNegCap st.kPosCap phiLo st.sF true cr.1
    let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
    have hQeR : 0 < (Qex : ℝ) := by dsimp only [Qex, phiLo]; exact_mod_cast hQe0
    have hBpR : (Bp : ℝ) ≤ 2 * (Qex : ℝ) * (Hplus : ℝ) := by
      dsimp only [Bp, Qex, phiLo]
      have hc := (Rat.cast_le (K := ℝ)).2 hBp_slope; push_cast at hc ⊢; exact hc
    have hvalR : ((A - reb : ℚ) : ℝ) + (Bp : ℝ) * (Hplus : ℝ) - (Qex : ℝ) * (Hplus : ℝ) ^ 2 <
        ((997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve : ℝ) := by
      dsimp only [A, reb, Bp, Qex, phiLo]
      have hc := (Rat.cast_lt (K := ℝ)).2 hval_lt; push_cast at hc ⊢; exact hc
    have hdec_quad : (((A - reb : ℚ) : ℝ) + (Bp : ℝ) * (Hplus : ℝ) - (Qex : ℝ) * (Hplus : ℝ) ^ 2) -
        (((A - reb : ℚ) : ℝ) + (Bp : ℝ) * |H| - (Qex : ℝ) * |H| ^ 2) =
        (|H| - (Hplus : ℝ)) * ((Qex : ℝ) * (|H| + (Hplus : ℝ)) - (Bp : ℝ)) := by ring
    have hfac_nn : 0 ≤ (Qex : ℝ) * (|H| + (Hplus : ℝ)) - (Bp : ℝ) := by
      nlinarith only [hQeR, habs_gt, hBpR]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr habs_gt.le) hfac_nn
    dsimp only [A, reb, Bp, Qex, phiLo] at hvalR hdec_quad hprod_nn hcr_D
    linarith only [hcr_D, rhs_le, hvalR, hdec_quad, hprod_nn]

/-- Certified survivor bundle emitted by `.toCount` on `(cur, finalStep)`. -/
structure CountPanelSurvivor (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (cur : PanelCarry) (st : FinitePanelStep)
    (Hminus Hplus : URat) (quads : List FiniteQuadSpec) : Prop where
  std : StandardizedLaw P
  prob : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ)
  rho : thirdAbsoluteMoment P ∈ Icc (max cur.rlBox st.moment.rmin : ℝ) (min cur.ruBox st.moment.Rho : ℝ)
  beta : signedSecondMoment P ∈ Icc (st.moment.betaLo : ℝ) (st.moment.betaHi : ℝ)
  theta : totalCondVariance P ≤ (st.lastFrame.theta : ℝ)
  supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ)
  h_bounds : -Hminus.toReal ≤ H ∧ H ≤ Hplus.toReal
  defect_carry : supportGapDefect P ≤ (cur.D : ℝ)
  defect_wnext : (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ)
  quad_dom : quads ≠ [] → ∃ q ∈ quads,
    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H
  gap : ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right
  gap_bounds : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    max (cur.al : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left ∧
    max (cur.bl : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right ∧
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -((st.rNegNext / st.lastFrame.gapLo - st.pl : ℚ) : ℝ) ≤ u) ∧
    (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ ((st.rPosNext / st.lastFrame.gapLo - (1 - st.pu) : ℚ) : ℝ)) ∧
    (let last := st.lastFrame
     let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
       (3 * (3162277660 / 1000000000 + 3) * last.al)
     let vPrice := base - (3 / 2 : ℚ) * st.env.reserve
     let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
     0 < (iPrice : ℝ) ∧ 0 < (vPrice : ℝ) ∧ 0 < 1 - (last.theta : ℝ) ∧ 0 < (st.sqrtCert.sHi : ℝ) ∧
     (st.env.reserve : ℝ) +
       (iPrice : ℝ) * (negNormInward P (-g.left) + posNormInward P g.right) +
       ((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * Mixture.signNoiseBudget P ≤
       supportGapDefect P)

/-- Computable compatibility check verifying that a `CountPanelSurvivor` on `(cur, st, outcome)`
implies `FiniteCountHyp spec P H` at sample size `n = spec.n` (supporting both same-index and
transferred floor-`N` acquisitions `st.N ≤ spec.n` and optional `[rhoLo, rhoHi]` / `[pL, pU]`
sub-splits). -/
def checkCountPanelMatchesSpec (cur : PanelCarry) (st : FinitePanelStep)
    (Hminus Hplus : URat) (quads : List FiniteQuadSpec) (spec : FiniteCountSpec) : Bool :=
  let last := st.lastFrame
  let m := st.moment
  let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
    (3 * (3162277660 / 1000000000 + 3) * last.al)
  let vPrice := base - (3 / 2 : ℚ) * st.env.reserve
  let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
  let E_n := max 0 (st.WNext - (spec.n : ℚ) * st.env.reserve)
  let out0 := st.rNegNext / last.gapLo - st.pl
  let out1 := st.rPosNext / last.gapLo - (1 - st.pu)
  let quadOk : Bool :=
    match spec.quads with
    | [] => true
    | _ =>
      !quads.isEmpty &&
      quads.all fun qOut =>
        spec.quads.any fun qS =>
          decide (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
              (sratToRat qOut.fPlus - sratToRat qS.fPlus)
              (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hplus) ≤ 0 ∧
            maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
              (sratToRat qOut.fMinus - sratToRat qS.fMinus)
              (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hminus) ≤ 0)
  let thetaOk : Bool :=
    match spec.thetaHiOpt with
    | none => true
    | some th => decide (last.theta ≤ uratToRat th)
  let betaOk : Bool :=
    match spec.betaOpt with
    | none => true
    | some (bl, bh) =>
      let rHi := min (uratToRat spec.rhoHi) (min cur.ruBox m.Rho)
      decide (
        (sratToRat bl ≤ m.betaLo ∨
          (sratToRat bl < 0 ∧ -1 < sratToRat bl ∧
            rHi ^ 2 * (1 - (sratToRat bl) ^ 2) < (1 + (sratToRat bl) ^ 2) ^ 2)) ∧
        (m.betaHi ≤ sratToRat bh ∨
          (0 < sratToRat bh ∧ sratToRat bh < 1 ∧
            rHi ^ 2 * (1 - (sratToRat bh) ^ 2) < (1 + (sratToRat bh) ^ 2) ^ 2)))
  spec.valid && quadOk && thetaOk && betaOk &&
  decide (st.N ≤ spec.n ∧
    0 < uratToRat spec.gapA ∧ uratToRat spec.gapA ≤ max cur.al last.al ∧
    0 < uratToRat spec.gapB ∧ uratToRat spec.gapB ≤ max cur.bl last.bl ∧
    st.rNegNext ≤ uratToRat spec.rNeg ∧ st.rPosNext ≤ uratToRat spec.rPos ∧
    out0 ≤ uratToRat spec.outer0 ∧ out1 ≤ uratToRat spec.outer1 ∧
    uratToRat Hminus ≤ uratToRat spec.hMinus ∧ uratToRat Hplus ≤ uratToRat spec.hPlus ∧
    min cur.D (st.WNext / (spec.n : ℚ)) ≤ uratToRat spec.dCap ∧
    st.sqrtCert.sHi * E_n / (vPrice * (1 - last.theta)) ≤ uratToRat spec.lamMax ∧
    E_n / ((spec.n : ℚ) * iPrice) ≤ uratToRat spec.d0 ∧
    uratToRat spec.bCharge ≤ st.env.reserve ∧
    uratToRat spec.gCharge ≤ iPrice ∧
    uratToRat spec.hCharge ≤ vPrice * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi))

/-- Soundness of `checkCountPanelMatchesSpec`: turns `CountPanelSurvivor` (plus sub-cell `(p, ρ)`
membership when a panel is sub-split across `[pL, pU]` or `[rhoLo, rhoHi]`) into `FiniteCountHyp`. -/
theorem checkCountPanelMatchesSpec_sound {P : ProbabilityMeasure ℝ} {n : ℕ} {H : ℝ}
    {cur : PanelCarry} {st : FinitePanelStep}
    {Hminus Hplus : URat} {quads : List FiniteQuadSpec} {spec : FiniteCountSpec}
    (hsurv : CountPanelSurvivor P n H cur st Hminus Hplus quads)
    (hn_eq : spec.n = n)
    (hmatch : checkCountPanelMatchesSpec cur st Hminus Hplus quads spec = true)
    (hp_spec : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal)
    (hrho_spec : thirdAbsoluteMoment P ∈ Icc spec.rhoLo.toReal spec.rhoHi.toReal) :
    FiniteCountHyp spec P H := by
  subst hn_eq
  unfold checkCountPanelMatchesSpec at hmatch
  simp only [Bool.and_eq_true] at hmatch
  obtain ⟨⟨⟨⟨hsp_v, hq_ok⟩, hth_ok⟩, hbe_ok⟩, hdec⟩ := hmatch
  rw [decide_eq_true_eq] at hdec
  obtain ⟨hNn, hgapA0, hgapA_le, hgapB0, hgapB_le, hrN_le, hrP_le, hout0_le, hout1_le,
    hHm_le, hHp_le, hdCap_le, hlam_le, hd0_le, hbCh_le, hgCh_le, hhCh_le⟩ := hdec
  obtain ⟨g0, ⟨hg0L, hg0R⟩, _⟩ := hsurv.gap
  obtain ⟨hal_g0, hbl_g0, hno0_g0, hno1_g0, hiP_pos, hvP_pos, h1mth_pos, hsHi_pos, hbud_g0⟩ :=
    hsurv.gap_bounds g0 hg0L hg0R
  have hgapA_pos : 0 < spec.gapA.toReal := by rw [← uratToRat_cast]; exact_mod_cast hgapA0
  have hgapB_pos : 0 < spec.gapB.toReal := by rw [← uratToRat_cast]; exact_mod_cast hgapB0
  have hgapA_R : spec.gapA.toReal ≤ -g0.left := by
    have hc : spec.gapA.toReal ≤ max (cur.al : ℝ) (st.lastFrame.al : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hgapA_le
    exact hc.trans hal_g0
  have hgapB_R : spec.gapB.toReal ≤ g0.right := by
    have hc : spec.gapB.toReal ≤ max (cur.bl : ℝ) (st.lastFrame.bl : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hgapB_le
    exact hc.trans hbl_g0
  have hsupp_compl : (P : Measure ℝ).support ⊆ (Ioo g0.left g0.right)ᶜ :=
    Measure.support_subset_of_isClosed isOpen_Ioo.isClosed_compl
      (measure_eq_zero_iff_ae_notMem.mp g0.measure_gap)
  have hsupp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-spec.gapA.toReal) spec.gapB.toReal := by
    intro y hy hy_mem
    exact hsupp_compl hy ⟨by linarith only [hy_mem.1, hgapA_R], by linarith only [hy_mem.2, hgapB_R]⟩
  have hzero_notMem : (0 : ℝ) ∉ (P : Measure ℝ).support := fun h0 =>
    hsupp_gap 0 h0 ⟨by linarith only [hgapA_pos], hgapB_pos⟩
  have hsupp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.rNeg.toReal) spec.rPos.toReal := by
    have hrN_R : (st.rNegNext : ℝ) ≤ spec.rNeg.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrN_le
    have hrP_R : (st.rPosNext : ℝ) ≤ spec.rPos.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrP_le
    exact hsurv.supp.mono fun _ hx => ⟨by linarith only [hx.1, hrN_R], hx.2.trans hrP_R⟩
  have hout0_R : ((st.rNegNext / st.lastFrame.gapLo - st.pl : ℚ) : ℝ) ≤ spec.outer0.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hout0_le
  have hout1_R : ((st.rPosNext / st.lastFrame.gapLo - (1 - st.pu) : ℚ) : ℝ) ≤ spec.outer1.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hout1_le
  have hh_bounds : -spec.hMinus.toReal ≤ H ∧ H ≤ spec.hPlus.toReal := by
    have h1 : Hminus.toReal ≤ spec.hMinus.toReal := by
      rw [← uratToRat_cast, ← uratToRat_cast]; exact_mod_cast hHm_le
    have h2 : Hplus.toReal ≤ spec.hPlus.toReal := by
      rw [← uratToRat_cast, ← uratToRat_cast]; exact_mod_cast hHp_le
    exact ⟨by linarith only [hsurv.h_bounds.1, h1], hsurv.h_bounds.2.trans h2⟩
  have hsp_parts : Nat.ble 2 spec.n = true ∧ spec.lamMax.pos = true ∧ spec.d0.pos = true := by
    unfold FiniteCountSpec.valid at hsp_v
    simp only [Bool.and_eq_true] at hsp_v
    tauto
  have hn_pos : (0 : ℝ) < (spec.n : ℝ) := by
    have h2 := Nat.le_of_ble_eq_true hsp_parts.1
    exact_mod_cast (by omega : 0 < spec.n)
  have hdCap_act : supportGapDefect P ≤ spec.dCap.toReal := by
    have hW_div : supportGapDefect P ≤ (st.WNext : ℝ) / (spec.n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith only [hsurv.defect_wnext])
    have hmin_le : supportGapDefect P ≤ ((min cur.D (st.WNext / (spec.n : ℚ)) : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
      exact le_min hsurv.defect_carry hW_div
    exact hmin_le.trans (by rw [← uratToRat_cast]; exact_mod_cast hdCap_le)
  -- Quadratic domination:
  have hquad_bd : spec.quads ≠ [] →
      ∃ q ∈ spec.quads, (997 / 15000 : ℝ) * (spec.n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H := by
    intro hne
    cases hsq_eq : spec.quads with
    | nil => exact False.elim (hne hsq_eq)
    | cons qs0 qsRest =>
      rw [hsq_eq] at hq_ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hq_ok
      obtain ⟨qOut, hqOut_mem, hqOut_val⟩ := hsurv.quad_dom hq_ok.1
      have hex_qS := List.any_eq_true.mp (List.all_eq_true.mp hq_ok.2 qOut hqOut_mem)
      obtain ⟨qS, hqS_mem, hqS_dec⟩ := hex_qS
      rw [decide_eq_true_eq] at hqS_dec
      refine ⟨qS, hqS_mem, hqOut_val.trans ?_⟩
      unfold finiteQuadVal
      split_ifs with hH0
      · have hdiff := maxQuadDiffOnIccZero_sound
          (sratToRat qOut.a - sratToRat qS.a) (sratToRat qOut.fPlus - sratToRat qS.fPlus)
          (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hplus)
          hH0 (by rw [uratToRat_cast]; exact hsurv.h_bounds.2)
        have hle0 : (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
            (sratToRat qOut.fPlus - sratToRat qS.fPlus)
            (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hplus) : ℝ) ≤ 0 := by
          exact_mod_cast hqS_dec.1
        push_cast [sratToRat_cast, uratToRat_cast] at hdiff
        linarith only [hdiff, hle0]
      · have hH_neg : 0 ≤ -H := by linarith [not_le.mp hH0]
        have hdiff := maxQuadDiffOnIccZero_sound
          (sratToRat qOut.a - sratToRat qS.a) (sratToRat qOut.fMinus - sratToRat qS.fMinus)
          (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hminus)
          hH_neg (by rw [uratToRat_cast]; linarith only [hsurv.h_bounds.1])
        have hle0 : (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
            (sratToRat qOut.fMinus - sratToRat qS.fMinus)
            (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hminus) : ℝ) ≤ 0 := by
          exact_mod_cast hqS_dec.2
        push_cast [sratToRat_cast, uratToRat_cast] at hdiff
        have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
        rw [hsq_neg] at hdiff
        linarith only [hdiff, hle0]
  -- Joint `(d, spec.n * s)` budget & affine inequality:
  let last := st.lastFrame
  let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
    (3 * (3162277660 / 1000000000 + 3) * last.al)
  let vPrice := base - (3 / 2 : ℚ) * st.env.reserve
  let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
  let E_n : ℚ := max 0 (st.WNext - (spec.n : ℚ) * st.env.reserve)
  let sAct := Mixture.signNoiseBudget P
  let dAct := negNormInward P (-g0.left) + posNormInward P g0.right
  have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
  have hdAct_nn : 0 ≤ dAct := by
    obtain ⟨_, _, ha, hb, _⟩ := hsurv.std.supportGapDefect_ge_joint_and_simultaneous g0 hg0L hg0R
    exact add_nonneg ha hb
  have hmul_n := mul_le_mul_of_nonneg_left hbud_g0 hn_pos.le
  have hjoint_E : ((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
      (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) ≤ (E_n : ℝ) := by
    have hE_ge : (st.WNext : ℝ) - (spec.n : ℝ) * (st.env.reserve : ℝ) ≤ (E_n : ℝ) := by
      dsimp [E_n]; push_cast; exact le_max_right _ _
    have hid_n : (spec.n : ℝ) * ((st.env.reserve : ℝ) + (iPrice : ℝ) * dAct +
        ((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * sAct) =
        (spec.n : ℝ) * (st.env.reserve : ℝ) + ((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
        (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) := by ring
    dsimp only [dAct, sAct, iPrice, vPrice, base, last] at hid_n ⊢
    linarith only [hmul_n, hsurv.defect_wnext, hE_ge, hid_n]
  have hvCoeff_pos : 0 < ((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) := by
    push_cast; positivity
  have hiCoeff_pos : 0 < (spec.n : ℝ) * (iPrice : ℝ) := mul_pos hn_pos hiP_pos
  have hlam_R : ((st.sqrtCert.sHi * E_n / (vPrice * (1 - last.theta)) : ℚ) : ℝ) ≤ spec.lamMax.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hlam_le
  have hd0_R : ((E_n / ((spec.n : ℚ) * iPrice) : ℚ) : ℝ) ≤ spec.d0.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hd0_le
  have hlam_max : (spec.n : ℝ) * sAct ≤ spec.lamMax.toReal := by
    refine le_trans ?_ hlam_R
    push_cast
    rw [le_div_iff₀ (by dsimp only [vPrice, base, last]; exact mul_pos hvP_pos h1mth_pos)]
    have h1 : (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) ≤ (E_n : ℝ) := by
      linarith only [hjoint_E, mul_nonneg hiCoeff_pos.le hdAct_nn]
    push_cast at h1
    have hm := mul_le_mul_of_nonneg_left h1 hsHi_pos.le
    have hid : (st.sqrtCert.sHi : ℝ) *
        (((vPrice : ℝ) * (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ)) * ((spec.n : ℝ) * sAct)) =
        ((spec.n : ℝ) * sAct) * ((vPrice : ℝ) * (1 - (last.theta : ℝ))) := by
      field_simp [hsHi_pos.ne']
    dsimp only [vPrice, base, last] at hm hid ⊢
    linarith only [hm, hid]
  have hlam_pos : 0 < spec.lamMax.toReal := spec.lamMax.toReal_pos_of_pos hsp_parts.2.1
  have hd0_pos : 0 < spec.d0.toReal := spec.d0.toReal_pos_of_pos hsp_parts.2.2
  have hinward_aff_g0 : dAct ≤ spec.d0.toReal * (1 - ((spec.n : ℝ) * sAct) / spec.lamMax.toReal) := by
    have hE_nn : 0 ≤ (E_n : ℝ) := by dsimp [E_n]; push_cast; exact le_max_left _ _
    rcases eq_or_lt_of_le hE_nn with hEz | hE_pos
    · have hd_z : dAct = 0 := by
        have hnn1 : 0 ≤ ((spec.n : ℝ) * (iPrice : ℝ)) * dAct := mul_nonneg hiCoeff_pos.le hdAct_nn
        have hnn2 : 0 ≤ (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) :=
          mul_nonneg hvCoeff_pos.le (mul_nonneg hn_pos.le hsAct_nn)
        have hprod_z : ((spec.n : ℝ) * (iPrice : ℝ)) * dAct = 0 := by
          linarith only [hjoint_E, hEz, hnn1, hnn2]
        exact (mul_eq_zero.mp hprod_z).resolve_left hiCoeff_pos.ne'
      rw [hd_z]
      exact mul_nonneg hd0_pos.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam_max))
    · have hsum_one : dAct / spec.d0.toReal + ((spec.n : ℝ) * sAct) / spec.lamMax.toReal ≤ 1 := by
        let dCapE : ℝ := (E_n : ℝ) / ((spec.n : ℝ) * (iPrice : ℝ))
        let lCapE : ℝ := (st.sqrtCert.sHi : ℝ) * (E_n : ℝ) / ((vPrice : ℝ) * (1 - (last.theta : ℝ)))
        have hdCapE_pos : 0 < dCapE := div_pos hE_pos hiCoeff_pos
        have hlCapE_pos : 0 < lCapE := div_pos (mul_pos hsHi_pos hE_pos) (mul_pos hvP_pos h1mth_pos)
        have hdCapE_le : dCapE ≤ spec.d0.toReal := by push_cast at hd0_R; exact hd0_R
        have hlCapE_le : lCapE ≤ spec.lamMax.toReal := by push_cast at hlam_R; exact hlam_R
        have h1 : dAct / spec.d0.toReal ≤ dAct / dCapE :=
          div_le_div_of_nonneg_left hdAct_nn hdCapE_pos hdCapE_le
        have h2 : ((spec.n : ℝ) * sAct) / spec.lamMax.toReal ≤ ((spec.n : ℝ) * sAct) / lCapE :=
          div_le_div_of_nonneg_left (mul_nonneg hn_pos.le hsAct_nn) hlCapE_pos hlCapE_le
        have hid_sum : dAct / dCapE + ((spec.n : ℝ) * sAct) / lCapE =
            (((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
              (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct)) / (E_n : ℝ) := by
          dsimp [dCapE, lCapE]; push_cast
          field_simp [hE_pos.ne', hn_pos.ne', hiP_pos.ne', hsHi_pos.ne', hvP_pos.ne', h1mth_pos.ne']
        have hle1 : (((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
            (((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct)) / (E_n : ℝ) ≤ 1 :=
          (div_le_one hE_pos).mpr hjoint_E
        linarith only [h1, h2, hid_sum, hle1]
      have hm := mul_le_mul_of_nonneg_left hsum_one hd0_pos.le
      have hdiv_d : spec.d0.toReal * (dAct / spec.d0.toReal) = dAct := mul_div_cancel₀ _ hd0_pos.ne'
      linarith only [hm, hdiv_d,
        show spec.d0.toReal * (dAct / spec.d0.toReal + ((spec.n : ℝ) * sAct) / spec.lamMax.toReal) =
          spec.d0.toReal * (dAct / spec.d0.toReal) +
          spec.d0.toReal * (((spec.n : ℝ) * sAct) / spec.lamMax.toReal) by ring,
        show spec.d0.toReal * (1 - ((spec.n : ℝ) * sAct) / spec.lamMax.toReal) =
          spec.d0.toReal * 1 - spec.d0.toReal * (((spec.n : ℝ) * sAct) / spec.lamMax.toReal) by ring]
  have hinward_bud_g0 : spec.bCharge.toReal + spec.gCharge.toReal * dAct +
      spec.hCharge.toReal * ((spec.n : ℝ) * sAct) ≤ supportGapDefect P := by
    have hb_R : spec.bCharge.toReal ≤ (st.env.reserve : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hbCh_le
    have hg_R : spec.gCharge.toReal ≤ (iPrice : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hgCh_le
    have hh_R : spec.hCharge.toReal ≤ ((vPrice * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi) : ℚ) : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hhCh_le
    have hm_g := mul_le_mul_of_nonneg_right hg_R hdAct_nn
    have hm_h := mul_le_mul_of_nonneg_right hh_R (mul_nonneg hn_pos.le hsAct_nn)
    have hid_h : ((vPrice * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi) : ℚ) : ℝ) *
        ((spec.n : ℝ) * sAct) =
        ((vPrice * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * sAct := by
      push_cast; field_simp [hn_pos.ne', hsHi_pos.ne']
    dsimp only [dAct, sAct, iPrice, vPrice, base, last] at hm_g hm_h hid_h ⊢
    linarith only [hbud_g0, hb_R, hm_g, hm_h, hid_h]
  exact {
    std := hsurv.std
    zero_notMem_supp := hzero_notMem
    supp_gap := hsupp_gap
    supp_mem := hsupp_mem
    outer_bounds := ⟨hno0_g0.mono fun _ hu => (neg_le_neg hout0_R).trans hu,
      hno1_g0.mono fun _ hu => hu.trans hout1_R⟩
    prob_mem := hp_spec
    rho_lo := hrho_spec.1
    rho_hi := hrho_spec.2
    h_bounds := hh_bounds
    defect_le := hdCap_act
    quad_bound := hquad_bd
    lam_max := hlam_max
    inward_budget := fun g' hg'L hg'R => by
      have hg_eq : g' = g0 := (ExistsUnique.unique hsurv.gap ⟨hg'L, hg'R⟩ ⟨hg0L, hg0R⟩)
      subst hg_eq; exact hinward_bud_g0
    inward_affine := fun g' hg'L hg'R => by
      have hg_eq : g' = g0 := (ExistsUnique.unique hsurv.gap ⟨hg'L, hg'R⟩ ⟨hg0L, hg0R⟩)
      subst hg_eq; exact hinward_aff_g0
    theta_opt := by
      cases hth : spec.thetaHiOpt with
      | none => trivial
      | some th =>
        rw [hth] at hth_ok; rw [decide_eq_true_eq] at hth_ok
        exact hsurv.theta.trans (by rw [← uratToRat_cast]; exact_mod_cast hth_ok)
    beta_opt := by
      cases hbe : spec.betaOpt with
      | none => trivial
      | some bp =>
        rcases bp with ⟨bl, bh⟩
        rw [hbe] at hbe_ok; dsimp only at hbe_ok; rw [decide_eq_true_eq] at hbe_ok
        have hρ_rHi : thirdAbsoluteMoment P ≤
            min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ)) :=
          le_min hrho_spec.2 hsurv.rho.2
        refine ⟨?_, ?_⟩
        · rcases hbe_ok.1 with hbl_le | ⟨hbl_neg, hbl_m1, hgap_q⟩
          · exact (by rw [← sratToRat_cast]; exact_mod_cast hbl_le : bl.toReal ≤ (st.moment.betaLo : ℝ)).trans hsurv.beta.1
          · have hb0 : 0 < -bl.toReal := by
              have hc : bl.toReal < 0 := by rw [← sratToRat_cast]; exact_mod_cast hbl_neg
              linarith only [hc]
            have hb1 : -bl.toReal < 1 := by
              have hc : -1 < bl.toReal := by rw [← sratToRat_cast]; exact_mod_cast hbl_m1
              linarith only [hc]
            have hgapR : (min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ))) ^ 2 *
                (1 - (-bl.toReal) ^ 2) < (1 + (-bl.toReal) ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              simpa only [neg_sq] using hc
            have habs := hsurv.std.abs_signedSecondMoment_lt_of_rho_le hρ_rHi ⟨hb0.le, hb1⟩ hgapR
            linarith only [(abs_lt.mp habs).1]
        · rcases hbe_ok.2 with hbh_ge | ⟨hbh0, hbh1, hgap_q⟩
          · exact hsurv.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbh_ge)
          · have hb0 : 0 < bh.toReal := by rw [← sratToRat_cast]; exact_mod_cast hbh0
            have hb1 : bh.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hbh1
            have hgapR : (min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ))) ^ 2 *
                (1 - bh.toReal ^ 2) < (1 + bh.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hsurv.std.abs_signedSecondMoment_lt_of_rho_le hρ_rHi ⟨hb0.le, hb1⟩ hgapR
            exact (abs_lt.mp habs).2.le
  }

/-- Real postcondition established by `FinitePanelStep.checkOutcome` on `(cur, st)`. -/
def PanelOutcomeRealProp (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (cur : PanelCarry) (st : FinitePanelStep) : FinitePanelOutcome → Prop
  | .exclude => False
  | .toCount Hminus Hplus _ _ _ _ _ _ _ _ quads =>
    CountPanelSurvivor P n H cur st Hminus Hplus quads

private theorem mem_zip_idx {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : ℕ) (hx : i < xs.length) (hy : i < ys.length),
      (xs[i]'hx, ys[i]'hy) ∈ xs.zip ys
  | [], _, _, hx, _ => False.elim (Nat.not_lt_zero _ hx)
  | _, [], _, _, hy => False.elim (Nat.not_lt_zero _ hy)
  | _ :: _, _ :: _, 0, _, _ => List.Mem.head _
  | _ :: xs', _ :: ys', i + 1, hx, hy =>
      List.Mem.tail _ (mem_zip_idx xs' ys' i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy))

set_option maxHeartbeats 800000 in
private theorem finitePanelStep_checkOutcome_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} {H : ℝ} {cur : PanelCarry} {st : FinitePanelStep} {outcome : FinitePanelOutcome}
    (hNn : st.N ≤ n)
    (henvV : st.env.Valid = true)
    (hD_lt : st.D < (3162 / 1000 : ℚ) - 1)
    (hpl_eq : st.env.pl = st.pl) (hpu_eq : st.env.pu = st.pu)
    (hlastV : st.lastFrame.valid st.env st.rNeg st.rPos = true)
    (hsV : sqrtValidAt st.cell st.sqrtCert = true)
    (hcc : st.cornersCheck = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hD_cur : supportGapDefect P ≤ (cur.D : ℝ))
    (hD_st : supportGapDefect P ≤ (st.D : ℝ))
    (hrl_cur : (cur.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hru_cur : thirdAbsoluteMoment P ≤ (cur.ruBox : ℝ))
    (hWNext : (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ))
    (hsupp_next : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ))
    (hm : MomentEnclosesAt st.moment P)
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hEncL : FiniteGeomEncloses P g st.lastFrame)
    (hal_max : max (cur.al : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left)
    (hbl_max : max (cur.bl : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right)
    (hcorner_env : ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)]),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt st pos cr.1 cr.2 |H|)
    (hout : st.checkOutcome outcome = true) :
    PanelOutcomeRealProp P n H cur st outcome := by
  have hp_env : (P (Ioi 0) : ℝ) ∈ Icc (st.env.pl : ℝ) (st.env.pu : ℝ) := by
    rw [hpl_eq, hpu_eq]; exact hp
  have hres0R : 0 ≤ (st.env.reserve : ℝ) := by
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    exact_mod_cast henvV.2.2.2.2.2.2.2.2.2.1
  have hlastV_saved := hlastV
  obtain ⟨hrootL, hd_loL, _, _⟩ := finiteGeomFrame_gap hP hgL hgR henvV hp_env hlastV_saved hEncL
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
  let last := st.lastFrame
  let baseR : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
    (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ))
  have hbR : baseR ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.2
        (by exact_mod_cast hlastV.2.2.2.2.2.2.2.1.le) (by positivity))
    · exact (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hEncL.2.2.1
        (by exact_mod_cast hlastV.2.2.2.2.2.2.1.le) (by positivity))
  let iPriceR : ℝ := 6 * (1 - (last.theta : ℝ)) * (last.gapLo : ℝ) * (1 - (last.inward : ℝ))
  let vPriceR : ℝ := baseR - (3 / 2 : ℝ) * (st.env.reserve : ℝ)
  have hιL : iPriceR ≤ 6 * (1 - (last.theta : ℝ)) *
      Real.sqrt ((1 - (last.theta : ℝ)) / (st.env.vHi : ℝ)) * (1 - (last.inward : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrootL (by
      have : (last.theta : ℝ) < 1 := by exact_mod_cast hlastV.2.1
      linarith only [this])) (by
      have : (last.inward : ℝ) ≤ 1 := by exact_mod_cast hlastV.2.2.2.1
      linarith only [this])
  obtain ⟨ha0L, hb0L, _, _, hbudL⟩ := hP.linear_defect_budget_of_central_gap g hgL hgR hres0R
    (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
    hEncL.2.1 (by exact_mod_cast hlastV.2.2.2.1) (by exact_mod_cast hlastV.2.1)
    hEncL.1 hbR hιL le_rfl
  change (st.env.reserve : ℝ) + iPriceR * (negNormInward P (-g.left) + posNormInward P g.right) +
      vPriceR * totalCondVariance P ≤ supportGapDefect P at hbudL
  -- Conditional sign-noise outer bounds from `hsupp_next`:
  obtain ⟨_, _, _, hno0, hno1⟩ := signNoise_support_of_ae_mem_Icc hP hsupp_next g hgL hgR
  have hgLoR_pos : 0 < (last.gapLo : ℝ) := by exact_mod_cast hlastV.2.2.2.2.1
  have hrNext_nn : 0 ≤ (st.rNegNext : ℝ) ∧ 0 ≤ (st.rPosNext : ℝ) := by
    have hy0 := hsupp_next.and (Measure.support_mem_ae (μ := (P : Measure ℝ)))
    obtain ⟨x, hx, _⟩ := hy0.exists
    -- Actually `0 < st.rNegNext` may not be immediate if `x` has one sign; use `StandardizedLaw` mean zero!
    have hm0 := integral_mono_ae (integrable_const (-(st.rNegNext : ℝ))) hP.integrable_id
      (hsupp_next.mono fun _ hx => hx.1)
    have hm1 := integral_mono_ae hP.integrable_id (integrable_const (st.rPosNext : ℝ))
      (hsupp_next.mono fun _ hx => hx.2)
    rw [hP.mean_zero, integral_const, probReal_univ, one_smul] at hm0 hm1
    exact ⟨by linarith only [hm0], hm1⟩
  have hno0_strip : ∀ᵐ u ∂Mixture.negativeSignNoise P,
      -((st.rNegNext / last.gapLo - st.pl : ℚ) : ℝ) ≤ u := by
    refine hno0.mono fun u hu => le_trans ?_ hu.1
    push_cast
    have hdiv := div_le_div_of_nonneg_left hrNext_nn.1 hgLoR_pos hd_loL
    linarith only [hdiv, hp.1]
  have hno1_strip : ∀ᵐ u ∂Mixture.positiveSignNoise P,
      u ≤ ((st.rPosNext / last.gapLo - (1 - st.pu) : ℚ) : ℝ) := by
    refine hno1.mono fun u hu => hu.2.trans ?_
    push_cast
    have hdiv := div_le_div_of_nonneg_left hrNext_nn.2 hgLoR_pos hd_loL
    linarith only [hdiv, hp.2]
  -- Shared variance-to-noise-budget lower bound using `st.sqrtCert.sHi`:
  have hsHi_ge_pq : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) ≤ (st.sqrtCert.sHi : ℝ) := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV
    have hps := (rightExclusion_mul_one_sub_bounds hp).2
    have h2 : (st.sqrtCert.sHi : ℝ) = max ((st.pl : ℝ) * (1 - (st.pl : ℝ)))
        (max ((st.pu : ℝ) * (1 - (st.pu : ℝ)))
          (if (st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsV.2.1]; dsimp [FinitePanelStep.cell]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : st.pl ≤ 1 / 2 ∧ 1 / 2 ≤ st.pu
      · have hr : (st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        simp only [hq, hr]; norm_num
      · have hr : ¬ ((st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        simp only [hq, hr]; norm_num
    rw [h2]; exact hps
  have hpq_pos : 0 < (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) :=
    mul_one_sub_pos_of_mem_Ioo hP.real_positive_weight_mem_Ioo
  have hsHi_pos : 0 < (st.sqrtCert.sHi : ℝ) := hpq_pos.trans_le hsHi_ge_pq
  cases outcome with
  | exclude =>
    unfold FinitePanelStep.checkOutcome at hout
    dsimp only at hout; rw [decide_eq_true_eq] at hout
    have hvp_nn : 0 ≤ vPriceR := by
      have hc := (Rat.cast_le (K := ℝ)).2 hout.2; dsimp [vPriceR, baseR]; push_cast at hc; linarith only [hc]
    have hiP_nn : 0 ≤ iPriceR := by
      have h1 : (last.theta : ℝ) < 1 := by exact_mod_cast hlastV.2.1
      have h2 : (last.inward : ℝ) ≤ 1 := by exact_mod_cast hlastV.2.2.2.1
      dsimp [iPriceR]; positivity
    have hres_le_D : (st.env.reserve : ℝ) ≤ supportGapDefect P := by
      linarith only [hbudL, mul_nonneg hiP_nn (add_nonneg ha0L hb0L),
        mul_nonneg hvp_nn (totalCondVariance_nonneg P)]
    have hm1 := mul_le_mul (Nat.cast_le.mpr hNn) hres_le_D hres0R (Nat.cast_nonneg n)
    have hW_lt : (st.WNext : ℝ) < (st.N : ℝ) * (st.env.reserve : ℝ) := by
      have hc := (Rat.cast_lt (K := ℝ)).2 hout.1; push_cast at hc; exact hc
    linarith only [hWNext, hm1, hW_lt]
  | toCount Hminus Hplus lamMax d0Max alMin blMin betaMax rhoMax rNegU rPosU quads =>
    unfold FinitePanelStep.checkOutcome at hout
    dsimp only at hout
    simp only [Bool.and_eq_true] at hout
    obtain ⟨⟨⟨_, hgates⟩, hdec⟩, hzip⟩ := hout
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hbase_ge, hvP_q, hiP_q, _, _, _, _, _, _, _, _, _, hlen_eq⟩ := hdec
    have hH_bds := checkSignedThresholdGates_sound hP hNn hgL hgR henvV hp_env
      hlastV_saved hEncL hbase_ge hcc hgates hcorner_env
    rw [uratToRat_cast, uratToRat_cast] at hH_bds
    -- Prove `quad_dom`:
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    have hquad_dom : quads ≠ [] → ∃ q ∈ quads,
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H := by
      intro _
      rcases le_or_gt 0 H with hH0 | hH0
      · obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env true hH0
        obtain ⟨idx, hidx_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr_mem
        have hidx_q : idx < quads.length := hlen_eq ▸ hidx_lt
        let qSpec := quads[idx]'hidx_q
        have hpair_zip : (cr, qSpec) ∈ corners.zip quads := by
          rw [← hcr_eq]
          exact mem_zip_idx corners quads idx hidx_lt hidx_q
        have hdom_one := List.all_eq_true.mp hzip (cr, qSpec) hpair_zip
        dsimp only at hdom_one; rw [decide_eq_true_eq] at hdom_one
        obtain ⟨ha_le, hfp_le, _, hq_le⟩ := hdom_one
        refine ⟨qSpec, List.getElem_mem hidx_q, hcr_D.trans ?_⟩
        unfold cornerQuadAt finiteQuadVal
        rw [ite_eq_left_of_eq_true _ _ (eq_true hH0), abs_of_nonneg hH0]
        have haR : (((st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2) -
            max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2 : ℚ) : ℝ) ≤ qSpec.a.toReal := by
          rw [← sratToRat_cast]; exact_mod_cast ha_le
        have hfpR : (centralLinearQ st.moment st.kNegCap st.kPosCap
            ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF true cr.1 : ℝ) ≤
            qSpec.fPlus.toReal := by
          rw [← sratToRat_cast]; exact_mod_cast hfp_le
        have hqR : qSpec.qBudget.toReal ≤
            ((centralCurvatureNoExtraQ st.moment
              ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) cr.1 cr.2 +
              extraPhaseCurvatureAtQ st.raw st.N st.D cr.2 : ℚ) : ℝ) := by
          rw [← uratToRat_cast]; exact_mod_cast hq_le
        linarith only [haR, mul_le_mul_of_nonneg_right hfpR hH0,
          mul_le_mul_of_nonneg_right hqR (sq_nonneg H)]
      · obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env false hH0.le
        obtain ⟨idx, hidx_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr_mem
        have hidx_q : idx < quads.length := hlen_eq ▸ hidx_lt
        let qSpec := quads[idx]'hidx_q
        have hpair_zip : (cr, qSpec) ∈ corners.zip quads := by
          rw [← hcr_eq]
          exact mem_zip_idx corners quads idx hidx_lt hidx_q
        have hdom_one := List.all_eq_true.mp hzip (cr, qSpec) hpair_zip
        dsimp only at hdom_one; rw [decide_eq_true_eq] at hdom_one
        obtain ⟨ha_le, _, hfm_le, hq_le⟩ := hdom_one
        refine ⟨qSpec, List.getElem_mem hidx_q, hcr_D.trans ?_⟩
        unfold cornerQuadAt finiteQuadVal
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hH0)), abs_of_neg hH0]
        have haR : (((st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2) -
            max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2 : ℚ) : ℝ) ≤ qSpec.a.toReal := by
          rw [← sratToRat_cast]; exact_mod_cast ha_le
        have hfmR : (centralLinearQ st.moment st.kNegCap st.kPosCap
            ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF false cr.1 : ℝ) ≤
            qSpec.fMinus.toReal := by
          rw [← sratToRat_cast]; exact_mod_cast hfm_le
        have hqR : qSpec.qBudget.toReal ≤
            ((centralCurvatureNoExtraQ st.moment
              ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) cr.1 cr.2 +
              extraPhaseCurvatureAtQ st.raw st.N st.D cr.2 : ℚ) : ℝ) := by
          rw [← uratToRat_cast]; exact_mod_cast hq_le
        have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
        rw [hsq_neg]
        linarith only [haR, mul_le_mul_of_nonneg_right hfmR (neg_pos.mpr hH0).le,
          mul_le_mul_of_nonneg_right hqR (sq_nonneg H)]
    have huniq := unique_central_gap_of_defect_lt hP hD_st hD_lt
    -- Convert `vPriceR * totalCondVariance P` to `(vPrice * (1 - last.theta) / sHi) * sAct`:
    have hvP_pos : 0 < vPriceR := by
      have hc := (Rat.cast_lt (K := ℝ)).2 hvP_q; dsimp [vPriceR, baseR]; push_cast at hc; exact hc
    have hiP_pos : 0 < iPriceR := by
      have hc := (Rat.cast_lt (K := ℝ)).2 hiP_q; dsimp [iPriceR]; push_cast at hc; exact hc
    have h1mth_pos : 0 < 1 - (last.theta : ℝ) := by
      have hc : (last.theta : ℝ) < 1 := by exact_mod_cast hlastV.2.1
      linarith only [hc]
    have hv_to_s : (( (min (3 * (3162277660 / 1000000000 + 1) * last.bl)
          (3 * (3162277660 / 1000000000 + 3) * last.al) - (3 / 2 : ℚ) * st.env.reserve) *
          (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * Mixture.signNoiseBudget P ≤
        vPriceR * totalCondVariance P := by
      let sAct := Mixture.signNoiseBudget P
      have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
      have hθ_ratio := conditionalVariance_eq_budget_ratio hP
      have hden_ne : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + Mixture.signNoiseBudget P ≠ 0 :=
        (add_pos_of_pos_of_nonneg hpq_pos hsAct_nn).ne'
      have h1m_th : 1 - totalCondVariance P =
          (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) /
            ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct) := by
        rw [hθ_ratio]; dsimp only [sAct]
        field_simp [hden_ne]; ring
      have hstep1 : (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ) ≤
          (1 - totalCondVariance P) / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) :=
        (div_le_div_of_nonneg_left h1mth_pos.le hpq_pos hsHi_ge_pq).trans
          (div_le_div_of_nonneg_right (sub_le_sub_left hEncL.1 1) hpq_pos.le)
      have hstep2 : (1 - totalCondVariance P) / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) =
          1 / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct) := by
        rw [h1m_th, div_div, mul_comm _ ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))),
          ← div_div, div_self hpq_pos.ne']
      rw [hstep2] at hstep1
      have hm_s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 hvP_pos.le) hsAct_nn
      rw [hθ_ratio]; dsimp [vPriceR, baseR] at hm_s ⊢; push_cast
      linarith only [hm_s,
        show (min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
              (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ)) -
              3 / 2 * (st.env.reserve : ℝ)) * (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ) * sAct =
          (min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
              (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ)) -
              3 / 2 * (st.env.reserve : ℝ)) * ((1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ)) * sAct by ring,
        show (min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
              (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ)) -
              3 / 2 * (st.env.reserve : ℝ)) *
              (1 / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct)) * sAct =
          (min (3 * (3162277660 / 1000000000 + 1) * (last.bl : ℝ))
              (3 * (3162277660 / 1000000000 + 3) * (last.al : ℝ)) -
              3 / 2 * (st.env.reserve : ℝ)) *
              (sAct / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct)) by ring]
    exact {
      std := hP
      prob := hp
      rho := ⟨max_le hrl_cur hm.rho.1, le_min hru_cur hm.rho.2⟩
      beta := hm.beta
      theta := hEncL.1
      supp := hsupp_next
      h_bounds := hH_bds
      defect_carry := hD_cur
      defect_wnext := hWNext
      quad_dom := hquad_dom
      gap := huniq
      gap_bounds := fun g' hg'L hg'R => by
        have hgeq : g' = g := ExistsUnique.unique huniq ⟨hg'L, hg'R⟩ ⟨hgL, hgR⟩
        subst hgeq
        refine ⟨hal_max, hbl_max, hno0_strip, hno1_strip, ?_⟩
        dsimp only
        refine ⟨by dsimp [iPriceR] at hiP_pos; push_cast; exact hiP_pos,
          by dsimp [vPriceR, baseR] at hvP_pos; push_cast; exact hvP_pos,
          h1mth_pos, hsHi_pos, ?_⟩
        have hip_cast : ((6 * (1 - last.theta) * last.gapLo * (1 - last.inward) : ℚ) : ℝ) = iPriceR := by
          dsimp [iPriceR]; push_cast; rfl
        rw [hip_cast]
        linarith only [hbudL, hv_to_s]
    }

/-! ## 6. Multi-Step `PanelCarry`, `checkFinitePanelCover_sound`, & Negative Controls -/

private def PanelCarrySound (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) (cur : PanelCarry) : Prop :=
  thirdAbsoluteMoment P ∈ Icc (cur.rlBox : ℝ) (cur.ruBox : ℝ) ∧
  fourthMoment P ≤ (cur.McBox : ℝ) ∧
  fifthAbsoluteMoment P ≤ (cur.etacBox : ℝ) ∧
  (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(cur.rNeg : ℝ)) (cur.rPos : ℝ)) ∧
  supportGapDefect P ≤ (cur.D : ℝ) ∧
  conservationRemainder P n H (optimalConstant n) ≤ (cur.raw : ℝ) ∧
  (0 < cur.al ∨ 0 < cur.bl →
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (cur.al : ℝ) ≤ -g.left ∧ (cur.bl : ℝ) ≤ g.right)

private theorem stepPanelCarryWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {N n : ℕ} {K cap pl pu : ℚ} {cur next : PanelCarry} {st : FinitePanelStep}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (K : ℝ) / (N : ℝ) ≤ optimalConstant n)
    (hK_exc : (K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hcur : PanelCarrySound P n H cur)
    (hstep : stepPanelCarryWithHCap tbl cRay S e q hcCapOpt N K cap pl pu cur st = some next) :
    PanelCarrySound P n H next := by
  unfold stepPanelCarryWithHCap at hstep
  split_ifs at hstep with hcond
  injection hstep with hnext_eq; subst hnext_eq
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hst_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hD_le, hraw_le,
    hrl_le, hru_le, hMc_le, hetac_le⟩ := hcond
  have hst_v' := hst_v; unfold FinitePanelStep.validWithHCap at hst_v'
  simp only [Bool.and_eq_true] at hst_v'
  have hhdr := hst_v'.1.1.1.1.1.1.1.1.2; rw [decide_eq_true_eq] at hhdr
  have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.1
  have hN25 : 5 ≤ st.N := hhdr.1
  obtain ⟨hraw_nxt, hW_nxt, hsupp_nxt, hm_nxt, ⟨g, hgL, hgR, _, hal_m, hbl_m⟩, _⟩ :=
    finitePanelStep_validWithHCap_sound htbl hscale hst_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K hK_exc hc_cap hhc_cap hp
      (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ st.rNeg by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
      (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
      ((by exact_mod_cast hrl_le : (st.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
      (hcur.1.2.trans (by exact_mod_cast hru_le))
      (hcur.2.1.trans (by exact_mod_cast hMc_le))
      (hcur.2.2.1.trans (by exact_mod_cast hetac_le))
      (hcur.2.2.2.2.2.2 (Or.inl hal_pos))
  refine ⟨?_, ?_, ?_, hsupp_nxt, ?_, ?_, ?_⟩
  · constructor
    · rw [Rat.cast_max]; exact max_le hcur.1.1 hm_nxt.rho.1
    · rw [Rat.cast_min]; exact le_min hcur.1.2 hm_nxt.rho.2
  · rw [Rat.cast_min]; exact le_min hcur.2.1 hm_nxt.fourth
  · rw [Rat.cast_min]; exact le_min hcur.2.2.1 hm_nxt.fifth
  · rw [Rat.cast_min]; refine le_min hcur.2.2.2.2.1 ?_
    rw [Rat.cast_div, Rat.cast_natCast, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < st.N))]
    have hm_n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) hP.supportGapDefect_nonneg
    linarith only [hm_n, hW_nxt, show (st.WNext : ℝ) * 1 = st.WNext by ring,
      show supportGapDefect P * (st.N : ℝ) = (st.N : ℝ) * supportGapDefect P by ring]
  · rw [Rat.cast_min]; exact le_min hcur.2.2.2.2.2.1 hraw_nxt
  · intro _; refine ⟨g, hgL, hgR, ?_, ?_⟩
    · rw [Rat.cast_max]; exact hal_m
    · rw [Rat.cast_max]; exact hbl_m

private theorem foldPanelStepListWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {N n : ℕ} {K cap pl pu : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (K : ℝ) / (N : ℝ) ≤ optimalConstant n)
    (hK_exc : (K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ)) :
    ∀ (steps : List FinitePanelStep) {cur out : PanelCarry},
      PanelCarrySound P n H cur →
      foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu cur steps = some out →
      PanelCarrySound P n H out
  | [], _, _, hcur, h => by simp only [foldPanelStepListWithHCap, Option.some.injEq] at h; subst h; exact hcur
  | st :: rest, cur, out, hcur, h => by
      unfold foldPanelStepListWithHCap at h
      cases hst : stepPanelCarryWithHCap tbl cRay S e q hcCapOpt N K cap pl pu cur st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rw [hst] at h
        exact foldPanelStepListWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_K hK_exc hc_cap hhc_cap hp rest
          (stepPanelCarryWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hc_lo_K hK_exc hc_cap hhc_cap hp hcur hst) h

theorem checkFinitePanelCertWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat}
    {N n : ℕ} {K cap pl pu rNeg0 rPos0 : ℚ} {exp : PanelBoxExport} {cert : FinitePanelCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (K : ℝ) / (N : ℝ) ≤ optimalConstant n)
    (hK_exc : (K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hsupp0 : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNeg0 : ℝ)) (rPos0 : ℝ))
    (hexp_raw : conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal)
    (hexp_D : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * exp.dHi.toReal)
    (hexp_rho : thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal)
    (hexp_Mc : fourthMoment P ≤ exp.McHi.toReal)
    (hexp_etac : fifthAbsoluteMoment P ≤ exp.etacHi.toReal)
    (hexp_gap : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right)
    (hchk : checkFinitePanelCertWithHCap tbl cRay S e q hcCapOpt N K cap pl pu rNeg0 rPos0 exp cert = true) :
    match cert with
    | .quickExclude _ => False
    | .chainQuickExclude _ _ => False
    | .chain steps finalStep outcome =>
      ∃ cur : PanelCarry,
        foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps = some cur ∧
        PanelOutcomeRealProp P n H cur finalStep outcome := by
  have hd_init : supportGapDefect P ≤ (uratToRat exp.dHi : ℝ) := by
    rw [uratToRat_cast]
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
    · cases cert with
      | quickExclude qe =>
        unfold checkFinitePanelCertWithHCap at hchk
        rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hqeV := hchk.1; unfold FiniteQuickExcludeCert.valid at hqeV
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqeV
        omega
      | chainQuickExclude steps qe =>
        unfold checkFinitePanelCertWithHCap at hchk
        dsimp only at hchk
        cases hf : foldPanelStepListWithHCap tbl cRay S e q hcCapOpt 0 K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
        | none => rw [hf] at hchk; cases hchk
        | some cur =>
          rw [hf] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hqeV := hchk.1; unfold FiniteQuickExcludeCert.valid at hqeV
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hqeV
          omega
      | chain steps finalStep outcome =>
        unfold checkFinitePanelCertWithHCap at hchk
        dsimp only at hchk
        cases hf : foldPanelStepListWithHCap tbl cRay S e q hcCapOpt 0 K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
        | none => rw [hf] at hchk; cases hchk
        | some cur =>
          rw [hf] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hfV := hchk.1.1; unfold FinitePanelStep.validWithHCap at hfV
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfV
          have := hfV.1.1.1.1.1.1.1.1.2.1; omega
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hNn)
      have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) exp.dHi.toReal_nonneg
      exact le_of_mul_le_mul_left (hexp_D.trans hm) hn_pos
  have hinit_sound : PanelCarrySound P n H (initPanelCarry rNeg0 rPos0 exp) := by
    unfold PanelCarrySound initPanelCarry; dsimp only
    refine ⟨⟨by rw [uratToRat_cast]; exact hexp_rho.1, by rw [uratToRat_cast]; exact hexp_rho.2⟩,
      by rwa [uratToRat_cast], by rwa [uratToRat_cast],
      hsupp0, hd_init, by rwa [uratToRat_cast], fun hpos => ?_⟩
    have hposR : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal := by
      rcases hpos with h1 | h2
      · exact Or.inl (by rw [← uratToRat_cast]; exact_mod_cast h1)
      · exact Or.inr (by rw [← uratToRat_cast]; exact_mod_cast h2)
    obtain ⟨g, hgL, hgR, ha, hb⟩ := hexp_gap hposR
    exact ⟨g, hgL, hgR, by rwa [uratToRat_cast], by rwa [uratToRat_cast]⟩
  cases cert with
  | quickExclude qe =>
    unfold checkFinitePanelCertWithHCap at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le, hrl_le, hru_le, hMc_le⟩ := hchk
    exact finiteQuickExcludeCert_sound hqe_v hP hNn hatt hc_ce hc_lo_K hc_cap hp
      (hsupp0.mono fun _ hx => ⟨by linarith only [hx.1, show (rNeg0 : ℝ) ≤ qe.rNeg by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      (hd_init.trans (by exact_mod_cast hd_le))
      (hexp_raw.trans (by rw [← uratToRat_cast]; exact_mod_cast hraw_le))
      ((by rw [← uratToRat_cast]; exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ exp.rlLo.toReal).trans hexp_rho.1)
      (hexp_rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hru_le))
      (hexp_Mc.trans (by rw [← uratToRat_cast]; exact_mod_cast hMc_le))
      (hinit_sound.2.2.2.2.2.2)
  | chainQuickExclude steps qe =>
    unfold checkFinitePanelCertWithHCap at hchk
    dsimp only at hchk
    cases hfold : foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le, hrl_le, hru_le, hMc_le⟩ := hchk
      have hcur := foldPanelStepListWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hhc_cap hp steps hinit_sound hfold
      exact finiteQuickExcludeCert_sound hqe_v hP hNn hatt hc_ce hc_lo_K hc_cap hp
        (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ qe.rNeg by exact_mod_cast hrN_le],
          hx.2.trans (by exact_mod_cast hrP_le)⟩)
        (hcur.2.2.2.2.1.trans (by exact_mod_cast hd_le))
        (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
        ((by exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
        (hcur.1.2.trans (by exact_mod_cast hru_le))
        (hcur.2.1.trans (by exact_mod_cast hMc_le))
        (hcur.2.2.2.2.2.2)
  | chain steps finalStep outcome =>
    unfold checkFinitePanelCertWithHCap at hchk
    dsimp only at hchk
    cases hfold : foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hf_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hD_le, hraw_le,
        hrl_le, hru_le, hMc_le, hetac_le⟩, hout_chk⟩ := hchk
      have hcur := foldPanelStepListWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hhc_cap hp steps hinit_sound hfold
      have hf_v' := hf_v; unfold FinitePanelStep.validWithHCap at hf_v'
      simp only [Bool.and_eq_true] at hf_v'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, _⟩, _⟩, _⟩, _⟩, hcc⟩ := hf_v'
      rw [decide_eq_true_eq] at hhdr
      rw [decide_eq_true_eq] at hchecks
      have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.1
      have hsV : sqrtValidAt finalStep.cell finalStep.sqrtCert = true := by
        have : { finalStep.cell with theta := min finalStep.lastFrame.theta (1 / 3) } = finalStep.cell := by
          dsimp [FinitePanelStep.cell]; rw [min_eq_left hchecks.1]
        rwa [this] at hsV_min
      obtain ⟨_, hW_nxt, hsupp_nxt, hm_nxt, ⟨g, hgL, hgR, hEncL, hal_m, hbl_m⟩, hcorner_env⟩ :=
        finitePanelStep_validWithHCap_sound htbl hscale hf_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_K hK_exc hc_cap hhc_cap hp
          (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ finalStep.rNeg by exact_mod_cast hrN_le],
            hx.2.trans (by exact_mod_cast hrP_le)⟩)
          (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
          (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
          ((by exact_mod_cast hrl_le : (finalStep.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
          (hcur.1.2.trans (by exact_mod_cast hru_le))
          (hcur.2.1.trans (by exact_mod_cast hMc_le))
          (hcur.2.2.1.trans (by exact_mod_cast hetac_le))
          (hcur.2.2.2.2.2.2 (Or.inl hal_pos))
      have hout_prop := finitePanelStep_checkOutcome_sound hP hNn henvV hhdr.2.2.2.2.2.1
        hhdr.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.1
        (finiteGeomFrame_last_valid finalStep.f0 finalStep.fRest hacc) hsV hcc hp
        hcur.2.2.2.2.1 (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
        hcur.1.1 hcur.1.2 hW_nxt hsupp_nxt hm_nxt hgL hgR hEncL hal_m hbl_m hcorner_env hout_chk
      exact ⟨cur, hfold, hout_prop⟩

theorem checkFinitePanelCert_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {N n : ℕ} {K cap pl pu rNeg0 rPos0 : ℚ} {exp : PanelBoxExport} {cert : FinitePanelCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (K : ℝ) / (N : ℝ) ≤ optimalConstant n)
    (hK_exc : (K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hsupp0 : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNeg0 : ℝ)) (rPos0 : ℝ))
    (hexp_raw : conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal)
    (hexp_D : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * exp.dHi.toReal)
    (hexp_rho : thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal)
    (hexp_Mc : fourthMoment P ≤ exp.McHi.toReal)
    (hexp_etac : fifthAbsoluteMoment P ≤ exp.etacHi.toReal)
    (hexp_gap : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right)
    (hchk : checkFinitePanelCert tbl cRay S e q N K cap pl pu rNeg0 rPos0 exp cert = true) :
    match cert with
    | .quickExclude _ => False
    | .chainQuickExclude _ _ => False
    | .chain steps finalStep outcome =>
      ∃ cur : PanelCarry,
        foldPanelStepList tbl cRay S e q N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps = some cur ∧
        PanelOutcomeRealProp P n H cur finalStep outcome := by
  have hs := checkFinitePanelCertWithHCap_sound (hcCapOpt := none) hP htbl hscale hNn hnLo hnHi hA hatt
    hc_ce hc_ray hq_ge hc_lo_K hK_exc hc_cap trivial hp hsupp0 hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap hchk
  cases cert <;> exact hs

/-! ## 6. Contiguous Probability-Panel Cover & End-to-End Band Dischargers -/

private theorem panelEntriesCoverAux_sound {curPu pEnd : ℚ} {p : ℝ} :
    ∀ (rest : List FinitePanelEntry),
      panelEntriesCoverAux curPu pEnd rest = true →
      p ≤ (pEnd : ℝ) →
      p ≤ (curPu : ℝ) ∨ ∃ en ∈ rest, p ∈ Icc (en.pl : ℝ) (en.pu : ℝ)
  | [], hcov, hle => by
      simp only [panelEntriesCoverAux, decide_eq_true_eq] at hcov
      exact Or.inl (hle.trans (by exact_mod_cast hcov))
  | en :: rest, hcov, hle => by
      simp only [panelEntriesCoverAux, Bool.and_eq_true, decide_eq_true_eq] at hcov
      rcases le_or_gt p (curPu : ℝ) with hp_le | hp_gt
      · exact Or.inl hp_le
      · rcases panelEntriesCoverAux_sound rest hcov.2 hle with hp_pu | ⟨en', hen', hp_en'⟩
        · exact Or.inr ⟨en, List.Mem.head _, ⟨by rw [hcov.1]; exact hp_gt.le, hp_pu⟩⟩
        · exact Or.inr ⟨en', List.Mem.tail _ hen', hp_en'⟩

/-- Soundness of a single `FinitePanelEntry` checked against `ch.panelExports` with `hcCapOpt`. -/
theorem checkFinitePanelEntryWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {ch : FiniteInitChainSpec} {en : FinitePanelEntry}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    {n : ℕ} (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hpanels : ∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ exp : PanelBoxExport,
        lookupPanelExport j ch.panelExports = some exp ∧
        exp.valid = true ∧
        conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * exp.dHi.toReal ∧
        thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal ∧
        fourthMoment P ≤ exp.McHi.toReal ∧
        fifthAbsoluteMoment P ≤ exp.etacHi.toReal ∧
        (0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
          ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
            exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right))
    (hp_en : (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ))
    (hen : checkFinitePanelEntryWithHCap tbl cRay S e q hcCapOpt ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos)
      ch.panelExports en = true) :
    match en.cert with
    | .quickExclude _ => False
    | .chainQuickExclude _ _ => False
    | .chain steps finalStep outcome =>
      ∃ exp : PanelBoxExport, ∃ cur : PanelCarry,
        lookupPanelExport en.boxPanelIdx ch.panelExports = some exp ∧
        foldPanelStepListWithHCap tbl cRay S e q hcCapOpt ch.N (uratToRat ch.K) (uratToRat ch.cap)
          en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps = some cur ∧
        PanelOutcomeRealProp P n H cur finalStep outcome := by
  unfold checkFinitePanelEntryWithHCap at hen
  rw [Bool.and_eq_true, decide_eq_true_eq] at hen
  obtain ⟨⟨hj_lt, hpl_ge, _, hpu_le⟩, hlk_body⟩ := hen
  have hp_j : (P : Measure ℝ).real (Ioi 0) ∈
      Icc ((en.boxPanelIdx : ℝ) / 100) (((en.boxPanelIdx + 1 : ℕ) : ℝ) / 100) := by
    rw [← probMeasure_coe_eq_measureReal]
    have h1 : ((en.boxPanelIdx : ℝ) / 100) ≤ (en.pl : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).2 hpl_ge; push_cast at hc; exact hc
    have h2 : (en.pu : ℝ) ≤ (((en.boxPanelIdx + 1 : ℕ) : ℝ) / 100) := by
      have hc := (Rat.cast_le (K := ℝ)).2 hpu_le; push_cast at hc ⊢; exact hc
    exact ⟨h1.trans hp_en.1, hp_en.2.trans h2⟩
  obtain ⟨exp, hlk, _, hexp_raw, hexp_D, hexp_rho, hexp_Mc, hexp_etac, hexp_gap⟩ :=
    hpanels en.boxPanelIdx hj_lt hp_j
  rw [hlk, Bool.and_eq_true] at hlk_body
  have hc_lo_K' : esseenConstant + (uratToRat ch.K : ℝ) / (ch.N : ℝ) ≤ optimalConstant n := by
    rwa [uratToRat_cast]
  have hK_exc' : (uratToRat ch.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant) := by
    rwa [uratToRat_cast]
  have hc_cap' : optimalConstant n ≤ (uratToRat ch.cap : ℝ) := by
    rwa [uratToRat_cast]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(uratToRat ch.rNeg : ℝ)) (uratToRat ch.rPos : ℝ) := by
    rwa [uratToRat_cast, uratToRat_cast]
  cases hce : en.cert with
  | quickExclude qe =>
    rw [hce] at hlk_body
    exact checkFinitePanelCertWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp' hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap
      hlk_body.2
  | chainQuickExclude steps qe =>
    rw [hce] at hlk_body
    exact checkFinitePanelCertWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp' hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap
      hlk_body.2
  | chain steps finalStep outcome =>
    rw [hce] at hlk_body
    obtain ⟨cur, hfold, hout⟩ := checkFinitePanelCertWithHCap_sound hP htbl hscale hNn hnLo hnHi hA
      hatt hc_ce hc_ray hq_ge hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp'
      hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap hlk_body.2
    exact ⟨exp, cur, hlk, hfold, hout⟩

/-- Soundness of a single `FinitePanelEntry` checked against `ch.panelExports`. -/
theorem checkFinitePanelEntry_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {ch : FiniteInitChainSpec} {en : FinitePanelEntry}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    {n : ℕ} (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hpanels : ∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ exp : PanelBoxExport,
        lookupPanelExport j ch.panelExports = some exp ∧
        exp.valid = true ∧
        conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * exp.dHi.toReal ∧
        thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal ∧
        fourthMoment P ≤ exp.McHi.toReal ∧
        fifthAbsoluteMoment P ≤ exp.etacHi.toReal ∧
        (0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
          ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
            exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right))
    (hp_en : (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ))
    (hen : checkFinitePanelEntry tbl cRay S e q ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos)
      ch.panelExports en = true) :
    match en.cert with
    | .quickExclude _ => False
    | .chainQuickExclude _ _ => False
    | .chain steps finalStep outcome =>
      ∃ exp : PanelBoxExport, ∃ cur : PanelCarry,
        lookupPanelExport en.boxPanelIdx ch.panelExports = some exp ∧
        foldPanelStepList tbl cRay S e q ch.N (uratToRat ch.K) (uratToRat ch.cap)
          en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps = some cur ∧
        PanelOutcomeRealProp P n H cur finalStep outcome :=
  checkFinitePanelEntryWithHCap_sound (hcCapOpt := none) hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
    hc_lo_K hK_exc hc_cap trivial hsupp hpanels hp_en hen

private theorem checkFinitePanelCover_eq_withHCap_none
    (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ch : FiniteInitChainSpec) (pStart pEnd : ℚ) (entries : List FinitePanelEntry) :
    checkFinitePanelCover tbl cRay S e q ch pStart pEnd entries =
      checkFinitePanelCoverWithHCap tbl cRay S e q none ch pStart pEnd entries := by
  cases entries <;> rfl

/-- **Complete real soundness of `checkFiniteInitChainWithHCap` + `checkFinitePanelCoverWithHCap`.** -/
theorem checkFinitePanelCoverWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {ch : FiniteInitChainSpec} {pStart pEnd : ℚ} {entries : List FinitePanelEntry}
    (hch : checkFiniteInitChainWithHCap ch hcCapOpt = true)
    (hcov : checkFinitePanelCoverWithHCap tbl cRay S e q hcCapOpt ch pStart pEnd entries = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ)) :
    ∃ en ∈ entries, (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ) ∧
      match en.cert with
      | .quickExclude _ => False
      | .chainQuickExclude _ _ => False
      | .chain steps finalStep outcome =>
        ∃ exp : PanelBoxExport, ∃ cur : PanelCarry,
          lookupPanelExport en.boxPanelIdx ch.panelExports = some exp ∧
          foldPanelStepListWithHCap tbl cRay S e q hcCapOpt ch.N (uratToRat ch.K) (uratToRat ch.cap)
            en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps = some cur ∧
          PanelOutcomeRealProp P n H cur finalStep outcome := by
  obtain ⟨_, _, _, _, _, hpanels⟩ := checkFiniteInitChainWithHCap_sound hch hP hNn hatt hc_ce
    hc_lo_K hK_exc hc_cap hhc_cap hρ_root hsupp
  unfold checkFinitePanelCoverWithHCap at hcov
  cases entries with
  | nil => cases hcov
  | cons first rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨⟨hf_pl, _⟩, haux⟩, hall⟩ := hcov
    have hex_en : ∃ en ∈ first :: rest, (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ) := by
      rcases panelEntriesCoverAux_sound rest haux hp_band.2 with hp_f | ⟨en', hen', hp_en'⟩
      · exact ⟨first, List.Mem.head _, ⟨(by exact_mod_cast hf_pl : (first.pl : ℝ) ≤ pStart).trans hp_band.1, hp_f⟩⟩
      · exact ⟨en', List.Mem.tail _ hen', hp_en'⟩
    obtain ⟨en, hen_mem, hp_en⟩ := hex_en
    have hen_chk := List.all_eq_true.mp hall en hen_mem
    exact ⟨en, hen_mem, hp_en,
      checkFinitePanelEntryWithHCap_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hhc_cap hsupp hpanels hp_en hen_chk⟩

/-- **Complete real soundness of `checkFiniteInitChain` + `checkFinitePanelCover`.** -/
theorem checkFinitePanelCover_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {ch : FiniteInitChainSpec} {pStart pEnd : ℚ} {entries : List FinitePanelEntry}
    (hch : checkFiniteInitChain ch = true)
    (hcov : checkFinitePanelCover tbl cRay S e q ch pStart pEnd entries = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ)) :
    ∃ en ∈ entries, (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ) ∧
      match en.cert with
      | .quickExclude _ => False
      | .chainQuickExclude _ _ => False
      | .chain steps finalStep outcome =>
        ∃ exp : PanelBoxExport, ∃ cur : PanelCarry,
          lookupPanelExport en.boxPanelIdx ch.panelExports = some exp ∧
          foldPanelStepList tbl cRay S e q ch.N (uratToRat ch.K) (uratToRat ch.cap)
            en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps = some cur ∧
          PanelOutcomeRealProp P n H cur finalStep outcome := by
  rw [checkFinitePanelCover_eq_withHCap_none] at hcov
  exact checkFinitePanelCoverWithHCap_sound (hcCapOpt := none) hch hcov hP hNn hnLo hnHi htbl hscale hA hatt hc_ce
    hc_ray hq_ge hc_lo_K hK_exc hc_cap trivial hρ_root hsupp hp_band

/-- Bounded-depth recursive rectangle cover check: verifies that `specs` covers `[pl, pu] × [rl, ru]`
using closed rectangles `[sp.pL, sp.pU] × [sp.rhoLo, sp.rhoHi]`. -/
def specsCoverRectAux : Nat → ℚ → ℚ → ℚ → ℚ → List FiniteCountSpec → Bool
  | 0, pl, pu, rl, ru, specs =>
    specs.any fun sp =>
      decide (uratToRat sp.pL ≤ pl ∧ pu ≤ uratToRat sp.pU ∧
        uratToRat sp.rhoLo ≤ rl ∧ ru ≤ uratToRat sp.rhoHi)
  | fuel + 1, pl, pu, rl, ru, specs =>
    specs.any (fun sp =>
      decide (uratToRat sp.pL ≤ pl ∧ pu ≤ uratToRat sp.pU ∧
        uratToRat sp.rhoLo ≤ rl ∧ ru ≤ uratToRat sp.rhoHi)) ||
    specs.any (fun sp =>
      let m := uratToRat sp.pU
      decide (pl < m ∧ m < pu) &&
      specsCoverRectAux fuel pl m rl ru specs &&
      specsCoverRectAux fuel m pu rl ru specs) ||
    specs.any (fun sp =>
      let m := uratToRat sp.rhoHi
      decide (rl < m ∧ m < ru) &&
      specsCoverRectAux fuel pl pu rl m specs &&
      specsCoverRectAux fuel pl pu m ru specs)

private theorem specsCoverRectAux_sound :
    ∀ (fuel : Nat) {pl pu rl ru : ℚ} {specs : List FiniteCountSpec} {p r : ℝ},
      specsCoverRectAux fuel pl pu rl ru specs = true →
      p ∈ Icc (pl : ℝ) (pu : ℝ) →
      r ∈ Icc (rl : ℝ) (ru : ℝ) →
      ∃ sp ∈ specs, p ∈ Icc sp.pL.toReal sp.pU.toReal ∧ r ∈ Icc sp.rhoLo.toReal sp.rhoHi.toReal
  | 0, pl, pu, rl, ru, _, _, _, hcov, hp, hr => by
      obtain ⟨sp, hmem, hdec⟩ := List.any_eq_true.mp hcov
      rw [decide_eq_true_eq] at hdec
      exact ⟨sp, hmem,
        ⟨(by rw [← uratToRat_cast]; exact_mod_cast hdec.1 : sp.pL.toReal ≤ (pl : ℝ)).trans hp.1,
         hp.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hdec.2.1)⟩,
        ⟨(by rw [← uratToRat_cast]; exact_mod_cast hdec.2.2.1 : sp.rhoLo.toReal ≤ (rl : ℝ)).trans hr.1,
         hr.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hdec.2.2.2)⟩⟩
  | fuel + 1, pl, pu, rl, ru, specs, p, r, hcov, hp, hr => by
      unfold specsCoverRectAux at hcov
      simp only [Bool.or_eq_true] at hcov
      rcases hcov with (hc1 | hc2) | hc3
      · obtain ⟨sp, hmem, hdec⟩ := List.any_eq_true.mp hc1
        rw [decide_eq_true_eq] at hdec
        exact ⟨sp, hmem,
          ⟨(by rw [← uratToRat_cast]; exact_mod_cast hdec.1 : sp.pL.toReal ≤ (pl : ℝ)).trans hp.1,
           hp.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hdec.2.1)⟩,
          ⟨(by rw [← uratToRat_cast]; exact_mod_cast hdec.2.2.1 : sp.rhoLo.toReal ≤ (rl : ℝ)).trans hr.1,
           hr.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hdec.2.2.2)⟩⟩
      · obtain ⟨sp, _, hsub⟩ := List.any_eq_true.mp hc2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
        rcases le_total p (uratToRat sp.pU : ℝ) with hpm | hmp
        · exact specsCoverRectAux_sound fuel hsub.1.2 ⟨hp.1, hpm⟩ hr
        · exact specsCoverRectAux_sound fuel hsub.2 ⟨hmp, hp.2⟩ hr
      · obtain ⟨sp, _, hsub⟩ := List.any_eq_true.mp hc3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
        rcases le_total r (uratToRat sp.rhoHi : ℝ) with hrm | hmr
        · exact specsCoverRectAux_sound fuel hsub.1.2 hp ⟨hr.1, hrm⟩
        · exact specsCoverRectAux_sound fuel hsub.2 hp ⟨hmr, hr.2⟩

/-- Weighted Bernoulli-parabola exclusion on `p ≥ 53 / 100` for `n ≥ 27` under
`totalCondVariance P ≤ 1 / 2500` and `(n : ℝ) * supportGapDefect P ≤ 125 / 16`
(`main.tex`, `j:finite:numerical539`, `(d, Θ) = (5 / 16, 1 / 2500)`). -/
private theorem weighted_excl_P53_of_defect {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 27 ≤ n)
    (hp : (53 / 100 : ℝ) ≤ (P (Ioi 0) : ℝ))
    (hθ : totalCondVariance P ≤ (1 / 2500 : ℝ))
    (hD : (n : ℝ) * supportGapDefect P ≤ (125 / 16 : ℝ)) :
    False := by
  have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h27 : (27 : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
    mul_le_mul_of_nonneg_right hn27 hP.supportGapDefect_nonneg
  have hs10 : (316227766 / 100000000 : ℝ) < Real.sqrt 10 := by
    simpa only [show (316227766 / 100000000 : ℝ) = 3162277660 / 1000000000 by norm_num] using
      certConstSqrt10_lower
  have hσr := mul_le_mul_of_nonneg_left hP.thirdAbsoluteMoment_ge_one
    (by linarith only [hs10] : 0 ≤ Real.sqrt 10 - 1)
  obtain ⟨g, ⟨hgL, hgR⟩, _⟩ := hP.existsUnique_central_gap_of_small_supportGapDefect
    (by linarith only [h27, hD, hs10, hσr])
  obtain ⟨hInN, hInP, _, _, _, _, _, _, hprof⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hgL hgR
  let p : ℝ := (P (Ioi 0) : ℝ)
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
  have hpq_pos : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hpq_le : p * (1 - p) ≤ (1 / 2) ^ 2 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  have hsqrt_pq : Real.sqrt (p * (1 - p)) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr hpq_le
  have hsqrt_pq_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq_pos
  have hprof_lb : (12 + 4 * Real.sqrt 10) * (p - pstar) ^ 2 ≤ bernoulliDefectProfile p := by
    unfold bernoulliDefectProfile
    rw [le_div_iff₀ hsqrt_pq_pos]
    have hnn : 0 ≤ (12 + 4 * Real.sqrt 10) * (p - pstar) ^ 2 :=
      mul_nonneg (by linarith only [hs10]) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hsqrt_pq hnn
    linarith only [hm]
  have hw_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hw_le1 : 1 - totalCondVariance P ≤ 1 := sub_le_self 1 (totalCondVariance_nonneg P)
  have hw_sqrt : 1 - totalCondVariance P ≤ Real.sqrt (1 - totalCondVariance P) := by
    have hsq : (1 - totalCondVariance P) ^ 2 ≤ (Real.sqrt (1 - totalCondVariance P)) ^ 2 := by
      rw [Real.sq_sqrt hw_nn]
      nlinarith only [hw_nn, hw_le1]
    nlinarith [Real.sqrt_nonneg (1 - totalCondVariance P)]
  have hw_pow : (1 - (1 / 2500 : ℝ)) ^ 2 ≤
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) := by
    have h1 : (1 - (1 / 2500 : ℝ)) ^ 2 ≤ (1 - totalCondVariance P) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (sub_le_sub_left hθ 1) 2
    have h2 : (1 - totalCondVariance P) ^ 2 ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) := by
      simpa only [sq] using mul_le_mul_of_nonneg_left hw_sqrt hw_nn
    exact h1.trans h2
  have hp_diff : (53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2 ≤ p - pstar := by
    unfold pstar
    linarith only [hp, hs10]
  have hp_sq : ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2 ≤ (p - pstar) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hp_diff 2
  have hc_le : (12 + 4 * (316227766 / 100000000 : ℝ)) *
      ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2 ≤ bernoulliDefectProfile p :=
    (mul_le_mul (by linarith only [hs10]) hp_sq (sq_nonneg _) (by linarith only [hs10])).trans
      hprof_lb
  have hprod_le :
      (12 + 4 * (316227766 / 100000000 : ℝ)) * (1 - (1 / 2500 : ℝ)) ^ 2 *
          ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2 ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile p := by
    calc
      (12 + 4 * (316227766 / 100000000 : ℝ)) * (1 - (1 / 2500 : ℝ)) ^ 2 *
          ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2
        = (1 - (1 / 2500 : ℝ)) ^ 2 * ((12 + 4 * (316227766 / 100000000 : ℝ)) *
            ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2) := by ring
      _ ≤ ((1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P)) *
            bernoulliDefectProfile p :=
          mul_le_mul hw_pow hc_le (by positivity) (mul_nonneg hw_nn (Real.sqrt_nonneg _))
  have hextra_inw : 0 ≤ 6 * halfAbsMean P *
      ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
        negCentralInward P (-g.left) * posCentralInward P g.right) :=
    mul_nonneg (mul_nonneg (by norm_num) (halfAbsMean_nonneg P))
      (add_nonneg (mul_nonneg (by linarith only [hgL, hgR]) (add_nonneg hInN hInP))
        (mul_nonneg hInN hInP))
  have hextra_vp : 0 ≤ 3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P :=
    mul_nonneg (mul_nonneg (by linarith only [hs10]) hgR.le) (posCondVariance_nonneg P)
  have hextra_vn : 0 ≤ 3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P :=
    mul_nonneg (mul_nonneg (by linarith only [hs10]) (neg_pos.mpr hgL).le) (negCondVariance_nonneg P)
  have hrat : (125 / 16 : ℝ) / 27 <
      (12 + 4 * (316227766 / 100000000 : ℝ)) * (1 - (1 / 2500 : ℝ)) ^ 2 *
        ((53 / 100 : ℝ) - (4 - (316227766 / 100000000 : ℝ)) / 2) ^ 2 := by norm_num
  linarith only [h27, hD, hrat, hprod_le, hextra_inw, hextra_vp, hextra_vn, hprof]

/-- Check exclusion or compatibility with the verified count specifications. -/
def checkSharpPanelEntryDischargedWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec) (n : ℕ)
    (verifiedSpecs : List FiniteCountSpec) (en : FinitePanelEntry) : Bool :=
  match lookupPanelExport en.boxPanelIdx ch.panelExports with
  | none => false
  | some exp =>
    match en.cert with
    | .quickExclude _ => true
    | .chainQuickExclude _ _ => true
    | .chain steps finalStep outcome =>
      match foldPanelStepListWithHCap tbl cRay S e q hcCapOpt ch.N (uratToRat ch.K) (uratToRat ch.cap)
          en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps with
      | none => false
      | some cur =>
        match outcome with
        | .exclude => true
        | .toCount Hminus Hplus _ _ _ _ _ _ _ _ quads =>
          decide (27 ≤ n ∧ (53 / 100 : ℚ) ≤ en.pl ∧
            finalStep.lastFrame.theta ≤ 1 / 2500 ∧ finalStep.WNext ≤ 125 / 16) ||
          (let candSpecs := verifiedSpecs.filter fun sp =>
             decide (sp.n = n ∧ ¬(uratToRat sp.pU < en.pl ∨ en.pu < uratToRat sp.pL)) &&
             checkCountPanelMatchesSpec cur finalStep Hminus Hplus quads sp
           specsCoverRectAux 6 en.pl en.pu
             (max (uratToRat ch.root.rl) (max cur.rlBox finalStep.moment.rmin))
             (min (uratToRat ch.root.ru) (min cur.ruBox finalStep.moment.Rho)) candSpecs)

/-- Checks that a validated `FinitePanelEntry` on `ch` is completely discharged at sample size `n`. -/
def checkSharpPanelEntryDischarged (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ch : FiniteInitChainSpec) (n : ℕ) (verifiedSpecs : List FiniteCountSpec)
    (en : FinitePanelEntry) : Bool :=
  checkSharpPanelEntryDischargedWithHCap tbl cRay S e q none ch n verifiedSpecs en

/-- Computable verifier certifying that `entries` both forms a valid probability-panel cover of
`[pStart, pEnd]` over `ch` (with optional `hcCapOpt`) and discharges every panel at sample size `n`. -/
def checkSharpPanelCoverDischargedWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec) (n : ℕ) (pStart pEnd : ℚ)
    (entries : List FinitePanelEntry) (verifiedSpecs : List FiniteCountSpec) : Bool :=
  checkFinitePanelCoverWithHCap tbl cRay S e q hcCapOpt ch pStart pEnd entries &&
  entries.all (checkSharpPanelEntryDischargedWithHCap tbl cRay S e q hcCapOpt ch n verifiedSpecs)

/-- Check coverage and discharge each panel. -/
def checkSharpPanelCoverDischarged (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ch : FiniteInitChainSpec) (n : ℕ) (pStart pEnd : ℚ)
    (entries : List FinitePanelEntry) (verifiedSpecs : List FiniteCountSpec) : Bool :=
  checkFinitePanelCover tbl cRay S e q ch pStart pEnd entries &&
  entries.all (checkSharpPanelEntryDischarged tbl cRay S e q ch n verifiedSpecs)

private theorem checkSharpPanelCoverDischarged_eq_withHCap_none
    (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ch : FiniteInitChainSpec) (n : ℕ) (pStart pEnd : ℚ)
    (entries : List FinitePanelEntry) (verifiedSpecs : List FiniteCountSpec) :
    checkSharpPanelCoverDischarged tbl cRay S e q ch n pStart pEnd entries verifiedSpecs =
      checkSharpPanelCoverDischargedWithHCap tbl cRay S e q none ch n pStart pEnd entries verifiedSpecs := by
  unfold checkSharpPanelCoverDischarged checkSharpPanelCoverDischargedWithHCap
  rw [checkFinitePanelCover_eq_withHCap_none]
  rfl

/-- **End-to-end sharp-band exclusion theorem with optional HIGH cap `hcCapOpt`.** -/
theorem checkSharpPanelCoverDischargedWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {ch : FiniteInitChainSpec} {n : ℕ} {pStart pEnd : ℚ}
    {entries : List FinitePanelEntry} {verifiedSpecs : List FiniteCountSpec}
    (hch : checkFiniteInitChainWithHCap ch hcCapOpt = true)
    (hdis : checkSharpPanelCoverDischargedWithHCap tbl cRay S e q hcCapOpt ch n pStart pEnd entries verifiedSpecs = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ))
    (hjobs : ∀ sp ∈ verifiedSpecs, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant) :
    False := by
  have hN25 : 5 ≤ ch.N := by
    unfold checkFiniteInitChainWithHCap at hch
    rw [Bool.and_eq_true] at hch
    have hhdr := hch.1
    simp only [Bool.and_eq_true] at hhdr
    exact Nat.le_of_ble_eq_true hhdr.1.1.1.1.1.1.1.1.2
  have hn_pos : 0 < n := by omega
  have hscore_eq : Mixture.positiveCdfScore P n (H / Real.sqrt (n : ℝ)) = optimalConstant n := by
    rwa [Mixture.positiveCdfScore, closedCDF_normalizedSumLaw_raw P n (by omega)]
  have hopt_le_norm : optimalConstant n ≤ normalizedScore P n :=
    hscore_eq ▸ positiveCdfScore_le_normalizedScore P hP n (H / Real.sqrt (n : ℝ))
  unfold checkSharpPanelCoverDischargedWithHCap at hdis
  rw [Bool.and_eq_true] at hdis
  obtain ⟨en, hen_mem, hp_en, hres⟩ := checkFinitePanelCoverWithHCap_sound hch hdis.1 hP hNn hnLo hnHi
    htbl hscale hA hatt hc_ce hc_ray hq_ge hc_lo_K hK_exc hc_cap hhc_cap hρ_root hsupp hp_band
  have hen_dis := List.all_eq_true.mp hdis.2 en hen_mem
  unfold checkSharpPanelEntryDischargedWithHCap at hen_dis
  cases hce : en.cert with
  | quickExclude _ => rw [hce] at hres; exact hres
  | chainQuickExclude _ _ => rw [hce] at hres; exact hres
  | chain steps finalStep outcome =>
    rw [hce] at hres hen_dis
    obtain ⟨exp, cur, hlk, hfold, hout_prop⟩ := hres
    rw [hlk] at hen_dis; dsimp only at hen_dis
    rw [hfold] at hen_dis; dsimp only at hen_dis
    cases outcome with
    | exclude => exact hout_prop
    | toCount Hminus Hplus _ _ _ _ _ _ _ _ quads =>
      rw [Bool.or_eq_true] at hen_dis
      rcases hen_dis with hw53 | hcov_specs
      · rw [decide_eq_true_eq] at hw53
        obtain ⟨hn27, hpl53, hth_le, hW_le⟩ := hw53
        have hp53 : (53 / 100 : ℝ) ≤ (P (Ioi 0) : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).2 hpl53; push_cast at hc
          exact hc.trans hp_en.1
        have hthR : totalCondVariance P ≤ (1 / 2500 : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).2 hth_le; push_cast at hc
          exact hout_prop.theta.trans hc
        have hWR : (n : ℝ) * supportGapDefect P ≤ (125 / 16 : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).2 hW_le; push_cast at hc
          exact hout_prop.defect_wnext.trans hc
        exact weighted_excl_P53_of_defect hP hn27 hp53 hthR hWR
      · have hρ_root_q : thirdAbsoluteMoment P ∈
            Icc (uratToRat ch.root.rl : ℝ) (uratToRat ch.root.ru : ℝ) := by
          rwa [uratToRat_cast, uratToRat_cast]
        have hρ_q : thirdAbsoluteMoment P ∈
            Icc ((max (uratToRat ch.root.rl) (max cur.rlBox finalStep.moment.rmin) : ℚ) : ℝ)
              ((min (uratToRat ch.root.ru) (min cur.ruBox finalStep.moment.Rho) : ℚ) : ℝ) := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_min, Rat.cast_min]
          exact ⟨max_le hρ_root_q.1 hout_prop.rho.1, le_min hρ_root_q.2 hout_prop.rho.2⟩
        obtain ⟨sp, hsp_filt, hp_sp, hρ_sp⟩ :=
          specsCoverRectAux_sound 6 hcov_specs hp_en hρ_q
        rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hsp_filt
        obtain ⟨hsp_mem, ⟨hsp_n, _⟩, hsp_match⟩ := hsp_filt
        have hhyp := checkCountPanelMatchesSpec_sound hout_prop hsp_n hsp_match hp_sp hρ_sp
        have hlt := hjobs sp hsp_mem hhyp
        rw [hsp_n, hatt] at hlt
        linarith only [hc_ce, hlt]

/-- **End-to-end sharp-band exclusion theorem.** -/
theorem checkSharpPanelCoverDischarged_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {ch : FiniteInitChainSpec} {n : ℕ} {pStart pEnd : ℚ}
    {entries : List FinitePanelEntry} {verifiedSpecs : List FiniteCountSpec}
    (hch : checkFiniteInitChain ch = true)
    (hdis : checkSharpPanelCoverDischarged tbl cRay S e q ch n pStart pEnd entries verifiedSpecs = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : ch.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ))
    (hjobs : ∀ sp ∈ verifiedSpecs, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant) :
    False := by
  rw [checkSharpPanelCoverDischarged_eq_withHCap_none] at hdis
  exact checkSharpPanelCoverDischargedWithHCap_sound (hcCapOpt := none) hch hdis hP hNn hnLo hnHi htbl hscale hA
    hatt hc_ce hc_ray hq_ge hc_lo_K hK_exc hc_cap trivial hρ_root hsupp hp_band hjobs

/-- Computable initial symmetric support check `∀ᵐ x ∂P, x ∈ [-(R40/40), R40/40]` from
`thirdAbsoluteMoment P ≤ rhoHi.toReal` using `StandardizedLaw.abs_signedSecondMoment_lt_of_rho_le`
and `checkSignedSupportRayPosWithTable` / `checkSignedSupportRayNegWithTable`. -/
def checkInitialSupportWithTable (tbl : List (Nat × SInt × SInt))
    (cRay rhoHi S e q betaCap : URat) (R40 : Nat) : Bool :=
  rhoHi.pos && betaCap.pos &&
  decide (betaCap.num < betaCap.den ∧
    (uratToRat rhoHi) ^ 2 * (1 - (uratToRat betaCap) ^ 2) < (1 + (uratToRat betaCap) ^ 2) ^ 2) &&
  checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat rhoHi) S e q
    (DInterval.ofSRat ⟨false, betaCap.num, betaCap.den⟩) R40 &&
  checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat rhoHi) S e q
    (DInterval.ofSRat ⟨false, betaCap.num, betaCap.den⟩) R40

/-- Soundness of `checkInitialSupportWithTable`: certifies `∀ᵐ x ∂P, x ∈ [-(R40/40), R40/40]`
without any prior support assumption. -/
theorem checkInitialSupportWithTable_sound
    {m_tbl nLo nHi H0_tbl n R40 : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay rhoHi S e q betaCap : URat}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hinit : checkInitialSupportWithTable tbl cRay rhoHi S e q betaCap R40 = true)
    (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hρ : thirdAbsoluteMoment P ≤ rhoHi.toReal) :
    ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-((R40 : ℝ) / 40)) ((R40 : ℝ) / 40) := by
  unfold checkInitialSupportWithTable at hinit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinit
  obtain ⟨⟨⟨⟨hr_p, hb_p⟩, hb_lt1, hgap_q⟩, hrayP⟩, hrayN⟩ := hinit
  have hb_v := URat.valid_of_pos hb_p
  have hr_v := URat.valid_of_pos hr_p
  have hb_pos : 0 < betaCap.toReal := betaCap.toReal_pos_of_pos hb_p
  have hb_lt_one : betaCap.toReal < 1 := by
    unfold URat.toReal
    rw [div_lt_one (betaCap.den_pos_of_valid hb_v)]
    exact_mod_cast hb_lt1
  have hgap_R : rhoHi.toReal ^ 2 * (1 - betaCap.toReal ^ 2) < (1 + betaCap.toReal ^ 2) ^ 2 := by
    have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
    push_cast at hc
    rwa [uratToRat_cast, uratToRat_cast] at hc
  have hβ_abs := hP.abs_signedSecondMoment_lt_of_rho_le hρ ⟨hb_pos.le, hb_lt_one⟩ hgap_R
  have hsrat_v : (⟨false, betaCap.num, betaCap.den⟩ : SRat).valid = true := hb_v
  have hsrat_eq : (⟨false, betaCap.num, betaCap.den⟩ : SRat).toReal = betaCap.toReal := by
    simp [SRat.toReal, URat.toReal]
  have hb_mem : (DInterval.ofSRat ⟨false, betaCap.num, betaCap.den⟩).mem betaCap.toReal := by
    rw [← hsrat_eq]; exact DInterval.mem_ofSRat hsrat_v
  have hr_mem : (DInterval.ofURat rhoHi).mem rhoHi.toReal := DInterval.mem_ofURat hr_v
  filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
  have hpos := checkSignedSupportRayPosWithTable_sound hP htbl hscale hrayP
    hnLo hnHi hA hatt hc_ray hq_ge hr_mem hb_mem hρ (abs_lt.mp hβ_abs).2.le hy
  have hneg := checkSignedSupportRayNegWithTable_sound hP htbl hscale hrayN
    hnLo hnHi hA hatt hc_ray hq_ge hr_mem hb_mem hρ (neg_lt.mp (abs_lt.mp hβ_abs).1).le hy
  exact ⟨hneg.le, hpos.le⟩

end FiniteAcq
end BerryEsseen
