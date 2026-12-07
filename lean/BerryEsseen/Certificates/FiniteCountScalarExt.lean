module

public import BerryEsseen.Certificates.FiniteCountFastCerts
public import BerryEsseen.Certificates.RationalValue

/-!
# Panel-Level Common-Inward Moment & Variance Contraction (`FiniteCountScalarExt`)

Formalizes the manuscript's panel-level scalar moment tightening (`j:finite:common-inward`)
built on `common_inward_rho_lower_bound` (`CountCellCertificate.lean`) and
`totalCondVariance_mul_bernoulli_eq` (`FiniteCountCerts.lean`):

Given `hyp : FiniteCountHyp spec P H`, when the folded probability interval `[l, u] ⊆ (0, 1 / 2]`
and inward displacement ceiling `δ` satisfy `0 < δ ≤ l` and `δ ≤ 6 l - 3 l^2 - 3 / 2`:
1. `thirdAbsoluteMoment P ≥ (1 - 2 b) / √b` (`b = u (1 - u)`), licensing tightened `rhoLoNew`;
2. Iterative rational bisection/contraction steps `sCand ∈ steps` tighten `signNoiseBudget P ≤ sFinal`
   using `negNormInward + posNormInward ≤ min ((dCap - bCharge) / gCharge) (d0 * (1 - n * sCand / lamMax))`;
3. `sFinal * (1 - thNew) ≤ thNew * a` (`a = l (1 - l)`) licenses `totalCondVariance P ≤ thNew`,
   producing `FiniteCountHyp { spec with rhoLo := rhoLoNew, thetaHiOpt := some thNew } P H` for the
   exact same standardized law `P` and raw threshold `H`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem uratToRat_cast (u : URat) :
    (FiniteAcq.uratToRat u : ℝ) = u.toReal := by
  simp [FiniteAcq.uratToRat, URat.toReal]

/-- Rational folded probability interval `(l, u) ⊆ (0, 1 / 2]` for `[pL, pU]` not straddling `1 / 2`. -/
def foldedProbRat (pL pU : URat) : Option (ℚ × ℚ) :=
  let pl := FiniteAcq.uratToRat pL
  let pu := FiniteAcq.uratToRat pU
  if decide (0 < pl ∧ pl ≤ pu ∧ pu ≤ 1 / 2) then
    some (pl, pu)
  else if decide (1 / 2 ≤ pl ∧ pl ≤ pu ∧ pu < 1) then
    some (1 - pu, 1 - pl)
  else
    none

/-- Helper for inward displacement ceiling `min ((dCap - bCharge) / gCharge) dAff` when `bCharge ≤ dCap ∧ 0 < gCharge`. -/
def scalarInwardDelta (spec : FiniteCountSpec) (dAff : ℚ) : ℚ :=
  let dCapQ := FiniteAcq.uratToRat spec.dCap
  let bChQ := FiniteAcq.uratToRat spec.bCharge
  let gChQ := FiniteAcq.uratToRat spec.gCharge
  if decide (bChQ ≤ dCapQ ∧ 0 < gChQ) then min ((dCapQ - bChQ) / gChQ) dAff else dAff

/-- Single coupled `s`-contraction step from `sCur` to `sCand` using `common_inward_rho_lower_bound`. -/
def checkScalarSContractionStep (spec : FiniteCountSpec) (l b rBern : ℚ)
    (sCur : ℚ) (sCandU : URat) : Option ℚ :=
  if !sCandU.pos then none
  else
    let a := l * (1 - l)
    let sCand := FiniteAcq.uratToRat sCandU
    let nQ : ℚ := spec.n
    let lamMaxQ := FiniteAcq.uratToRat spec.lamMax
    let d0Q := FiniteAcq.uratToRat spec.d0
    if !decide (0 < sCand ∧ sCand ≤ sCur ∧ nQ * sCand < lamMaxQ ∧ 0 < a) then none
    else
      let dAff := d0Q * (1 - nQ * sCand / lamMaxQ)
      let δ := scalarInwardDelta spec dAff
      let lin := 6 * l - 3 * l ^ 2 - δ - 3 / 2
      let quad := 1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * a) / a)
      let lhs := lin * sCand + quad * sCand ^ 2
      let eps := max 0 (FiniteAcq.uratToRat spec.rhoHi - rBern)
      if decide (0 < δ ∧ δ ≤ l ∧ 0 ≤ lin ∧ 0 < quad ∧
          eps ^ 2 * (b + sCur) ^ 3 ≤ lhs ^ 2) then
        some sCand
      else
        none

def foldScalarSContractionSteps (spec : FiniteCountSpec) (l b rBern : ℚ) :
    ℚ → List URat → Option ℚ
  | sCur, [] => some sCur
  | sCur, u :: us =>
    match checkScalarSContractionStep spec l b rBern sCur u with
    | none => none
    | some sNext => foldScalarSContractionSteps spec l b rBern sNext us

/-- Decidable rational verifier licensing `{ spec with rhoLo := rhoLoNew, thetaHiOpt := thNewOpt }`. -/
def checkScalarTightSpec (spec : FiniteCountSpec) (rBernU rhoLoNew : URat)
    (thNewOpt : Option URat) (steps : List URat) : Bool :=
  spec.valid && rBernU.pos && rhoLoNew.pos &&
  ({ spec with rhoLo := rhoLoNew, thetaHiOpt := thNewOpt }).valid &&
  match foldedProbRat spec.pL spec.pU with
  | none => false
  | some (l, u) =>
    let a := l * (1 - l)
    let b := u * (1 - u)
    let rBern := FiniteAcq.uratToRat rBernU
    let d0Q := FiniteAcq.uratToRat spec.d0
    let dInit := scalarInwardDelta spec d0Q
    let bernOk := decide (rBern ^ 2 * b ≤ (1 - 2 * b) ^ 2)
    let rhoOk :=
      decide (rhoLoNew = spec.rhoLo) ||
      decide (0 < dInit ∧ dInit ≤ l ∧ dInit ≤ 6 * l - 3 * l ^ 2 - 3 / 2 ∧
        FiniteAcq.uratToRat rhoLoNew ≤ rBern)
    bernOk && rhoOk &&
    match foldScalarSContractionSteps spec l b rBern
        (FiniteAcq.uratToRat spec.lamMax / (spec.n : ℚ)) steps with
    | none => false
    | some sFin =>
      match thNewOpt with
      | none => decide (spec.thetaHiOpt = none)
      | some thU =>
        decide (thNewOpt = spec.thetaHiOpt) ||
        (thU.pos && decide (thU.num < thU.den ∧
          sFin * (1 - FiniteAcq.uratToRat thU) ≤ FiniteAcq.uratToRat thU * a))

/-- Core real master inequality derived from `common_inward_rho_lower_bound`:
under `w = min p (1 - p) ∈ [l, u] ⊆ (0, 1 / 2]` and `0 < δ ≤ l` with `δ ≤ 6 l - 3 l^2 - 3 / 2`,
`((1 - 2 v) / √v) (v + s)^{3/2} + lin s + quad s^2 ≤ ρ (v + s)^{3/2}`. -/
private theorem common_inward_master_real {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a₀ a₁ δ l u : ℝ}
    (hδ_pos : 0 < δ) (hinward : a₀ + a₁ ≤ δ)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hl_pos : 0 < l) (hlu : l ≤ u) (hu_half : u ≤ 1 / 2)
    (hw_mem : min ((P (Ioi (0 : ℝ)) : ℝ)) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc l u) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let v := p * (1 - p)
    let s := Mixture.signNoiseBudget P
    let a := l * (1 - l)
    let lin := 6 * l - 3 * l ^ 2 - δ - 3 / 2
    let quad := 1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * a) / a)
    ((1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) + lin * s + quad * s ^ 2 ≤
      thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) := by
  dsimp only
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set v := p * q
  set s := Mixture.signNoiseBudget P
  set w := min p q
  set a := l * (1 - l)
  have hw_lo : l ≤ w := hw_mem.1
  have hw_hi : w ≤ u := hw_mem.2
  have hw_pos : 0 < w := lt_of_lt_of_le hl_pos hw_lo
  have hw_half : w ≤ 1 / 2 := hw_hi.trans hu_half
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hq_pos : 0 < q := sub_pos.mpr hp_ioo.2
  have hv_eq_w : v = w * (1 - w) := by
    dsimp [v, q, w]
    rcases le_total p (1 - p) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge]; ring
  have ha_pos : 0 < a := mul_pos hl_pos (by linarith only [hlu, hu_half])
  have hv_ge_a : a ≤ v := by
    rw [hv_eq_w]; dsimp [a]
    have hdiff : w * (1 - w) - l * (1 - l) = (w - l) * (1 - w - l) := by ring
    nlinarith only [hdiff, hw_lo, hw_half]
  have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv_ge_a
  have hv_qtr : v ≤ 1 / 4 := by rw [hv_eq_w]; nlinarith [sq_nonneg (w - 1 / 2)]
  -- Construct variance share `α ∈ [0, 1]`:
  set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hw_part : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hs_decomp : q * s0 + p * s1 = s := by
    dsimp [s, s0, s1, q]; unfold Mixture.signNoiseBudget
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw_part]]
  have hs0_nn : 0 ≤ q * s0 := mul_nonneg hq_pos.le (integral_nonneg fun _ => sq_nonneg _)
  have hs1_nn : 0 ≤ p * s1 := mul_nonneg hp_pos.le (integral_nonneg fun _ => sq_nonneg _)
  have hs_nn : 0 ≤ s := by linarith only [hs_decomp, hs0_nn, hs1_nn]
  set α : ℝ := if s = 0 then 0 else p * s1 / s
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := by
    dsimp [α]; split_ifs with hs0_eq
    · exact ⟨le_rfl, zero_le_one⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0_eq)
      exact ⟨div_nonneg hs1_nn hs_pos.le, (div_le_one hs_pos).mpr (by linarith only [hs_decomp, hs0_nn])⟩
  have hα1 : p * s1 = α * s := by
    dsimp [α]; split_ifs with hs0_eq
    · rw [hs0_eq] at hs_decomp ⊢; linarith only [hs_decomp, hs0_nn, hs1_nn]
    · exact (div_mul_cancel₀ _ hs0_eq).symm
  have hα0 : q * s0 = (1 - α) * s := by
    linarith only [hs_decomp, hα1, show (1 - α) * s = s - α * s by ring]
  have hci := common_inward_rho_lower_bound hP hδ_pos hinward hBound₀ hBound₁ hα_mem hα0 hα1
  dsimp only at hci
  change v * (1 - 2 * v) + (3 * p * (1 - α) + 3 * q * α - δ * max α (1 - α)) * s +
      ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 * s ^ 2 / δ ≤
    thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) at hci
  -- 1. Lower bound `Bstar`:
  have hp_ge_w : w ≤ p := min_le_left p q
  have hq_ge_w : w ≤ q := min_le_right p q
  have hmax_le1 : max α (1 - α) ≤ 1 := max_le hα_mem.2 (by linarith only [hα_mem.1])
  have hB_lb : 3 * w - δ ≤ 3 * p * (1 - α) + 3 * q * α - δ * max α (1 - α) := by
    have h1 : 3 * w * (1 - α) ≤ 3 * p * (1 - α) :=
      mul_le_mul_of_nonneg_right (by linarith only [hp_ge_w]) (by linarith only [hα_mem.2])
    have h2 : 3 * w * α ≤ 3 * q * α :=
      mul_le_mul_of_nonneg_right (by linarith only [hq_ge_w]) hα_mem.1
    have h3 : δ * max α (1 - α) ≤ δ * 1 := mul_le_mul_of_nonneg_left hmax_le1 hδ_pos.le
    linarith only [h1, h2, h3, show 3 * w * (1 - α) + 3 * w * α = 3 * w by ring]
  -- 2. Lower bound `Hstar`:
  have hp_le_1mw : p ≤ 1 - w := by
    have hm : w ≤ 1 - p := min_le_right p q
    linarith only [hm]
  have hq_le_1mw : q ≤ 1 - w := by
    have hm : w ≤ p := min_le_left p q
    dsimp [q]
    linarith only [hm]
  have h1mw_pos : 0 < 1 - w := by linarith only [hw_half]
  have hsq_1mw_pos : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.mpr h1mw_pos
  have hH_sum : 1 / Real.sqrt (1 - w) ≤ (1 - α) / Real.sqrt q + α / Real.sqrt p := by
    have hsq_q : Real.sqrt q ≤ Real.sqrt (1 - w) := Real.sqrt_le_sqrt hq_le_1mw
    have hsq_p : Real.sqrt p ≤ Real.sqrt (1 - w) := Real.sqrt_le_sqrt hp_le_1mw
    have h1 : (1 - α) / Real.sqrt (1 - w) ≤ (1 - α) / Real.sqrt q := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hα_mem.2) with h0 | hpos
      · rw [← h0, zero_div, zero_div]
      · exact div_le_div_of_nonneg_left hpos.le (Real.sqrt_pos.mpr hq_pos) hsq_q
    have h2 : α / Real.sqrt (1 - w) ≤ α / Real.sqrt p := by
      rcases eq_or_lt_of_le hα_mem.1 with h0 | hpos
      · rw [← h0, zero_div, zero_div]
      · exact div_le_div_of_nonneg_left hpos.le (Real.sqrt_pos.mpr hp_pos) hsq_p
    have hadd : (1 - α) / Real.sqrt (1 - w) + α / Real.sqrt (1 - w) = 1 / Real.sqrt (1 - w) := by ring
    linarith only [h1, h2, hadd]
  have hH_lb : 1 / (1 - l) ≤ ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 := by
    have hsq1 : (1 / Real.sqrt (1 - w)) ^ 2 ≤ ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH_sum 2
    have hsq_eq : (1 / Real.sqrt (1 - w)) ^ 2 = 1 / (1 - w) := by
      rw [div_pow, one_pow, Real.sq_sqrt h1mw_pos.le]
    have h1ml : 1 / (1 - l) ≤ 1 / (1 - w) :=
      div_le_div_of_nonneg_left zero_le_one h1mw_pos (by linarith only [hw_lo])
    linarith only [hsq1, hsq_eq, h1ml]
  have hH_term : s ^ 2 / ((1 - l) * δ) ≤
      ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 * s ^ 2 / δ := by
    have h1ml_ne : 1 - l ≠ 0 := by linarith only [hlu, hu_half]
    have heq : s ^ 2 / ((1 - l) * δ) = (1 / (1 - l)) * s ^ 2 / δ := by
      field_simp [h1ml_ne, hδ_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH_lb (sq_nonneg s)) hδ_pos.le
  -- 3. Upper bound `(v + s)^{3/2}`:
  have hvs_pos : 0 < v + s := by linarith only [hv_pos, hs_nn]
  have hrpow : (v + s) ^ (3 / 2 : ℝ) = (v + s) * Real.sqrt (v + s) :=
    rpow_three_halves_eq_mul_sqrt hvs_pos.le
  have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hprod_le : Real.sqrt v * ((v + s) ^ (3 / 2 : ℝ)) ≤ v ^ 2 + (3 / 2) * v * s + (3 / 8) * s ^ 2 := by
    rw [hrpow]
    have hsq_lhs : (Real.sqrt v * ((v + s) * Real.sqrt (v + s))) ^ 2 = v * (v + s) ^ 3 := by
      calc (Real.sqrt v * ((v + s) * Real.sqrt (v + s))) ^ 2
          = (Real.sqrt v) ^ 2 * ((v + s) ^ 2 * (Real.sqrt (v + s)) ^ 2) := by ring
        _ = v * ((v + s) ^ 2 * (v + s)) := by rw [Real.sq_sqrt hv_pos.le, Real.sq_sqrt hvs_pos.le]
        _ = v * (v + s) ^ 3 := by ring
    have hsq_cmp : (Real.sqrt v * ((v + s) * Real.sqrt (v + s))) ^ 2 ≤
        (v ^ 2 + (3 / 2) * v * s + (3 / 8) * s ^ 2) ^ 2 := by
      rw [hsq_lhs]
      have hrem : 0 ≤ (1 / 8) * v * s ^ 3 + (9 / 64) * s ^ 4 :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv_pos.le) (pow_nonneg hs_nn 3))
          (mul_nonneg (by norm_num) (pow_nonneg hs_nn 4))
      linarith only [hrem,
        show (v ^ 2 + (3 / 2) * v * s + (3 / 8) * s ^ 2) ^ 2 - v * (v + s) ^ 3 =
          (1 / 8) * v * s ^ 3 + (9 / 64) * s ^ 4 by ring]
    have hrhs_nn : 0 ≤ v ^ 2 + (3 / 2) * v * s + (3 / 8) * s ^ 2 := by positivity
    nlinarith only [hsq_cmp, hrhs_nn]
  have h1m2v_nn : 0 ≤ 1 - 2 * v := by linarith only [hv_qtr]
  have hbern_ub : ((1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) ≤
      v * (1 - 2 * v) + (3 / 2) * (1 - 2 * v) * s + (3 / 8) * ((1 - 2 * v) / v) * s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (div_nonneg h1m2v_nn hv_pos.le)
    have h1 : ((1 - 2 * v) / v) * (Real.sqrt v * (v + s) ^ (3 / 2 : ℝ)) =
        ((1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) := by
      have hdiv : ((1 - 2 * v) / v) * Real.sqrt v = (1 - 2 * v) / Real.sqrt v := by
        calc ((1 - 2 * v) / v) * Real.sqrt v
            = ((1 - 2 * v) / (Real.sqrt v * Real.sqrt v)) * Real.sqrt v := by
                rw [Real.mul_self_sqrt hv_pos.le]
          _ = (1 - 2 * v) / Real.sqrt v := by field_simp [hsqrt_v_pos.ne']
      rw [← mul_assoc, hdiv]
    have h2 : ((1 - 2 * v) / v) * (v ^ 2 + (3 / 2) * v * s + (3 / 8) * s ^ 2) =
        v * (1 - 2 * v) + (3 / 2) * (1 - 2 * v) * s + (3 / 8) * ((1 - 2 * v) / v) * s ^ 2 := by
      field_simp [hv_pos.ne']
    linarith only [hmul, h1, h2]
  -- 4. Combine linear and quadratic coefficients:
  have hlin_cmp : (6 * l - 3 * l ^ 2 - δ - 3 / 2) * s ≤
      (3 * w - δ - (3 / 2) * (1 - 2 * v)) * s := by
    apply mul_le_mul_of_nonneg_right _ hs_nn
    rw [hv_eq_w]
    have hdiff : (3 * w - δ - (3 / 2) * (1 - 2 * (w * (1 - w)))) -
        (6 * l - 3 * l ^ 2 - δ - 3 / 2) = 3 * (w - l) * (2 - w - l) := by ring
    nlinarith only [hdiff, hw_lo, hw_half]
  have hquad_cmp : (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * a) / a)) * s ^ 2 ≤
      (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * v) / v)) * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    have hdiv : (1 - 2 * v) / v ≤ (1 - 2 * a) / a := by
      rw [div_le_div_iff₀ hv_pos ha_pos]
      nlinarith only [hv_ge_a]
    linarith only [hdiv]
  have hB_s : (3 * w - δ) * s ≤ (3 * p * (1 - α) + 3 * q * α - δ * max α (1 - α)) * s :=
    mul_le_mul_of_nonneg_right hB_lb hs_nn
  have hexp1 : (3 * w - δ - (3 / 2) * (1 - 2 * v)) * s =
      (3 * w - δ) * s - (3 / 2) * (1 - 2 * v) * s := by ring
  have hexp2 : (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * v) / v)) * s ^ 2 =
      s ^ 2 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * v) / v) * s ^ 2 := by ring
  linarith only [hci, hB_s, hH_term, hbern_ub, hlin_cmp, hquad_cmp, hexp1, hexp2]

private theorem bernoulli_rho_sq_anti {v b : ℝ} (hv_pos : 0 < v) (hvb : v ≤ b) (hb_qtr : b ≤ 1 / 4) :
    (1 - 2 * b) ^ 2 / b ≤ (1 - 2 * v) ^ 2 / v := by
  have hb_pos : 0 < b := lt_of_lt_of_le hv_pos hvb
  rw [div_le_div_iff₀ hb_pos hv_pos]
  have hdiff : (1 - 2 * v) ^ 2 * b - (1 - 2 * b) ^ 2 * v = (b - v) * (1 - 4 * v * b) := by ring
  have h4vb : 4 * v * b ≤ 1 := by nlinarith only [hv_pos, hvb, hb_qtr]
  nlinarith only [hdiff, hvb, h4vb]

private theorem foldScalarSContractionSteps_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ negNormInward P (-g.left))
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ x)
    {l u rBern : ℚ}
    (hl_pos : 0 < (l : ℝ)) (hlu : (l : ℝ) ≤ (u : ℝ)) (hu_half : (u : ℝ) ≤ 1 / 2)
    (hw_mem : min ((P (Ioi (0 : ℝ)) : ℝ)) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc (l : ℝ) (u : ℝ))
    (hrBern_nn : 0 ≤ (rBern : ℝ))
    (hrBern_sq : (rBern : ℝ) ^ 2 * ((u : ℝ) * (1 - (u : ℝ))) ≤ (1 - 2 * ((u : ℝ) * (1 - (u : ℝ)))) ^ 2)
    (hlamM_pos : 0 < spec.lamMax.toReal) :
    ∀ (sCur : ℚ) (steps : List URat) {sFin : ℚ},
      Mixture.signNoiseBudget P ≤ (sCur : ℝ) →
      foldScalarSContractionSteps spec l (u * (1 - u)) rBern sCur steps = some sFin →
      Mixture.signNoiseBudget P ≤ (sFin : ℝ)
  | sCur, [], sFin, hs_cur, hfold => by
    simp only [foldScalarSContractionSteps, Option.some.injEq] at hfold
    rwa [← hfold]
  | sCur, sCandU :: us, sFin, hs_cur, hfold => by
    unfold foldScalarSContractionSteps at hfold
    cases hst : checkScalarSContractionStep spec l (u * (1 - u)) rBern sCur sCandU with
    | none => rw [hst] at hfold; simp at hfold
    | some sNext =>
      rw [hst] at hfold
      have hs_next : Mixture.signNoiseBudget P ≤ (sNext : ℝ) := by
        unfold checkScalarSContractionStep at hst
        cases hpos : sCandU.pos with
        | false => simp [hpos] at hst
        | true =>
          simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
          by_cases hg1 : (0 : ℚ) < FiniteAcq.uratToRat sCandU ∧
              FiniteAcq.uratToRat sCandU ≤ sCur ∧
              (spec.n : ℚ) * FiniteAcq.uratToRat sCandU < FiniteAcq.uratToRat spec.lamMax ∧
              0 < l * (1 - l)
          · simp only [decide_eq_true hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
            set sCand : ℚ := FiniteAcq.uratToRat sCandU
            set nQ : ℚ := (spec.n : ℚ)
            set lamMaxQ : ℚ := FiniteAcq.uratToRat spec.lamMax
            set d0Q : ℚ := FiniteAcq.uratToRat spec.d0
            set dAff : ℚ := d0Q * (1 - nQ * sCand / lamMaxQ)
            set δ : ℚ := scalarInwardDelta spec dAff
            by_cases hg2 : 0 < δ ∧ δ ≤ l ∧ 0 ≤ 6 * l - 3 * l ^ 2 - δ - 3 / 2 ∧
                0 < 1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l))) ∧
                max 0 (FiniteAcq.uratToRat spec.rhoHi - rBern) ^ 2 * (u * (1 - u) + sCur) ^ 3 ≤
                  ((6 * l - 3 * l ^ 2 - δ - 3 / 2) * sCand +
                    (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l)))) * sCand ^ 2) ^ 2
            swap
            · change (if decide (0 < δ ∧ δ ≤ l ∧ 0 ≤ 6 * l - 3 * l ^ 2 - δ - 3 / 2 ∧
                  0 < 1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l))) ∧
                  max 0 (FiniteAcq.uratToRat spec.rhoHi - rBern) ^ 2 * (u * (1 - u) + sCur) ^ 3 ≤
                    ((6 * l - 3 * l ^ 2 - δ - 3 / 2) * sCand +
                      (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l)))) * sCand ^ 2) ^ 2)
                then some sCand else none) = some sNext at hst
              rw [decide_eq_false hg2] at hst
              simp at hst
            have hst_eq : sCand = sNext := by
              change (if decide (0 < δ ∧ δ ≤ l ∧ 0 ≤ 6 * l - 3 * l ^ 2 - δ - 3 / 2 ∧
                  0 < 1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l))) ∧
                  max 0 (FiniteAcq.uratToRat spec.rhoHi - rBern) ^ 2 * (u * (1 - u) + sCur) ^ 3 ≤
                    ((6 * l - 3 * l ^ 2 - δ - 3 / 2) * sCand +
                      (1 / ((1 - l) * δ) - (3 / 8) * ((1 - 2 * (l * (1 - l))) / (l * (1 - l)))) * sCand ^ 2) ^ 2)
                then some sCand else none) = some sNext at hst
              rw [decide_eq_true hg2] at hst
              simpa using hst
            rw [← hst_eq]
            by_contra! hs_gt
            set s := Mixture.signNoiseBudget P
            obtain ⟨hδ_pos_q, hδ_le_l_q, hlin_nn_q, hquad_pos_q, hcmp_q⟩ := hg2
            have hδ_pos : 0 < (δ : ℝ) := by exact_mod_cast hδ_pos_q
            have hδ_le_l : (δ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hδ_le_l_q
            have haff_real : negNormInward P (-g.left) + posNormInward P g.right ≤ (dAff : ℝ) := by
              have h1 := hyp.inward_affine g hgL hgR
              have hn_nn : (0 : ℝ) ≤ (spec.n : ℝ) := Nat.cast_nonneg _
              have hns_gt : (spec.n : ℝ) * (sCand : ℝ) ≤ (spec.n : ℝ) * s :=
                mul_le_mul_of_nonneg_left hs_gt.le hn_nn
              have hdiv_le : ((spec.n : ℝ) * (sCand : ℝ)) / spec.lamMax.toReal ≤
                  ((spec.n : ℝ) * s) / spec.lamMax.toReal :=
                div_le_div_of_nonneg_right hns_gt hlamM_pos.le
              have hd0_nn : 0 ≤ spec.d0.toReal := spec.d0.toReal_nonneg
              have h2 : spec.d0.toReal * (1 - ((spec.n : ℝ) * s) / spec.lamMax.toReal) ≤
                  spec.d0.toReal * (1 - ((spec.n : ℝ) * (sCand : ℝ)) / spec.lamMax.toReal) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv_le 1) hd0_nn
              have hcast : (dAff : ℝ) =
                  spec.d0.toReal * (1 - ((spec.n : ℝ) * (sCand : ℝ)) / spec.lamMax.toReal) := by
                dsimp [dAff, d0Q, nQ, lamMaxQ, sCand]
                push_cast
                rw [uratToRat_cast, uratToRat_cast, uratToRat_cast]
              linarith only [h1, h2, hcast]
            have hinward : negNormInward P (-g.left) + posNormInward P g.right ≤ (δ : ℝ) := by
              dsimp [δ, scalarInwardDelta]
              split_ifs with hbg
              · rw [decide_eq_true_eq] at hbg
                rw [Rat.cast_min]
                refine le_min ?_ haff_real
                have hbud := hyp.inward_budget g hgL hgR
                have hdef := hyp.defect_le
                have hs_nn : 0 ≤ s := le_trans (by exact_mod_cast hg1.1.le) hs_gt.le
                have hh_nn : 0 ≤ spec.hCharge.toReal * ((spec.n : ℝ) * s) :=
                  mul_nonneg spec.hCharge.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) hs_nn)
                have hg_pos : 0 < spec.gCharge.toReal := by
                  rw [← uratToRat_cast]; exact_mod_cast hbg.2
                have hle_prod : spec.gCharge.toReal *
                    (negNormInward P (-g.left) + posNormInward P g.right) ≤
                    spec.dCap.toReal - spec.bCharge.toReal := by
                  linarith only [hbud, hdef, hh_nn]
                have hmc := mul_comm spec.gCharge.toReal
                  (negNormInward P (-g.left) + posNormInward P g.right)
                have hdiv : negNormInward P (-g.left) + posNormInward P g.right ≤
                    (spec.dCap.toReal - spec.bCharge.toReal) / spec.gCharge.toReal :=
                  (le_div_iff₀ hg_pos).mpr (by linarith only [hle_prod, hmc])
                have hcast : (((FiniteAcq.uratToRat spec.dCap - FiniteAcq.uratToRat spec.bCharge) /
                    FiniteAcq.uratToRat spec.gCharge : ℚ) : ℝ) =
                    (spec.dCap.toReal - spec.bCharge.toReal) / spec.gCharge.toReal := by
                  push_cast
                  rw [uratToRat_cast, uratToRat_cast, uratToRat_cast]
                rwa [hcast]
              · exact haff_real
            have hmaster := common_inward_master_real hyp.std hδ_pos hinward hBound₀ hBound₁
              hl_pos hlu hu_half hw_mem
            dsimp only at hmaster
            set p := (P (Ioi (0 : ℝ)) : ℝ)
            set v := p * (1 - p)
            set w := min p (1 - p)
            set bR := (u : ℝ) * (1 - (u : ℝ))
            have hv_eq_w : v = w * (1 - w) := by
              dsimp [v, w]; rcases le_total p (1 - p) with h | h
              · rw [min_eq_left h]
              · rw [min_eq_right h]; ring
            have hv_pos : 0 < v := by
              rw [hv_eq_w]; exact mul_pos (lt_of_lt_of_le hl_pos hw_mem.1)
                (by linarith only [hw_mem.2, hu_half])
            have hv_le_b : v ≤ bR := by
              rw [hv_eq_w]; dsimp [bR]
              have hd : (u : ℝ) * (1 - (u : ℝ)) - w * (1 - w) = ((u : ℝ) - w) * (1 - (u : ℝ) - w) := by ring
              nlinarith only [hd, hw_mem.2, hu_half]
            have hb_qtr : bR ≤ 1 / 4 := by dsimp [bR]; nlinarith [sq_nonneg ((u : ℝ) - 1 / 2)]
            have hrBern_le : (rBern : ℝ) ≤ (1 - 2 * v) / Real.sqrt v := by
              have hb_pos : 0 < bR := lt_of_lt_of_le hv_pos hv_le_b
              have h1 : (rBern : ℝ) ^ 2 ≤ (1 - 2 * bR) ^ 2 / bR :=
                (le_div_iff₀ hb_pos).mpr (by exact_mod_cast hrBern_sq)
              have h2 := h1.trans (bernoulli_rho_sq_anti hv_pos hv_le_b hb_qtr)
              have h3 : (1 - 2 * v) ^ 2 / v = ((1 - 2 * v) / Real.sqrt v) ^ 2 := by
                rw [div_pow, Real.sq_sqrt hv_pos.le]
              rw [h3] at h2
              have h1m2v_nn : 0 ≤ (1 - 2 * v) / Real.sqrt v :=
                div_nonneg (by linarith only [hv_le_b, hb_qtr]) (Real.sqrt_nonneg v)
              nlinarith only [h2, hrBern_nn, h1m2v_nn]
            set linR : ℝ := 6 * (l : ℝ) - 3 * (l : ℝ) ^ 2 - (δ : ℝ) - 3 / 2
            set aR : ℝ := (l : ℝ) * (1 - (l : ℝ))
            set quadR : ℝ := 1 / ((1 - (l : ℝ)) * (δ : ℝ)) - (3 / 8) * ((1 - 2 * aR) / aR)
            have hlin_nn : 0 ≤ linR := by
              dsimp [linR]; have hc := (Rat.cast_le (K := ℝ)).2 hlin_nn_q; push_cast at hc; exact hc
            have hquad_pos : 0 < quadR := by
              dsimp [quadR, aR]; have hc := (Rat.cast_lt (K := ℝ)).2 hquad_pos_q; push_cast at hc; exact hc
            have hsCand_pos : 0 < (sCand : ℝ) := by exact_mod_cast hg1.1
            have hlhs_pos : 0 < linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2 :=
              add_pos_of_nonneg_of_pos (mul_nonneg hlin_nn hsCand_pos.le)
                (mul_pos hquad_pos (sq_pos_of_pos hsCand_pos))
            have hlhs_lt : linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2 <
                linR * s + quadR * s ^ 2 := by
              have h1 : linR * (sCand : ℝ) ≤ linR * s := mul_le_mul_of_nonneg_left hs_gt.le hlin_nn
              have h2 : quadR * (sCand : ℝ) ^ 2 < quadR * s ^ 2 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_gt hsCand_pos.le (by norm_num)) hquad_pos
              linarith only [h1, h2]
            set epsQ : ℚ := max 0 (FiniteAcq.uratToRat spec.rhoHi - rBern)
            have hrpow_pos : 0 < (v + s) ^ (3 / 2 : ℝ) :=
              Real.rpow_pos_of_pos (by linarith only [hv_pos, hsCand_pos, hs_gt]) _
            have hrho_diff : thirdAbsoluteMoment P - (1 - 2 * v) / Real.sqrt v ≤ (epsQ : ℝ) := by
              have h1 : thirdAbsoluteMoment P - (1 - 2 * v) / Real.sqrt v ≤
                  spec.rhoHi.toReal - (rBern : ℝ) := by linarith only [hyp.rho_hi, hrBern_le]
              have h2 : spec.rhoHi.toReal - (rBern : ℝ) ≤ (epsQ : ℝ) := by
                dsimp [epsQ]; rw [Rat.cast_max]; push_cast; rw [uratToRat_cast]
                exact le_max_right _ _
              exact h1.trans h2
            have hrhs_le : linR * s + quadR * s ^ 2 ≤ (epsQ : ℝ) * (v + s) ^ (3 / 2 : ℝ) := by
              have h1 : linR * s + quadR * s ^ 2 ≤
                  (thirdAbsoluteMoment P - (1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) := by
                linarith only [hmaster,
                  show (thirdAbsoluteMoment P - (1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) =
                    thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) -
                    ((1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) by ring]
              exact h1.trans (mul_le_mul_of_nonneg_right hrho_diff hrpow_pos.le)
            have hvs_le : v + s ≤ bR + (sCur : ℝ) := add_le_add hv_le_b hs_cur
            have hrpow_sq : ((v + s) ^ (3 / 2 : ℝ)) ^ 2 ≤ (bR + (sCur : ℝ)) ^ 3 := by
              have hvs_nn : 0 ≤ v + s := by linarith only [hv_pos, hsCand_pos, hs_gt]
              rw [rpow_three_halves_eq_mul_sqrt hvs_nn]
              have hsq : ((v + s) * Real.sqrt (v + s)) ^ 2 = (v + s) ^ 3 := by
                calc ((v + s) * Real.sqrt (v + s)) ^ 2
                    = (v + s) ^ 2 * (Real.sqrt (v + s)) ^ 2 := by ring
                  _ = (v + s) ^ 2 * (v + s) := by rw [Real.sq_sqrt hvs_nn]
                  _ = (v + s) ^ 3 := by ring
              rw [hsq]
              exact pow_le_pow_left₀ hvs_nn hvs_le 3
            have heps_nn : 0 ≤ (epsQ : ℝ) := by
              dsimp [epsQ]; rw [Rat.cast_max]; push_cast; exact le_max_left 0 _
            have hstrict_sq :
                (linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2) ^ 2 <
                  (epsQ : ℝ) ^ 2 * (bR + (sCur : ℝ)) ^ 3 := by
              have hlt1 : linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2 <
                  (epsQ : ℝ) * (v + s) ^ (3 / 2 : ℝ) := hlhs_lt.trans_le hrhs_le
              have hsq1 : (linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2) ^ 2 <
                  ((epsQ : ℝ) * (v + s) ^ (3 / 2 : ℝ)) ^ 2 :=
                pow_lt_pow_left₀ hlt1 hlhs_pos.le (by norm_num)
              have hsq2 : ((epsQ : ℝ) * (v + s) ^ (3 / 2 : ℝ)) ^ 2 ≤
                  (epsQ : ℝ) ^ 2 * (bR + (sCur : ℝ)) ^ 3 := by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left hrpow_sq (sq_nonneg _)
              exact hsq1.trans_le hsq2
            have hcmp_r : (epsQ : ℝ) ^ 2 * (bR + (sCur : ℝ)) ^ 3 ≤
                (linR * (sCand : ℝ) + quadR * (sCand : ℝ) ^ 2) ^ 2 := by
              dsimp [bR, linR, quadR, aR]
              have hc := (Rat.cast_le (K := ℝ)).2 hcmp_q
              push_cast at hc
              exact hc
            linarith only [hstrict_sq, hcmp_r]
          · simp [decide_eq_false hg1] at hst
      exact foldScalarSContractionSteps_sound hyp hgL hgR hBound₀ hBound₁
        hl_pos hlu hu_half hw_mem hrBern_nn hrBern_sq hlamM_pos sNext us hs_next hfold

/-- **Soundness of `checkScalarTightSpec`:** upgrades `FiniteCountHyp spec P H` to
`FiniteCountHyp { spec with rhoLo := rhoLoNew, thetaHiOpt := thNewOpt } P H` for the exact same
standardized law `P` and raw threshold `H`. -/
theorem checkScalarTightSpec_sound {spec : FiniteCountSpec}
    {rBernU rhoLoNew : URat} {thNewOpt : Option URat} {steps : List URat}
    (htight : checkScalarTightSpec spec rBernU rhoLoNew thNewOpt steps = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H) :
    FiniteCountHyp { spec with rhoLo := rhoLoNew, thetaHiOpt := thNewOpt } P H := by
  unfold checkScalarTightSpec at htight
  simp only [Bool.and_eq_true] at htight
  obtain ⟨⟨⟨⟨hsv, hrB_pos⟩, hrhoN_pos⟩, _⟩, hbody⟩ := htight
  cases hfp : foldedProbRat spec.pL spec.pU with
  | none => rw [hfp] at hbody; simp at hbody
  | some lu =>
    rcases lu with ⟨l, u⟩
    rw [hfp] at hbody; dsimp only at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨⟨hbern_b, hrho_b⟩, hsteps_b⟩ := hbody
    rw [decide_eq_true_eq] at hbern_b
    -- Extract folded interval properties:
    have hfold_props : 0 < (l : ℝ) ∧ (l : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 / 2 ∧
        min ((P (Ioi (0 : ℝ)) : ℝ)) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc (l : ℝ) (u : ℝ) := by
      unfold foldedProbRat at hfp
      dsimp only at hfp
      split_ifs at hfp with h1 h2
      · rw [decide_eq_true_eq] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl⟩
        have hp_mem := hyp.prob_mem
        rw [← uratToRat_cast, ← uratToRat_cast] at hp_mem
        have hu_le : (FiniteAcq.uratToRat spec.pU : ℝ) ≤ 1 / 2 := by
          have hc := (Rat.cast_le (K := ℝ)).2 h1.2.2; push_cast at hc; exact hc
        have hp_le_half : (P (Ioi (0 : ℝ)) : ℝ) ≤ 1 / 2 := hp_mem.2.trans hu_le
        have hmin_eq : min ((P (Ioi (0 : ℝ)) : ℝ)) (1 - (P (Ioi (0 : ℝ)) : ℝ)) =
            (P (Ioi (0 : ℝ)) : ℝ) := min_eq_left (by linarith only [hp_le_half])
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.1, hu_le, by rwa [hmin_eq]⟩
      · rw [decide_eq_true_eq] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl⟩
        have hp_mem := hyp.prob_mem
        rw [← uratToRat_cast, ← uratToRat_cast] at hp_mem
        have hl_ge : (1 / 2 : ℝ) ≤ (FiniteAcq.uratToRat spec.pL : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).2 h2.1; push_cast at hc; exact hc
        have hp_ge_half : 1 / 2 ≤ (P (Ioi (0 : ℝ)) : ℝ) := hl_ge.trans hp_mem.1
        have hmin_eq : min ((P (Ioi (0 : ℝ)) : ℝ)) (1 - (P (Ioi (0 : ℝ)) : ℝ)) =
            1 - (P (Ioi (0 : ℝ)) : ℝ) := min_eq_right (by linarith only [hp_ge_half])
        rw [hmin_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · push_cast; linarith only [show (FiniteAcq.uratToRat spec.pU : ℝ) < 1 by exact_mod_cast h2.2.2]
        · push_cast; linarith only [show (FiniteAcq.uratToRat spec.pL : ℝ) ≤ FiniteAcq.uratToRat spec.pU by exact_mod_cast h2.2.1]
        · push_cast; linarith only [hl_ge]
        · refine ⟨by push_cast; linarith only [hp_mem.2], by push_cast; linarith only [hp_mem.1]⟩
    obtain ⟨hl_pos, hlu, hu_half, hw_mem⟩ := hfold_props
    obtain ⟨g, hgL, hgR, hcanon, _, ha1_nn, _, _, hB0_c, hB1, _, _⟩ :=
      finite_canonical_inward_props hyp
    have hB0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ negNormInward P (-g.left) := by
      rwa [← hcanon]
    obtain ⟨hn2, _, _, _, _, _, _, _, _, hlamM_pos_b, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      finite_spec_valid_props hsv
    have hlamM_pos : 0 < spec.lamMax.toReal := URat.toReal_pos_of_pos hlamM_pos_b
    have hn_pos : (0 : ℝ) < (spec.n : ℝ) := Nat.cast_pos.mpr (by omega)
    set rBern := FiniteAcq.uratToRat rBernU
    have hrBern_nn : 0 ≤ (rBern : ℝ) := by
      dsimp [rBern]; rw [uratToRat_cast]; exact rBernU.toReal_nonneg
    have hrBern_sq : (rBern : ℝ) ^ 2 * ((u : ℝ) * (1 - (u : ℝ))) ≤
        (1 - 2 * ((u : ℝ) * (1 - (u : ℝ)))) ^ 2 := by exact_mod_cast hbern_b
    -- 1. Prove `rhoLoNew.toReal ≤ thirdAbsoluteMoment P`:
    have hrho_lo_new : rhoLoNew.toReal ≤ thirdAbsoluteMoment P := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrho_b
      rcases hrho_b with rfl | ⟨hdI_pos_q, hdI_le_l_q, hdI_lin_q, hrN_le_q⟩
      · exact hyp.rho_lo
      · set d0Q := FiniteAcq.uratToRat spec.d0
        set dInit : ℚ := scalarInwardDelta spec d0Q
        have hs_nn : 0 ≤ Mixture.signNoiseBudget P := by
          unfold Mixture.signNoiseBudget
          exact add_nonneg
            (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
            (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
        have hd0_bound : negNormInward P (-g.left) + posNormInward P g.right ≤ (d0Q : ℝ) := by
          have haff := hyp.inward_affine g hgL hgR
          have hq_nn : 0 ≤ ((spec.n : ℝ) * Mixture.signNoiseBudget P) / spec.lamMax.toReal :=
            div_nonneg (mul_nonneg hn_pos.le hs_nn) hlamM_pos.le
          have h1 : spec.d0.toReal * (1 - ((spec.n : ℝ) * Mixture.signNoiseBudget P) / spec.lamMax.toReal) ≤
              spec.d0.toReal := by
            nlinarith [spec.d0.toReal_nonneg, hq_nn]
          dsimp [d0Q]; rw [uratToRat_cast]
          linarith only [haff, h1]
        have hinw_init : negNormInward P (-g.left) + posNormInward P g.right ≤ (dInit : ℝ) := by
          dsimp [dInit, scalarInwardDelta]
          split_ifs with hbg
          · rw [decide_eq_true_eq] at hbg
            rw [Rat.cast_min]
            refine le_min ?_ hd0_bound
            have hbud := hyp.inward_budget g hgL hgR
            have hdef := hyp.defect_le
            have hh_nn : 0 ≤ spec.hCharge.toReal * ((spec.n : ℝ) * Mixture.signNoiseBudget P) :=
              mul_nonneg spec.hCharge.toReal_nonneg (mul_nonneg hn_pos.le hs_nn)
            have hg_pos : 0 < spec.gCharge.toReal := by
              rw [← uratToRat_cast]; exact_mod_cast hbg.2
            have hmc := mul_comm spec.gCharge.toReal
              (negNormInward P (-g.left) + posNormInward P g.right)
            have hdiv : negNormInward P (-g.left) + posNormInward P g.right ≤
                (spec.dCap.toReal - spec.bCharge.toReal) / spec.gCharge.toReal :=
              (le_div_iff₀ hg_pos).mpr (by linarith only [hbud, hdef, hh_nn, hmc])
            have hcast : (((FiniteAcq.uratToRat spec.dCap - FiniteAcq.uratToRat spec.bCharge) /
                FiniteAcq.uratToRat spec.gCharge : ℚ) : ℝ) =
                (spec.dCap.toReal - spec.bCharge.toReal) / spec.gCharge.toReal := by
              push_cast
              rw [uratToRat_cast, uratToRat_cast, uratToRat_cast]
            rwa [hcast]
          · exact hd0_bound
        have hdI_pos : 0 < (dInit : ℝ) := by exact_mod_cast hdI_pos_q
        have hdI_le_l : (dInit : ℝ) ≤ (l : ℝ) := by exact_mod_cast hdI_le_l_q
        have hmaster := common_inward_master_real hyp.std hdI_pos hinw_init hB0 hB1
          hl_pos hlu hu_half hw_mem
        dsimp only at hmaster
        set p := (P (Ioi (0 : ℝ)) : ℝ)
        set v := p * (1 - p)
        set s := Mixture.signNoiseBudget P
        set aR := (l : ℝ) * (1 - (l : ℝ))
        have hv_eq_w : v = min p (1 - p) * (1 - min p (1 - p)) := by
          dsimp [v]; rcases le_total p (1 - p) with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h]; ring
        have ha_pos : 0 < aR := mul_pos hl_pos (by linarith only [hlu, hu_half])
        have hv_pos : 0 < v := by
          rw [hv_eq_w]; exact mul_pos (lt_of_lt_of_le hl_pos hw_mem.1)
            (by linarith only [hw_mem.2, hu_half])
        have hv_le_b : v ≤ (u : ℝ) * (1 - (u : ℝ)) := by
          rw [hv_eq_w]
          have hd : (u : ℝ) * (1 - (u : ℝ)) - min p (1 - p) * (1 - min p (1 - p)) =
              ((u : ℝ) - min p (1 - p)) * (1 - (u : ℝ) - min p (1 - p)) := by ring
          nlinarith only [hd, hw_mem.2, hu_half]
        have hb_qtr : (u : ℝ) * (1 - (u : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((u : ℝ) - 1 / 2)]
        have hlin_nn : 0 ≤ 6 * (l : ℝ) - 3 * (l : ℝ) ^ 2 - (dInit : ℝ) - 3 / 2 := by
          have hq := (Rat.cast_le (K := ℝ)).2 hdI_lin_q
          push_cast at hq
          linarith only [hq]
        have hquad_nn : 0 ≤ 1 / ((1 - (l : ℝ)) * (dInit : ℝ)) - (3 / 8) * ((1 - 2 * aR) / aR) := by
          have hd_le_a : (1 - (l : ℝ)) * (dInit : ℝ) ≤ aR := by
            dsimp [aR]; nlinarith only [hl_pos, hlu, hu_half, hdI_le_l]
          have h1 : 1 / aR ≤ 1 / ((1 - (l : ℝ)) * (dInit : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one
              (mul_pos (by linarith only [hlu, hu_half]) hdI_pos) hd_le_a
          have h2 : (3 / 8) * ((1 - 2 * aR) / aR) ≤ 1 / aR := by
            have hsub : 1 / aR - (3 / 8) * ((1 - 2 * aR) / aR) = (5 / 8) / aR + 3 / 4 := by
              field_simp [ha_pos.ne']; ring
            have hdiv_pos : 0 < (5 / 8) / aR := div_pos (by norm_num) ha_pos
            linarith only [hsub, hdiv_pos]
          linarith only [h1, h2]
        have hrpow_pos : 0 < (v + s) ^ (3 / 2 : ℝ) :=
          Real.rpow_pos_of_pos (by linarith only [hv_pos, hs_nn]) _
        have hbern_le_rho : (1 - 2 * v) / Real.sqrt v ≤ thirdAbsoluteMoment P := by
          have h1 : ((1 - 2 * v) / Real.sqrt v) * (v + s) ^ (3 / 2 : ℝ) ≤
              thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) := by
            have hl_s : 0 ≤ (6 * (l : ℝ) - 3 * (l : ℝ) ^ 2 - (dInit : ℝ) - 3 / 2) * s :=
              mul_nonneg hlin_nn hs_nn
            have hq_s : 0 ≤ (1 / ((1 - (l : ℝ)) * (dInit : ℝ)) - (3 / 8) * ((1 - 2 * aR) / aR)) * s ^ 2 :=
              mul_nonneg hquad_nn (sq_nonneg s)
            linarith only [hmaster, hl_s, hq_s]
          exact le_of_mul_le_mul_right h1 hrpow_pos
        have hrBern_le : (rBern : ℝ) ≤ (1 - 2 * v) / Real.sqrt v := by
          have hb_pos : 0 < (u : ℝ) * (1 - (u : ℝ)) := lt_of_lt_of_le hv_pos hv_le_b
          have h1 : (rBern : ℝ) ^ 2 ≤ (1 - 2 * ((u : ℝ) * (1 - (u : ℝ)))) ^ 2 / ((u : ℝ) * (1 - (u : ℝ))) :=
            (le_div_iff₀ hb_pos).mpr hrBern_sq
          have h2 := h1.trans (bernoulli_rho_sq_anti hv_pos hv_le_b hb_qtr)
          rw [show (1 - 2 * v) ^ 2 / v = ((1 - 2 * v) / Real.sqrt v) ^ 2 by
            rw [div_pow, Real.sq_sqrt hv_pos.le]] at h2
          have h1m2v_nn : 0 ≤ (1 - 2 * v) / Real.sqrt v :=
            div_nonneg (by linarith only [hv_le_b, hb_qtr]) (Real.sqrt_nonneg v)
          nlinarith only [h2, hrBern_nn, h1m2v_nn]
        have hrN_le : rhoLoNew.toReal ≤ (rBern : ℝ) := by
          rw [← uratToRat_cast]; exact_mod_cast hrN_le_q
        exact (hrN_le.trans hrBern_le).trans hbern_le_rho
    -- 2. Prove `s ≤ sFin` and `theta_opt` on `thNewOpt`:
    cases hfold_s : foldScalarSContractionSteps spec l (u * (1 - u)) rBern
        (FiniteAcq.uratToRat spec.lamMax / (spec.n : ℚ)) steps with
    | none => rw [hfold_s] at hsteps_b; simp at hsteps_b
    | some sFin =>
      rw [hfold_s] at hsteps_b; dsimp only at hsteps_b
      have hs_init : Mixture.signNoiseBudget P ≤
          ((FiniteAcq.uratToRat spec.lamMax / (spec.n : ℚ) : ℚ) : ℝ) := by
        push_cast; rw [uratToRat_cast]
        have hmc := mul_comm (spec.n : ℝ) (Mixture.signNoiseBudget P)
        exact (le_div_iff₀ hn_pos).mpr (by linarith only [hyp.lam_max, hmc])
      have hs_fin := foldScalarSContractionSteps_sound hyp hgL hgR hB0 hB1
        hl_pos hlu hu_half hw_mem hrBern_nn hrBern_sq hlamM_pos _ steps hs_init hfold_s
      have hth_new : ∀ (opt : Option URat), opt = thNewOpt →
          (match opt with | none => True | some th => totalCondVariance P ≤ th.toReal) := by
        rintro (_ | thU) hopt_eq
        · trivial
        · rw [← hopt_eq] at hsteps_b
          dsimp only at hsteps_b
          rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at hsteps_b
          rcases hsteps_b with hsame | ⟨hth_pos_b, hth_lt1, hth_ineq_q⟩
          · have hprev := hyp.theta_opt
            rwa [← hsame] at hprev
          · set p := (P (Ioi (0 : ℝ)) : ℝ)
            set v := p * (1 - p)
            set s := Mixture.signNoiseBudget P
            set aR := (l : ℝ) * (1 - (l : ℝ))
            have hv_eq_w : v = min p (1 - p) * (1 - min p (1 - p)) := by
              dsimp [v]; rcases le_total p (1 - p) with h | h
              · rw [min_eq_left h]
              · rw [min_eq_right h]; ring
            have hv_ge_a : aR ≤ v := by
              rw [hv_eq_w]; dsimp [aR]
              have hd : min p (1 - p) * (1 - min p (1 - p)) - (l : ℝ) * (1 - (l : ℝ)) =
                  (min p (1 - p) - (l : ℝ)) * (1 - min p (1 - p) - (l : ℝ)) := by ring
              nlinarith only [hd, hw_mem.1, hw_mem.2, hu_half]
            have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos hl_pos (by linarith only [hlu, hu_half])) hv_ge_a
            have hs_nn : 0 ≤ s := by
              dsimp [s]; unfold Mixture.signNoiseBudget
              exact add_nonneg
                (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
                (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
            have hvs_pos : 0 < v + s := by linarith only [hv_pos, hs_nn]
            have hid := totalCondVariance_mul_bernoulli_eq hyp.std
            change totalCondVariance P * v = (1 - totalCondVariance P) * s at hid
            have hth_v := URat.valid_of_pos hth_pos_b
            have hth_lt_one : thU.toReal < 1 := by
              unfold URat.toReal
              rw [div_lt_one (thU.den_pos_of_valid hth_v)]
              exact_mod_cast hth_lt1
            have hth_pos : 0 < thU.toReal := thU.toReal_pos_of_pos hth_pos_b
            have hineq_r : (sFin : ℝ) * (1 - thU.toReal) ≤ thU.toReal * aR := by
              have hc := (Rat.cast_le (K := ℝ)).2 hth_ineq_q
              push_cast at hc
              rwa [uratToRat_cast] at hc
            have hs_ineq : s * (1 - thU.toReal) ≤ thU.toReal * v := by
              have h1 : s * (1 - thU.toReal) ≤ (sFin : ℝ) * (1 - thU.toReal) :=
                mul_le_mul_of_nonneg_right hs_fin (by linarith only [hth_lt_one])
              have h2 : thU.toReal * aR ≤ thU.toReal * v :=
                mul_le_mul_of_nonneg_left hv_ge_a hth_pos.le
              exact (h1.trans hineq_r).trans h2
            have hprod_nonpos : (totalCondVariance P - thU.toReal) * (v + s) ≤ 0 := by
              linarith only [hid, hs_ineq,
                show (totalCondVariance P - thU.toReal) * (v + s) =
                  (totalCondVariance P * v - (1 - totalCondVariance P) * s) +
                  (s * (1 - thU.toReal) - thU.toReal * v) by ring]
            by_contra! hgt
            have hpos : 0 < (totalCondVariance P - thU.toReal) * (v + s) :=
              mul_pos (sub_pos.mpr hgt) hvs_pos
            linarith only [hprod_nonpos, hpos]
      exact {
        std := hyp.std
        zero_notMem_supp := hyp.zero_notMem_supp
        supp_gap := hyp.supp_gap
        supp_mem := hyp.supp_mem
        outer_bounds := hyp.outer_bounds
        prob_mem := hyp.prob_mem
        rho_lo := hrho_lo_new
        rho_hi := hyp.rho_hi
        h_bounds := hyp.h_bounds
        defect_le := hyp.defect_le
        quad_bound := hyp.quad_bound
        lam_max := hyp.lam_max
        inward_budget := hyp.inward_budget
        inward_affine := hyp.inward_affine
        theta_opt := hth_new thNewOpt rfl
        beta_opt := hyp.beta_opt
      }

end BerryEsseen

end
