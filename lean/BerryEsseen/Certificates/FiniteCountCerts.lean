module

public import BerryEsseen.Certificates.FiniteCountProbHelpers
public import BerryEsseen.Probability.Finite30To39Entry
public import BerryEsseen.Analysis.ConditionalPricing

/-!
# Soundness of the General-`n` Finite Count-Forest Verifier (`FiniteCountCerts`)

Establishes end-to-end kernel soundness for `checkFiniteCountForest` across arbitrary sample sizes
`n ≥ 2` (in particular `30 ≤ n ≤ 39`):

1. `FiniteCountHyp`: localization, support, central-gap, phase-quadratic, resource-pricing, and
   optional `(θ, β)` moment hypotheses on an actual standardized law `(P, H)` at sample size
   `spec.n`.
2. `stage1ContractDI_sound` & `applyAllocCapDI_sound`: exact conditional-variance / signed-second-
   moment / Bhatia–Davis allocation contractions on `(λ, α)`.
3. `checkFiniteLeafDI_sound`, `checkFiniteTreeAux_sound`, `checkFiniteRootsAux_sound`, and
   `checkFiniteCountForest_sound`: automatic nearest-count `(k, u)` and variance-share `α`
   construction proving
   `√n / ρ(P) * (rawSumCDF P n H - Φ(H / √n)) ≤ spec.scoreCap.toReal`,
   together with `checkFiniteCountForest_lt_esseenConstant` (`< esseenConstant`) and formal
   corrupted/incomplete-cover negative controls (`checkFiniteCountForest_rejects_corrupted`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

/-! ## 1. General-`n` Count Localization Hypothesis & `FiniteCountSpec.valid` Properties -/

/-- Acquired localization and resource-pricing hypotheses on `(P, H)` for `spec : FiniteCountSpec`.
Retains closed-CDF events, arbitrary threshold atoms, both signs of `H`, and shared closed cell
endpoints. -/
structure FiniteCountHyp (spec : FiniteCountSpec) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  std : StandardizedLaw P
  zero_notMem_supp : (0 : ℝ) ∉ (P : Measure ℝ).support
  supp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-spec.gapA.toReal) spec.gapB.toReal
  supp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.rNeg.toReal) spec.rPos.toReal
  outer_bounds :
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -spec.outer0.toReal ≤ u) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ spec.outer1.toReal)
  prob_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal
  rho_lo : spec.rhoLo.toReal ≤ thirdAbsoluteMoment P
  rho_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal
  h_bounds : -spec.hMinus.toReal ≤ H ∧ H ≤ spec.hPlus.toReal
  defect_le : supportGapDefect P ≤ spec.dCap.toReal
  quad_bound : spec.quads ≠ [] →
    ∃ q ∈ spec.quads,
      (997 / 15000 : ℝ) * (spec.n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H
  lam_max : (spec.n : ℝ) * Mixture.signNoiseBudget P ≤ spec.lamMax.toReal
  inward_budget : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    spec.bCharge.toReal +
      spec.gCharge.toReal * (negNormInward P (-g.left) + posNormInward P g.right) +
      spec.hCharge.toReal * ((spec.n : ℝ) * Mixture.signNoiseBudget P) ≤ supportGapDefect P
  inward_affine : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    negNormInward P (-g.left) + posNormInward P g.right ≤
      spec.d0.toReal *
        (1 - ((spec.n : ℝ) * Mixture.signNoiseBudget P) / spec.lamMax.toReal)
  theta_opt : match spec.thetaHiOpt with
    | none => True
    | some th => totalCondVariance P ≤ th.toReal
  beta_opt : match spec.betaOpt with
    | none => True
    | some (bl, bh) => signedSecondMoment P ∈ Icc bl.toReal bh.toReal

private theorem ptF_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem nat_mul_defF (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_defF (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_defF (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_div_defF (a b : Nat) : Nat.div a b = a / b := rfl

private theorem nonnegDI_invPosF (a : DInterval) : NonnegDI (DInterval.invPos a) := by
  unfold DInterval.invPos; exact ⟨rfl, rfl⟩

private theorem dinterval_add_hi_toRealF (a b : DInterval) :
    (DInterval.add a b).hi.toReal = a.hi.toReal + b.hi.toReal := by
  simp [DInterval.add, SInt.toReal_add]

private theorem cube_monoF {x y : ℝ} (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have hid : y ^ 3 - x ^ 3 = (y - x) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) := by ring
  have hnn : 0 ≤ (y - x) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  linarith only [hid, hnn]

private theorem qtrDI_exactF :
    (DInterval.ofURat ⟨1, 4⟩).lo.toReal = 1 / 4 ∧
    (DInterval.ofURat ⟨1, 4⟩).hi.toReal = 1 / 4 := by
  unfold DInterval.ofURat SInt.toReal SInt.toInt prawitzGridScale
  simp only [nat_mul_defF, nat_add_defF, nat_sub_defF, nat_div_defF]
  norm_num

private theorem sint_min_neg_falseF {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.min a b).neg = false := by
  unfold SInt.min; split_ifs <;> assumption

private theorem sint_max_neg_falseF {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.max a b).neg = false := by
  unfold SInt.max; split_ifs <;> assumption

private theorem urat_leVal_iff_toReal_leF {a b : URat} (ha : a.valid = true) (hb : b.valid = true) :
    URat.leVal a b = true ↔ a.toReal ≤ b.toReal := by
  constructor
  · exact URat.toReal_le_of_leVal ha hb
  · intro hle
    have ha_d : (0 : ℝ) < (a.den : ℝ) := a.den_pos_of_valid ha
    have hb_d : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hb
    have hmul_r : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
      (div_le_div_iff₀ ha_d hb_d).mp hle
    have hmul_n : a.num * b.den ≤ b.num * a.den := by exact_mod_cast hmul_r
    unfold URat.leVal
    simp only [nat_mul_defF]
    exact Nat.ble_eq_true_of_le hmul_n

private theorem finite_variance_bounds_sound {pL pU : URat}
    (hpLv : pL.valid = true) (hpUv : pU.valid = true)
    (hpLU : pL.toReal ≤ pU.toReal) (hpU99 : pU.toReal ≤ 99 / 100) :
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat pL
    let puI := DInterval.ofURat pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let vL : ℝ := min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
    let vU : ℝ :=
      if pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal then 1 / 4
      else max (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
    NonnegDI vlI ∧ NonnegDI vhI ∧
    vlI.mem vL ∧ vhI.mem vU ∧
    vhI.hi.toReal ≤ 1 / 4 ∧
    (∀ x ∈ Icc pL.toReal pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU) := by
  dsimp only
  set one := DInterval.ofNat 1
  set qtr := DInterval.ofURat ⟨1, 4⟩
  set plI := DInterval.ofURat pL
  set puI := DInterval.ofURat pU
  set vLeft := DInterval.mul plI (DInterval.sub one plI)
  set vRight := DInterval.mul puI (DInterval.sub one puI)
  set vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
  set vL : ℝ := min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
  have hvL_m : vLeft.mem (pL.toReal * (1 - pL.toReal)) :=
    DInterval.mem_mul (DInterval.mem_ofURat hpLv)
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hpLv))
  have hvR_m : vRight.mem (pU.toReal * (1 - pU.toReal)) :=
    DInterval.mem_mul (DInterval.mem_ofURat hpUv)
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hpUv))
  have hvL_nn : NonnegDI vLeft := nonnegDI_mul (nonnegDI_ofURat pL)
    (nonnegDI_one_sub_ofURat_99_100 hpLv (hpLU.trans hpU99))
  have hvR_nn : NonnegDI vRight := nonnegDI_mul (nonnegDI_ofURat pU)
    (nonnegDI_one_sub_ofURat_99_100 hpUv hpU99)
  have hqtr_nn : NonnegDI qtr := nonnegDI_ofURat ⟨1, 4⟩
  have hvl_nn : NonnegDI vlI :=
    ⟨sint_min_neg_falseF hvL_nn.1 hvR_nn.1, sint_min_neg_falseF hvL_nn.2 hvR_nn.2⟩
  have hvlI_m : vlI.mem vL := by
    refine ⟨?_, ?_⟩
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.1 hvR_m.1
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.2 hvR_m.2
  have hhalf_eq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by unfold URat.toReal; norm_num
  have hstrad_iff :
      (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true ↔
        (pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal) := by
    rw [Bool.and_eq_true, urat_leVal_iff_toReal_leF hpLv rfl, urat_leVal_iff_toReal_leF rfl hpUv,
        hhalf_eq]
  have hpq_quarter : ∀ t : ℝ, t * (1 - t) ≤ 1 / 4 := fun t => by
    nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨hvl_nn, ?_, hvlI_m, ?_, ?_, ?_⟩
  · split_ifs
    · exact hqtr_nn
    · exact ⟨sint_min_neg_falseF hqtr_nn.2 (sint_max_neg_falseF hvL_nn.1 hvR_nn.1),
             sint_min_neg_falseF hqtr_nn.2 (sint_max_neg_falseF hvL_nn.2 hvR_nn.2)⟩
  · by_cases hst : pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal
    · have hb : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true := hstrad_iff.mpr hst
      simp only [hb, hst, and_self, ↓reduceIte]
      exact ⟨qtrDI_exactF.1.le, qtrDI_exactF.2.ge⟩
    · have hb : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = false := by
        cases h : URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU
        · rfl
        · exact False.elim (hst (hstrad_iff.mp h))
      simp only [hb, Bool.false_eq_true, hst, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · change (SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo)).toReal ≤ _
        rw [SInt.toReal_min, SInt.toReal_max]
        exact (min_le_right _ _).trans (max_le_max hvL_m.1 hvR_m.1)
      · change _ ≤ (SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)).toReal
        rw [SInt.toReal_min, SInt.toReal_max, qtrDI_exactF.2]
        exact le_min (max_le (hpq_quarter _) (hpq_quarter _)) (max_le_max hvL_m.2 hvR_m.2)
  · split_ifs
    · exact qtrDI_exactF.2.le
    · change (SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)).toReal ≤ 1 / 4
      rw [SInt.toReal_min, qtrDI_exactF.2]
      exact min_le_left _ _
  · intro x hx
    refine ⟨?_, ?_⟩
    · rcases le_total x (1 / 2) with hx_lo | hx_hi
      · exact (min_le_left _ _).trans (pq_mono_below_half hx.1 hx_lo)
      · have h1 : pU.toReal * (1 - pU.toReal) ≤ x * (1 - x) := by
          have hd : x * (1 - x) - pU.toReal * (1 - pU.toReal) =
              (pU.toReal - x) * (x + pU.toReal - 1) := by ring
          nlinarith [hx.2, hx_hi]
        exact (min_le_right _ _).trans h1
    · split_ifs with hst
      · exact hpq_quarter x
      · rcases lt_or_ge pU.toReal (1 / 2) with hpU_lt | hpU_ge
        · exact (pq_mono_below_half hx.2 hpU_lt.le).trans (le_max_right _ _)
        · have hpL_gt : 1 / 2 < pL.toReal := by
            by_contra hle; exact hst ⟨not_lt.mp hle, hpU_ge⟩
          have h1 : x * (1 - x) ≤ pL.toReal * (1 - pL.toReal) := by
            have hd : pL.toReal * (1 - pL.toReal) - x * (1 - x) =
                (x - pL.toReal) * (x + pL.toReal - 1) := by ring
            nlinarith [hx.1, hpL_gt]
          exact h1.trans (le_max_left _ _)

private theorem clampEndpointsDI_mem {lI0 hI0 : DInterval} {loS hiS : SInt} {l0 h0 x : ℝ}
    (hlI0 : lI0.mem l0) (hhI0 : hI0.mem h0)
    (hx0 : x ∈ Icc l0 h0) (hxS : x ∈ Icc loS.toReal hiS.toReal) :
    (⟨loS, SInt.max loS (SInt.min hiS lI0.hi)⟩ : DInterval).mem (max l0 loS.toReal) ∧
    (⟨SInt.min hiS (SInt.max loS hI0.lo), hiS⟩ : DInterval).mem (min h0 hiS.toReal) ∧
    x ∈ Icc (max l0 loS.toReal) (min h0 hiS.toReal) := by
  refine ⟨⟨le_max_right _ _, ?_⟩, ⟨?_, min_le_right _ _⟩, ⟨max_le hx0.1 hxS.1, le_min hx0.2 hxS.2⟩⟩
  · change max l0 loS.toReal ≤ (SInt.max loS (SInt.min hiS lI0.hi)).toReal
    rw [SInt.toReal_max, SInt.toReal_min]
    exact max_le ((le_min (hx0.1.trans hxS.2) hlI0.2).trans (le_max_right _ _)) (le_max_left _ _)
  · change (SInt.min hiS (SInt.max loS hI0.lo)).toReal ≤ min h0 hiS.toReal
    rw [SInt.toReal_min, SInt.toReal_max]
    exact le_min ((min_le_right _ _).trans (max_le (hxS.1.trans hx0.2) hhI0.1)) (min_le_left _ _)

theorem finite_spec_valid_props {spec : FiniteCountSpec} (hv : spec.valid = true) :
    2 ≤ spec.n ∧
    spec.scoreCap.pos = true ∧ spec.scoreCap.valid = true ∧
    spec.pL.pos = true ∧ spec.pL.valid = true ∧ spec.pU.valid = true ∧
    spec.pL.den = spec.pU.den ∧
    spec.pL.toReal ≤ spec.pU.toReal ∧ spec.pU.toReal ≤ 99 / 100 ∧
    spec.lamMax.pos = true ∧ spec.lamMax.valid = true ∧
    spec.d0.pos = true ∧ spec.d0.valid = true ∧ spec.d0.toReal < 1 / 2 ∧
    spec.rhoLo.pos = true ∧ spec.rhoLo.valid = true ∧ 1 ≤ spec.rhoLo.toReal ∧
    spec.rhoHi.pos = true ∧ spec.rhoHi.valid = true ∧ spec.rhoLo.toReal ≤ spec.rhoHi.toReal ∧
    spec.rNeg.pos = true ∧ spec.rNeg.valid = true ∧
    spec.rPos.pos = true ∧ spec.rPos.valid = true ∧
    spec.outer0.pos = true ∧ spec.outer0.valid = true ∧
    spec.outer1.pos = true ∧ spec.outer1.valid = true ∧
    spec.hMinus.valid = true ∧ spec.hPlus.valid = true ∧
    spec.dCap.valid = true ∧
    spec.bCharge.valid = true ∧
    spec.gCharge.pos = true ∧ spec.gCharge.valid = true ∧
    spec.hCharge.valid = true ∧
    spec.gapA.valid = true ∧ spec.gapB.valid = true ∧
    spec.lamMax.toReal < 3 * (spec.n : ℝ) / 4 ∧
    spec.hMinus.toReal ≤ (spec.n : ℝ) * spec.pL.toReal ∧
    (spec.n : ℝ) * spec.pU.toReal + spec.hPlus.toReal ≤ (spec.n : ℝ) ∧
    spec.rootBoxShift.commonValid := by
  unfold FiniteCountSpec.valid at hv
  simp only [Bool.and_eq_true, and_assoc] at hv
  rcases hv with ⟨hn2_b, hcap_p, hpL_p, hpU_v, hp_den_b, hp_le_b, hp_99_b,
    hlam_p, hd0_p, hd0_lt_b, hrl_p, hrl_1_b, hrh_p, hrlh_b,
    hrn_p, hrp_p, ho0_p, ho1_p, hhm_v, hhp_v, hdCap_v,
    hbCh_v, hgCh_p, hhCh_v, hga_v, hgb_v, _hquads_v, _hth_v, _hb_v,
    hcov_lam_b, hcov_hm_b, hcov_hp_b⟩
  have hn2 : 2 ≤ spec.n := Nat.le_of_ble_eq_true hn2_b
  have hpL_v := URat.valid_of_pos hpL_p
  have hlam_v := URat.valid_of_pos hlam_p
  have hd0_v := URat.valid_of_pos hd0_p
  have hrl_v := URat.valid_of_pos hrl_p
  have hrh_v := URat.valid_of_pos hrh_p
  have hp_den : spec.pL.den = spec.pU.den := Nat.eq_of_beq_eq_true hp_den_b
  have hcov1 : spec.lamMax.toReal < 3 * (spec.n : ℝ) / 4 := by
    have hlt := URat.toReal_lt_of_ltVal hlam_v rfl hcov_lam_b
    refine hlt.trans_eq ?_
    unfold URat.toReal
    simp only [nat_mul_defF]
    push_cast
    ring
  have hcov2 : spec.hMinus.toReal ≤ (spec.n : ℝ) * spec.pL.toReal := by
    have hle := URat.toReal_le_of_leVal (b := ⟨Nat.mul spec.n spec.pL.num, spec.pL.den⟩)
      hhm_v hpL_v hcov_hm_b
    have heq : (⟨Nat.mul spec.n spec.pL.num, spec.pL.den⟩ : URat).toReal =
        (spec.n : ℝ) * spec.pL.toReal := by
      unfold URat.toReal; simp only [nat_mul_defF]; push_cast; ring
    rwa [heq] at hle
  have hcov3 : (spec.n : ℝ) * spec.pU.toReal + spec.hPlus.toReal ≤ (spec.n : ℝ) := by
    have hpU_d1 : 1 ≤ spec.pU.den := Nat.le_of_ble_eq_true hpU_v
    have hhp_d1 : 1 ≤ spec.hPlus.den := Nat.le_of_ble_eq_true hhp_v
    have hlhs_v : (⟨Nat.add (Nat.mul (Nat.mul spec.n spec.pU.num) spec.hPlus.den)
                            (Nat.mul spec.hPlus.num spec.pU.den),
                    Nat.mul spec.pU.den spec.hPlus.den⟩ : URat).valid = true := by
      unfold URat.valid; simp only [nat_mul_defF]
      exact Nat.ble_eq_true_of_le (Nat.mul_le_mul hpU_d1 hhp_d1)
    have hle := URat.toReal_le_of_leVal hlhs_v rfl hcov_hp_b
    have hpU_dpos : (0 : ℝ) < (spec.pU.den : ℝ) := spec.pU.den_pos_of_valid hpU_v
    have hhp_dpos : (0 : ℝ) < (spec.hPlus.den : ℝ) := spec.hPlus.den_pos_of_valid hhp_v
    have heq : (⟨Nat.add (Nat.mul (Nat.mul spec.n spec.pU.num) spec.hPlus.den)
                         (Nat.mul spec.hPlus.num spec.pU.den),
                 Nat.mul spec.pU.den spec.hPlus.den⟩ : URat).toReal =
        (spec.n : ℝ) * spec.pU.toReal + spec.hPlus.toReal := by
      unfold URat.toReal
      simp only [nat_add_defF, nat_mul_defF]
      push_cast
      field_simp [hpU_dpos.ne', hhp_dpos.ne']
    have hrhs : (⟨spec.n, 1⟩ : URat).toReal = (spec.n : ℝ) := by
      unfold URat.toReal; simp
    rwa [heq, hrhs] at hle
  refine ⟨hn2, hcap_p, URat.valid_of_pos hcap_p, hpL_p, hpL_v, hpU_v, hp_den,
    URat.toReal_le_of_leVal hpL_v hpU_v hp_le_b,
    (URat.toReal_le_of_leVal hpU_v rfl hp_99_b).trans_eq (by unfold URat.toReal; norm_num),
    hlam_p, hlam_v, hd0_p, hd0_v,
    (URat.toReal_lt_of_ltVal hd0_v rfl hd0_lt_b).trans_eq (by unfold URat.toReal; norm_num),
    hrl_p, hrl_v,
    (by unfold URat.toReal; norm_num : (1 : ℝ) = (⟨1, 1⟩ : URat).toReal).trans_le
      (URat.toReal_le_of_leVal rfl hrl_v hrl_1_b),
    hrh_p, hrh_v, URat.toReal_le_of_leVal hrl_v hrh_v hrlh_b,
    hrn_p, URat.valid_of_pos hrn_p, hrp_p, URat.valid_of_pos hrp_p,
    ho0_p, URat.valid_of_pos ho0_p, ho1_p, URat.valid_of_pos ho1_p,
    hhm_v, hhp_v, hdCap_v, hbCh_v, hgCh_p, URat.valid_of_pos hgCh_p, hhCh_v,
    hga_v, hgb_v, hcov1, hcov2, hcov3, ?_⟩
  unfold FiniteCountSpec.rootBoxShift Box5Shift.commonValid
  exact ⟨hpL_v, hpU_v, hp_den, hlam_v, hlam_v, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd0_v, hd0_v, rfl⟩

/-! ## 2. Canonical Central Gap & Conditional-Variance / Signed-Moment Algebra -/

/-- Canonical central-gap and sharp/halfplane defect properties under `FiniteCountHyp`,
valid uniformly for any nonnegative `spec.gapA, spec.gapB` (including `0`). -/
theorem finite_canonical_inward_props {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H) :
    ∃ (g : BoundedSupportGap P),
      g.left < 0 ∧ 0 < g.right ∧
      canonicalNegInward P = negNormInward P (-g.left) ∧
      0 ≤ canonicalNegInward P ∧
      0 ≤ posNormInward P g.right ∧
      canonicalNegInward P ≤ (P (Ioi (0 : ℝ)) : ℝ) - spec.gapA.toReal * signScaleH P ∧
      posNormInward P g.right ≤ (1 - (P (Ioi (0 : ℝ)) : ℝ)) - spec.gapB.toReal * signScaleH P ∧
      (∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ canonicalNegInward P) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ u) ∧
      (∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
        let p := (P (Ioi (0 : ℝ)) : ℝ)
        let q := 1 - p
        let v := p * q
        let s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
        let s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
        let a0 := canonicalNegInward P
        let a1 := posNormInward P g.right
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            q * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
            p * ((3 * q * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
          supportGapDefect P * (signScaleH P) ^ 3) ∧
      (∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
        let p := (P (Ioi (0 : ℝ)) : ℝ)
        let q := 1 - p
        let v := p * q
        let s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
        let s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
        let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
        let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
        let a0 := canonicalNegInward P
        let a1 := posNormInward P g.right
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            q * s0 * (3 * p * (σ + 3) - 6 * a0) +
            p * s1 * (3 * q * (σ + 1) - 6 * a1) -
            (σ + 1) * q * m0 + (σ - 1) * p * m1 ≤
          supportGapDefect P * (signScaleH P) ^ 3) := by
  have hP := hyp.std
  obtain ⟨g, hg, huniq⟩ := hP.existsUnique_boundedSupportGap_at_zero hyp.zero_notMem_supp
  have hex : ∃ g' : BoundedSupportGap P, g'.left < 0 ∧ 0 < g'.right := ⟨g, hg⟩
  have hcanon : canonicalNegInward P = negNormInward P (-g.left) := by
    unfold canonicalNegInward
    split
    · next hex' =>
      exact congrArg (fun g' => negNormInward P (-g'.left)) (huniq _ (Classical.choose_spec hex'))
    · next hne => exact False.elim (hne hex)
  obtain ⟨_, _, ha0_nn, ha1_nn, _, hB0, hB1, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hg.1 hg.2
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set h := signScaleH P
  have hh_pos : 0 < h := signScaleH_pos hP
  have hd_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have ha0_eq : negNormInward P (-g.left) = p - (-g.left) * h := by
    dsimp [h, p]
    unfold negNormInward negCentralInward negSignMeanMag signScaleH
    field_simp [hd_pos.ne']
  have ha1_eq : posNormInward P g.right = (1 - p) - g.right * h := by
    dsimp [h, p]
    unfold posNormInward posCentralInward posSignMeanMag signScaleH
    field_simp [hd_pos.ne']
  have hgL_le : g.left ≤ -spec.gapA.toReal := by
    by_contra hlt
    exact hyp.supp_gap g.left g.left_mem
      ⟨not_le.mp hlt, lt_of_lt_of_le hg.1 spec.gapB.toReal_nonneg⟩
  have hgR_ge : spec.gapB.toReal ≤ g.right := by
    by_contra hgt
    exact hyp.supp_gap g.right g.right_mem
      ⟨lt_of_le_of_lt (neg_nonpos.mpr spec.gapA.toReal_nonneg) hg.2, not_le.mp hgt⟩
  have ha0_le_p : negNormInward P (-g.left) ≤ p := by rw [ha0_eq]; nlinarith [hg.1, hh_pos]
  have ha1_le_q : posNormInward P g.right ≤ 1 - p := by rw [ha1_eq]; nlinarith [hg.2, hh_pos]
  have hA_rec : (p - negNormInward P (-g.left)) / h = -g.left := by
    rw [ha0_eq]; field_simp [hh_pos.ne']; ring
  have hB_rec : (1 - p - posNormInward P g.right) / h = g.right := by
    rw [ha1_eq]; field_simp [hh_pos.ne']; ring
  set J_o := supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2
  have hJo_raw := ((boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hg.1 hg.2).2
  change J_o ≤ (centralTPos P g.right - 2 * g.right * centralRPos P g.right) +
    (centralTNeg P (-g.left) - 2 * (-g.left) * centralRNeg P (-g.left)) at hJo_raw
  have hJo_for_hp :
      J_o ≤ (centralTPos P ((1 - p - posNormInward P g.right) / h) -
              2 * ((1 - p - posNormInward P g.right) / h) *
                centralRPos P ((1 - p - posNormInward P g.right) / h)) +
            (centralTNeg P ((p - negNormInward P (-g.left)) / h) -
              2 * ((p - negNormInward P (-g.left)) / h) *
                centralRNeg P ((p - negNormInward P (-g.left)) / h)) := by
    rwa [hA_rec, hB_rec]
  have hD_id :
      (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
        3 * (halfAbsMean P * ((p - negNormInward P (-g.left)) / h +
          (1 - p - posNormInward P g.right) / h) ^ 2 + J_o) =
        supportGapDefect P := by
    rw [hA_rec, hB_rec]; dsimp [J_o]; unfold supportGapDefect GapFamily.defect supportGapJ; ring
  refine ⟨g, hg.1, hg.2, hcanon, ?_, ha1_nn, ?_, ?_, ?_, hB1, ?_, ?_⟩
  · rwa [hcanon]
  · rw [hcanon, ha0_eq]
    have : spec.gapA.toReal * h ≤ (-g.left) * h :=
      mul_le_mul_of_nonneg_right (by linarith only [hgL_le]) hh_pos.le
    linarith only [this]
  · rw [ha1_eq]
    have : spec.gapB.toReal * h ≤ g.right * h :=
      mul_le_mul_of_nonneg_right hgR_ge hh_pos.le
    linarith only [this]
  · rwa [hcanon]
  · intro σ hσ1 hσ
    dsimp only; rw [hcanon]
    have hsh := physical_defect_sharp_scalar hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ1 hσ
    dsimp only at hsh; rwa [hD_id] at hsh
  · intro σ hσ
    dsimp only; rw [hcanon]
    have hhp := physical_defect_halfplane hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ
    dsimp only at hhp; rwa [hD_id] at hhp

/-- Exact bridge `posCondVariance P = signGap(P)^2 * (p * ∫ u^2 ∂positiveSignNoise P)`. -/
theorem posCondVariance_eq_signGap_sq_mul {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    posCondVariance P =
      (Mixture.signGap P) ^ 2 *
        ((P (Ioi (0 : ℝ)) : ℝ) * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
  set a := Mixture.signCenter P + Mixture.signGap P
  set d := Mixture.signGap P
  have hd : d ≠ 0 := (Mixture.signGap_pos hP).ne'
  have hpos_eq : posCondVariance P =
      (P (Ioi (0 : ℝ)) : ℝ) *
        ∫ x : ℝ, (x - a) ^ 2 ∂(Mixture.partitionComponent P (Ioi (0 : ℝ)) : Measure ℝ) := by
    unfold posCondVariance
    have hcongr : Set.EqOn (fun x : ℝ => (signResidual P x) ^ 2)
        (fun x : ℝ => (x - a) ^ 2) (Ioi (0 : ℝ)) := by
      intro x hx; simp [signResidual, signMean, Set.mem_Ioi.mp hx, a]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        ← Mixture.mass_smul_partitionComponent P (Ioi (0 : ℝ)),
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hnoise_eq : d ^ 2 * (∫ u : ℝ, u ^ 2 ∂Mixture.positiveSignNoise P) =
      ∫ x : ℝ, (x - a) ^ 2 ∂(Mixture.partitionComponent P (Ioi (0 : ℝ)) : Measure ℝ) := by
    unfold Mixture.positiveSignNoise Mixture.partitionNoise
    rw [integral_map (f := fun u : ℝ => u ^ 2) (by fun_prop) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [a, d]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
  rw [hpos_eq, ← hnoise_eq]
  ring

/-- Exact cross-product identity `θ * (p (1 - p)) = (1 - θ) * signNoiseBudget(P)`. -/
theorem totalCondVariance_mul_bernoulli_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    totalCondVariance P * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) =
      (1 - totalCondVariance P) * Mixture.signNoiseBudget P := by
  calc totalCondVariance P * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
      = (Mixture.signGap P ^ 2 * (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) *
          Mixture.signNoiseBudget P := by
        rw [hP.totalCondVariance_eq_signGap_sq_mul_budget]; ring
    _ = (1 - totalCondVariance P) * Mixture.signNoiseBudget P := by
        rw [← hP.one_sub_totalCondVariance_eq]

/-- Exact polynomial identity `(v + s) * β = v * (1 - 2 p) + (2 α - 1) * s` connecting
`signedSecondMoment P`, `signNoiseBudget P`, and positive-variance share `α`. -/
theorem signedSecondMoment_mul_var_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {α : ℝ}
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let v := p * (1 - p)
    let s := Mixture.signNoiseBudget P
    (v + s) * signedSecondMoment P = v * (1 - 2 * p) + (2 * α - 1) * s := by
  dsimp only
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  set d := Mixture.signGap P
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hd2_unit : d ^ 2 * (v + s) = 1 := by
    have hv_id := Mixture.signGap_sq_mul_variance hP
    rwa [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]] at hv_id
  have hpos_v : posCondVariance P = d ^ 2 * (α * s) := by
    rw [posCondVariance_eq_signGap_sq_mul hP, hα1]
  have htot_v : totalCondVariance P = d ^ 2 * s := hP.totalCondVariance_eq_signGap_sq_mul_budget
  have hneg_v : negCondVariance P = d ^ 2 * s - d ^ 2 * (α * s) := by
    linarith only [hP.posCondVariance_add_negCondVariance, htot_v, hpos_v]
  have h1sub : 1 - totalCondVariance P = d ^ 2 * v := by
    have h := hP.one_sub_totalCondVariance_eq
    dsimp [d, v, p]; linarith only [h, show d ^ 2 * p * (1 - p) = d ^ 2 * (p * (1 - p)) by ring]
  have hβ_eq : signedSecondMoment P = d ^ 2 * (v * (1 - 2 * p) + (2 * α - 1) * s) := by
    rw [hP.signedSecondMoment_eq_condVariance, h1sub, hpos_v, hneg_v]
    ring
  calc
    (v + s) * signedSecondMoment P
        = (d ^ 2 * (v + s)) * (v * (1 - 2 * p) + (2 * α - 1) * s) := by rw [hβ_eq]; ring
    _ = v * (1 - 2 * p) + (2 * α - 1) * s := by rw [hd2_unit, one_mul]

/-! ## 3. Stage 1 Contractions (`applyAllocCapDI_sound`, `stage1ContractDI_sound`) -/

section IrreducibleStage1

attribute [local irreducible]
  allocCoefLoDI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

theorem applyAllocCapDI_sound {spec : FiniteCountSpec}
    (hn1 : 1 ≤ spec.n)
    (hlamM_p : spec.lamMax.pos = true) (hd0_p : spec.d0.pos = true)
    (ho0_p : spec.outer0.pos = true) (ho1_p : spec.outer1.pos = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {plI puI alI ahI : DInterval} {loS hiS hiOut : SInt} {isEmp : Bool}
    {pl_r pu_r al_r ah_r α : ℝ}
    (hplI : plI.mem pl_r) (hpuI : puI.mem pu_r)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl_r pu_r)
    (halI : alI.mem al_r) (hahI : ahI.mem ah_r)
    (hα_box : α ∈ Icc al_r ah_r)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hlam_in : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loS.toReal hiS.toReal)
    (halloc : applyAllocCapDI spec plI puI alI ahI loS hiS = some (isEmp, hiOut)) :
    (isEmp = true → False) ∧ (spec.n : ℝ) * Mixture.signNoiseBudget P ≤ hiOut.toReal := by
  unfold applyAllocCapDI at halloc
  cases huse : spec.useAlloc with
  | false =>
    rw [huse] at halloc; simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at halloc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj halloc
    exact ⟨fun hf => Bool.false_ne_true hf, hlam_in.2⟩
  | true =>
    rw [huse] at halloc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at halloc
    set o0Cfg := DInterval.ofURat spec.outer0
    set o1Cfg := DInterval.ofURat spec.outer1
    set d0I := DInterval.ofURat spec.d0
    set lamMaxI := DInterval.ofURat spec.lamMax
    set nD0 := DInterval.mulNat spec.n d0I
    by_cases hg : (lamMaxI.posGuard && nD0.posGuard) = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at halloc
      simp only [Bool.and_eq_true] at hg
      rcases hg with ⟨hlamM_pg, hnD0_pg⟩
      cases hcL : allocCoefLoDI plI puI alI o0Cfg o1Cfg with
      | none => rw [hcL] at halloc; simp at halloc
      | some cL =>
        rw [hcL] at halloc
        cases hcH : allocCoefLoDI plI puI ahI o0Cfg o1Cfg with
        | none => rw [hcH] at halloc; simp at halloc
        | some cH =>
          rw [hcH] at halloc; dsimp only at halloc
          set cMin := SInt.min cL cH
          set allocDen := DInterval.add (DInterval.invPos lamMaxI)
            (DInterval.divPos ⟨cMin, cMin⟩ nD0)
          by_cases had_pg : allocDen.posGuard = true
          · simp only [had_pg, ↓reduceIte, Option.some.injEq] at halloc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj halloc
            have hP := hyp.std
            set p := (P (Ioi (0 : ℝ)) : ℝ)
            set s := Mixture.signNoiseBudget P
            set lam := (spec.n : ℝ) * s
            have hn_pos : (0 : ℝ) < (spec.n : ℝ) :=
              Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
            have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
            have hlam_nn : 0 ≤ lam := mul_nonneg hn_pos.le hs_nn
            have hp_ioo := hP.real_positive_weight_mem_Ioo
            have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
              simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
            rw [← hp_coe] at hp_ioo
            have ho0_pos : 0 < spec.outer0.toReal := URat.toReal_pos_of_pos ho0_p
            have ho1_pos : 0 < spec.outer1.toReal := URat.toReal_pos_of_pos ho1_p
            have hd0_pos : 0 < spec.d0.toReal := URat.toReal_pos_of_pos hd0_p
            have hlamM_pos : 0 < spec.lamMax.toReal := URat.toReal_pos_of_pos hlamM_p
            obtain ⟨g, hgL, hgR, hcanon, ha0_nn, ha1_nn, _, _, hB0_in, hB1_in, _, _⟩ :=
              finite_canonical_inward_props hyp
            have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                -spec.outer0.toReal ≤ x ∧ x ≤ canonicalNegInward P := by
              filter_upwards [hyp.outer_bounds.1, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
            have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                -posNormInward P g.right ≤ x ∧ x ≤ spec.outer1.toReal := by
              filter_upwards [hB1_in, hyp.outer_bounds.2] with x h1 h2; exact ⟨h1, h2⟩
            obtain ⟨hs0_LR, _, _, _, _, _, _, _, _, _⟩ :=
              bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
                ho0_pos.le ha0_nn hbdd0
            obtain ⟨hs1_LR, _, _, _, _, _, _, _, _, _⟩ :=
              bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
                ha1_nn ho1_pos.le hbdd1
            have ha0_ge : ((1 - α) / ((1 - p) * spec.outer0.toReal)) * s ≤ canonicalNegInward P := by
              have hden0_pos : 0 < (1 - p) * spec.outer0.toReal :=
                mul_pos (sub_pos.mpr hp_ioo.2) ho0_pos
              rw [div_mul_eq_mul_div, div_le_iff₀ hden0_pos, ← hα0]
              have hmul := mul_le_mul_of_nonneg_left hs0_LR (sub_pos.mpr hp_ioo.2).le
              linarith only [hmul,
                show (1 - p) * (spec.outer0.toReal * canonicalNegInward P) =
                  canonicalNegInward P * ((1 - p) * spec.outer0.toReal) by ring]
            have ha1_ge : (α / (p * spec.outer1.toReal)) * s ≤ posNormInward P g.right := by
              have hden1_pos : 0 < p * spec.outer1.toReal := mul_pos hp_ioo.1 ho1_pos
              rw [div_mul_eq_mul_div, div_le_iff₀ hden1_pos, ← hα1]
              have hmul := mul_le_mul_of_nonneg_left hs1_LR hp_ioo.1.le
              linarith only [hmul,
                show p * (posNormInward P g.right * spec.outer1.toReal) =
                  posNormInward P g.right * (p * spec.outer1.toReal) by ring]
            have haff_real := hyp.inward_affine g hgL hgR
            rw [← hcanon] at haff_real
            let fCoef : ℝ → ℝ := fun x =>
              (1 - x) / ((1 - p) * spec.outer0.toReal) + x / (p * spec.outer1.toReal)
            have hcL_le : cL.toReal ≤ fCoef al_r :=
              allocCoefLoDI_sound hcL hplI hpuI hp_box halI
                (DInterval.mem_ofURat (URat.valid_of_pos ho0_p))
                (DInterval.mem_ofURat (URat.valid_of_pos ho1_p))
            have hcH_le : cH.toReal ≤ fCoef ah_r :=
              allocCoefLoDI_sound hcH hplI hpuI hp_box hahI
                (DInterval.mem_ofURat (URat.valid_of_pos ho0_p))
                (DInterval.mem_ofURat (URat.valid_of_pos ho1_p))
            have hcMin_le : cMin.toReal ≤ fCoef α := by
              dsimp [cMin]; rw [SInt.toReal_min]
              rcases le_or_gt (1 / (p * spec.outer1.toReal))
                  (1 / ((1 - p) * spec.outer0.toReal)) with hslope | hslope
              · have hmono : fCoef ah_r ≤ fCoef α := by
                  have hdiff : fCoef α - fCoef ah_r =
                      (ah_r - α) * (1 / ((1 - p) * spec.outer0.toReal) -
                        1 / (p * spec.outer1.toReal)) := by dsimp [fCoef]; ring
                  have hnn : 0 ≤ (ah_r - α) * (1 / ((1 - p) * spec.outer0.toReal) -
                      1 / (p * spec.outer1.toReal)) :=
                    mul_nonneg (sub_nonneg.mpr hα_box.2) (by linarith only [hslope])
                  linarith only [hdiff, hnn]
                exact (min_le_right _ _).trans (hcH_le.trans hmono)
              · have hmono : fCoef al_r ≤ fCoef α := by
                  have hdiff : fCoef α - fCoef al_r =
                      (α - al_r) * (1 / (p * spec.outer1.toReal) -
                        1 / ((1 - p) * spec.outer0.toReal)) := by dsimp [fCoef]; ring
                  have hnn : 0 ≤ (α - al_r) * (1 / (p * spec.outer1.toReal) -
                      1 / ((1 - p) * spec.outer0.toReal)) :=
                    mul_nonneg (sub_nonneg.mpr hα_box.1) (by linarith only [hslope])
                  linarith only [hdiff, hnn]
                exact (min_le_left _ _).trans (hcL_le.trans hmono)
            have hcoef_s : cMin.toReal * s ≤ spec.d0.toReal * (1 - lam / spec.lamMax.toReal) := by
              have h1 : cMin.toReal * s ≤ fCoef α * s :=
                mul_le_mul_of_nonneg_right hcMin_le hs_nn
              have h2 : fCoef α * s ≤ canonicalNegInward P + posNormInward P g.right := by
                have hexp : fCoef α * s =
                    ((1 - α) / ((1 - p) * spec.outer0.toReal)) * s +
                      (α / (p * spec.outer1.toReal)) * s := by dsimp [fCoef]; ring
                linarith only [hexp, ha0_ge, ha1_ge]
              exact h1.trans (h2.trans haff_real)
            set D_alloc := 1 / spec.lamMax.toReal + cMin.toReal / ((spec.n : ℝ) * spec.d0.toReal)
            have hD_mul_le : D_alloc * lam ≤ 1 := by
              have hnd0_pos : 0 < (spec.n : ℝ) * spec.d0.toReal := mul_pos hn_pos hd0_pos
              have hdiv : (cMin.toReal * s) / spec.d0.toReal ≤ 1 - lam / spec.lamMax.toReal := by
                rw [div_le_iff₀ hd0_pos]
                linarith only [hcoef_s]
              have hid : D_alloc * lam = lam / spec.lamMax.toReal + (cMin.toReal * s) / spec.d0.toReal := by
                dsimp [D_alloc, lam]
                field_simp [hn_pos.ne', hd0_pos.ne', hlamM_pos.ne']
              linarith only [hid, hdiv]
            have halloc_m : allocDen.mem D_alloc :=
              DInterval.mem_add
                (DInterval.mem_invPos hlamM_pg
                  (DInterval.mem_ofURat (URat.valid_of_pos hlamM_p)))
                (DInterval.mem_divPos hnD0_pg (ptF_mem cMin)
                  (DInterval.mem_mulNat spec.n (DInterval.mem_ofURat (URat.valid_of_pos hd0_p))))
            have hD_pos : 0 < D_alloc := DInterval.pos_of_posGuard had_pg halloc_m
            have hlam_le_inv : lam ≤ (DInterval.invPos allocDen).hi.toReal := by
              have h1 : lam ≤ 1 / D_alloc := by
                rw [le_div_iff₀ hD_pos]; linarith only [hD_mul_le]
              exact h1.trans (DInterval.mem_invPos had_pg halloc_m).2
            have hlam_hiNew : lam ≤ (SInt.min hiS (DInterval.invPos allocDen).hi).toReal := by
              rw [SInt.toReal_min]; exact le_min hlam_in.2 hlam_le_inv
            refine ⟨?_, hlam_hiNew⟩
            intro hlt_b
            have hlt := (SInt.blt_iff_toReal_lt _ loS).mp hlt_b
            linarith only [hlam_in.1, hlam_hiNew, hlt]
          · simp only [had_pg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at halloc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj halloc
            exact ⟨fun hf => Bool.false_ne_true hf, hlam_in.2⟩
    · simp [hg] at halloc

private theorem stage1ContractDI_none_sound {spec : FiniteCountSpec}
    (hth_none : spec.thetaHiOpt = none)
    (hn1 : 1 ≤ spec.n)
    (hlamM_p : spec.lamMax.pos = true) (hd0_p : spec.d0.pos = true)
    (ho0_p : spec.outer0.pos = true) (ho1_p : spec.outer1.pos = true)
    (hb_spec : match spec.betaOpt with
      | none => True
      | some (bl, bh) => bl.valid = true ∧ bh.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {plI puI pI vlI vhI alI0 ahI0 alphaI0 : DInterval} {loS0 hiS1 : SInt}
    {pl_r pu_r al0_r ah0_r α : ℝ}
    (hplI : plI.mem pl_r) (hpuI : puI.mem pu_r)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl_r pu_r)
    (hpI_m : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (halI0 : alI0.mem al0_r) (hahI0 : ahI0.mem ah0_r)
    (hal0_nn : 0 ≤ al0_r) (hah0_le1 : ah0_r ≤ 1)
    (hα_box0 : α ∈ Icc al0_r ah0_r) (halphaI0 : alphaI0.mem α)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hlam1 : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loS0.toReal hiS1.toReal) :
    match stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS1 with
    | .fail => True
    | .emptyTheta => False
    | .emptyBetaVar => False
    | .emptyBetaAlpha => False
    | .emptyAlloc => False
    | .ok loS hiS alI ahI alphaI =>
      (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loS.toReal hiS.toReal ∧
      ∃ al' ah' : ℝ,
        0 ≤ al' ∧ ah' ≤ 1 ∧ α ∈ Icc al' ah' ∧
        alI.mem al' ∧ ahI.mem ah' ∧ alphaI.mem α := by
  have hP := hyp.std
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  set lam := (spec.n : ℝ) * s
  have hn_pos : (0 : ℝ) < (spec.n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hv_pos : 0 < v := mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
  unfold stage1ContractDI
  rw [hth_none]
  dsimp only
  set one := DInterval.ofNat 1
  -- Step 2: optional allocation cap (pass 1):
  cases halloc1 : applyAllocCapDI spec plI puI alI0 ahI0 loS0 hiS1 with
  | none => trivial
  | some p2 =>
    rcases p2 with ⟨empAl1, hiS2⟩
    obtain ⟨hno_empAl1, hlam2_hi⟩ := applyAllocCapDI_sound hn1 hlamM_p hd0_p ho0_p ho1_p
      hyp hplI hpuI hp_box halI0 hahI0 hα_box0 hα0 hα1 hlam1 halloc1
    have hlam2 : lam ∈ Icc loS0.toReal hiS2.toReal := ⟨hlam1.1, hlam2_hi⟩
    cases empAl1 with
    | true => exact hno_empAl1 rfl
    | false =>
      dsimp only
      -- Step 3: optional `betaOpt`:
      cases hbOpt : spec.betaOpt with
      | none =>
        exact ⟨hlam2, al0_r, ah0_r, hal0_nn, hah0_le1, hα_box0, halI0, hahI0, halphaI0⟩
      | some bPair =>
        rcases bPair with ⟨bLo, bHi⟩
        rw [hbOpt] at hb_spec
        have hb_hyp := hyp.beta_opt
        rw [hbOpt] at hb_hyp
        dsimp only
        rcases hb_spec with ⟨hbl_v, hbh_v⟩
        have hblI := DInterval.mem_ofSRat hbl_v
        have hbhI := DInterval.mem_ofSRat hbh_v
        set blI := DInterval.ofSRat bLo
        set bhI := DInterval.ofSRat bHi
        set tmin := DInterval.sub one (DInterval.mulNat 2 ⟨puI.hi, puI.hi⟩)
        set tmax := DInterval.sub one (DInterval.mulNat 2 ⟨plI.lo, plI.lo⟩)
        have htmin_m : tmin.mem (1 - 2 * puI.hi.toReal) := by
          simpa [tmin, one] using DInterval.mem_sub (DInterval.mem_ofNat 1)
            (DInterval.mem_mulNat 2 (ptF_mem puI.hi))
        have htmax_m : tmax.mem (1 - 2 * plI.lo.toReal) := by
          simpa [tmax, one] using DInterval.mem_sub (DInterval.mem_ofNat 1)
            (DInterval.mem_mulNat 2 (ptF_mem plI.lo))
        have hpI_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
          ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
        have hβ_id := signedSecondMoment_mul_var_eq hP hα1
        dsimp only at hβ_id
        -- Sub-step 3a (`bStep1`):
        have hbStep1_sound :
            ∀ {isEmp : Bool} {loS1 : SInt},
              (if SInt.blt bhI.hi tmin.lo then
                 let denB := DInterval.sub (DInterval.add bhI one)
                   (DInterval.mulNat 2 ⟨alI0.lo, alI0.lo⟩)
                 if SInt.ble denB.hi SInt.zero then some (true, loS0)
                 else if denB.posGuard then
                   let numB := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub tmin bhI)
                   let lo1 := SInt.max loS0 (DInterval.mulNat spec.n (DInterval.divPos numB denB)).lo
                   some (SInt.blt hiS2 lo1, lo1)
                 else some (false, loS0)
               else some (false, loS0)) = some (isEmp, loS1) →
              (isEmp = true → False) ∧ lam ∈ Icc loS1.toReal hiS2.toReal := by
          intro isEmp loS1 hb1
          by_cases hlt1 : SInt.blt bhI.hi tmin.lo = true
          · simp only [hlt1, ↓reduceIte] at hb1
            have hbh_lt_tmin : bhI.hi.toReal < tmin.lo.toReal :=
              (SInt.blt_iff_toReal_lt _ _).mp hlt1
            have hgap1_pos : 0 < (1 - 2 * puI.hi.toReal) - bHi.toReal := by
              linarith only [hbhI.2, htmin_m.1, hbh_lt_tmin]
            have hβ_lt_1m2p : 0 < (1 - 2 * p) - signedSecondMoment P := by
              linarith only [hgap1_pos, hpI_box.2, hb_hyp.2]
            have hrhs_pos : 0 < (1 + signedSecondMoment P - 2 * α) * s := by
              have hprod_pos : 0 < v * ((1 - 2 * p) - signedSecondMoment P) :=
                mul_pos hv_pos hβ_lt_1m2p
              linarith only [hprod_pos, hβ_id,
                show (1 + signedSecondMoment P - 2 * α) * s =
                  v * ((1 - 2 * p) - signedSecondMoment P) by linarith only [hβ_id]]
            have h1pβ_pos : 0 < 1 + signedSecondMoment P - 2 * α :=
              pos_of_mul_pos_left hrhs_pos hs_nn
            set D_b1 := (bHi.toReal + 1) - 2 * alI0.lo.toReal
            have hDb1_ge : 1 + signedSecondMoment P - 2 * α ≤ D_b1 := by
              dsimp [D_b1]; linarith only [hb_hyp.2, halI0.1, hα_box0.1]
            set denB := DInterval.sub (DInterval.add bhI one)
              (DInterval.mulNat 2 ⟨alI0.lo, alI0.lo⟩)
            have hdenB_m : denB.mem D_b1 := by
              simpa [denB, D_b1, one] using DInterval.mem_sub
                (DInterval.mem_add hbhI (DInterval.mem_ofNat 1))
                (DInterval.mem_mulNat 2 (ptF_mem alI0.lo))
            by_cases hden_np : SInt.ble denB.hi SInt.zero = true
            · simp only [hden_np, ↓reduceIte, Option.some.injEq] at hb1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
              have hle0 := (SInt.ble_iff_toReal_le denB.hi SInt.zero).mp hden_np
              rw [SInt.toReal_zero] at hle0
              exact False.elim (by linarith only [h1pβ_pos, hDb1_ge, hdenB_m.2, hle0])
            · simp only [hden_np, Bool.false_eq_true, ↓reduceIte] at hb1
              by_cases hdpg : denB.posGuard = true
              · simp only [hdpg, ↓reduceIte, Option.some.injEq] at hb1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
                set N_b1 := vlI.lo.toReal * ((1 - 2 * puI.hi.toReal) - bHi.toReal)
                have hNb1_le : N_b1 ≤ D_b1 * s := by
                  have h1 : N_b1 ≤ v * ((1 - 2 * p) - signedSecondMoment P) :=
                    mul_le_mul hvl (by linarith only [hpI_box.2, hb_hyp.2])
                      hgap1_pos.le hv_pos.le
                  have h2 : (1 + signedSecondMoment P - 2 * α) * s ≤ D_b1 * s :=
                    mul_le_mul_of_nonneg_right hDb1_ge hs_nn
                  linarith only [h1, h2, hβ_id]
                have hDb1_pos : 0 < D_b1 := h1pβ_pos.trans_le hDb1_ge
                have hlam_ge1 : (spec.n : ℝ) * (N_b1 / D_b1) ≤ lam := by
                  have hdiv : N_b1 / D_b1 ≤ s := (div_le_iff₀ hDb1_pos).mpr
                    (by linarith only [hNb1_le, show D_b1 * s = s * D_b1 by ring])
                  exact mul_le_mul_of_nonneg_left hdiv hn_pos.le
                have hnumB_m := DInterval.mem_mul (ptF_mem vlI.lo) (DInterval.mem_sub htmin_m hbhI)
                have hfl_m := DInterval.mem_mulNat spec.n (DInterval.mem_divPos hdpg hnumB_m hdenB_m)
                have hlo1_le :
                    (SInt.max loS0 (DInterval.mulNat spec.n
                      (DInterval.divPos (DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub tmin bhI))
                        denB)).lo).toReal ≤ lam := by
                  rw [SInt.toReal_max]; exact max_le hlam2.1 (hfl_m.1.trans hlam_ge1)
                refine ⟨?_, ⟨hlo1_le, hlam2.2⟩⟩
                intro hlt_b
                have hlt := (SInt.blt_iff_toReal_lt hiS2 _).mp hlt_b
                linarith only [hlo1_le, hlam2.2, hlt]
              · simp only [hdpg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
                exact ⟨fun hf => Bool.false_ne_true hf, hlam2⟩
          · simp only [hlt1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
            exact ⟨fun hf => Bool.false_ne_true hf, hlam2⟩
        set denB1 := DInterval.sub (DInterval.add bhI one)
          (DInterval.mulNat 2 ⟨alI0.lo, alI0.lo⟩)
        set numB1 := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub tmin bhI)
        set lo1S := SInt.max loS0 (DInterval.mulNat spec.n (DInterval.divPos numB1 denB1)).lo
        cases hb1R :
            (if SInt.blt bhI.hi tmin.lo then
               if SInt.ble denB1.hi SInt.zero then some (true, loS0)
               else if denB1.posGuard then some (SInt.blt hiS2 lo1S, lo1S)
               else some (false, loS0)
             else some (false, loS0)) with
        | none => trivial
        | some p3 =>
          rcases p3 with ⟨empB1, loS1⟩
          obtain ⟨hno_empB1, hlam3⟩ := hbStep1_sound hb1R
          cases empB1 with
          | true => exact hno_empB1 rfl
          | false =>
            dsimp only
            -- Sub-step 3b (`bStep2`):
            have hbStep2_sound :
                ∀ {isEmp : Bool} {loS2 : SInt},
                  (if SInt.blt tmax.hi blI.lo then
                     let denB := DInterval.sub
                       (DInterval.sub (DInterval.mulNat 2 ⟨ahI0.hi, ahI0.hi⟩) one) blI
                     if SInt.ble denB.hi SInt.zero then some (true, loS1)
                     else if denB.posGuard then
                       let numB := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub blI tmax)
                       let lo2 := SInt.max loS1
                         (DInterval.mulNat spec.n (DInterval.divPos numB denB)).lo
                       some (SInt.blt hiS2 lo2, lo2)
                     else some (false, loS1)
                   else some (false, loS1)) = some (isEmp, loS2) →
                  (isEmp = true → False) ∧ lam ∈ Icc loS2.toReal hiS2.toReal := by
              intro isEmp loS2 hb2
              by_cases hlt2 : SInt.blt tmax.hi blI.lo = true
              · simp only [hlt2, ↓reduceIte] at hb2
                have htmax_lt_bl : tmax.hi.toReal < blI.lo.toReal :=
                  (SInt.blt_iff_toReal_lt _ _).mp hlt2
                have hgap2_pos : 0 < bLo.toReal - (1 - 2 * plI.lo.toReal) := by
                  linarith only [hblI.1, htmax_m.2, htmax_lt_bl]
                have hβ_gt_1m2p : 0 < signedSecondMoment P - (1 - 2 * p) := by
                  linarith only [hgap2_pos, hpI_box.1, hb_hyp.1]
                have hrhs_pos : 0 < (2 * α - 1 - signedSecondMoment P) * s := by
                  have hprod_pos : 0 < v * (signedSecondMoment P - (1 - 2 * p)) :=
                    mul_pos hv_pos hβ_gt_1m2p
                  linarith only [hprod_pos, hβ_id]
                have h2α_pos : 0 < 2 * α - 1 - signedSecondMoment P :=
                  pos_of_mul_pos_left hrhs_pos hs_nn
                set D_b2 := (2 * ahI0.hi.toReal - 1) - bLo.toReal
                have hDb2_ge : 2 * α - 1 - signedSecondMoment P ≤ D_b2 := by
                  dsimp [D_b2]; linarith only [hb_hyp.1, hahI0.2, hα_box0.2]
                set denB := DInterval.sub
                  (DInterval.sub (DInterval.mulNat 2 ⟨ahI0.hi, ahI0.hi⟩) one) blI
                have hdenB_m : denB.mem D_b2 := by
                  simpa [denB, D_b2, one] using DInterval.mem_sub
                    (DInterval.mem_sub (DInterval.mem_mulNat 2 (ptF_mem ahI0.hi))
                      (DInterval.mem_ofNat 1)) hblI
                by_cases hden_np : SInt.ble denB.hi SInt.zero = true
                · simp only [hden_np, ↓reduceIte, Option.some.injEq] at hb2
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
                  have hle0 := (SInt.ble_iff_toReal_le denB.hi SInt.zero).mp hden_np
                  rw [SInt.toReal_zero] at hle0
                  exact False.elim (by linarith only [h2α_pos, hDb2_ge, hdenB_m.2, hle0])
                · simp only [hden_np, Bool.false_eq_true, ↓reduceIte] at hb2
                  by_cases hdpg : denB.posGuard = true
                  · simp only [hdpg, ↓reduceIte, Option.some.injEq] at hb2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
                    set N_b2 := vlI.lo.toReal * (bLo.toReal - (1 - 2 * plI.lo.toReal))
                    have hNb2_le : N_b2 ≤ D_b2 * s := by
                      have h1 : N_b2 ≤ v * (signedSecondMoment P - (1 - 2 * p)) :=
                        mul_le_mul hvl (by linarith only [hpI_box.1, hb_hyp.1])
                          hgap2_pos.le hv_pos.le
                      have h2 : (2 * α - 1 - signedSecondMoment P) * s ≤ D_b2 * s :=
                        mul_le_mul_of_nonneg_right hDb2_ge hs_nn
                      linarith only [h1, h2, hβ_id]
                    have hDb2_pos : 0 < D_b2 := h2α_pos.trans_le hDb2_ge
                    have hlam_ge2 : (spec.n : ℝ) * (N_b2 / D_b2) ≤ lam := by
                      have hdiv : N_b2 / D_b2 ≤ s := (div_le_iff₀ hDb2_pos).mpr
                        (by linarith only [hNb2_le, show D_b2 * s = s * D_b2 by ring])
                      exact mul_le_mul_of_nonneg_left hdiv hn_pos.le
                    have hnumB_m := DInterval.mem_mul (ptF_mem vlI.lo) (DInterval.mem_sub hblI htmax_m)
                    have hfl_m := DInterval.mem_mulNat spec.n (DInterval.mem_divPos hdpg hnumB_m hdenB_m)
                    have hlo2_le :
                        (SInt.max loS1 (DInterval.mulNat spec.n
                          (DInterval.divPos (DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub blI tmax))
                            denB)).lo).toReal ≤ lam := by
                      rw [SInt.toReal_max]; exact max_le hlam3.1 (hfl_m.1.trans hlam_ge2)
                    refine ⟨?_, ⟨hlo2_le, hlam3.2⟩⟩
                    intro hlt_b
                    have hlt := (SInt.blt_iff_toReal_lt hiS2 _).mp hlt_b
                    linarith only [hlo2_le, hlam3.2, hlt]
                  · simp only [hdpg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb2
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
                    exact ⟨fun hf => Bool.false_ne_true hf, hlam3⟩
              · simp only [hlt2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
                exact ⟨fun hf => Bool.false_ne_true hf, hlam3⟩
            set denB2 := DInterval.sub
              (DInterval.sub (DInterval.mulNat 2 ⟨ahI0.hi, ahI0.hi⟩) one) blI
            set numB2 := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub blI tmax)
            set lo2S := SInt.max loS1
              (DInterval.mulNat spec.n (DInterval.divPos numB2 denB2)).lo
            cases hb2R :
                (if SInt.blt tmax.hi blI.lo then
                   if SInt.ble denB2.hi SInt.zero then some (true, loS1)
                   else if denB2.posGuard then some (SInt.blt hiS2 lo2S, lo2S)
                   else some (false, loS1)
                 else some (false, loS1)) with
            | none => trivial
            | some p4 =>
              rcases p4 with ⟨empB2, loS2⟩
              obtain ⟨hno_empB2, hlam4⟩ := hbStep2_sound hb2R
              cases empB2 with
              | true => exact hno_empB2 rfl
              | false =>
                dsimp only
                -- Sub-step 3c (`poss` for `α` when `loS2 > 0`):
                by_cases hlo_pos_b : SInt.blt SInt.zero loS2 = true
                · simp only [hlo_pos_b, ↓reduceIte]
                  set sCur := DInterval.divNat ⟨loS2, hiS2⟩ spec.n
                  set twoSCur := DInterval.mulNat 2 sCur
                  by_cases h2s_pg : twoSCur.posGuard = true
                  · simp only [h2s_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hlam4I : (⟨loS2, hiS2⟩ : DInterval).mem lam := hlam4
                    have hsCur_m : sCur.mem s := by
                      have hm := DInterval.mem_divNat hlam4I hn1
                      simpa [sCur, lam, mul_div_cancel_left₀ s hn_pos.ne'] using hm
                    have h2s_m : twoSCur.mem (2 * s) := by
                      simpa [twoSCur] using DInterval.mem_mulNat 2 hsCur_m
                    have h2s_pos : 0 < 2 * s := DInterval.pos_of_posGuard h2s_pg h2s_m
                    have hvCur_m : (⟨vlI.lo, vhI.hi⟩ : DInterval).mem v := ⟨hvl, hvh⟩
                    have hbCur_m : (⟨blI.lo, bhI.hi⟩ : DInterval).mem (signedSecondMoment P) :=
                      ⟨hblI.1.trans hb_hyp.1, hb_hyp.2.trans hbhI.2⟩
                    have hα_solve :
                        (signedSecondMoment P * (v + s) - v * (1 - 2 * p) + s) / (2 * s) = α := by
                      rw [div_eq_iff h2s_pos.ne']
                      dsimp [p, v, s]
                      linarith only [hβ_id,
                        show signedSecondMoment P * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) +
                            Mixture.signNoiseBudget P) =
                          ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) +
                            Mixture.signNoiseBudget P) * signedSecondMoment P by ring,
                        show α * (2 * Mixture.signNoiseBudget P) =
                          2 * α * Mixture.signNoiseBudget P by ring]
                    set poss := DInterval.divPos
                      (DInterval.add
                        (DInterval.sub
                          (DInterval.mul ⟨blI.lo, bhI.hi⟩
                            (DInterval.add ⟨vlI.lo, vhI.hi⟩ sCur))
                          (DInterval.mul ⟨vlI.lo, vhI.hi⟩
                            (DInterval.sub one (DInterval.mulNat 2 pI))))
                        sCur)
                      twoSCur
                    have h1m2p_m : (DInterval.sub one (DInterval.mulNat 2 pI)).mem (1 - 2 * p) := by
                      simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 hpI_m)
                    have hposs_m : poss.mem α := by
                      rw [← hα_solve]
                      exact DInterval.mem_divPos h2s_pg
                        (DInterval.mem_add
                          (DInterval.mem_sub
                            (DInterval.mem_mul hbCur_m (DInterval.mem_add hvCur_m hsCur_m))
                            (DInterval.mem_mul hvCur_m h1m2p_m))
                          hsCur_m)
                        h2s_m
                    set alLoNew := SInt.max alI0.lo poss.lo
                    set ahHiNew := SInt.min ahI0.hi poss.hi
                    have hα_new : α ∈ Icc alLoNew.toReal ahHiNew.toReal := by
                      refine ⟨?_, ?_⟩
                      · dsimp [alLoNew]; rw [SInt.toReal_max]
                        exact max_le (halI0.1.trans hα_box0.1) hposs_m.1
                      · dsimp [ahHiNew]; rw [SInt.toReal_min]
                        exact le_min (hα_box0.2.trans hahI0.2) hposs_m.2
                    by_cases hba_emp : SInt.blt ahHiNew alLoNew = true
                    · simp only [hba_emp, ↓reduceIte]
                      have hlt := (SInt.blt_iff_toReal_lt ahHiNew alLoNew).mp hba_emp
                      linarith only [hα_new.1, hα_new.2, hlt]
                    · simp only [hba_emp, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨halINew_m, hahINew_m, hα_clamped⟩ :=
                        clampEndpointsDI_mem halI0 hahI0 hα_box0 hα_new
                      set alINew : DInterval :=
                        ⟨alLoNew, SInt.max alLoNew (SInt.min ahHiNew alI0.hi)⟩
                      set ahINew : DInterval :=
                        ⟨SInt.min ahHiNew (SInt.max alLoNew ahI0.lo), ahHiNew⟩
                      cases halloc2 :
                          applyAllocCapDI spec plI puI alINew ahINew loS2 hiS2 with
                      | none => trivial
                      | some p5 =>
                        rcases p5 with ⟨empAl2, hiS3⟩
                        obtain ⟨hno_empAl2, hlam5_hi⟩ := applyAllocCapDI_sound hn1
                          hlamM_p hd0_p ho0_p ho1_p hyp hplI hpuI hp_box
                          halINew_m hahINew_m hα_clamped hα0 hα1 hlam4 halloc2
                        cases empAl2 with
                        | true => exact hno_empAl2 rfl
                        | false =>
                          exact ⟨⟨hlam4.1, hlam5_hi⟩,
                            max al0_r alLoNew.toReal, min ah0_r ahHiNew.toReal,
                            hal0_nn.trans (le_max_left _ _),
                            (min_le_left _ _).trans hah0_le1,
                            hα_clamped, halINew_m, hahINew_m, hα_new⟩
                  · simp only [h2s_pg, Bool.not_false, ↓reduceIte]
                    exact ⟨hlam4, al0_r, ah0_r, hal0_nn, hah0_le1, hα_box0,
                      halI0, hahI0, halphaI0⟩
                · simp only [hlo_pos_b, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨hlam4, al0_r, ah0_r, hal0_nn, hah0_le1, hα_box0,
                    halI0, hahI0, halphaI0⟩

theorem stage1ContractDI_sound {spec : FiniteCountSpec}
    (hn1 : 1 ≤ spec.n)
    (hlamM_p : spec.lamMax.pos = true) (hd0_p : spec.d0.pos = true)
    (ho0_p : spec.outer0.pos = true) (ho1_p : spec.outer1.pos = true)
    (hth_spec : match spec.thetaHiOpt with
      | none => True
      | some th => th.valid = true)
    (hb_spec : match spec.betaOpt with
      | none => True
      | some (bl, bh) => bl.valid = true ∧ bh.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {plI puI pI vlI vhI alI0 ahI0 alphaI0 : DInterval} {loS0 hiS0 : SInt}
    {pl_r pu_r al0_r ah0_r α : ℝ}
    (hplI : plI.mem pl_r) (hpuI : puI.mem pu_r)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl_r pu_r)
    (hpI_m : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (_hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (halI0 : alI0.mem al0_r) (hahI0 : ahI0.mem ah0_r)
    (hal0_nn : 0 ≤ al0_r) (hah0_le1 : ah0_r ≤ 1)
    (hα_box0 : α ∈ Icc al0_r ah0_r) (halphaI0 : alphaI0.mem α)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hlam0 : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loS0.toReal hiS0.toReal) :
    match stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS0 with
    | .fail => True
    | .emptyTheta => False
    | .emptyBetaVar => False
    | .emptyBetaAlpha => False
    | .emptyAlloc => False
    | .ok loS hiS alI ahI alphaI =>
      (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loS.toReal hiS.toReal ∧
      ∃ al' ah' : ℝ,
        0 ≤ al' ∧ ah' ≤ 1 ∧ α ∈ Icc al' ah' ∧
        alI.mem al' ∧ ahI.mem ah' ∧ alphaI.mem α := by
  cases hthOpt : spec.thetaHiOpt with
  | none =>
    exact stage1ContractDI_none_sound hthOpt hn1 hlamM_p hd0_p ho0_p ho1_p hb_spec hyp
      hplI hpuI hp_box hpI_m hvl hvh halI0 hahI0 hal0_nn hah0_le1 hα_box0 halphaI0 hα0 hα1 hlam0
  | some thU =>
    rw [hthOpt] at hth_spec
    have hth_hyp := hyp.theta_opt
    rw [hthOpt] at hth_hyp
    set one := DInterval.ofNat 1
    set thI := DInterval.ofURat thU
    set oneSubTh := DInterval.sub one thI
    cases h1th_pg : oneSubTh.posGuard with
    | false =>
      have hfail : stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS0 = .fail := by
        unfold stage1ContractDI; rw [hthOpt]; dsimp only
        have h1th_pg' : (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat thU)).posGuard = false := h1th_pg
        rw [h1th_pg']
        rfl
      rw [hfail]
      trivial
    | true =>
      have hP := hyp.std
      set p := (P (Ioi (0 : ℝ)) : ℝ)
      set v := p * (1 - p)
      set s := Mixture.signNoiseBudget P
      set lam := (spec.n : ℝ) * s
      have hn_pos : (0 : ℝ) < (spec.n : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
      have hp_ioo := hP.real_positive_weight_mem_Ioo
      have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
        simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      rw [← hp_coe] at hp_ioo
      have hv_pos : 0 < v := mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
      have hthI := DInterval.mem_ofURat hth_spec
      have h1th_m : oneSubTh.mem (1 - thU.toReal) := by
        simpa [oneSubTh, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hthI
      have h1th_pos : 0 < 1 - thU.toReal := DInterval.pos_of_posGuard h1th_pg h1th_m
      have hcross := totalCondVariance_mul_bernoulli_eq hP
      have hs_th : (1 - thU.toReal) * s ≤ vhI.hi.toReal * thU.toReal := by
        have h1 : (1 - thU.toReal) * s ≤ (1 - totalCondVariance P) * s :=
          mul_le_mul_of_nonneg_right (by linarith only [hth_hyp]) hs_nn
        have h2 : totalCondVariance P * v ≤ vhI.hi.toReal * thU.toReal := by
          have := mul_le_mul hth_hyp hvh hv_pos.le ((totalCondVariance_nonneg P).trans hth_hyp)
          linarith only [this, show thU.toReal * vhI.hi.toReal = vhI.hi.toReal * thU.toReal by ring]
        linarith only [h1, hcross, h2]
      have hlam_th : lam ≤
          ((spec.n : ℝ) * (vhI.hi.toReal * thU.toReal)) / (1 - thU.toReal) := by
        rw [le_div_iff₀ h1th_pos]
        have hmul := mul_le_mul_of_nonneg_left hs_th hn_pos.le
        dsimp [lam]; linarith only [hmul,
          show (spec.n : ℝ) * ((1 - thU.toReal) * s) = ((spec.n : ℝ) * s) * (1 - thU.toReal) by ring]
      have hcap_m := DInterval.mem_divPos h1th_pg
        (DInterval.mem_mulNat spec.n (DInterval.mem_mul (ptF_mem vhI.hi) hthI)) h1th_m
      set hi1 := SInt.min hiS0
        (DInterval.divPos (DInterval.mulNat spec.n (DInterval.mul ⟨vhI.hi, vhI.hi⟩ thI)) oneSubTh).hi
      have hhi1_ge : lam ≤ hi1.toReal := by
        dsimp [hi1]; rw [SInt.toReal_min]; exact le_min hlam0.2 (hlam_th.trans hcap_m.2)
      have hno_emp : SInt.blt hi1 loS0 = false := by
        rw [Bool.eq_false_iff]
        intro hlt_b
        have hlt := (SInt.blt_iff_toReal_lt hi1 loS0).mp hlt_b
        linarith only [hlam0.1, hhi1_ge, hlt]
      have heq_st1 :
          stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS0 =
            stage1ContractDI { spec with thetaHiOpt := none } plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hi1 := by
        unfold stage1ContractDI applyAllocCapDI
        rw [hthOpt]
        dsimp only
        have h1th_pg' : (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat thU)).posGuard = true := h1th_pg
        rw [h1th_pg']
        simp only [↓reduceIte]
        have hno_emp' :
            SInt.blt
              (SInt.min hiS0
                (DInterval.divPos
                  (DInterval.mulNat spec.n (DInterval.mul ⟨vhI.hi, vhI.hi⟩ (DInterval.ofURat thU)))
                  (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat thU))).hi)
              loS0 = false := hno_emp
        rw [hno_emp']
      rw [heq_st1]
      have hyp' : FiniteCountHyp { spec with thetaHiOpt := none } P H :=
        { hyp with theta_opt := trivial }
      exact stage1ContractDI_none_sound (spec := { spec with thetaHiOpt := none })
        rfl hn1 hlamM_p hd0_p ho0_p ho1_p hb_spec hyp'
        hplI hpuI hp_box hpI_m hvl hvh halI0 hahI0 hal0_nn hah0_le1 hα_box0 halphaI0 hα0 hα1
        ⟨hlam0.1, hhi1_ge⟩

end IrreducibleStage1

/-! ## 4. Plane Builder, Stage 4, Stage 3, Leaf, Tree, and Forest Soundness -/

private theorem finite_leaf_planes_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rhoHi pL pU : URat} (hrhoHi_v : rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    {plI puI vlI vhI sI s0 s1 h3HiD h3LoD : DInterval}
    {o0S o1S a0lS a0S a1S dS dCapS rhoLoS xlS xhS ylS yhS c0uS c1uS : SInt}
    {a0 a1 : ℝ}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hplI : plI.mem pL.toReal) (hpuI : puI.mem pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal)
    (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hxl : boundedCubicLoDI s0 o0S = some xlS)
    (hxh : cubicUpperHiDI s0 a0S = some xhS)
    (hyl : boundedCubicLoDI s1 a1S = some ylS)
    (hyh : cubicUpperHiDI s1 o1S = some yhS)
    (hc0u : cubicUpperHiDI s0 o0S = some c0uS)
    (hc1u : cubicUpperHiDI s1 o1S = some c1uS)
    (hh3L : DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) 3) =
      some h3LoD)
    (hh3L_pg : (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard = true)
    {planesOut : List (DInterval × DInterval × DInterval)} {offsetLoSOut : SInt}
    (hbuild : buildGeneralLeafPlanesDI rhoHi plI puI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩ s0 s1
      ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ ⟨h3HiD.hi, h3HiD.hi⟩ ⟨rhoLoS, rhoLoS⟩ ⟨h3LoD.lo, h3LoD.lo⟩
      a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS = (planesOut, offsetLoSOut)) :
    let one := DInterval.ofNat 1
    let pmI := DInterval.divNat (DInterval.add plI puI) 2
    let cxRho := DInterval.neg (DInterval.sub one pmI)
    let cyRho := pmI
    let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let pm := (pL.toReal + pU.toReal) / 2
    (⟨xlS, xhS⟩ : DInterval).mem m0 ∧
    (⟨ylS, yhS⟩ : DInterval).mem m1 ∧
    cxRho.mem (-(1 - pm)) ∧
    cyRho.mem pm ∧
    offsetLoSOut.toReal + (-(1 - pm) * m0 + pm * m1) ≤ thirdAbsoluteMoment P * (signScaleH P) ^ 3 ∧
    PlaneListValid m0 m1 planesOut := by
  unfold buildGeneralLeafPlanesDI at hbuild
  dsimp (config := { iota := false, proj := false }) only at hbuild ⊢
  injection hbuild with hpl_eq hoff_eq
  subst hpl_eq hoff_eq
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  set h := signScaleH P
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hpI_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
    ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
  have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
    filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
  have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
    filter_upwards [hbdd1] with x hx; exact ⟨by linarith only [hx.1, ha1_le], hx.2⟩
  obtain ⟨_, ho0_z, ho0_lo, ha0S_z, ha0S_hi, _, _, ho0_nz, ho0_nhi, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
      ho0_pos.le (ha0_nn.trans ha0_in.2) hbdd0S
  obtain ⟨_, ha1S_z, ha1S_lo, ho1_z, ho1_hi, _, _, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
      (ha1_nn.trans ha1_le) ho1_pos.le hbdd1S
  have hm0_m : (⟨xlS, xhS⟩ : DInterval).mem m0 :=
    ⟨boundedCubicLoDI_sound hxl hs0 (hs0_nn.trans hs0.1) ho0_z ho0_lo,
     cubicUpperHiDI_sound hxh hs0 (hs0_nn.trans hs0.1) ha0S_z ha0S_hi⟩
  have hm1_m : (⟨ylS, yhS⟩ : DInterval).mem m1 :=
    ⟨boundedCubicLoDI_sound hyl hs1 (hs1_nn.trans hs1.1) ha1S_z ha1S_lo,
     cubicUpperHiDI_sound hyh hs1 (hs1_nn.trans hs1.1) ho1_z ho1_hi⟩
  have hc0u_ge : -m0 ≤ c0uS.toReal :=
    cubicUpperHiDI_sound hc0u hs0 (hs0_nn.trans hs0.1) ho0_nz ho0_nhi
  have hc1u_ge : m1 ≤ c1uS.toReal :=
    cubicUpperHiDI_sound hc1u hs1 (hs1_nn.trans hs1.1) ho1_z ho1_hi
  have hh2_eq : h ^ 2 = v + s := by
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
  have hh3L_m := DInterval.mem_sqrtChecked hh3L
    (DInterval.mem_pow (DInterval.mem_add (ptF_mem vlI.lo) (ptF_mem sI.lo)) 3)
  have hh3L_pos : 0 < h3LoD.lo.toReal := (DInterval.posGuard_iff ⟨h3LoD.lo, h3LoD.lo⟩).mp hh3L_pg
  have hh3L_le : h3LoD.lo.toReal ≤ h ^ 3 := by
    have hsq_eq : Real.sqrt ((h ^ 2) ^ 3) = h ^ 3 := by
      rw [show (h ^ 2) ^ 3 = (h ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
    rw [← hsq_eq]
    exact hh3L_m.1.trans (Real.sqrt_le_sqrt (cube_monoF (by linarith only [hh2_eq, hvl, hsI.1])))
  set one := DInterval.ofNat 1
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
  set qC0u := if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
              else DInterval.sub one ⟨plI.lo, plI.lo⟩
  set pC1u : DInterval := if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
  have hqC0u_ge : -(1 - p) * m0 ≤ (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal := by
    dsimp [qC0u]
    split_ifs with hc_neg
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem puI.hi)) (ptF_mem c0uS)
      rw [Nat.cast_one] at hm
      have hneg : c0uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c0uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - puI.hi.toReal) * c0uS.toReal :=
        mul_le_mul_of_nonpos_right (by linarith only [hpI_box.2]) hneg.le
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem plI.lo)) (ptF_mem c0uS)
      rw [Nat.cast_one] at hm
      have hnn : 0 ≤ c0uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c0uS SInt.zero).mpr
          (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - plI.lo.toReal) * c0uS.toReal :=
        mul_le_mul_of_nonneg_right (by linarith only [hpI_box.1]) hnn
      linarith only [h1, h2, hm.2]
  have hpC1u_ge : p * m1 ≤ (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
    dsimp [pC1u]
    split_ifs with hc_neg
    · have hm := DInterval.mem_mul (ptF_mem plI.lo) (ptF_mem c1uS)
      have hneg : c1uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c1uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ plI.lo.toReal * c1uS.toReal :=
        mul_le_mul_of_nonpos_right hpI_box.1 hneg.le
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul (ptF_mem puI.hi) (ptF_mem c1uS)
      have hnn : 0 ≤ c1uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c1uS SInt.zero).mpr
          (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ puI.hi.toReal * c1uS.toReal :=
        mul_le_mul_of_nonneg_right hpI_box.2 hnn
      linarith only [h1, h2, hm.2]
  have hv12_lo : vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤ v * (1 - 2 * v) :=
    (v_one_sub_two_v_mem_Icc hvl_nn (hvh.trans hvh_q) ⟨hvl, le_rfl⟩).1
  have hv12_hi : v * (1 - 2 * v) ≤ vhI.hi.toReal * (1 - 2 * vhI.hi.toReal) :=
    (v_one_sub_two_v_mem_Icc (hvl_nn.trans hvl) hvh_q ⟨le_rfl, hvh⟩).2
  have hv3s_lo : 3 * vlI.lo.toReal * (s0.lo.toReal + s1.lo.toReal) ≤ 3 * v * (s0_r + s1_r) := by
    have hm := mul_le_mul hvl (add_le_add hs0.1 hs1.1) (add_nonneg hs0_nn hs1_nn) (hvl_nn.trans hvl)
    linarith only [hm]
  have hv3s_hi : 3 * v * (s0_r + s1_r) ≤ 3 * vhI.hi.toReal * (s0.hi.toReal + s1.hi.toReal) := by
    have hm := mul_le_mul hvh (add_le_add hs0.2 hs1.2)
      (add_nonneg (hs0_nn.trans hs0.1) (hs1_nn.trans hs1.1)) ((hvl_nn.trans hvl).trans hvh)
    linarith only [hm]
  have hbaseHi_m := DInterval.mem_add
    (DInterval.mem_mul (ptF_mem vhI.hi)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptF_mem vhI.hi))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem vhI.hi))
      (DInterval.mem_add (ptF_mem s0.hi) (ptF_mem s1.hi)))
  have hbaseLo_m := DInterval.mem_add
    (DInterval.mem_mul (ptF_mem vlI.lo)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptF_mem vlI.lo))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem vlI.lo))
      (DInterval.mem_add (ptF_mem s0.lo) (ptF_mem s1.lo)))
  rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hbaseHi_m hbaseLo_m
  set rawHi := DInterval.add
    (DInterval.add
      (DInterval.add
        (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
        (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
      (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
    (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
  set rawHiPos := SInt.maxZero rawHi.hi
  set rhohS := SInt.min (DInterval.ofURat rhoHi).hi
    (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ ⟨h3LoD.lo, h3LoD.lo⟩).hi
  have hrho_le_rhohS : thirdAbsoluteMoment P ≤ rhohS.toReal := by
    have hraw_hi : thirdAbsoluteMoment P * h ^ 3 ≤ rawHiPos.toReal := by
      dsimp [rawHiPos]; rw [SInt.toReal_maxZero]
      refine le_trans ?_ (le_max_right 0 rawHi.hi.toReal)
      have hexact : rawHi.hi.toReal =
          (DInterval.add
            (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
            (DInterval.mul (DInterval.mulNat 3 vhHi)
              (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).hi.toReal +
          (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal +
          (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
        dsimp [rawHi]; simp only [DInterval.add, SInt.toReal_add]
      rw [hexact, rho_mul_signScaleH_cube_eq hP]
      linarith only [hbaseHi_m.2, hv12_hi, hv3s_hi, hqC0u_ge, hpC1u_ge]
    dsimp [rhohS]; rw [SInt.toReal_min]
    refine le_min (hρ_hi.trans (DInterval.mem_ofURat hrhoHi_v).2) ?_
    have hdiv_m := DInterval.mem_divPos hh3L_pg (ptF_mem rawHiPos) (ptF_mem h3LoD.lo)
    have h1 : thirdAbsoluteMoment P ≤ rawHiPos.toReal / h3LoD.lo.toReal := by
      rw [le_div_iff₀ hh3L_pos]
      exact (mul_le_mul_of_nonneg_left hh3L_le hP.thirdAbsoluteMoment_pos.le).trans hraw_hi
    exact h1.trans hdiv_m.2
  set pm := (pL.toReal + pU.toReal) / 2
  set w := (pU.toReal - pL.toReal) / 2
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set wI := DInterval.divNat (DInterval.sub puI plI) 2
  have hpmI : pmI.mem pm := DInterval.mem_divNat (DInterval.mem_add hplI hpuI) (by decide)
  have hwI : wI.mem w := DInterval.mem_divNat (DInterval.mem_sub hpuI hplI) (by decide)
  have hp_pm : |p - pm| ≤ w := by
    dsimp [pm, w]; rw [abs_le]; exact ⟨by linarith only [hp_box.1], by linarith only [hp_box.2]⟩
  set cxRho := DInterval.neg (DInterval.sub one pmI)
  set cyRho := pmI
  have hcxRho : cxRho.mem (-(1 - pm)) :=
    DInterval.mem_neg (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
  have hcyRho : cyRho.mem pm := hpmI
  set maxSumMag := SInt.max (SInt.absVal (SInt.add xlS ylS)) (SInt.absVal (SInt.add xhS yhS))
  set errRhoS := (DInterval.mul wI ⟨maxSumMag, maxSumMag⟩).hi
  have herrRho : |(p - pm) * (m0 + m1)| ≤ errRhoS.toReal := by
    have hsum_abs : |m0 + m1| ≤ maxSumMag.toReal := by
      dsimp [maxSumMag]
      simp only [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_add]
      rw [abs_le]
      exact ⟨by linarith only [hm0_m.1, hm1_m.1, neg_abs_le (xlS.toReal + ylS.toReal),
                               le_max_left |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|],
             by linarith only [hm0_m.2, hm1_m.2, le_abs_self (xhS.toReal + yhS.toReal),
                               le_max_right |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|]⟩
    have hm := DInterval.mem_mul hwI (ptF_mem maxSumMag)
    rw [abs_mul]
    exact (mul_le_mul hp_pm hsum_abs (abs_nonneg _)
      (by dsimp [w]; linarith only [hp_box.1, hp_box.2])).trans hm.2
  have hLrho_split : -(1 - p) * m0 + p * m1 = (-(1 - pm) * m0 + pm * m1) + (p - pm) * (m0 + m1) := by
    ring
  have hrho_id := rho_mul_signScaleH_cube_eq hP
  change thirdAbsoluteMoment P * h ^ 3 =
    v * (1 - 2 * v) + 3 * v * (s0_r + s1_r) - (1 - p) * m0 + p * m1 at hrho_id
  set baseNorm := DInterval.add
    (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))
  set offsetLoS := SInt.sub baseNorm.lo errRhoS
  have hoffset_le : offsetLoS.toReal + (-(1 - pm) * m0 + pm * m1) ≤ thirdAbsoluteMoment P * h ^ 3 := by
    dsimp [offsetLoS]; rw [SInt.toReal_sub, hrho_id]
    obtain ⟨herr1, _⟩ := abs_le.mp herrRho
    linarith only [hbaseLo_m.1, hv12_lo, hv3s_lo, hLrho_split, herr1]
  set tlS := (DInterval.sub
    (DInterval.sub (DInterval.mul ⟨rhoLoS, rhoLoS⟩ ⟨h3LoD.lo, h3LoD.lo⟩)
      (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi))))
    (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).lo
  set thS := (DInterval.sub
    (DInterval.sub (DInterval.mul ⟨rhohS, rhohS⟩ ⟨h3HiD.hi, h3HiD.hi⟩)
      (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo))))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))).hi
  set stripLoS := SInt.sub tlS errRhoS
  set stripHiS := SInt.add thS errRhoS
  have htl_le : tlS.toReal ≤ -(1 - p) * m0 + p * m1 := by
    have hm := DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptF_mem rhoLoS) (ptF_mem h3LoD.lo))
        (DInterval.mem_mul (ptF_mem vhI.hi)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptF_mem vhI.hi)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem vhI.hi))
        (DInterval.mem_add (ptF_mem s0.hi) (ptF_mem s1.hi)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : rhoLoS.toReal * h3LoD.lo.toReal ≤ thirdAbsoluteMoment P * h ^ 3 :=
      mul_le_mul hrho_lo hh3L_le hh3L_pos.le hP.thirdAbsoluteMoment_pos.le
    linarith only [hm.1, hrho_id, hprod, hv12_hi, hv3s_hi]
  have hth_ge : -(1 - p) * m0 + p * m1 ≤ thS.toReal := by
    have hm := DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptF_mem rhohS) (ptF_mem h3HiD.hi))
        (DInterval.mem_mul (ptF_mem vlI.lo)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptF_mem vlI.lo)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem vlI.lo))
        (DInterval.mem_add (ptF_mem s0.lo) (ptF_mem s1.lo)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : thirdAbsoluteMoment P * h ^ 3 ≤ rhohS.toReal * h3HiD.hi.toReal :=
      mul_le_mul hrho_le_rhohS hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
        (hP.thirdAbsoluteMoment_pos.le.trans hrho_le_rhohS)
    linarith only [hm.2, hrho_id, hprod, hv12_lo, hv3s_lo]
  set basePlanes : List (DInterval × DInterval × DInterval) :=
    [ (cxRho, cyRho, ⟨stripHiS, stripHiS⟩)
    , (DInterval.neg cxRho, DInterval.neg cyRho, ⟨SInt.negate stripLoS, SInt.negate stripLoS⟩) ]
  have hbase_valid : PlaneListValid m0 m1 basePlanes := by
    intro pl hpl
    obtain ⟨herr1, herr2⟩ := abs_le.mp herrRho
    rcases List.mem_cons.mp hpl with rfl | hpl2
    · refine ⟨-(1 - pm), pm, stripHiS.toReal, hcxRho, hcyRho, ptF_mem stripHiS, ?_⟩
      dsimp [stripHiS]; rw [SInt.toReal_add]
      linarith only [hth_ge, hLrho_split, herr1]
    · rcases List.mem_singleton.mp hpl2 with rfl
      refine ⟨1 - pm, -pm, (SInt.negate stripLoS).toReal, ?_, DInterval.mem_neg hcyRho,
        ptF_mem (SInt.negate stripLoS), ?_⟩
      · simpa using DInterval.mem_neg hcxRho
      · dsimp [stripLoS]; rw [SInt.toReal_negate, SInt.toReal_sub]
        linarith only [htl_le, hLrho_split, herr2,
          show (1 - pm) * m0 + -pm * m1 = -(-(1 - pm) * m0 + pm * m1) by ring]
  clear_value tlS thS rhohS rawHiPos rawHi qC0u pC1u
  refine ⟨hm0_m, hm1_m, hcxRho, hcyRho, hoffset_le, ?_⟩
  set l0D := SInt.max a0lS (DInterval.divPos ⟨s0.lo, s0.lo⟩ ⟨o0S, o0S⟩).lo
  set l1D := (DInterval.divPos ⟨s1.lo, s1.lo⟩ ⟨o1S, o1S⟩).lo
  set plLo : DInterval := ⟨plI.lo, plI.lo⟩
  set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  set ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  set c0D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ssLo (DInterval.ofNat 3)))
    (DInterval.mulNat 6 ⟨a0S, a0S⟩)
  set c1D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ssLo one))
    (DInterval.mulNat 6 ⟨a1S, a1S⟩)
  cases hinw : inwardMinDI l0D a0S l1D a1S dS with
  | none => dsimp only; exact hbase_valid
  | some inwMin =>
    change PlaneListValid m0 m1
      (if SInt.ble SInt.zero inwMin && SInt.ble SInt.zero c0D.lo && SInt.ble SInt.zero c1D.lo then
        let coBin : Coeffs5DI :=
          ⟨DInterval.zero, DInterval.sub ssLo one,
           DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
           DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
           DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
        let (binLo, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
        let baseDef := DInterval.add
          (DInterval.add
            (DInterval.add ⟨binLo, binLo⟩
              (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
            (DInterval.mul (DInterval.mul qLo ⟨s0.lo, s0.lo⟩) c0D))
          (DInterval.mul (DInterval.mul plLo ⟨s1.lo, s1.lo⟩) c1D)
        let axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
        let byD := DInterval.mul (DInterval.sub ssLo one) pmI
        let maxM0 := SInt.max (SInt.absVal xlS) (SInt.absVal xhS)
        let maxM1 := SInt.max (SInt.absVal ylS) (SInt.absVal yhS)
        let errD := DInterval.add
          (DInterval.mul (DInterval.mul (DInterval.add ssLo one) wI) ⟨maxM0, maxM0⟩)
          (DInterval.mul (DInterval.mul (DInterval.sub ssLo one) wI) ⟨maxM1, maxM1⟩)
        let upperD := DInterval.add
          (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ ⟨h3HiD.hi, h3HiD.hi⟩) ⟨baseDef.lo, baseDef.lo⟩)
          ⟨errD.hi, errD.hi⟩
        basePlanes ++ [(axD, byD, ⟨upperD.hi, upperD.hi⟩)]
      else basePlanes)
    split_ifs with hcond
    · dsimp (config := { iota := false }) only
      set coBin : Coeffs5DI :=
        ⟨DInterval.zero, DInterval.sub ssLo one,
         DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
         DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
         DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
      rcases hbin_eq : bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩ with ⟨binLo, _⟩
      dsimp only
      refine PlaneListValid.append hbase_valid ?_
      intro pl hpl
      rcases List.mem_singleton.mp hpl with rfl
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨_, hc0_b⟩, hc1_b⟩
      set σ := sigma10DI.lo.toReal
      have hσ1 : 1 < σ := sigma10DI_lo_gt_one
      have hσ10 : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
      have hhp_σ := hhp hσ10
      have hl0D_le : l0D.toReal ≤ a0 := by
        dsimp [l0D]; rw [SInt.toReal_max]
        refine max_le ha0_in.1 ?_
        have ho0_pg : (⟨o0S, o0S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr ho0_pos
        have hm := DInterval.mem_divPos ho0_pg (ptF_mem s0.lo) (ptF_mem o0S)
        have hdiv : s0.lo.toReal / o0S.toReal ≤ a0 := by
          rw [div_le_iff₀ ho0_pos]
          have : s0_r ≤ o0S.toReal * a0 :=
            (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
              ho0_pos.le ha0_nn hbdd0).1
          linarith only [hs0.1, this]
        exact hm.1.trans hdiv
      have hl1D_le : l1D.toReal ≤ a1 := by
        have ho1_pg : (⟨o1S, o1S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr ho1_pos
        have hm := DInterval.mem_divPos ho1_pg (ptF_mem s1.lo) (ptF_mem o1S)
        have hdiv : s1.lo.toReal / o1S.toReal ≤ a1 := by
          rw [div_le_iff₀ ho1_pos]
          have : s1_r ≤ a1 * o1S.toReal :=
            (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
              ha1_nn ho1_pos.le hbdd1).1
          linarith only [hs1.1, this]
        exact hm.1.trans hdiv
      obtain ⟨hinw_nn, hinw_le⟩ :=
        inwardMinDI_sound hinw ⟨hl0D_le, ha0_in.2⟩ ⟨hl1D_le, ha1_le⟩ ha_sum
      have hss_m : ssLo.mem σ := ⟨le_rfl, le_rfl⟩
      have hbin_le : binLo.toReal ≤ bernoulliDefectSq σ p := by
        have hco1 : coBin.c1.mem (σ - 1) := by
          simpa using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)
        have hco2 : coBin.c2.mem (-3 * σ - 3) := by
          have hm := DInterval.mem_sub (DInterval.mem_neg (DInterval.mem_mulNat 3 hss_m))
            (DInterval.mem_ofNat 3)
          convert hm using 1; push_cast; ring
        have hco3 : coBin.c3.mem (4 * σ + 10) := by
          have hm := DInterval.mem_add (DInterval.mem_mulNat 4 hss_m) (DInterval.mem_ofNat 10)
          push_cast at hm; exact hm
        have hco4 : coBin.c4.mem (-2 * σ - 6) := by
          have hm := DInterval.mem_sub (DInterval.mem_neg (DInterval.mem_mulNat 2 hss_m))
            (DInterval.mem_ofNat 6)
          convert hm using 1; push_cast; ring
        obtain ⟨_, _, _, hbin_min⟩ := bernstein4BoundsDI_sound DInterval.mem_zero
          hco1 hco2 hco3 hco4 (ptF_mem plI.lo) (ptF_mem puI.hi)
        rw [hbin_eq] at hbin_min
        refine (hbin_min p hpI_box).trans_eq ?_
        unfold bernoulliDefectSq; ring
      clear_value coBin
      have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
        simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem puI.hi)
      have hc0D_m : c0D.mem (3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem plI.lo))
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 3)))
          (DInterval.mem_mulNat 6 (ptF_mem a0S))
        push_cast at hm; exact hm
      have hc1D_m : c1D.mem (3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 hqLo_m)
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (DInterval.mem_mulNat 6 (ptF_mem a1S))
        push_cast at hm; exact hm
      have hc0D_nn : 0 ≤ c0D.lo.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero c0D.lo).mp hc0_b; rwa [SInt.toReal_zero] at hb
      have hc1D_nn : 0 ≤ c1D.lo.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero c1D.lo).mp hc1_b; rwa [SInt.toReal_zero] at hb
      set baseDef := DInterval.add
        (DInterval.add
          (DInterval.add ⟨binLo, binLo⟩
            (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
          (DInterval.mul (DInterval.mul qLo ⟨s0.lo, s0.lo⟩) c0D))
        (DInterval.mul (DInterval.mul plLo ⟨s1.lo, s1.lo⟩) c1D)
      have hbaseDef_le : baseDef.lo.toReal ≤
          bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            (1 - p) * s0_r * (3 * p * (σ + 3) - 6 * a0) +
            p * s1_r * (3 * (1 - p) * (σ + 1) - 6 * a1) := by
        have hm := DInterval.mem_add
          (DInterval.mem_add
            (DInterval.mem_add (ptF_mem binLo)
              (DInterval.mem_mul (DInterval.mem_mulNat 6 (ptF_mem vlI.lo)) (ptF_mem inwMin)))
            (DInterval.mem_mul (DInterval.mem_mul hqLo_m (ptF_mem s0.lo)) hc0D_m))
          (DInterval.mem_mul (DInterval.mem_mul (ptF_mem plI.lo) (ptF_mem s1.lo)) hc1D_m)
        rw [Nat.cast_ofNat] at hm
        have hinw_t : 6 * vlI.lo.toReal * inwMin.toReal ≤ 6 * v * inwardConcaveF a0 a1 := by
          have hm1 := mul_le_mul hvl hinw_le hinw_nn (hvl_nn.trans hvl)
          linarith only [hm1]
        have ht0 : (1 - puI.hi.toReal) * s0.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal) ≤
            (1 - p) * s0_r * (3 * p * (σ + 3) - 6 * a0) := by
          have hcoef : 3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal ≤ 3 * p * (σ + 3) - 6 * a0 := by
            nlinarith only [hpI_box.1, ha0_in.2, hσ1]
          have hc_nn : 0 ≤ 3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal := hc0D_nn.trans hc0D_m.1
          have h12 : (1 - puI.hi.toReal) * s0.lo.toReal ≤ (1 - p) * s0_r := by
            rcases le_or_gt 0 (1 - puI.hi.toReal) with hq0 | hqneg
            · exact mul_le_mul (by linarith only [hpI_box.2]) hs0.1 hs0_nn (by linarith only [hp_ioo.2])
            · exact (mul_nonpos_of_nonpos_of_nonneg hqneg.le hs0_nn).trans
                (mul_nonneg (by linarith only [hp_ioo.2]) (hs0_nn.trans hs0.1))
          exact mul_le_mul h12 hcoef hc_nn (mul_nonneg (by linarith only [hp_ioo.2]) (hs0_nn.trans hs0.1))
        have ht1 : plI.lo.toReal * s1.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal) ≤
            p * s1_r * (3 * (1 - p) * (σ + 1) - 6 * a1) := by
          have hcoef : 3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal ≤
              3 * (1 - p) * (σ + 1) - 6 * a1 := by
            nlinarith only [hpI_box.2, ha1_le, hσ1]
          have hc_nn : 0 ≤ 3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal := hc1D_nn.trans hc1D_m.1
          have h12 : plI.lo.toReal * s1.lo.toReal ≤ p * s1_r := by
            rcases le_or_gt 0 plI.lo.toReal with hp0' | hpneg
            · exact mul_le_mul hpI_box.1 hs1.1 hs1_nn hp_ioo.1.le
            · exact (mul_nonpos_of_nonpos_of_nonneg hpneg.le hs1_nn).trans
                (mul_nonneg hp_ioo.1.le (hs1_nn.trans hs1.1))
          exact mul_le_mul h12 hcoef hc_nn (mul_nonneg hp_ioo.1.le (hs1_nn.trans hs1.1))
        linarith only [hm.1, hbin_le, hinw_t, ht0, ht1]
      clear_value baseDef
      set maxM0 := SInt.max (SInt.absVal xlS) (SInt.absVal xhS)
      set maxM1 := SInt.max (SInt.absVal ylS) (SInt.absVal yhS)
      set errD := DInterval.add
        (DInterval.mul (DInterval.mul (DInterval.add ssLo one) wI) ⟨maxM0, maxM0⟩)
        (DInterval.mul (DInterval.mul (DInterval.sub ssLo one) wI) ⟨maxM1, maxM1⟩)
      have herrD_ge : -((σ + 1) * (p - pm) * m0 + (σ - 1) * (p - pm) * m1) ≤ errD.hi.toReal := by
        have hm0_abs : |m0| ≤ maxM0.toReal := by
          dsimp [maxM0]; simp only [SInt.toReal_max, SInt.toReal_absVal]; rw [abs_le]
          exact ⟨by linarith only [hm0_m.1, neg_abs_le xlS.toReal, le_max_left |xlS.toReal| |xhS.toReal|],
                 by linarith only [hm0_m.2, le_abs_self xhS.toReal, le_max_right |xlS.toReal| |xhS.toReal|]⟩
        have hm1_abs : |m1| ≤ maxM1.toReal := by
          dsimp [maxM1]; simp only [SInt.toReal_max, SInt.toReal_absVal]; rw [abs_le]
          exact ⟨by linarith only [hm1_m.1, neg_abs_le ylS.toReal, le_max_left |ylS.toReal| |yhS.toReal|],
                 by linarith only [hm1_m.2, le_abs_self yhS.toReal, le_max_right |ylS.toReal| |yhS.toReal|]⟩
        have hm := DInterval.mem_add
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)) hwI)
            (ptF_mem maxM0))
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hwI)
            (ptF_mem maxM1))
        have he0 : |(σ + 1) * (p - pm) * m0| ≤ (σ + 1) * w * maxM0.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hσ1])]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith only [hσ1])) hm0_abs
            (abs_nonneg m0) (mul_nonneg (by linarith only [hσ1]) (by dsimp [w]; linarith only [hp_box.1, hp_box.2]))
        have he1 : |(σ - 1) * (p - pm) * m1| ≤ (σ - 1) * w * maxM1.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hσ1])]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith only [hσ1])) hm1_abs
            (abs_nonneg m1) (mul_nonneg (by linarith only [hσ1]) (by dsimp [w]; linarith only [hp_box.1, hp_box.2]))
        linarith only [neg_abs_le ((σ + 1) * (p - pm) * m0),
                       neg_abs_le ((σ - 1) * (p - pm) * m1), he0, he1, hm.2]
      clear_value errD maxM0 maxM1
      set axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
      set byD := DInterval.mul (DInterval.sub ssLo one) pmI
      set upperD := DInterval.add
        (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ ⟨h3HiD.hi, h3HiD.hi⟩) ⟨baseDef.lo, baseDef.lo⟩)
        ⟨errD.hi, errD.hi⟩
      refine ⟨-(σ + 1) * (1 - pm), (σ - 1) * pm, upperD.hi.toReal, ?_, ?_, ptF_mem upperD.hi, ?_⟩
      · have hm := DInterval.mem_mul
          (DInterval.mem_neg (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
        simpa [axD] using hm
      · have hm := DInterval.mem_mul
          (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hpmI
        simpa [byD] using hm
      · have hup_m := DInterval.mem_add
          (DInterval.mem_sub (DInterval.mem_mul (ptF_mem dCapS) (ptF_mem h3HiD.hi)) (ptF_mem baseDef.lo))
          (ptF_mem errD.hi)
        have hDh3 : supportGapDefect P * h ^ 3 ≤ dCapS.toReal * h3HiD.hi.toReal :=
          mul_le_mul hdDef_le hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
            (hP.supportGapDefect_nonneg.trans hdDef_le)
        have hsplit : -(σ + 1) * (1 - pm) * m0 + (σ - 1) * pm * m1 =
            (-(σ + 1) * (1 - p) * m0 + (σ - 1) * p * m1) -
              ((σ + 1) * (p - pm) * m0 + (σ - 1) * (p - pm) * m1) := by ring
        linarith only [hup_m.2, hDh3, hhp_σ, hbaseDef_le, hsplit, herrD_ge]
    · exact hbase_valid

/-- Configurable Stage 4 leaf checker parameterized by `(ownZs, incZs, mgfHorizon, useCent)`. -/
def checkSlimLeafStage4DI (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  let nVl := DInterval.mulNat n vlLo
  let nVh := DInterval.mulNat n vhHi
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if !nV.posGuard then false
  else
    let vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat n pI))
            (DInterval.sub alphaI pI)) nV))
    let vLo := SInt.maxZero vRaw.lo
    let vHi := vRaw.hi
    let vSum := DInterval.add (DInterval.mulNat (Nat.sub n k) s0) (DInterval.mulNat k s1)
    match mode with
    | .emptyVarId =>
      SInt.blt vHi vSum.lo || SInt.blt vSum.hi vLo
    | _ =>
      if !(SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) then false
      else
        let vInt : DInterval := ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩
        let bkLo := (binomNMassBoundsDI n pL pU k).1
        let cumBkHi := binomNCumHiAux n plI (Nat.add k 1)
        let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
        let plLo : DInterval := ⟨plI.lo, plI.lo⟩
        let a1Pt : DInterval := ⟨a1S, a1S⟩
        let cheapS : SInt :=
          if SInt.blt uhI.hi SInt.zero then
            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
            let chCant := if denCh.posGuard then (DInterval.divPos vMaxPt denCh).hi else one.lo
            let chMgf := ownMgfUpperListNDI ownZs n k hiI qLo plLo o0 a1Pt alI ahI uhI
            SInt.min chCant chMgf
          else one.lo
        let numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
        let denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
        match incomingPerCountSlimNDI incZs mgfHorizon n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
                ulI uhI s0 s1 o0 a1Pt nVl nVh,
              normalLowerAnyDI numNorm denNorm with
        | some (incS, incLeftS, incLipS, gaussLipS), some normLoS =>
          let centOpt : Option SInt :=
            if useCent then
              centeredBinomGaussNDI n k pL pU plI puI pI loI hiI ulI nVl nVh
            else
              some (SInt.sub cumBkHi normLoS)
          match centOpt with
          | none => false
          | some centHiS =>
            checkFiniteLeafStage4ModeDI spec k mode
              plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
              a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
              bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
        | _, _ => false

/-- Configurable Stage 3 leaf checker parameterized by `(ownZs, incZs, mgfHorizon, useCent)`. -/
def checkSlimLeafStage3DI (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let o0S := SInt.min (DInterval.ofURat spec.outer0).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi
  let o1S := SInt.min (DInterval.ofURat spec.outer1).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHi, srHi⟩)
      (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  let o0 : DInterval := ⟨o0S, o0S⟩
  let o1 : DInterval := ⟨o1S, o1S⟩
  let oneSubP := DInterval.sub one pI
  let rlI := DInterval.ofURat spec.rhoLo
  let rhI := DInterval.ofURat spec.rhoHi
  let lamMaxI := DInterval.ofURat spec.lamMax
  let d0I := DInterval.ofURat spec.d0
  let gChI := DInterval.ofURat spec.gCharge
  if !(o0.posGuard && o1.posGuard && pI.posGuard && oneSubP.posGuard &&
       lamMaxI.posGuard && gChI.posGuard) then false
  else
    let loPt : DInterval := ⟨loI.lo, loI.lo⟩
    let budgetHi := (DInterval.sub
      (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
      (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi
    match cert.mode with
    | .emptyPhaseResource => SInt.blt budgetHi SInt.zero
    | _ =>
      if !SInt.ble SInt.zero budgetHi then false
      else
        let dAffS := (DInterval.mul d0I
          (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
        let dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
        let dS := SInt.min dAffS dBudS
        if SInt.blt dS SInt.zero then
          match cert.mode with
          | .emptySupportVar => true
          | _ => false
        else
          let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
          let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
          let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
            (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLo, srLo⟩)).hi
          let sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
            (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLo, srLo⟩)).hi
          let a0lS := SInt.max (DInterval.ofURat b.a0L).lo
            (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
          let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
          let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
          let a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
          if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then
            match cert.mode with
            | .emptySupportVar => true
            | _ => false
          else
            let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
            let s1Hi1 := SInt.min s1Init.hi
              (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
            if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then
              match cert.mode with
              | .emptySupportVar => true
              | _ => false
            else if !(SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) then false
            else
              let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
              let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
              match cert.mode with
              | .emptySharpGap =>
                if sharpGatesPosDI plI puI vlI s0Mid s1Mid o0S o1S dS then
                  match sharpLowerDI plI puI vlI vhI sI s0Mid s1Mid a0lS SInt.zero o0S o1S with
                  | some vSl => SInt.blt dCapS vSl
                  | none => false
                else false
              | _ =>
                match applyMonoSharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                        a0lS l1S o0S o1S dS dCapS a0hS a1InitS cert.monoCuts with
                | none => false
                | some (a0MonoS, a1MonoS) =>
                  match applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                          a0lS l1S dS dCapS a0MonoS a1MonoS cert.sharpCuts with
                  | none => false
                  | some (a0S, a1S) =>
                    match cert.mode with
                    | .emptySharpBox =>
                      match boxSharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                              a0lS a0S l1S a1S dS with
                      | some vBsl => SInt.blt dCapS vBsl
                      | none => false
                    | _ =>
                      let a0Pt : DInterval := ⟨a0S, a0S⟩
                      let a1Pt : DInterval := ⟨a1S, a1S⟩
                      let s0Hi2 := SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi
                      let s1Hi2 := SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi
                      if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2) then
                        match cert.mode with
                        | .emptySupportVar => true
                        | _ => false
                      else
                        let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
                        let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
                        let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                        let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                        match boundedCubicLoDI s0 a0S, boundedCubicLoDI s1 a1S,
                              cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                              DInterval.sqrtChecked
                                (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3),
                              DInterval.sqrtChecked
                                (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                        | some c0S, some c1S, some c0uS, some c1uS, some h3HiD, some h3LoD =>
                          let h3Hi := h3HiD.hi
                          let h3Lo := h3LoD.lo
                          let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
                          let h3LoPt : DInterval := ⟨h3Lo, h3Lo⟩
                          if !(h3HiPt.posGuard && h3LoPt.posGuard && vlLo.posGuard) then false
                          else
                            let qC0 :=
                              if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
                              else DInterval.sub one ⟨puI.hi, puI.hi⟩
                            let pC1 : DInterval :=
                              if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩ else ⟨plI.lo, plI.lo⟩
                            let rawRho := DInterval.add
                              (DInterval.add
                                (DInterval.add
                                  (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                                  (DInterval.mul (DInterval.mulNat 3 vlLo)
                                    (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
                                (DInterval.mul qC0 ⟨c0S, c0S⟩))
                              (DInterval.mul pC1 ⟨c1S, c1S⟩)
                            let rawRhoPos := SInt.maxZero rawRho.lo
                            let rhoLoS := SInt.max rlI.lo
                              (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo
                            let qC0u :=
                              if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
                              else DInterval.sub one ⟨plI.lo, plI.lo⟩
                            let pC1u : DInterval :=
                              if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
                            let rawHi := DInterval.add
                              (DInterval.add
                                (DInterval.add
                                  (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                                  (DInterval.mul (DInterval.mulNat 3 vhHi)
                                    (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
                                (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
                              (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
                            let rawHiPos := SInt.maxZero rawHi.hi
                            let rhoLawHiS := (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi
                            match cert.mode with
                            | .emptyRhoUpper =>
                              SInt.blt rawHi.hi SInt.zero || SInt.blt rhoLawHiS rlI.lo
                            | .emptyRhoBranch =>
                              SInt.blt (SInt.min rhI.hi rhoLawHiS) rhoLoS
                            | _ =>
                              checkSlimLeafStage4DI ownZs incZs mgfHorizon useCent spec k b.pL b.pU cert.mode
                                plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI
                                sI s0 s1 o0 o1 a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo
                                rhoLoS c0uS c1uS
                        | _, _, _, _, _, _ => false

/-- Configurable single-leaf checker parameterized by `(ownZs, incZs, mgfHorizon, useCent)`. -/
def checkSlimLeafDI (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) : Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(spec.valid && Nat.ble k spec.n && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let pI := DInterval.hullURat b.pL b.pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let loI0 := DInterval.ofURat b.lamL
    let hiI0 := DInterval.ofURat b.lamU
    let alI0 := DInterval.ofURat b.alL
    let ahI0 := DInterval.ofURat b.alU
    let alphaI0 := DInterval.hullURat b.alL b.alU
    match stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loI0.lo hiI0.hi with
    | .fail => false
    | .emptyTheta =>
      match cert.mode with
      | .emptyThetaVar => true
      | _ => false
    | .emptyBetaVar =>
      match cert.mode with
      | .emptyBetaVar => true
      | _ => false
    | .emptyBetaAlpha =>
      match cert.mode with
      | .emptyBetaAlpha => true
      | _ => false
    | .emptyAlloc =>
      match cert.mode with
      | .emptyAllocVar => true
      | _ => false
    | .ok loS hiS alI ahI alphaI =>
      if !SInt.ble SInt.zero loS || !SInt.ble loS hiS then false
      else
        let loI : DInterval := ⟨loS, SInt.max loS (SInt.min hiS loI0.hi)⟩
        let hiI : DInterval := ⟨SInt.min hiS (SInt.max loS hiI0.lo), hiS⟩
        let lamI : DInterval := ⟨loS, hiS⟩
        let sI := DInterval.divNat lamI spec.n
        let ulI := DInterval.ofSRat uL
        let uhI := DInterval.ofSRat uU
        match DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩),
              DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
        | some srLoD, some srHiD =>
          let srLo := srLoD.lo
          let srHi := srHiD.hi
          if !SInt.ble ulI.lo uhI.hi then false
          else
            let sr : DInterval := ⟨srLo, srHi⟩
            if !sr.posGuard then false
            else
              let hRaw := DInterval.divPos
                (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                  (DInterval.mulNat spec.n pI)) sr
              let hmHi := (DInterval.ofURat spec.hMinus).hi
              let hpHi := (DInterval.ofURat spec.hPlus).hi
              let hlS := SInt.max hRaw.lo (SInt.negate hmHi)
              let hhS := SInt.min hRaw.hi hpHi
              match cert.mode with
              | .emptyPhase => SInt.blt hhS hlS
              | _ =>
                if !SInt.ble hlS hhS then false
                else
                  match quadraticCapFiniteDI spec.n spec.dCap spec.quads ⟨hlS, hhS⟩ with
                  | none => false
                  | some dCapS =>
                    match cert.mode with
                    | .emptyNegBudget => SInt.blt dCapS SInt.zero
                    | _ =>
                      if !SInt.ble SInt.zero dCapS then false
                      else
                        checkSlimLeafStage3DI ownZs incZs mgfHorizon useCent spec k b cert
                          plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI
                          srLo srHi dCapS
        | _, _ => false

private theorem incomingPerCountNDI_eq_slimCerts (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountNDI n k pl pu plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountSlimNDI [2, 3, 4, 6, 8] n n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountNDI incomingPerCountSlimNDI
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  have hsel : ∀ (prods : List IncMgfProd) (rem j : Nat), j + rem ≤ n + 1 →
      incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods rem j =
        incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (fun idx => if Nat.ble (Nat.sub idx k) n then prods else []) rem j := by
    intro prods rem
    induction rem with
    | zero => intros; rfl
    | succ rem' ih =>
      intro j hj
      unfold incomingLoopNDI incomingLoopSelNDI
      dsimp only
      have hle : Nat.ble (Nat.sub j k) n = true := Nat.ble_eq_true_of_le (by change j - k ≤ n; omega)
      rw [hle, ih (Nat.add j 1) (by change (j + 1) + rem' ≤ n + 1; omega)]
      simp only [↓reduceIte]
      convert rfl
  by_cases hg : (nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo) = true
  · simp only [hg, ↓reduceIte]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => rfl
    | some prods =>
      dsimp only
      by_cases hkn : k ≤ n
      · rw [hsel prods (Nat.sub n k) (Nat.add k 1) (by change (k + 1) + (n - k) ≤ n + 1; omega)]
        convert rfl
      · have h0 : Nat.sub n k = 0 := by change n - k = 0; omega
        rw [h0]; rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]

private theorem checkFiniteLeafStage4DI_eq_slim (spec : FiniteCountSpec) (k : Nat) (pL pU : URat)
    (mode : FiniteLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) :
    checkFiniteLeafStage4DI spec k pL pU mode
        plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS =
      checkSlimLeafStage4DI [2, 4, 6, 8] [2, 3, 4, 6, 8] spec.n true spec k pL pU mode
        plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS := by
  unfold checkFiniteLeafStage4DI checkSlimLeafStage4DI
  have hown : ∀ (hiI' qLo' plLo' a1Pt' : DInterval),
      ownMgfUpperNDI spec.n k hiI' qLo' plLo' o0 a1Pt' alI ahI uhI =
        ownMgfUpperListNDI [2, 4, 6, 8] spec.n k hiI' qLo' plLo' o0 a1Pt' alI ahI uhI :=
    fun _ _ _ _ => rfl
  simp only [hown, incomingPerCountNDI_eq_slimCerts, ↓reduceIte]
  set nVl := DInterval.mulNat spec.n vlLo
  set nVh := DInterval.mulNat spec.n vhHi
  set a1Pt : DInterval := ⟨a1S, a1S⟩
  set numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat spec.n puI)
  set denNorm : DInterval :=
    if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
    else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
    else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
  cases incomingPerCountSlimNDI [2, 3, 4, 6, 8] spec.n spec.n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
      ulI uhI s0 s1 o0 a1Pt nVl nVh with
  | none => convert rfl
  | some iq =>
    rcases iq with ⟨i1, i2, i3, i4⟩
    cases normalLowerAnyDI numNorm denNorm with
    | none => convert rfl
    | some nl =>
      cases centeredBinomGaussNDI spec.n k pL pU plI puI pI loI hiI ulI nVl nVh <;> convert rfl

private theorem checkFiniteLeafStage3DI_eq_slim (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift)
    (cert : FiniteLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) :
    checkFiniteLeafStage3DI spec k b cert
        plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS =
      checkSlimLeafStage3DI [2, 4, 6, 8] [2, 3, 4, 6, 8] spec.n true spec k b cert
        plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS := by
  unfold checkFiniteLeafStage3DI checkSlimLeafStage3DI
  simp only [checkFiniteLeafStage4DI_eq_slim]
  convert rfl

private theorem checkFiniteLeafDI_eq_slim (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift)
    (cert : FiniteLeafCert) :
    checkFiniteLeafDI spec k b cert =
      checkSlimLeafDI [2, 4, 6, 8] [2, 3, 4, 6, 8] spec.n true spec k b cert := by
  unfold checkFiniteLeafDI checkSlimLeafDI
  simp only [checkFiniteLeafStage3DI_eq_slim]
  convert rfl

section IrreducibleCountSoundness

attribute [local irreducible]
  bernstein4BoundsDI
  buildGeneralLeafPlanesDI buildLeafQuarticBaseBNDI
  binomNTermDI binomNMassBoundsDI binomNCumHiAux
  inwardMinDI applyMonoSharpCutsDI applySharpCutsDI boxSharpLowerDI
  sharpGatesPosDI sharpLowerDI quadraticCapFiniteDI
  stage1ContractDI
  ownMgfUpperNDI incomingPerCountNDI normalLowerAnyDI centeredBinomGaussNDI ownCdfSingleNDI
  ownMgfUpperListNDI incomingPerCountSlimNDI
  boundedCubicLoDI cubicUpperHiDI
  checkDualEmptyDI evalDualLinearHiDI evalCoupledBernsteinNHi checkNormPieceN
  sigma10DI quarticKDI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

private theorem checkFiniteUpperS_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) {H u : ℝ}
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {cap_r : ℝ} (hcap_nn : 0 ≤ cap_r)
    {capDI : DInterval} (hcapDI : capDI.mem cap_r)
    {multHiS bkLo cumBkHi upS incS normLoS centHiS : SInt}
    (hmult_ge : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P ≤ multHiS.toReal)
    (hbk_nn : 0 ≤ bkLo.toReal) (hbk_le : bkLo.toReal ≤ signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k)
    (hup_b : 1 - upS.toReal ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hcum_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) ≤ cumBkHi.toReal)
    {ul : ℝ}
    (hnorm_b : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt (n : ℝ) * signScaleH P)))
    (hcent_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤ centHiS.toReal)
    (hinc_tot : (∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      incS.toReal -
        gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt (n : ℝ) * signScaleH P)))
    (hok : (let one := DInterval.ofNat 1
            let ownLossLo :=
              (DInterval.mul ⟨bkLo, bkLo⟩ ⟨SInt.sub one.lo upS, SInt.sub one.lo upS⟩).lo
            let d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
            let d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
            let diff := SInt.maxZero (SInt.min d1 d2)
            let sc := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨diff, diff⟩).hi
            SInt.ble sc capDI.lo) = true) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) ≤ cap_r := by
  dsimp only at hok
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hscore_pos_mult : 0 < Real.sqrt (n : ℝ) / thirdAbsoluteMoment P :=
    div_pos (Real.sqrt_pos.mpr hn_pos) hP.thirdAbsoluteMoment_pos
  set one := DInterval.ofNat 1
  set ownLossLo := (DInterval.mul ⟨bkLo, bkLo⟩ ⟨SInt.sub one.lo upS, SInt.sub one.lo upS⟩).lo
  set d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
  set d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
  set diffFast := SInt.maxZero (SInt.min d1 d2)
  have hown_le : ownLossLo.toReal ≤
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
          (Mixture.positiveSignNoise P) n).real
          {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    have hm := DInterval.mem_mul (ptF_mem bkLo) (ptF_mem (SInt.sub one.lo upS))
    rw [SInt.toReal_sub, DInterval.toReal_ofNat_lo, Nat.cast_one] at hm
    rcases le_or_gt 0 (1 - upS.toReal) with hc_nn | hc_neg
    · exact hm.1.trans (mul_le_mul hbk_le hup_b hc_nn (hbk_nn.trans hbk_le))
    · exact hm.1.trans ((mul_nonpos_of_nonneg_of_nonpos hbk_nn hc_neg.le).trans
        (mul_nonneg (hbk_nn.trans hbk_le) measureReal_nonneg))
  have hraw_count := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
  change rawSumCDF P n H ≤
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
    signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k *
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} +
    ∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))} at hraw_count
  have hH_sr : H / Real.sqrt (n : ℝ) =
      ((k : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt (n : ℝ) * signScaleH P) := by
    field_simp [(signScaleH_pos hP).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    linarith only [hku]
  have hdiff_le : rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤ diffFast.toReal := by
    rw [hH_sr]
    dsimp [diffFast, d1, d2]
    simp only [SInt.toReal_maxZero, SInt.toReal_min, SInt.toReal_sub, SInt.toReal_add]
    refine le_trans ?_ (le_max_right 0 _)
    exact le_min
      (by linarith only [hraw_count, hcum_b, hown_le, hinc_tot, hnorm_b])
      (by linarith only [hraw_count, hcent_b, hown_le, hinc_tot])
  have hble := (SInt.ble_iff_toReal_le _ _).mp hok
  have hm := DInterval.mem_mul (ptF_mem multHiS) (ptF_mem diffFast)
  rcases le_or_gt (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) 0 with hd_np | hd_pos
  · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
  · exact (mul_le_mul hmult_ge hdiff_le hd_pos.le
      (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))

private theorem checkFiniteLeafStage4ModeDI_sound {spec : FiniteCountSpec}
    (hn : 1 ≤ spec.n)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H ul uh u a0 a1 : ℝ}
    (hrhoHi_v : spec.rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    {k : Nat} (hk : k ≤ spec.n) {pL pU : URat} {mode : FiniteLeafMode}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hu_box : u ∈ Icc ul uh)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI vlI vhI sI ulI uhI s0 s1 vInt h3HiD h3LoD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS c0uS c1uS bkLo cumBkHi cheapS
     incS incLeftS incLipS gaussLipS normLoS centHiS : SInt}
    (hplI : plI.mem pL.toReal) (hpuI : puI.mem pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem ul) (huhI : uhI.mem uh)
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0_m : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1_m : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal) (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_pg : (⟨h3HiD.hi, h3HiD.hi⟩ : DInterval).posGuard = true)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hc0u : cubicUpperHiDI s0 o0S = some c0uS)
    (hc1u : cubicUpperHiDI s1 o1S = some c1uS)
    (hh3L : DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) 3) =
      some h3LoD)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hvInt_m : vInt.mem (Mixture.signCountVariance P spec.n k))
    (hbk_nn : 0 ≤ bkLo.toReal)
    (hbk_le : bkLo.toReal ≤ signBinomWeight spec.n (P (Ioi (0 : ℝ)) : ℝ) k)
    (hcheap_b : 1 - cheapS.toReal ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) spec.n).real
        {ω | u < commonNoiseSum spec.n k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hcum_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight spec.n (P (Ioi (0 : ℝ)) : ℝ) j) ≤
      cumBkHi.toReal)
    (hnorm_b : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + ul - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt (spec.n : ℝ) * signScaleH P)))
    (hcent_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight spec.n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + ul - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (spec.n : ℝ) * signScaleH P)) ≤ centHiS.toReal)
    (hinc_tot : (∑ j ∈ Finset.Ico (k + 1) (spec.n + 1),
      signBinomWeight spec.n (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
          (Mixture.positiveSignNoise P) spec.n).real
          {ω | commonNoiseSum spec.n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (spec.n : ℝ) * signScaleH P)) ≤
      incS.toReal -
        gaussianCDF (((k : ℝ) + ul - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt (spec.n : ℝ) * signScaleH P)))
    (hinc_aff : (∑ j ∈ Finset.Ico (k + 1) (spec.n + 1),
      signBinomWeight spec.n (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
          (Mixture.positiveSignNoise P) spec.n).real
          {ω | commonNoiseSum spec.n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (spec.n : ℝ) * signScaleH P)) ≤
      incLeftS.toReal -
        gaussianCDF (((k : ℝ) + ul - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt (spec.n : ℝ) * signScaleH P)) +
        (incLipS.toReal - gaussLipS.toReal) * (u - ul))
    (hleaf : checkFiniteLeafStage4ModeDI spec k mode plI puI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩
      sI ulI uhI s0 s1 vInt ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ a0lS a0S a1S o0S o1S dS dCapS
      h3HiD.hi h3LoD.lo rhoLoS c0uS c1uS
      bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkFiniteLeafStage4ModeDI at hleaf
  dsimp only at hleaf
  cases hsqN : DInterval.sqrtChecked (DInterval.ofNat spec.n) with
  | none => rw [hsqN] at hleaf; simp at hleaf
  | some sqrtND =>
    rw [hsqN] at hleaf; dsimp only at hleaf
    set rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
    set h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
    by_cases hpg3 : (rhoLoPt.posGuard && h3LoPt.posGuard && sqrtND.posGuard) = true
    · simp only [hpg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
      simp only [Bool.and_eq_true] at hpg3
      rcases hpg3 with ⟨⟨hrho_pg, hh3L_pg⟩, _⟩
      have hn_pos : (0 : ℝ) < (spec.n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hrho_pos : 0 < rhoLoS.toReal := (DInterval.posGuard_iff rhoLoPt).mp hrho_pg
      have hsqN_m := DInterval.mem_sqrtChecked hsqN (DInterval.mem_ofNat spec.n)
      have hsqN_hi_nn : 0 ≤ sqrtND.hi.toReal := (Real.sqrt_nonneg (spec.n : ℝ)).trans hsqN_m.2
      set sqNHi : DInterval := ⟨sqrtND.hi, sqrtND.hi⟩
      set multHiS := (DInterval.divPos sqNHi rhoLoPt).hi
      set capDI := DInterval.ofURat spec.scoreCap
      set a0Pt : DInterval := ⟨a0S, a0S⟩
      set a1Pt : DInterval := ⟨a1S, a1S⟩
      set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
      set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
      set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
      set o0 : DInterval := ⟨o0S, o0S⟩
      set o1 : DInterval := ⟨o1S, o1S⟩
      have hcapDI := DInterval.mem_ofURat hcap_v
      have hmult_ge : Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P ≤ multHiS.toReal := by
        have hm := DInterval.mem_divPos hrho_pg (ptF_mem sqrtND.hi) (ptF_mem rhoLoS)
        have h1 : Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P ≤ sqrtND.hi.toReal / rhoLoS.toReal :=
          (div_le_div_of_nonneg_right hsqN_m.2 hP.thirdAbsoluteMoment_pos.le).trans
            (div_le_div_of_nonneg_left hsqN_hi_nn hrho_pos hrho_lo)
        exact h1.trans hm.2
      have hscore_pos_mult : 0 < Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P :=
        div_pos (Real.sqrt_pos.mpr hn_pos) hP.thirdAbsoluteMoment_pos
      have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
        filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
      have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
        filter_upwards [hbdd1] with x hx; exact ⟨by linarith only [hx.1, ha1_le], hx.2⟩
      cases mode with
      | emptyThetaVar => simp at hleaf
      | emptyBetaVar => simp at hleaf
      | emptyBetaAlpha => simp at hleaf
      | emptyAllocVar => simp at hleaf
      | emptyPhase => simp at hleaf
      | emptyNegBudget => simp at hleaf
      | emptyPhaseResource => simp at hleaf
      | emptySupportVar => simp at hleaf
      | emptySharpGap => simp at hleaf
      | emptySharpBox => simp at hleaf
      | emptyRhoUpper => simp at hleaf
      | emptyRhoBranch => simp at hleaf
      | emptyVarId => simp at hleaf
      | fast =>
        exact checkFiniteUpperS_sound hP hn hk hku hcap_nn hcapDI hmult_ge
          hbk_nn hbk_le hcheap_b hcum_b hnorm_b hcent_b hinc_tot hleaf
      | ownSingle bIdx =>
        dsimp only at hleaf
        cases hown : ownCdfSingleNDI spec.n k bIdx uhI s0 s1 o1S a0S a1S with
        | none => rw [hown] at hleaf; simp at hleaf
        | some upB =>
          rw [hown] at hleaf; dsimp only at hleaf
          have hIn0_a0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a0S.toReal := by
            filter_upwards [hbdd0S] with x hx; exact hx.2
          have hupB_b := ownCdfSingleNDI_sound hP hk hown huhI hu_box.2 hs0_m hs1_m
            (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le) ho1_pos.le hIn0_a0S hbdd1S
          have hmin_b : 1 - (SInt.min cheapS upB).toReal ≤
              (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
                (Mixture.positiveSignNoise P) spec.n).real
                {ω | u < commonNoiseSum spec.n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
            rw [SInt.toReal_min]
            rcases min_cases cheapS.toReal upB.toReal with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
              rw [heq] <;> assumption
          exact checkFiniteUpperS_sound hP hn hk hku hcap_nn hcapDI hmult_ge
            hbk_nn hbk_le hmin_b hcum_b hnorm_b hcent_b hinc_tot hleaf
      | emptyJointCubics ws =>
        exfalso
        dsimp only at hleaf
        cases hxl : boundedCubicLoDI s0 o0S with
        | none => rw [hxl] at hleaf; simp at hleaf
        | some xlS =>
          rw [hxl] at hleaf
          cases hxh : cubicUpperHiDI s0 a0S with
          | none => rw [hxh] at hleaf; simp at hleaf
          | some xhS =>
            rw [hxh] at hleaf
            cases hyl : boundedCubicLoDI s1 a1S with
            | none => rw [hyl] at hleaf; simp at hleaf
            | some ylS =>
              rw [hyl] at hleaf
              cases hyh : cubicUpperHiDI s1 o1S with
              | none => rw [hyh] at hleaf; simp at hleaf
              | some yhS =>
                rw [hyh] at hleaf; dsimp only at hleaf
                by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS) = true
                · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                  rcases hplB : buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1
                      o0 o1 h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS
                      xlS xhS ylS yhS c0uS c1uS with ⟨planes, _⟩
                  rw [hplB] at hleaf; dsimp only at hleaf
                  obtain ⟨hm0_m, hm1_m, _, _, _, hplanes_v⟩ :=
                    finite_leaf_planes_sound hP hrhoHi_v hρ_hi hp_box hplI hpuI
                      hvl_nn hvl hvh hvh_q hsI hs0_nn hs0_m hs1_nn hs1_m
                      ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                      hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hhp
                      hxl hxh hyl hyh hc0u hc1u hh3L hh3L_pg hplB
                  exact checkDualEmptyDI_sound hm0_m hm1_m hplanes_v hleaf
                · simp [hxy_g] at hleaf
      | coupledZero aa20 =>
        dsimp only at hleaf
        by_cases haa_g : (Nat.ble 1 aa20 && quarticKDI.posGuard) = true
        · simp only [haa_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          simp only [Bool.and_eq_true] at haa_g
          set aa := DInterval.ofURat ⟨aa20, 20⟩
          set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          cases hdQ_pg : denomQ.posGuard with
          | false => rw [hdQ_pg] at hleaf; simp at hleaf
          | true =>
            simp only [hdQ_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
            cases hxl : boundedCubicLoDI s0 o0S with
            | none => rw [hxl] at hleaf; simp at hleaf
            | some xlS =>
              rw [hxl] at hleaf
              cases hxh : cubicUpperHiDI s0 a0S with
              | none => rw [hxh] at hleaf; simp at hleaf
              | some xhS =>
                rw [hxh] at hleaf
                cases hyl : boundedCubicLoDI s1 a1S with
                | none => rw [hyl] at hleaf; simp at hleaf
                | some ylS =>
                  rw [hyl] at hleaf
                  cases hyh : cubicUpperHiDI s1 o1S with
                  | none => rw [hyh] at hleaf; simp at hleaf
                  | some yhS =>
                    rw [hyh] at hleaf; dsimp only at hleaf
                    by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS) = true
                    · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                      obtain ⟨_, ho0_z, ho0_lo, ha0S_z, ha0S_hi, _, _, _, _, _⟩ :=
                        bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
                          ho0_pos.le (ha0_nn.trans ha0_in.2) hbdd0S
                      obtain ⟨_, ha1S_z, ha1S_lo, ho1_z, ho1_hi, _, _, _, _, _⟩ :=
                        bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
                          (ha1_nn.trans ha1_le) ho1_pos.le hbdd1S
                      have hm0_m : (⟨xlS, xhS⟩ : DInterval).mem
                          (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) :=
                        ⟨boundedCubicLoDI_sound hxl hs0_m (hs0_nn.trans hs0_m.1) ho0_z ho0_lo,
                         cubicUpperHiDI_sound hxh hs0_m (hs0_nn.trans hs0_m.1) ha0S_z ha0S_hi⟩
                      have hm1_m : (⟨ylS, yhS⟩ : DInterval).mem
                          (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) :=
                        ⟨boundedCubicLoDI_sound hyl hs1_m (hs1_nn.trans hs1_m.1) ha1S_z ha1S_lo,
                         cubicUpperHiDI_sound hyh hs1_m (hs1_nn.trans hs1_m.1) ho1_z ho1_hi⟩
                      obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                        leaf_quartic_bernsteinN_bound hP hn hk (Nat.le_of_ble_eq_true haa_g.1) hku
                          hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                          hulI huhI hu_box hs0_m hs1_m hvInt_m
                          ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                          hbdd0S hbdd1S hdQ_pg
                      have hnil_v : PlaneListValid
                          (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P)
                          (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) [] :=
                        fun _ h => by cases h
                      have hstep_le := evalCoupledBernsteinNHi_sound (dw := ⟨[], [], [], [], []⟩)
                        hm0_m hm1_m hnil_v hb_le hcxy_m
                      have hdiff_mc := hbern_le.trans
                        (bernsteinExpansion4_le_of_forall_le hstep_le ht_mem)
                      have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
                      rcases le_or_gt
                          (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) 0
                          with hd_np | hd_pos
                      · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                      · set baseB := buildLeafQuarticBaseBNDI spec.n k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        set mc := evalCoupledBernsteinNHi spec.n k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                          [] baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ ⟨[], [], [], [], []⟩
                        have hmp_ge :
                            rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ)) ≤
                              (SInt.maxZero mc).toReal := by
                          rw [SInt.toReal_maxZero]; exact hdiff_mc.trans (le_max_right 0 _)
                        have hm := DInterval.mem_mul (ptF_mem multHiS) (ptF_mem (SInt.maxZero mc))
                        exact (mul_le_mul hmult_ge hmp_ge hd_pos.le
                          (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))
                    · simp [hxy_g] at hleaf
        · simp [haa_g] at hleaf
      | coupled aa20 dw =>
        dsimp only at hleaf
        by_cases haa_g : (Nat.ble 1 aa20 && quarticKDI.posGuard) = true
        · simp only [haa_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          simp only [Bool.and_eq_true] at haa_g
          set aa := DInterval.ofURat ⟨aa20, 20⟩
          set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          cases hdQ_pg : denomQ.posGuard with
          | false => rw [hdQ_pg] at hleaf; simp at hleaf
          | true =>
            simp only [hdQ_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
            cases hxl : boundedCubicLoDI s0 o0S with
            | none => rw [hxl] at hleaf; simp at hleaf
            | some xlS =>
              rw [hxl] at hleaf
              cases hxh : cubicUpperHiDI s0 a0S with
              | none => rw [hxh] at hleaf; simp at hleaf
              | some xhS =>
                rw [hxh] at hleaf
                cases hyl : boundedCubicLoDI s1 a1S with
                | none => rw [hyl] at hleaf; simp at hleaf
                | some ylS =>
                  rw [hyl] at hleaf
                  cases hyh : cubicUpperHiDI s1 o1S with
                  | none => rw [hyh] at hleaf; simp at hleaf
                  | some yhS =>
                    rw [hyh] at hleaf; dsimp only at hleaf
                    by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS) = true
                    · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                      rcases hplB : buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1
                          o0 o1 h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS
                          xlS xhS ylS yhS c0uS c1uS with ⟨planes, _⟩
                      rw [hplB] at hleaf; dsimp only at hleaf
                      obtain ⟨hm0_m, hm1_m, _, _, _, hplanes_v⟩ :=
                        finite_leaf_planes_sound hP hrhoHi_v hρ_hi hp_box hplI hpuI
                          hvl_nn hvl hvh hvh_q hsI hs0_nn hs0_m hs1_nn hs1_m
                          ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                          hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hhp
                          hxl hxh hyl hyh hc0u hc1u hh3L hh3L_pg hplB
                      obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                        leaf_quartic_bernsteinN_bound hP hn hk (Nat.le_of_ble_eq_true haa_g.1) hku
                          hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                          hulI huhI hu_box hs0_m hs1_m hvInt_m
                          ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                          hbdd0S hbdd1S hdQ_pg
                      have hstep_le := evalCoupledBernsteinNHi_sound (dw := dw)
                        hm0_m hm1_m hplanes_v hb_le hcxy_m
                      have hdiff_mc := hbern_le.trans
                        (bernsteinExpansion4_le_of_forall_le hstep_le ht_mem)
                      have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
                      rcases le_or_gt
                          (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) 0
                          with hd_np | hd_pos
                      · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                      · set baseB := buildLeafQuarticBaseBNDI spec.n k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        set mc := evalCoupledBernsteinNHi spec.n k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                          planes baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ dw
                        have hmp_ge :
                            rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ)) ≤
                              (SInt.maxZero mc).toReal := by
                          rw [SInt.toReal_maxZero]; exact hdiff_mc.trans (le_max_right 0 _)
                        have hm := DInterval.mem_mul (ptF_mem multHiS) (ptF_mem (SInt.maxZero mc))
                        exact (mul_le_mul hmult_ge hmp_ge hd_pos.le
                          (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))
                    · simp [hxy_g] at hleaf
        · simp [haa_g] at hleaf
      | normalized aa20 p1 p2 =>
        dsimp only at hleaf
        by_cases haa_g : (Nat.ble 1 aa20 && quarticKDI.posGuard) = true
        · simp only [haa_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          simp only [Bool.and_eq_true] at haa_g
          set aa := DInterval.ofURat ⟨aa20, 20⟩
          set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          cases hdQ_pg : denomQ.posGuard with
          | false => rw [hdQ_pg] at hleaf; simp at hleaf
          | true =>
            simp only [hdQ_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
            cases hxl : boundedCubicLoDI s0 o0S with
            | none => rw [hxl] at hleaf; simp at hleaf
            | some xlS =>
              rw [hxl] at hleaf
              cases hxh : cubicUpperHiDI s0 a0S with
              | none => rw [hxh] at hleaf; simp at hleaf
              | some xhS =>
                rw [hxh] at hleaf
                cases hyl : boundedCubicLoDI s1 a1S with
                | none => rw [hyl] at hleaf; simp at hleaf
                | some ylS =>
                  rw [hyl] at hleaf
                  cases hyh : cubicUpperHiDI s1 o1S with
                  | none => rw [hyh] at hleaf; simp at hleaf
                  | some yhS =>
                    rw [hyh] at hleaf; dsimp only at hleaf
                    by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS) = true
                    · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                      rcases hplB : buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1
                          o0 o1 h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS
                          xlS xhS ylS yhS c0uS c1uS with ⟨planes, offsetLoS⟩
                      rw [hplB] at hleaf; dsimp only at hleaf
                      simp only [Bool.and_eq_true] at hleaf
                      rcases hleaf with ⟨hok1, hok2⟩
                      obtain ⟨hm0_m, hm1_m, hcxRho_m, hcyRho_m, hoffset_le, hplanes_v⟩ :=
                        finite_leaf_planes_sound hP hrhoHi_v hρ_hi hp_box hplI hpuI
                          hvl_nn hvl hvh hvh_q hsI hs0_nn hs0_m hs1_nn hs1_m
                          ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                          hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hhp
                          hxl hxh hyl hyh hc0u hc1u hh3L hh3L_pg hplB
                      obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                        leaf_quartic_bernsteinN_bound hP hn hk (Nat.le_of_ble_eq_true haa_g.1) hku
                          hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                          hulI huhI hu_box hs0_m hs1_m hvInt_m
                          ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                          hbdd0S hbdd1S hdQ_pg
                      set one := DInterval.ofNat 1
                      set pm := (pL.toReal + pU.toReal) / 2
                      set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
                      set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
                      set L_rho := -(1 - pm) * m0 + pm * m1
                      set pmI := DInterval.divNat (DInterval.add plI puI) 2
                      set swI := DInterval.sub (DInterval.mul h3HiPt rhoLoPt) ⟨offsetLoS, offsetLoS⟩
                      have hsw_m : swI.mem (h3HiD.hi.toReal * rhoLoS.toReal - offsetLoS.toReal) :=
                        DInterval.mem_sub
                          (DInterval.mem_mul (ptF_mem h3HiD.hi) (ptF_mem rhoLoS))
                          (ptF_mem offsetLoS)
                      rcases le_or_gt
                          (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) 0
                          with hd_np | hd_pos
                      · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                      · rcases le_total L_rho (h3HiD.hi.toReal * rhoLoS.toReal - offsetLoS.toReal)
                            with hpiece1 | hpiece2
                        · have hp1_valid : PlaneListValid m0 m1
                              (planes ++ [(DInterval.neg (DInterval.sub one pmI), pmI,
                                ⟨swI.hi, swI.hi⟩)]) := by
                            refine PlaneListValid.append hplanes_v ?_
                            intro pl hpl
                            rcases List.mem_singleton.mp hpl with rfl
                            exact ⟨-(1 - pm), pm, swI.hi.toReal, hcxRho_m, hcyRho_m,
                              ptF_mem swI.hi, by dsimp [L_rho] at hpiece1; linarith only [hpiece1, hsw_m.2]⟩
                          cases p1 with
                          | empty ws =>
                            exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp1_valid hok1)
                          | active dw =>
                            have hall := checkNormPieceN_sound_false hok1 hm0_m hm1_m hp1_valid
                              hsqN_hi_nn (ptF_mem sqrtND.hi) hcapDI hb_le hcxy_m
                            have hsum_le := bernsteinExpansion4_le_of_forall_le
                              (fun i => le_of_sub_nonpos (hall i)) ht_mem
                            have hmul_sum : sqrtND.hi.toReal *
                                (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤
                                spec.scoreCap.toReal * rhoLoS.toReal := by
                              have hm := mul_le_mul_of_nonneg_left hbern_le hsqN_hi_nn
                              dsimp only at hm
                              have h2 : ∀ (f : Fin 5 → ℝ),
                                  sqrtND.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                    ∑ i : Fin 5, (sqrtND.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                              rw [h2] at hm
                              linarith only [hm, hsum_le]
                            rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
                            calc
                              Real.sqrt (spec.n : ℝ) *
                                  (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ)))
                                ≤ sqrtND.hi.toReal *
                                    (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) :=
                                  mul_le_mul_of_nonneg_right hsqN_m.2 hd_pos.le
                              _ ≤ spec.scoreCap.toReal * rhoLoS.toReal := hmul_sum
                              _ ≤ spec.scoreCap.toReal * thirdAbsoluteMoment P :=
                                  mul_le_mul_of_nonneg_left hrho_lo hcap_nn
                        · have hp2_valid : PlaneListValid m0 m1
                              (planes ++ [(DInterval.neg (DInterval.neg (DInterval.sub one pmI)),
                                DInterval.neg pmI, ⟨SInt.negate swI.lo, SInt.negate swI.lo⟩)]) := by
                            refine PlaneListValid.append hplanes_v ?_
                            intro pl hpl
                            rcases List.mem_singleton.mp hpl with rfl
                            refine ⟨1 - pm, -pm, (SInt.negate swI.lo).toReal,
                              by simpa using DInterval.mem_neg hcxRho_m,
                              DInterval.mem_neg hcyRho_m, ptF_mem (SInt.negate swI.lo), ?_⟩
                            rw [SInt.toReal_negate]; dsimp [L_rho] at hpiece2
                            linarith only [hpiece2, hsw_m.1,
                              show (1 - pm) * m0 + -pm * m1 = -(-(1 - pm) * m0 + pm * m1) by ring]
                          cases p2 with
                          | empty ws =>
                            exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp2_valid hok2)
                          | active dw =>
                            set invH3 := DInterval.invPos h3HiPt
                            set c_r := capDI.lo.toReal * invH3.lo.toReal
                            have hcDen_m : (DInterval.mul ⟨capDI.lo, capDI.lo⟩
                                ⟨invH3.lo, invH3.lo⟩).mem c_r :=
                              DInterval.mem_mul (ptF_mem capDI.lo) (ptF_mem invH3.lo)
                            have hall := checkNormPieceN_sound_true hok2 hm0_m hm1_m hp2_valid
                              hsqN_hi_nn (ptF_mem sqrtND.hi) hcDen_m hcxRho_m hcyRho_m hb_le hcxy_m
                            have hsum_le := bernsteinExpansion4_le_of_forall_le
                              (fun i => le_of_sub_nonpos (hall i)) ht_mem
                            have hmul_sum : sqrtND.hi.toReal *
                                (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤
                                c_r * (offsetLoS.toReal + L_rho) := by
                              have hm := mul_le_mul_of_nonneg_left hbern_le hsqN_hi_nn
                              dsimp only at hm
                              have h2 : ∀ (f : Fin 5 → ℝ),
                                  sqrtND.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                    ∑ i : Fin 5, (sqrtND.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                              rw [h2] at hm
                              dsimp [L_rho]; linarith only [hm, hsum_le,
                                show -(1 - pm) * m0 + pm * m1 = (-(1 - pm)) * m0 + pm * m1 by ring]
                            have hh3Hi_pos : 0 < h3HiD.hi.toReal :=
                              (DInterval.posGuard_iff h3HiPt).mp hh3_pg
                            have hinv_m := DInterval.mem_invPos hh3_pg (ptF_mem h3HiD.hi)
                            have hc_le : c_r ≤ spec.scoreCap.toReal * (1 / h3HiD.hi.toReal) :=
                              mul_le_mul hcapDI.1 hinv_m.1 (nonnegDI_invPosF h3HiPt).lo_nonneg hcap_nn
                            have hden_nn : 0 ≤ offsetLoS.toReal + L_rho := by
                              have : 0 < h3HiD.hi.toReal * rhoLoS.toReal := mul_pos hh3Hi_pos hrho_pos
                              linarith only [hpiece2, this]
                            have hden_le : offsetLoS.toReal + L_rho ≤
                                thirdAbsoluteMoment P * h3HiD.hi.toReal :=
                              hoffset_le.trans (mul_le_mul_of_nonneg_left hh3_hi
                                hP.thirdAbsoluteMoment_pos.le)
                            have hc_prod : c_r * (offsetLoS.toReal + L_rho) ≤
                                spec.scoreCap.toReal * thirdAbsoluteMoment P := by
                              calc
                                c_r * (offsetLoS.toReal + L_rho)
                                  ≤ (spec.scoreCap.toReal * (1 / h3HiD.hi.toReal)) *
                                      (thirdAbsoluteMoment P * h3HiD.hi.toReal) :=
                                    mul_le_mul hc_le hden_le hden_nn (mul_nonneg hcap_nn (by positivity))
                                _ = spec.scoreCap.toReal * thirdAbsoluteMoment P := by
                                    field_simp [hh3Hi_pos.ne']
                            rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
                            calc
                              Real.sqrt (spec.n : ℝ) *
                                  (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ)))
                                ≤ sqrtND.hi.toReal *
                                    (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) :=
                                  mul_le_mul_of_nonneg_right hsqN_m.2 hd_pos.le
                              _ ≤ c_r * (offsetLoS.toReal + L_rho) := hmul_sum
                              _ ≤ spec.scoreCap.toReal * thirdAbsoluteMoment P := hc_prod
                    · simp [hxy_g] at hleaf
        · simp [haa_g] at hleaf
    · simp [hpg3] at hleaf

attribute [local irreducible] checkFiniteLeafStage4ModeDI

private theorem checkSlimLeafStage4DI_sound {ownZs incZs : List Nat} {mgfHorizon : Nat} {useCent : Bool}
    {spec : FiniteCountSpec}
    (hn : 1 ≤ spec.n)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H lo_r hi_r al_r ah_r α ul uh u a0 a1 : ℝ}
    (hrhoHi_v : spec.rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    {k : Nat} (hk : k ≤ spec.n) {pL pU : URat} {mode : FiniteLeafMode}
    (hpLp : pL.pos = true) (hpLv : pL.valid = true) (hpUv : pU.valid = true)
    (hpLU : pL.toReal ≤ pU.toReal) (hpU99 : pU.toReal ≤ 99 / 100)
    (hlo_nn : 0 ≤ lo_r) (hal0 : 0 ≤ al_r) (hah1 : ah_r ≤ 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hlam_box : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc lo_r hi_r)
    (hα_box : α ∈ Icc al_r ah_r)
    (hu_box : u ∈ Icc ul uh)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 h3HiD h3LoD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS c0uS c1uS : SInt} {vL vU : ℝ}
    (hplI : plI.mem pL.toReal) (hpuI : puI.mem pU.toReal)
    (hpI_all : ∀ x ∈ Icc pL.toReal pU.toReal, pI.mem x)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_all : ∀ x ∈ Icc pL.toReal pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hloI : loI.mem lo_r) (hhiI : hiI.mem hi_r)
    (hlamI : lamI.mem ((spec.n : ℝ) * Mixture.signNoiseBudget P))
    (halI : alI.mem al_r) (hahI : ahI.mem ah_r)
    (halphaI : alphaI.mem α)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem ul) (huhI : uhI.mem uh)
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0_m : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1_m : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal) (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hOut0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x)
    (hB0_in : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a0)
    (hB1_in : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x)
    (hOut1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_pg : (⟨h3HiD.hi, h3HiD.hi⟩ : DInterval).posGuard = true)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hc0u : cubicUpperHiDI s0 o0S = some c0uS)
    (hc1u : cubicUpperHiDI s1 o1S = some c1uS)
    (hh3L : DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) 3) =
      some h3LoD)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hst4 : checkSlimLeafStage4DI ownZs incZs mgfHorizon useCent spec k pL pU mode
      plI puI pI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩ loI hiI lamI alI ahI alphaI ulI uhI
      sI s0 s1 ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ a0lS a0S a1S o0S o1S dS dCapS
      h3HiD.hi h3LoD.lo rhoLoS c0uS c1uS = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkSlimLeafStage4DI at hst4
  dsimp only at hst4
  set n := spec.n
  have hn_pos_n : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_n
  set one := DInterval.ofNat 1
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
  set nVl := DInterval.mulNat n vlLo
  set nVh := DInterval.mulNat n vhHi
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  cases hnV_pg : nV.posGuard with
  | false => rw [hnV_pg] at hst4; simp at hst4
  | true =>
    simp only [hnV_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst4
    set p := (P (Ioi (0 : ℝ)) : ℝ)
    set s := Mixture.signNoiseBudget P
    set lam := (n : ℝ) * s
    set sr := Real.sqrt (n : ℝ) * signScaleH P
    set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    have hp_pos : 0 < p := (URat.toReal_pos_of_pos hpLp).trans_le hp_box.1
    have hq_pos : 0 < 1 - p := by linarith only [hp_box.2, hpU99]
    have hnVl_all : ∀ x ∈ Icc pL.toReal pU.toReal, (n : ℝ) * vlI.lo.toReal ≤ (n : ℝ) * (x * (1 - x)) := by
      intro x hx; exact mul_le_mul_of_nonneg_left (hvlI.1.trans (hv_all x hx).1) hn_pos.le
    have hnVh_all : ∀ x ∈ Icc pL.toReal pU.toReal, (n : ℝ) * (x * (1 - x)) ≤ (n : ℝ) * vhI.hi.toReal := by
      intro x hx; exact mul_le_mul_of_nonneg_left ((hv_all x hx).2.trans hvhI.2) hn_pos.le
    have hnVl_m : nVl.mem ((n : ℝ) * vlI.lo.toReal) := by
      simpa [nVl, vlLo] using DInterval.mem_mulNat n (ptF_mem vlI.lo)
    have hnVh_m : nVh.mem ((n : ℝ) * vhI.hi.toReal) := by
      simpa [nVh, vhHi] using DInterval.mem_mulNat n (ptF_mem vhI.hi)
    have hnV_m : nV.mem ((n : ℝ) * (p * (1 - p))) :=
      ⟨hnVl_m.1.trans (hnVl_all p hp_box), (hnVh_all p hp_box).trans hnVh_m.2⟩
    have hVk_id : Mixture.signCountVariance P n k =
        lam * (1 + ((k : ℝ) - (n : ℝ) * p) * (α - p) / ((n : ℝ) * (p * (1 - p)))) := by
      rw [Mixture.signCountVariance_eq_budget P n k hk]
      have hs_diff : s1_r - s0_r = s * (α - p) / (p * (1 - p)) := by
        have hs0_d : s0_r = (1 - α) * s / (1 - p) := by field_simp [hq_pos.ne']; linarith only [hα0]
        have hs1_d : s1_r = α * s / p := by field_simp [hp_pos.ne']; linarith only [hα1]
        rw [hs0_d, hs1_d]; field_simp [hp_pos.ne', hq_pos.ne']; ring
      rw [hs_diff]; dsimp [lam]; field_simp [hn_pos.ne', hp_pos.ne', hq_pos.ne']; ring
    set vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat n pI))
            (DInterval.sub alphaI pI)) nV))
    set vLo := SInt.maxZero vRaw.lo
    set vHi := vRaw.hi
    set vSum := DInterval.add (DInterval.mulNat (Nat.sub n k) s0) (DInterval.mulNat k s1)
    have hvRaw_m : vRaw.mem (Mixture.signCountVariance P n k) := by
      rw [hVk_id]
      exact DInterval.mem_mul hlamI
        (DInterval.mem_add (by simpa [one] using DInterval.mem_ofNat 1)
          (DInterval.mem_divPos hnV_pg
            (DInterval.mem_mul
              (DInterval.mem_sub (DInterval.mem_ofNat k) (DInterval.mem_mulNat n (hpI_all p hp_box)))
              (DInterval.mem_sub halphaI (hpI_all p hp_box))) hnV_m))
    have hvSum_m : vSum.mem (Mixture.signCountVariance P n k) := by
      unfold Mixture.signCountVariance
      exact DInterval.mem_add (DInterval.mem_mulNat (n - k) hs0_m) (DInterval.mem_mulNat k hs1_m)
    have hVk_nn : 0 ≤ Mixture.signCountVariance P n k := by
      unfold Mixture.signCountVariance
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
        (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
    have hvLo_le : vLo.toReal ≤ Mixture.signCountVariance P n k := by
      dsimp [vLo]; rw [SInt.toReal_maxZero]; exact max_le hVk_nn hvRaw_m.1
    split at hst4
    · exfalso
      simp only [Bool.or_eq_true] at hst4
      rcases hst4 with h1 | h2
      · have hlt := (SInt.blt_iff_toReal_lt vHi vSum.lo).mp h1
        linarith only [hvRaw_m.2, hvSum_m.1, hlt]
      · have hlt := (SInt.blt_iff_toReal_lt vSum.hi vLo).mp h2
        linarith only [hvLo_le, hvSum_m.2, hlt]
    · by_cases hv_ord : (SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) = true
      · simp only [hv_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst4
        set vInt : DInterval := ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩
        have hvInt_m : vInt.mem (Mixture.signCountVariance P n k) := by
          refine ⟨?_, ?_⟩
          · dsimp [vInt]; rw [SInt.toReal_max]; exact max_le hvLo_le hvSum_m.1
          · dsimp [vInt]; rw [SInt.toReal_min]; exact le_min hvRaw_m.2 hvSum_m.2
        set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
        set plLo : DInterval := ⟨plI.lo, plI.lo⟩
        set a1Pt : DInterval := ⟨a1S, a1S⟩
        set cheapS : SInt :=
          if SInt.blt uhI.hi SInt.zero then
            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
            let chCant := if denCh.posGuard then (DInterval.divPos vMaxPt denCh).hi else one.lo
            let chMgf := ownMgfUpperListNDI ownZs n k hiI qLo plLo ⟨o0S, o0S⟩ a1Pt alI ahI uhI
            SInt.min chCant chMgf
          else one.lo
        set numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
        set denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
        cases hinc : incomingPerCountSlimNDI incZs mgfHorizon n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
            ulI uhI s0 s1 ⟨o0S, o0S⟩ a1Pt nVl nVh with
        | none => rw [hinc] at hst4; simp at hst4
        | some incQuad =>
          rcases incQuad with ⟨incS, incLeftS, incLipS, gaussLipS⟩
          rw [hinc] at hst4
          cases hnorm : normalLowerAnyDI numNorm denNorm with
          | none => rw [hnorm] at hst4; simp at hst4
          | some normLoS =>
            rw [hnorm] at hst4; dsimp only at hst4
            set centOpt : Option SInt :=
              if useCent then
                centeredBinomGaussNDI n k pL pU plI puI pI loI hiI ulI nVl nVh
              else
                some (SInt.sub (binomNCumHiAux n plI (Nat.add k 1)) normLoS)
            cases hcent : centOpt with
            | none => rw [hcent] at hst4; simp at hst4
            | some centHiS =>
              rw [hcent] at hst4; dsimp only at hst4
              have hIn1_a1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x := by
                filter_upwards [hB1_in] with x hx; linarith only [hx, ha1_le]
              have hcheap_bound : 1 - cheapS.toReal ≤
                  μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
                have hWm : Measurable (fun ω : Fin n → ℝ × ℝ =>
                    commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)) :=
                  measurable_commonNoiseSum
                    (fun i => measurable_fst.comp (measurable_pi_apply i))
                    (fun i => measurable_snd.comp (measurable_pi_apply i)) k
                have hcompl := closedProbability_eq_one_sub_strict (μ := μ_pair) hWm u
                dsimp [cheapS]
                by_cases huh_neg : SInt.blt uhI.hi SInt.zero = true
                · simp only [huh_neg, ↓reduceIte, SInt.toReal_min]
                  have huh_lt0 : uhI.hi.toReal < 0 := by
                    have := (SInt.blt_iff_toReal_lt uhI.hi SInt.zero).mp huh_neg
                    rwa [SInt.toReal_zero] at this
                  have hu_lt0 : u < 0 := (hu_box.2.trans huhI.2).trans_lt huh_lt0
                  -- Cantelli bound:
                  have hcant_le :
                      μ_pair.real {ω | commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ≤ u} ≤
                        (if (DInterval.add ⟨vInt.hi, vInt.hi⟩ (DInterval.sq ⟨uhI.hi, uhI.hi⟩)).posGuard then
                          (DInterval.divPos ⟨vInt.hi, vInt.hi⟩
                            (DInterval.add ⟨vInt.hi, vInt.hi⟩ (DInterval.sq ⟨uhI.hi, uhI.hi⟩))).hi
                         else one.lo).toReal := by
                    split_ifs with hden_pg
                    · have hcant := prob_commonNoiseSum_le_cantelli
                        (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
                        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
                        (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
                        hk (hVk_nn.trans hvInt_m.2) hvInt_m.2 (neg_pos.mpr hu_lt0)
                      rw [neg_neg] at hcant
                      have huh_sq_pos : 0 < uhI.hi.toReal ^ 2 := by
                        rw [← neg_sq]; exact sq_pos_of_pos (neg_pos.mpr huh_lt0)
                      have huh_sq_le : uhI.hi.toReal ^ 2 ≤ (-u) ^ 2 := by
                        rw [← neg_sq]
                        exact pow_le_pow_left₀ (by linarith only [huh_lt0])
                          (by linarith only [hu_box.2, huhI.2]) 2
                      have hdiv_le : vInt.hi.toReal / (vInt.hi.toReal + (-u) ^ 2) ≤
                          vInt.hi.toReal / (vInt.hi.toReal + uhI.hi.toReal ^ 2) :=
                        div_le_div_of_nonneg_left (hVk_nn.trans hvInt_m.2)
                          (by linarith only [hVk_nn, hvInt_m.2, huh_sq_pos])
                          (by linarith only [huh_sq_le])
                      have hm := DInterval.mem_divPos hden_pg (ptF_mem vInt.hi)
                        (DInterval.mem_add (ptF_mem vInt.hi) (DInterval.mem_sq (ptF_mem uhI.hi)))
                      exact hcant.trans (hdiv_le.trans hm.2)
                    · dsimp only [one]; rw [DInterval.toReal_ofNat_lo, Nat.cast_one]
                      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
                  -- Chernoff MGF bound:
                  have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
                    simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem puI.hi)
                  have hmgf_le := ownMgfUpperListNDI_sound (ownZs := ownZs) hP hn hk
                    (ptF_mem plI.lo) (hplI.1.trans hp_box.1)
                    hqLo_m (by linarith only [hp_box.2, hpuI.2])
                    hhiI hlam_box.2 halI hahI hal0 hah1 hα_box
                    (ptF_mem o0S) (ptF_mem a1S) huhI hu_box.2 hOut0 hIn1_a1S hα0 hα1
                  have hmin_ge := le_min hcant_le hmgf_le
                  linarith only [hcompl, hmin_ge]
                · simp only [huh_neg, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [one]
                  rw [DInterval.toReal_ofNat_lo, Nat.cast_one, sub_self]
                  exact measureReal_nonneg
              have hcum := binomNCumHiAux_sound (n := n) hplI pL.toReal_nonneg
                (by linarith only [hp_box.2, hpU99]) hp_box.1 (k + 1)
              have hsr_sq : sr ^ 2 = (n : ℝ) * (p * (1 - p)) + lam := by
                dsimp [sr, lam]
                have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                  dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                rw [mul_pow, Real.sq_sqrt hn_pos.le, signScaleH_sq_eq hP]
                unfold Mixture.signTotalVariance
                rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]; ring
              have hsr_pos : 0 < sr := mul_pos (Real.sqrt_pos.mpr hn_pos) (signScaleH_pos hP)
              have hsr_eq_sqrt : Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam) = sr := by
                rw [← hsr_sq, Real.sqrt_sq hsr_pos.le]
              have hnum_m : numNorm.mem ((k : ℝ) + ul - (n : ℝ) * pU.toReal) := by
                simpa [numNorm] using DInterval.mem_sub
                  (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat n hpuI)
              have hnum_le_p : (k : ℝ) + ul - (n : ℝ) * pU.toReal ≤ (k : ℝ) + ul - (n : ℝ) * p := by
                linarith only [mul_le_mul_of_nonneg_left hp_box.2 hn_pos.le]
              have hnorm_bound : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) := by
                dsimp [denNorm] at hnorm
                split_ifs at hnorm with hn_pos_b hn_neg_b
                · have hden_m := DInterval.mem_add hnVh_m hhiI
                  have hnl := normalLowerAnyDI_sound hnorm hnum_m hden_m
                  have hn0 : 0 ≤ (k : ℝ) + ul - (n : ℝ) * pU.toReal := by
                    have hb := (SInt.ble_iff_toReal_le SInt.zero numNorm.lo).mp hn_pos_b
                    rw [SInt.toReal_zero] at hb; exact hb.trans hnum_m.1
                  have hden_ge : sr ≤ Real.sqrt ((n : ℝ) * vhI.hi.toReal + hi_r) := by
                    rw [← hsr_eq_sqrt]
                    exact Real.sqrt_le_sqrt (by linarith only [hnVh_all p hp_box, hlam_box.2])
                  have harg : ((k : ℝ) + ul - (n : ℝ) * pU.toReal) /
                        Real.sqrt ((n : ℝ) * vhI.hi.toReal + hi_r) ≤
                      ((k : ℝ) + ul - (n : ℝ) * p) / sr :=
                    (div_le_div_of_nonneg_left hn0 hsr_pos hden_ge).trans
                      (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)
                  exact hnl.trans (gaussianCDF_mono harg)
                · have hden_m := DInterval.mem_add hnVl_m hloI
                  have hnl := normalLowerAnyDI_sound hnorm hnum_m hden_m
                  have hn0 : (k : ℝ) + ul - (n : ℝ) * pU.toReal ≤ 0 := by
                    have hb := (SInt.ble_iff_toReal_le numNorm.hi SInt.zero).mp hn_neg_b
                    rw [SInt.toReal_zero] at hb; exact hnum_m.2.trans hb
                  have hden_pos : 0 < Real.sqrt ((n : ℝ) * vlI.lo.toReal + lo_r) := by
                    have hnV_pos : 0 < nVl.lo.toReal := (DInterval.posGuard_iff nV).mp hnV_pg
                    exact Real.sqrt_pos.mpr (by linarith only [hnV_pos, hnVl_m.1, hlo_nn])
                  have hden_le : Real.sqrt ((n : ℝ) * vlI.lo.toReal + lo_r) ≤ sr := by
                    rw [← hsr_eq_sqrt]
                    exact Real.sqrt_le_sqrt (by linarith only [hnVl_all p hp_box, hlam_box.1])
                  have harg1 : ((k : ℝ) + ul - (n : ℝ) * pU.toReal) /
                        Real.sqrt ((n : ℝ) * vlI.lo.toReal + lo_r) ≤
                      ((k : ℝ) + ul - (n : ℝ) * pU.toReal) / sr := by
                    rw [div_le_div_iff₀ hden_pos hsr_pos]
                    exact mul_le_mul_of_nonpos_left hden_le hn0
                  exact hnl.trans (gaussianCDF_mono (harg1.trans
                    (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)))
                · have hden_m : (⟨(DInterval.add nVl loI).lo,
                      (DInterval.add nVh hiI).hi⟩ : DInterval).mem (sr ^ 2) := by
                    rw [hsr_sq]
                    exact ⟨le_trans (DInterval.mem_add hnVl_m hloI).1
                             (by linarith only [hnVl_all p hp_box, hlam_box.1]),
                           le_trans (by linarith only [hnVh_all p hp_box, hlam_box.2])
                             (DInterval.mem_add hnVh_m hhiI).2⟩
                  have hnl := normalLowerAnyDI_sound hnorm hnum_m hden_m
                  rw [Real.sqrt_sq hsr_pos.le] at hnl
                  exact hnl.trans (gaussianCDF_mono (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le))
              have hpU_lt1 : pU.toReal < 1 := by linarith only [hpU99]
              have hcent_bound : (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
                  gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) ≤ centHiS.toReal := by
                dsimp [centOpt] at hcent
                cases useCent with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcent
                  rw [← hcent, SInt.toReal_sub]
                  change (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) - _ ≤
                    (binomNCumHiAux n plI (k + 1)).toReal - normLoS.toReal
                  linarith only [hcum, hnorm_bound]
                | true =>
                  simp only [↓reduceIte] at hcent
                  have hc := centeredBinomGaussNDI_sound hn hk hcent hpLp hpUv hpU_lt1 hp_box
                    hplI hpuI hpI_all hlo_nn hloI hhiI hlam_box hulI le_rfl
                    hnVl_m hnVl_all hnVh_m hnVh_all
                  rwa [hsr_eq_sqrt] at hc
              obtain ⟨hinc_tot, hinc_aff⟩ := incomingPerCountSlimNDI_sound hP hn hk hinc hpLv hpUv
                hpU_lt1 hp_box hplI hpuI (hpI_all p hp_box) (hloI.1.trans hlam_box.1)
                hhiI hlam_box.2 hlamI halI hahI hal0 hah1 hα_box halphaI hulI huhI hu_box
                hs0_m hs1_m (ptF_mem o0S) (ptF_mem a1S) hOut0 hIn1_a1S hα0 hα1
                hnVl_m (hnVl_all p hp_box) hnVh_m (hnVh_all p hp_box)
              have hbk_nn : 0 ≤ (binomNMassBoundsDI n pL pU k).1.toReal :=
                binomNMassBoundsDI_lo_nonneg_99_100 n hpLv hpUv (hpLU.trans hpU99) hpU99 k
              have hbk_le :=
                (binomNMassBoundsDI_sound hn_pos_n hpLv hpUv (hpU99.trans (by norm_num)) hp_box hk).1
              have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0 := by
                filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
              have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal := by
                filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
              exact checkFiniteLeafStage4ModeDI_sound hn hP hrhoHi_v hρ_hi hcap_v hcap_nn hk
                hp_box hu_box hku hplI hpuI hvl_nn
                (hvlI.1.trans (hv_all p hp_box).1) ((hv_all p hp_box).2.trans hvhI.2)
                hvh_q hsI hulI huhI hs0_nn hs0_m hs1_nn hs1_m
                ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum hbdd0 hbdd1
                hdDef_le hh3_pg hh3_hi hc0u hc1u hh3L hrho_lo hhp
                hvInt_m hbk_nn hbk_le hcheap_bound hcum hnorm_bound hcent_bound
                hinc_tot hinc_aff hst4
      · simp [hv_ord] at hst4

attribute [local irreducible] checkFiniteLeafStage4DI checkSlimLeafStage4DI

private theorem checkSlimLeafStage3DI_sound {ownZs incZs : List Nat} {mgfHorizon : Nat} {useCent : Bool}
    {spec : FiniteCountSpec}
    (hn : 1 ≤ spec.n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    (hlamM_pos : spec.lamMax.pos = true) (hlamM_v : spec.lamMax.valid = true)
    (hd0_v : spec.d0.valid = true)
    (hrhoLo_v : spec.rhoLo.valid = true) (hrhoHi_v : spec.rhoHi.valid = true)
    (hrNeg_v : spec.rNeg.valid = true) (hrPos_v : spec.rPos.valid = true)
    (ho0Cfg_v : spec.outer0.valid = true) (ho1Cfg_v : spec.outer1.valid = true)
    (hga_v : spec.gapA.valid = true) (hgb_v : spec.gapB.valid = true)
    (hbc_v : spec.bCharge.valid = true)
    (hgc_pos : spec.gCharge.pos = true) (hgc_v : spec.gCharge.valid = true)
    (hhc_v : spec.hCharge.valid = true)
    {k : Nat} (hk : k ≤ spec.n) {b : Box5Shift} {cert : FiniteLeafCert}
    {lo_r hi_r al_r ah_r α ul uh u : ℝ}
    (hpLp : b.pL.pos = true) (hpLv : b.pL.valid = true) (hpUv : b.pU.valid = true)
    (hpLU : b.pL.toReal ≤ b.pU.toReal) (hpU99 : b.pU.toReal ≤ 99 / 100)
    (hlo_nn : 0 ≤ lo_r) (hal0 : 0 ≤ al_r) (hah1 : ah_r ≤ 1)
    (ha0Lv : b.a0L.valid = true) (ha0Uv : b.a0U.valid = true)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hlam_box : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc lo_r hi_r)
    (hα_box : α ∈ Icc al_r ah_r)
    (hu_box : u ∈ Icc ul uh)
    (ha0_box : canonicalNegInward P ∈ Icc b.a0L.toReal b.a0U.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval}
    {srLoS srHiS dCapS : SInt} {vL vU : ℝ}
    (hpl_nn : NonnegDI plI)
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvl_nn : NonnegDI vlI)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hloI : loI.mem lo_r) (hhiI : hiI.mem hi_r)
    (hlamI : lamI.mem ((spec.n : ℝ) * Mixture.signNoiseBudget P))
    (halI : alI.mem al_r) (hahI : ahI.mem ah_r)
    (halphaI : alphaI.mem α)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem ul) (huhI : uhI.mem uh)
    (hsr_m : (⟨srLoS, srHiS⟩ : DInterval).mem (signScaleH P))
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hpuI_lt1 : puI.hi.toReal < 1)
    (hst3 : checkSlimLeafStage3DI ownZs incZs mgfHorizon useCent spec k b cert
      plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLoS srHiS dCapS = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  have hP := hyp.std
  rcases cert with ⟨monoCuts, sharpCuts, mode⟩
  unfold checkSlimLeafStage3DI at hst3
  dsimp only at hst3
  set one := DInterval.ofNat 1
  set o0DynS := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHiS, srHiS⟩) ⟨plI.lo, plI.lo⟩).hi
  set o1DynS := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHiS, srHiS⟩)
    (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  set o0S := SInt.min (DInterval.ofURat spec.outer0).hi o0DynS
  set o1S := SInt.min (DInterval.ofURat spec.outer1).hi o1DynS
  set o0 : DInterval := ⟨o0S, o0S⟩
  set o1 : DInterval := ⟨o1S, o1S⟩
  set oneSubP := DInterval.sub one pI
  set rlI := DInterval.ofURat spec.rhoLo
  set rhI := DInterval.ofURat spec.rhoHi
  set lamMaxI := DInterval.ofURat spec.lamMax
  set d0I := DInterval.ofURat spec.d0
  set gChI := DInterval.ofURat spec.gCharge
  by_cases hpg6 : (o0.posGuard && o1.posGuard && pI.posGuard && oneSubP.posGuard &&
      lamMaxI.posGuard && gChI.posGuard) = true
  · simp only [hpg6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
    simp only [Bool.and_eq_true] at hpg6
    rcases hpg6 with ⟨⟨⟨⟨⟨ho0_pg, ho1_pg⟩, hpI_pg⟩, hosp_pg⟩, hlamM_pg⟩, hgCh_pg⟩
    obtain ⟨g, hgL, hgR, hcanon, ha0_nn, ha1_nn, ha0_sign, ha1_sign, hB0_in, hB1_in,
            hsharp, hhp⟩ := finite_canonical_inward_props hyp
    have ho0Dyn_ge : signScaleH P * spec.rNeg.toReal - (P (Ioi (0 : ℝ)) : ℝ) ≤ o0DynS.toReal := by
      have hm := DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_ofURat hrNeg_v) (ptF_mem srHiS))
        (ptF_mem plI.lo)
      have hprod : spec.rNeg.toReal * signScaleH P ≤ spec.rNeg.toReal * srHiS.toReal :=
        mul_le_mul_of_nonneg_left hsr_m.2 spec.rNeg.toReal_nonneg
      linarith only [hm.2, hprod, hplI.1, hp_box.1,
        show signScaleH P * spec.rNeg.toReal = spec.rNeg.toReal * signScaleH P by ring]
    have ho1Dyn_ge : signScaleH P * spec.rPos.toReal - (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ o1DynS.toReal := by
      have hm := DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_ofURat hrPos_v) (ptF_mem srHiS))
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem puI.hi))
      rw [Nat.cast_one] at hm
      have hprod : spec.rPos.toReal * signScaleH P ≤ spec.rPos.toReal * srHiS.toReal :=
        mul_le_mul_of_nonneg_left hsr_m.2 spec.rPos.toReal_nonneg
      linarith only [hm.2, hprod, hpuI.2, hp_box.2,
        show signScaleH P * spec.rPos.toReal = spec.rPos.toReal * signScaleH P by ring]
    obtain ⟨hOut0_dyn, hOut1_dyn⟩ :=
      signNoise_outward_bounds_of_ae_Icc hP hyp.supp_mem ho0Dyn_ge ho1Dyn_ge
    have hOut0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x := by
      have ho0_cfg_m := (DInterval.mem_ofURat ho0Cfg_v).2
      filter_upwards [hyp.outer_bounds.1, hOut0_dyn] with x hx1 hx2
      dsimp [o0S]; rw [SInt.toReal_min]
      rcases min_cases (DInterval.ofURat spec.outer0).hi.toReal o0DynS.toReal with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; linarith only [hx1, ho0_cfg_m]
      · rw [heq]; exact hx2
    have hOut1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ≤ o1S.toReal := by
      have ho1_cfg_m := (DInterval.mem_ofURat ho1Cfg_v).2
      filter_upwards [hyp.outer_bounds.2, hOut1_dyn] with x hx1 hx2
      dsimp [o1S]; rw [SInt.toReal_min]
      exact le_min (hx1.trans ho1_cfg_m) hx2
    set loPt : DInterval := ⟨loI.lo, loI.lo⟩
    set budgetHi := (DInterval.sub
      (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
      (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi
    have hlo_le_lam : loI.lo.toReal ≤ (spec.n : ℝ) * Mixture.signNoiseBudget P :=
      hloI.1.trans hlam_box.1
    have hbud_ge : spec.gCharge.toReal * (canonicalNegInward P + posNormInward P g.right) ≤
        budgetHi.toReal := by
      have hbud_real := hyp.inward_budget g hgL hgR
      rw [← hcanon] at hbud_real
      have hm := DInterval.mem_sub
        (DInterval.mem_sub (ptF_mem dCapS) (DInterval.mem_ofURat hbc_v))
        (DInterval.mem_mul (DInterval.mem_ofURat hhc_v) (ptF_mem loI.lo))
      have hhlam : spec.hCharge.toReal * loI.lo.toReal ≤
          spec.hCharge.toReal * ((spec.n : ℝ) * Mixture.signNoiseBudget P) :=
        mul_le_mul_of_nonneg_left hlo_le_lam spec.hCharge.toReal_nonneg
      linarith only [hm.2, hbud_real, hdDef_le, hhlam]
    have hgc_real_pos : 0 < spec.gCharge.toReal := URat.toReal_pos_of_pos hgc_pos
    split at hst3
    · exfalso
      have hlt := (SInt.blt_iff_toReal_lt budgetHi SInt.zero).mp hst3
      rw [SInt.toReal_zero] at hlt
      have hnn : 0 ≤ spec.gCharge.toReal * (canonicalNegInward P + posNormInward P g.right) :=
        mul_nonneg hgc_real_pos.le (add_nonneg ha0_nn ha1_nn)
      linarith only [hbud_ge, hnn, hlt]
    · by_cases hbud_nn : SInt.ble SInt.zero budgetHi = true
      · simp only [hbud_nn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
        set dAffS := (DInterval.mul d0I (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
        set dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
        set dS := SInt.min dAffS dBudS
        have hdAff_ge : canonicalNegInward P + posNormInward P g.right ≤ dAffS.toReal := by
          have haff_real := hyp.inward_affine g hgL hgR
          rw [← hcanon] at haff_real
          have hlamM_pos_r : 0 < spec.lamMax.toReal := URat.toReal_pos_of_pos hlamM_pos
          have hm := DInterval.mem_mul (DInterval.mem_ofURat hd0_v)
            (DInterval.mem_sub (DInterval.mem_ofNat 1)
              (DInterval.mem_divPos hlamM_pg (ptF_mem loI.lo) (DInterval.mem_ofURat hlamM_v)))
          rw [Nat.cast_one] at hm
          have hdiv_le : loI.lo.toReal / spec.lamMax.toReal ≤
              ((spec.n : ℝ) * Mixture.signNoiseBudget P) / spec.lamMax.toReal :=
            div_le_div_of_nonneg_right hlo_le_lam hlamM_pos_r.le
          have hmul_le : spec.d0.toReal *
                (1 - ((spec.n : ℝ) * Mixture.signNoiseBudget P) / spec.lamMax.toReal) ≤
              spec.d0.toReal * (1 - loI.lo.toReal / spec.lamMax.toReal) :=
            mul_le_mul_of_nonneg_left (by linarith only [hdiv_le]) spec.d0.toReal_nonneg
          exact haff_real.trans (hmul_le.trans hm.2)
        have hdBud_ge : canonicalNegInward P + posNormInward P g.right ≤ dBudS.toReal := by
          have hm := DInterval.mem_divPos hgCh_pg (ptF_mem budgetHi) (DInterval.mem_ofURat hgc_v)
          have hdiv : canonicalNegInward P + posNormInward P g.right ≤
              budgetHi.toReal / spec.gCharge.toReal := by
            rw [le_div_iff₀ hgc_real_pos]; linarith only [hbud_ge,
              show (canonicalNegInward P + posNormInward P g.right) * spec.gCharge.toReal =
                spec.gCharge.toReal * (canonicalNegInward P + posNormInward P g.right) by ring]
          exact hdiv.trans hm.2
        have ha_sum : canonicalNegInward P + posNormInward P g.right ≤ dS.toReal := by
          dsimp [dS]; rw [SInt.toReal_min]; exact le_min hdAff_ge hdBud_ge
        by_cases hdS_neg : SInt.blt dS SInt.zero = true
        · exfalso
          have hlt := (SInt.blt_iff_toReal_lt dS SInt.zero).mp hdS_neg
          rw [SInt.toReal_zero] at hlt
          linarith only [ha0_nn, ha1_nn, ha_sum, hlt]
        · simp only [hdS_neg, Bool.false_eq_true, ↓reduceIte] at hst3
          set p := (P (Ioi (0 : ℝ)) : ℝ)
          set s := Mixture.signNoiseBudget P
          set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
          set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
          set a0 := canonicalNegInward P
          set a1 := posNormInward P g.right
          have hp_pos : 0 < p := (URat.toReal_pos_of_pos hpLp).trans_le hp_box.1
          have hq_pos : 0 < 1 - p := by linarith only [hp_box.2, hpU99]
          have ho0_pos : 0 < o0S.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
          have ho1_pos : 0 < o1S.toReal := (DInterval.posGuard_iff o1).mp ho1_pg
          set s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
          set s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
          have hs0_eq_div : s0_r = s * (1 - α) / (1 - p) := by field_simp [hq_pos.ne']; linarith only [hα0]
          have hs1_eq_div : s1_r = s * α / p := by field_simp [hp_pos.ne']; linarith only [hα1]
          have hs0Init_m : s0Init.mem s0_r := by
            rw [hs0_eq_div]
            exact DInterval.mem_divPos hosp_pg
              (DInterval.mem_mul hsI (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) halphaI))
              (by simpa [oneSubP, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (hpI_all p hp_box))
          have hs1Init_m : s1Init.mem s1_r := by
            rw [hs1_eq_div]
            exact DInterval.mem_divPos hpI_pg (DInterval.mem_mul hsI halphaI) (hpI_all p hp_box)
          have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0 := by
            filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
          have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal := by
            filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
          obtain ⟨hs0_LR, _, _, ha0_z, _, _, _, _, _, _⟩ :=
            bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_pos.le ha0_nn hbdd0
          obtain ⟨hs1_LR, ha1_z, _, _, _, _, _, _, _, _⟩ :=
            bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1_nn ho1_pos.le hbdd1
          set sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
            (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLoS, srLoS⟩)).hi
          set sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
            (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLoS, srLoS⟩)).hi
          set a0lS := SInt.max (DInterval.ofURat b.a0L).lo (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
          set l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
          set a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
          set a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
          have ha0l_le : a0lS.toReal ≤ a0 := by
            dsimp [a0lS]; rw [SInt.toReal_max]
            refine max_le ((DInterval.mem_ofURat ha0Lv).1.trans ha0_box.1) ?_
            have hm := DInterval.mem_divPos ho0_pg (ptF_mem s0Init.lo) (ptF_mem o0S)
            have hdiv : s0Init.lo.toReal / o0S.toReal ≤ a0 := by
              rw [div_le_iff₀ ho0_pos]; linarith only [hs0Init_m.1, hs0_LR,
                show a0 * o0S.toReal = o0S.toReal * a0 by ring]
            exact hm.1.trans hdiv
          have hl1_le : l1S.toReal ≤ a1 := by
            have hm := DInterval.mem_divPos ho1_pg (ptF_mem s1Init.lo) (ptF_mem o1S)
            have hdiv : s1Init.lo.toReal / o1S.toReal ≤ a1 := by
              rw [div_le_iff₀ ho1_pos]; linarith only [hs1Init_m.1, hs1_LR]
            exact hm.1.trans hdiv
          have hsign0 : a0 ≤ sign0S.toReal := by
            have hm := DInterval.mem_sub (ptF_mem puI.hi)
              (DInterval.mem_mul (DInterval.mem_ofURat hga_v) (ptF_mem srLoS))
            have hprod : spec.gapA.toReal * srLoS.toReal ≤ spec.gapA.toReal * signScaleH P :=
              mul_le_mul_of_nonneg_left hsr_m.1 spec.gapA.toReal_nonneg
            linarith only [hm.2, ha0_sign, hp_box.2, hpuI.2, hprod]
          have hsign1 : a1 ≤ sign1S.toReal := by
            have hm := DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem plI.lo))
              (DInterval.mem_mul (DInterval.mem_ofURat hgb_v) (ptF_mem srLoS))
            rw [Nat.cast_one] at hm
            have hprod : spec.gapB.toReal * srLoS.toReal ≤ spec.gapB.toReal * signScaleH P :=
              mul_le_mul_of_nonneg_left hsr_m.1 spec.gapB.toReal_nonneg
            linarith only [hm.2, ha1_sign, hp_box.1, hplI.1, hprod]
          have ha0_cur : a0 ∈ Icc a0lS.toReal a0hS.toReal := by
            refine ⟨ha0l_le, ?_⟩
            dsimp [a0hS]; rw [SInt.toReal_min, SInt.toReal_min, SInt.toReal_sub]
            exact le_min (le_min (ha0_box.2.trans (DInterval.mem_ofURat ha0Uv).2)
              (by linarith only [ha_sum, hl1_le])) hsign0
          have ha1_cur : a1 ∈ Icc l1S.toReal a1InitS.toReal := by
            refine ⟨hl1_le, ?_⟩
            dsimp [a1InitS]; rw [SInt.toReal_min, SInt.toReal_sub]
            exact le_min (by linarith only [ha_sum, ha0l_le]) hsign1
          by_cases ha_ord : (SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) = true
          · simp only [ha_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
            set s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
            set s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
            have hs0Mid_m : (⟨s0Init.lo, s0Hi1⟩ : DInterval).mem s0_r := by
              refine ⟨hs0Init_m.1, ?_⟩
              dsimp [s0Hi1]; rw [SInt.toReal_min]
              refine le_min hs0Init_m.2 ?_
              have hm := DInterval.mem_mul (ptF_mem o0S) (ptF_mem a0hS)
              exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_cur.2 ho0_pos.le).trans hm.2)
            have hs1Mid_m : (⟨s1Init.lo, s1Hi1⟩ : DInterval).mem s1_r := by
              refine ⟨hs1Init_m.1, ?_⟩
              dsimp [s1Hi1]; rw [SInt.toReal_min]
              refine le_min hs1Init_m.2 ?_
              have hm := DInterval.mem_mul (ptF_mem o1S) (ptF_mem (SInt.sub dS a0lS))
              rw [SInt.toReal_sub] at hm
              have h1 : s1_r ≤ o1S.toReal * (dS.toReal - a0lS.toReal) := by
                have hd_ge : a1 ≤ dS.toReal - a0lS.toReal := by linarith only [ha_sum, ha0l_le]
                exact hs1_LR.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd_ge ho1_pos.le)
              exact h1.trans hm.2
            by_cases hs1_ord : (SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) = true
            · simp only [hs1_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
              by_cases hs01_nn_b : (SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) = true
              · simp only [hs01_nn_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
                simp only [Bool.and_eq_true] at hs01_nn_b
                have hs0_nn : 0 ≤ s0Init.lo.toReal := by
                  have hb := (SInt.ble_iff_toReal_le SInt.zero s0Init.lo).mp hs01_nn_b.1
                  rwa [SInt.toReal_zero] at hb
                have hs1_nn : 0 ≤ s1Init.lo.toReal := by
                  have hb := (SInt.ble_iff_toReal_le SInt.zero s1Init.lo).mp hs01_nn_b.2
                  rwa [SInt.toReal_zero] at hb
                set s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
                set s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
                have hh2_eq : (signScaleH P) ^ 2 = p * (1 - p) + s := by
                  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                  rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
                  rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
                have hpI_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
                  ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
                have hvl_le : vlI.lo.toReal ≤ p * (1 - p) := hvlI.1.trans (hv_all p hp_box).1
                have hvh_ge : p * (1 - p) ≤ vhI.hi.toReal := (hv_all p hp_box).2.trans hvhI.2
                have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
                have hs1_supp : s1_r ≤ o1S.toReal * a1 := by rw [mul_comm]; exact hs1_LR
                split at hst3
                · -- `.emptySharpGap`:
                  exfalso
                  cases hgates : sharpGatesPosDI plI puI vlI s0Mid s1Mid o0S o1S dS with
                  | false => rw [hgates] at hst3; simp at hst3
                  | true =>
                    rw [hgates] at hst3; simp only [↓reduceIte] at hst3
                    cases hsl : sharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                        a0lS SInt.zero o0S o1S with
                    | none => rw [hsl] at hst3; simp at hst3
                    | some vSl =>
                      rw [hsl] at hst3; dsimp only at hst3
                      have hv_le := sharpGatesPosDI_and_sharpLowerDI_sound hgates hsl
                        hpI_box hpl_nn.lo_nonneg hpuI_lt1.le hvl_le hvh_ge hsI.2
                        hs0_nn hs0Mid_m hs1_nn hs1Mid_m hs0_LR hs1_supp
                        (signScaleH_pos hP) hh2_eq hD_nn ha0_cur.1
                        (by rw [SInt.toReal_zero]; exact ha1_nn) ha_sum hsharp
                      have hlt := (SInt.blt_iff_toReal_lt dCapS vSl).mp hst3
                      linarith only [hv_le, hdDef_le, hlt]
                · cases hmcuts : applyMonoSharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                      a0lS l1S o0S o1S dS dCapS a0hS a1InitS monoCuts with
                  | none => rw [hmcuts] at hst3; simp at hst3
                  | some aMono =>
                    rcases aMono with ⟨a0MonoS, a1MonoS⟩
                    rw [hmcuts] at hst3; dsimp (config := { zetaDelta := false }) only at hst3
                    obtain ⟨ha0_mono, ha1_mono⟩ := applyMonoSharpCutsDI_sound hmcuts
                      hpI_box hpl_nn.lo_nonneg hpuI_lt1.le hvl_le hvh_ge hsI.2
                      hs0_nn hs0Mid_m hs1_nn hs1Mid_m hs0_LR hs1_supp
                      (signScaleH_pos hP) hh2_eq hD_nn hdDef_le ha0_nn ha1_nn
                      ha0_cur ha1_cur ha_sum hsharp
                    cases hcuts : applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                        a0lS l1S dS dCapS a0MonoS a1MonoS sharpCuts with
                    | none => rw [hcuts] at hst3; simp at hst3
                    | some aPair =>
                      rcases aPair with ⟨a0S, a1S⟩
                      rw [hcuts] at hst3; dsimp (config := { zetaDelta := false }) only at hst3
                      obtain ⟨ha0_out, ha1_out⟩ := applySharpCutsDI_sound hcuts
                        hpI_box hpuI_lt1.le hvl_le hvh_ge hsI.2
                        hs0_nn hs0Mid_m.1 hs1_nn hs1Mid_m.1
                        (fun h0 => (ha0_z h0).1) (fun h0 => (ha1_z h0).1)
                        (signScaleH_pos hP) hh2_eq hD_nn hdDef_le
                        ha0_mono ha1_mono ha_sum hsharp
                      split at hst3
                      · -- `.emptySharpBox`:
                        exfalso
                        cases hbsl : boxSharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                            a0lS a0S l1S a1S dS with
                        | none => rw [hbsl] at hst3; simp at hst3
                        | some vBsl =>
                          rw [hbsl] at hst3; dsimp only at hst3
                          have hv_le := boxSharpLowerDI_sound hbsl
                            hpI_box hpuI_lt1.le hvl_le hvh_ge hsI.2
                            hs0_nn hs0Mid_m.1 hs1_nn hs1Mid_m.1
                            (fun h0 => (ha0_z h0).1) (fun h0 => (ha1_z h0).1)
                            (signScaleH_pos hP) hh2_eq hD_nn ha0_out ha1_out ha_sum hsharp
                          have hlt := (SInt.blt_iff_toReal_lt dCapS vBsl).mp hst3
                          linarith only [hv_le, hdDef_le, hlt]
                      · set a0Pt : DInterval := ⟨a0S, a0S⟩
                        set a1Pt : DInterval := ⟨a1S, a1S⟩
                        set s0Hi2 := SInt.min s0Hi1 (DInterval.mul o0 a0Pt).hi
                        set s1Hi2 := SInt.min s1Hi1 (DInterval.mul o1 a1Pt).hi
                        have hs0_m : (⟨s0Init.lo, s0Hi2⟩ : DInterval).mem s0_r := by
                          refine ⟨hs0Mid_m.1, ?_⟩
                          dsimp [s0Hi2]; rw [SInt.toReal_min]
                          refine le_min hs0Mid_m.2 ?_
                          have hm := DInterval.mem_mul (ptF_mem o0S) (ptF_mem a0S)
                          exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_out.2 ho0_pos.le).trans hm.2)
                        have hs1_m : (⟨s1Init.lo, s1Hi2⟩ : DInterval).mem s1_r := by
                          refine ⟨hs1Mid_m.1, ?_⟩
                          dsimp [s1Hi2]; rw [SInt.toReal_min]
                          refine le_min hs1Mid_m.2 ?_
                          have hm := DInterval.mem_mul (ptF_mem o1S) (ptF_mem a1S)
                          have h1 : s1_r ≤ o1S.toReal * a1S.toReal :=
                            hs1_LR.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha1_out.2 ho1_pos.le)
                          exact h1.trans hm.2
                        by_cases hs2_ord : (SInt.ble s0Init.lo s0Hi2 && SInt.ble s1Init.lo s1Hi2) = true
                        · simp only [hs2_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
                          set s0 : DInterval := ⟨s0Init.lo, s0Hi2⟩
                          set s1 : DInterval := ⟨s1Init.lo, s1Hi2⟩
                          set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                          set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                          cases hc0 : boundedCubicLoDI s0 a0S with
                          | none => rw [hc0] at hst3; simp at hst3
                          | some c0S =>
                            rw [hc0] at hst3
                            cases hc1 : boundedCubicLoDI s1 a1S with
                            | none => rw [hc1] at hst3; simp at hst3
                            | some c1S =>
                              rw [hc1] at hst3
                              cases hc0u : cubicUpperHiDI s0 o0S with
                              | none => rw [hc0u] at hst3; simp at hst3
                              | some c0uS =>
                                rw [hc0u] at hst3
                                cases hc1u : cubicUpperHiDI s1 o1S with
                                | none => rw [hc1u] at hst3; simp at hst3
                                | some c1uS =>
                                  rw [hc1u] at hst3
                                  cases hh3 : DInterval.sqrtChecked
                                      (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3) with
                                  | none => rw [hh3] at hst3; simp at hst3
                                  | some h3HiD =>
                                    rw [hh3] at hst3
                                    cases hh3L : DInterval.sqrtChecked
                                        (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                                    | none => rw [hh3L] at hst3; simp at hst3
                                    | some h3LoD =>
                                      rw [hh3L] at hst3
                                      dsimp (config := { zetaDelta := false }) only at hst3
                                      set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
                                      set h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
                                      by_cases hh3_pg3 : (h3HiPt.posGuard && h3LoPt.posGuard && vlLo.posGuard) = true
                                      · simp only [hh3_pg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
                                        simp only [Bool.and_eq_true] at hh3_pg3
                                        rcases hh3_pg3 with ⟨⟨hh3_pg, hh3L_pg⟩, _⟩
                                        obtain ⟨hh3_hi, hrho_lo_one⟩ := leaf_rhoLo_sound hP hpI_box
                                          hvl_nn.lo_nonneg hvl_le hvh_ge hvh_q hsI hs0_m hs1_m
                                          ho0_pos.le ho1_pos.le ha0_nn ha1_nn ha0_out.2 ha1_out.2
                                          hbdd0 hbdd1 hc0 hc1 hh3 hh3_pg
                                        have hrlI_m := DInterval.mem_ofURat hrhoLo_v
                                        set qC0 := if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
                                                   else DInterval.sub one ⟨puI.hi, puI.hi⟩
                                        set pC1 : DInterval := if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩
                                                               else ⟨plI.lo, plI.lo⟩
                                        set rawRho := DInterval.add
                                          (DInterval.add
                                            (DInterval.add
                                              (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                                              (DInterval.mul (DInterval.mulNat 3 vlLo)
                                                (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
                                            (DInterval.mul qC0 ⟨c0S, c0S⟩))
                                          (DInterval.mul pC1 ⟨c1S, c1S⟩)
                                        set rhoLoS := SInt.max rlI.lo
                                          (DInterval.divPos ⟨SInt.maxZero rawRho.lo, SInt.maxZero rawRho.lo⟩
                                            h3HiPt).lo
                                        have hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P := by
                                          dsimp [rhoLoS]; rw [SInt.toReal_max]
                                          refine max_le (hrlI_m.1.trans hyp.rho_lo) ?_
                                          rw [SInt.toReal_max] at hrho_lo_one
                                          exact (le_max_right _ _).trans hrho_lo_one
                                        -- Upper bound `thirdAbsoluteMoment P ≤ rhoLawHiS`:
                                        set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
                                        set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
                                        have hp_ioo := hP.real_positive_weight_mem_Ioo
                                        have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
                                          simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
                                        rw [← hp_coe] at hp_ioo
                                        obtain ⟨_, _, _, _, _, _, _, ho0_nz, ho0_nhi, _⟩ :=
                                          bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
                                            ho0_pos.le ha0_nn hbdd0
                                        obtain ⟨_, _, _, ho1_z, ho1_hi, _, _, _, _, _⟩ :=
                                          bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
                                            ha1_nn ho1_pos.le hbdd1
                                        have hc0u_ge : -m0 ≤ c0uS.toReal :=
                                          cubicUpperHiDI_sound hc0u hs0_m (hs0_nn.trans hs0_m.1) ho0_nz ho0_nhi
                                        have hc1u_ge : m1 ≤ c1uS.toReal :=
                                          cubicUpperHiDI_sound hc1u hs1_m (hs1_nn.trans hs1_m.1) ho1_z ho1_hi
                                        have hh3L_m := DInterval.mem_sqrtChecked hh3L
                                          (DInterval.mem_pow (DInterval.mem_add (ptF_mem vlI.lo) (ptF_mem sI.lo)) 3)
                                        have hh3L_pos : 0 < h3LoD.lo.toReal :=
                                          (DInterval.posGuard_iff h3LoPt).mp hh3L_pg
                                        have hh3L_le : h3LoD.lo.toReal ≤ (signScaleH P) ^ 3 := by
                                          have hsq_eq : Real.sqrt (((signScaleH P) ^ 2) ^ 3) = (signScaleH P) ^ 3 := by
                                            rw [show ((signScaleH P) ^ 2) ^ 3 = ((signScaleH P) ^ 3) ^ 2 by ring,
                                                Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
                                          rw [← hsq_eq]
                                          exact hh3L_m.1.trans (Real.sqrt_le_sqrt
                                            (cube_monoF (by linarith only [hh2_eq, hvl_le, hsI.1])))
                                        set qC0u := if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
                                                    else DInterval.sub one ⟨plI.lo, plI.lo⟩
                                        set pC1u : DInterval := if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩
                                                                else ⟨puI.hi, puI.hi⟩
                                        have hqC0u_ge : -(1 - p) * m0 ≤ (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal := by
                                          dsimp [qC0u]; split_ifs with hc_neg
                                          · have hm := DInterval.mem_mul
                                              (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem puI.hi)) (ptF_mem c0uS)
                                            rw [Nat.cast_one] at hm
                                            have hneg : c0uS.toReal < 0 := by
                                              have := (SInt.blt_iff_toReal_lt c0uS SInt.zero).mp hc_neg
                                              rwa [SInt.toReal_zero] at this
                                            have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
                                              mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
                                            have h2 : (1 - p) * c0uS.toReal ≤ (1 - puI.hi.toReal) * c0uS.toReal :=
                                              mul_le_mul_of_nonpos_right (by linarith only [hpI_box.2]) hneg.le
                                            linarith only [hm.2, h1, h2]
                                          · have hm := DInterval.mem_mul
                                              (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptF_mem plI.lo)) (ptF_mem c0uS)
                                            rw [Nat.cast_one] at hm
                                            have hnn : 0 ≤ c0uS.toReal := by
                                              by_contra hlt
                                              exact hc_neg ((SInt.blt_iff_toReal_lt c0uS SInt.zero).mpr
                                                (by rw [SInt.toReal_zero]; linarith only [hlt]))
                                            have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
                                              mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
                                            have h2 : (1 - p) * c0uS.toReal ≤ (1 - plI.lo.toReal) * c0uS.toReal :=
                                              mul_le_mul_of_nonneg_right (by linarith only [hpI_box.1]) hnn
                                            linarith only [hm.2, h1, h2]
                                        have hpC1u_ge : p * m1 ≤ (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
                                          dsimp [pC1u]; split_ifs with hc_neg
                                          · have hm := DInterval.mem_mul (ptF_mem plI.lo) (ptF_mem c1uS)
                                            have hneg : c1uS.toReal < 0 := by
                                              have := (SInt.blt_iff_toReal_lt c1uS SInt.zero).mp hc_neg
                                              rwa [SInt.toReal_zero] at this
                                            have h1 : p * m1 ≤ p * c1uS.toReal :=
                                              mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
                                            have h2 : p * c1uS.toReal ≤ plI.lo.toReal * c1uS.toReal :=
                                              mul_le_mul_of_nonpos_right hpI_box.1 hneg.le
                                            linarith only [hm.2, h1, h2]
                                          · have hm := DInterval.mem_mul (ptF_mem puI.hi) (ptF_mem c1uS)
                                            have hnn : 0 ≤ c1uS.toReal := by
                                              by_contra hlt
                                              exact hc_neg ((SInt.blt_iff_toReal_lt c1uS SInt.zero).mpr
                                                (by rw [SInt.toReal_zero]; linarith only [hlt]))
                                            have h1 : p * m1 ≤ p * c1uS.toReal :=
                                              mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
                                            have h2 : p * c1uS.toReal ≤ puI.hi.toReal * c1uS.toReal :=
                                              mul_le_mul_of_nonneg_right hpI_box.2 hnn
                                            linarith only [hm.2, h1, h2]
                                        have hv12_hi : (p * (1 - p)) * (1 - 2 * (p * (1 - p))) ≤
                                            vhI.hi.toReal * (1 - 2 * vhI.hi.toReal) :=
                                          (v_one_sub_two_v_mem_Icc (hvl_nn.lo_nonneg.trans hvl_le)
                                            hvh_q ⟨le_rfl, hvh_ge⟩).2
                                        have hv3s_hi : 3 * (p * (1 - p)) * (s0_r + s1_r) ≤
                                            3 * vhI.hi.toReal * (s0.hi.toReal + s1.hi.toReal) := by
                                          have hm := mul_le_mul hvh_ge (add_le_add hs0_m.2 hs1_m.2)
                                            (add_nonneg (hs0_nn.trans hs0_m.1) (hs1_nn.trans hs1_m.1))
                                            ((hvl_nn.lo_nonneg.trans hvl_le).trans hvh_ge)
                                          linarith only [hm]
                                        have hbaseHi_m := DInterval.mem_add
                                          (DInterval.mem_mul (ptF_mem vhI.hi)
                                            (DInterval.mem_sub (DInterval.mem_ofNat 1)
                                              (DInterval.mem_mulNat 2 (ptF_mem vhI.hi))))
                                          (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptF_mem vhI.hi))
                                            (DInterval.mem_add (ptF_mem s0.hi) (ptF_mem s1.hi)))
                                        rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hbaseHi_m
                                        set rawHi := DInterval.add
                                          (DInterval.add
                                            (DInterval.add
                                              (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                                              (DInterval.mul (DInterval.mulNat 3 vhHi)
                                                (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
                                            (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
                                          (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
                                        have hraw_ge : thirdAbsoluteMoment P * (signScaleH P) ^ 3 ≤
                                            rawHi.hi.toReal := by
                                          have hexact : rawHi.hi.toReal =
                                              (DInterval.add
                                                (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                                                (DInterval.mul (DInterval.mulNat 3 vhHi)
                                                  (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).hi.toReal +
                                              (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal +
                                              (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
                                            dsimp [rawHi]
                                            rw [dinterval_add_hi_toRealF, dinterval_add_hi_toRealF]
                                          rw [hexact, rho_mul_signScaleH_cube_eq hP]
                                          linarith only [hbaseHi_m.2, hv12_hi, hv3s_hi, hqC0u_ge, hpC1u_ge]
                                        set rawHiPos := SInt.maxZero rawHi.hi
                                        set rhoLawHiS := (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi
                                        have hrho_le_lawHi : thirdAbsoluteMoment P ≤ rhoLawHiS.toReal := by
                                          have hraw_pos : thirdAbsoluteMoment P * (signScaleH P) ^ 3 ≤
                                              rawHiPos.toReal := by
                                            dsimp [rawHiPos]; rw [SInt.toReal_maxZero]
                                            exact hraw_ge.trans (le_max_right 0 _)
                                          have hdiv_m := DInterval.mem_divPos hh3L_pg
                                            (ptF_mem rawHiPos) (ptF_mem h3LoD.lo)
                                          have h1 : thirdAbsoluteMoment P ≤
                                              rawHiPos.toReal / h3LoD.lo.toReal := by
                                            rw [le_div_iff₀ hh3L_pos]
                                            exact (mul_le_mul_of_nonneg_left hh3L_le
                                              hP.thirdAbsoluteMoment_pos.le).trans hraw_pos
                                          exact h1.trans hdiv_m.2
                                        split at hst3
                                        · -- `.emptyRhoUpper`:
                                          exfalso
                                          simp only [Bool.or_eq_true] at hst3
                                          rcases hst3 with hneg_raw | hdiv_lt
                                          · have hlt := (SInt.blt_iff_toReal_lt rawHi.hi SInt.zero).mp hneg_raw
                                            rw [SInt.toReal_zero] at hlt
                                            have hrh3_pos : 0 < thirdAbsoluteMoment P * (signScaleH P) ^ 3 :=
                                              mul_pos hP.thirdAbsoluteMoment_pos (pow_pos (signScaleH_pos hP) 3)
                                            linarith only [hrh3_pos, hraw_ge, hlt]
                                          · have hlt := (SInt.blt_iff_toReal_lt rhoLawHiS rlI.lo).mp hdiv_lt
                                            linarith only [hrlI_m.1, hyp.rho_lo, hrho_le_lawHi, hlt]
                                        · -- `.emptyRhoBranch`:
                                          exfalso
                                          have hlt := (SInt.blt_iff_toReal_lt _ rhoLoS).mp hst3
                                          rw [SInt.toReal_min] at hlt
                                          have hrh_m := (DInterval.mem_ofURat hrhoHi_v).2
                                          have hmin_ge : thirdAbsoluteMoment P ≤
                                              min rhI.hi.toReal rhoLawHiS.toReal :=
                                            le_min (hyp.rho_hi.trans hrh_m) hrho_le_lawHi
                                          linarith only [hrho_lo, hmin_ge, hlt]
                                        · exact checkSlimLeafStage4DI_sound hn hP hrhoHi_v hyp.rho_hi
                                            hcap_v hcap_nn hk hpLp hpLv hpUv hpLU hpU99
                                            hlo_nn hal0 hah1 hp_box hlam_box hα_box hu_box
                                            hα0 hα1 hku hplI hpuI hpI_all hvl_nn.lo_nonneg
                                            hvlI hvhI hv_all hvh_q hloI hhiI hlamI
                                            halI hahI halphaI hsI hulI huhI
                                            (show 0 ≤ s0.lo.toReal from hs0_nn) hs0_m
                                            (show 0 ≤ s1.lo.toReal from hs1_nn) hs1_m
                                            ho0_pos ho1_pos ha0_nn ha1_nn ha0_out ha1_out.2 ha_sum
                                            hOut0 hB0_in hB1_in hOut1 hdDef_le
                                            hh3_pg hh3_hi hc0u hc1u hh3L hrho_lo hhp hst3
                                      · simp [hh3_pg3] at hst3
                        · exfalso
                          by_cases hc0 : SInt.ble s0Init.lo s0Hi2 = true
                          · simp only [hc0, Bool.true_and] at hs2_ord
                            exact hs2_ord ((SInt.ble_iff_toReal_le _ _).mpr (hs1_m.1.trans hs1_m.2))
                          · exact hc0 ((SInt.ble_iff_toReal_le _ _).mpr (hs0_m.1.trans hs0_m.2))
              · simp [hs01_nn_b] at hst3
            · exfalso
              by_cases hc0 : SInt.ble s0Init.lo s0Hi1 = true
              · simp only [hc0, Bool.true_and] at hs1_ord
                exact hs1_ord ((SInt.ble_iff_toReal_le _ _).mpr (hs1Mid_m.1.trans hs1Mid_m.2))
              · exact hc0 ((SInt.ble_iff_toReal_le _ _).mpr (hs0Mid_m.1.trans hs0Mid_m.2))
          · exfalso
            by_cases hc0 : SInt.ble a0lS a0hS = true
            · simp only [hc0, Bool.true_and] at ha_ord
              exact ha_ord ((SInt.ble_iff_toReal_le _ _).mpr (ha1_cur.1.trans ha1_cur.2))
            · exact hc0 ((SInt.ble_iff_toReal_le _ _).mpr (ha0_cur.1.trans ha0_cur.2))
      · simp [hbud_nn] at hst3
  · simp [hpg6] at hst3

attribute [local irreducible] checkFiniteLeafStage3DI checkSlimLeafStage3DI

private theorem finite_spec_opt_valid {spec : FiniteCountSpec} (hv : spec.valid = true) :
    (match spec.thetaHiOpt with
     | none => True
     | some th => th.valid = true) ∧
    (match spec.betaOpt with
     | none => True
     | some (bl, bh) => bl.valid = true ∧ bh.valid = true) := by
  unfold FiniteCountSpec.valid at hv
  simp only [Bool.and_eq_true, and_assoc] at hv
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hth_b, hb_b, _, _, _⟩
  refine ⟨?_, ?_⟩
  · cases hth : spec.thetaHiOpt with
    | none => trivial
    | some th =>
      rw [hth] at hth_b
      simp only [Bool.and_eq_true] at hth_b
      exact hth_b.1
  · cases hb : spec.betaOpt with
    | none => trivial
    | some bp =>
      rcases bp with ⟨bl, bh⟩
      rw [hb] at hb_b
      simp only [Bool.and_eq_true] at hb_b
      exact ⟨hb_b.1.1, hb_b.1.2⟩

/-- **General-`n` configurable slim-leaf soundness (`checkSlimLeafDI_sound`).** -/
theorem checkSlimLeafDI_sound {ownZs incZs : List Nat} {mgfHorizon : Nat} {useCent : Bool}
    {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {b : Box5Shift} {cert : FiniteLeafCert} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hleaf : checkSlimLeafDI ownZs incZs mgfHorizon useCent spec k b cert = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  have hP := hyp.std
  unfold checkSlimLeafDI at hleaf
  dsimp only at hleaf
  set uL := uShiftToSRat b.uShiftL
  set uU := uShiftToSRat b.uShiftU
  set box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  by_cases hg0 : (spec.valid && Nat.ble k spec.n && box5.validGen &&
      URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
      URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    simp only [Bool.and_eq_true, and_assoc] at hg0
    rcases hg0 with ⟨hspec_val, hk_b, hb_val, _, _, _, _⟩
    have hk : k ≤ spec.n := Nat.le_of_ble_eq_true hk_b
    obtain ⟨hn2, _, hcap_v, _, _, _, _, _, _,
            hlamM_pos, hlamM_v, hd0_pos, hd0_v, _,
            _, hrhoLo_v, _, _, hrhoHi_v, _,
            _, hrNeg_v, _, hrPos_v, ho0_pos, ho0_v, ho1_pos, ho1_v,
            hhMinus_v, hhPlus_v, hdCap_v, hbc_v, hgc_pos, hgc_v, hhc_v,
            hga_v, hgb_v, _, _, _, _⟩ := finite_spec_valid_props hspec_val
    obtain ⟨hth_spec, hb_spec⟩ := finite_spec_opt_valid hspec_val
    have hn1 : 1 ≤ spec.n := by omega
    have hcap_nn : 0 ≤ spec.scoreCap.toReal := spec.scoreCap.toReal_nonneg
    obtain ⟨hpLp, hpLv, hpUv, hpLU, hpU99, hlamLv, hlamUv, _, halLv, halUv, hal0, _, halU1,
            huLv, huUv, _, _, _, ha0Lv, ha0Uv, _⟩ := box5_validGen_props hb_val
    rcases hb_mem with ⟨hp_box, hlam_box0, hα_box0, hu_box, ha0_box⟩
    set one := DInterval.ofNat 1
    set qtr := DInterval.ofURat ⟨1, 4⟩
    set plI := DInterval.ofURat b.pL
    set puI := DInterval.ofURat b.pU
    set pI := DInterval.hullURat b.pL b.pU
    set vLeft := DInterval.mul plI (DInterval.sub one plI)
    set vRight := DInterval.mul puI (DInterval.sub one puI)
    set vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    set vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    set loI0 := DInterval.ofURat b.lamL
    set hiI0 := DInterval.ofURat b.lamU
    set alI0 := DInterval.ofURat b.alL
    set ahI0 := DInterval.ofURat b.alU
    set alphaI0 := DInterval.hullURat b.alL b.alU
    have hpl_nn : NonnegDI plI := nonnegDI_ofURat b.pL
    have hplI := DInterval.mem_ofURat hpLv
    have hpuI := DInterval.mem_ofURat hpUv
    have hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x :=
      fun _ hx => DInterval.mem_hullURat hpLv hpUv hx
    obtain ⟨hvl_nn, _, hvlI, hvhI, hvh_q, hv_all⟩ :=
      finite_variance_bounds_sound hpLv hpUv hpLU hpU99
    have hloI0 := DInterval.mem_ofURat hlamLv
    have hhiI0 := DInterval.mem_ofURat hlamUv
    have halI0 := DInterval.mem_ofURat halLv
    have hahI0 := DInterval.mem_ofURat halUv
    have halphaI0 := DInterval.mem_hullURat halLv halUv hα_box0
    have hlam0_S : (spec.n : ℝ) * Mixture.signNoiseBudget P ∈ Icc loI0.lo.toReal hiI0.hi.toReal :=
      ⟨hloI0.1.trans hlam_box0.1, hlam_box0.2.trans hhiI0.2⟩
    have hst1 := stage1ContractDI_sound hn1 hlamM_pos hd0_pos ho0_pos ho1_pos
      hth_spec hb_spec hyp hplI hpuI hp_box (hpI_all _ hp_box) hvl_nn.lo_nonneg
      (hvlI.1.trans (hv_all _ hp_box).1) ((hv_all _ hp_box).2.trans hvhI.2)
      halI0 hahI0 hal0 halU1 hα_box0 halphaI0 hα0 hα1 hlam0_S
    cases hst1_eq : stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loI0.lo hiI0.hi with
    | fail => rw [hst1_eq] at hleaf; simp at hleaf
    | emptyTheta => rw [hst1_eq] at hst1; exact False.elim hst1
    | emptyBetaVar => rw [hst1_eq] at hst1; exact False.elim hst1
    | emptyBetaAlpha => rw [hst1_eq] at hst1; exact False.elim hst1
    | emptyAlloc => rw [hst1_eq] at hst1; exact False.elim hst1
    | ok loS hiS alI ahI alphaI =>
      rw [hst1_eq] at hleaf hst1
      dsimp only at hleaf hst1
      obtain ⟨hlam_S, al_r, ah_r, hal_nn, hah_le1, hα_box, halI, hahI, halphaI⟩ := hst1
      by_cases hlo_bad : (!SInt.ble SInt.zero loS || !SInt.ble loS hiS) = true
      · simp [hlo_bad] at hleaf
      · simp only [hlo_bad, Bool.false_eq_true, ↓reduceIte] at hleaf
        have hn_pos : (0 : ℝ) < (spec.n : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
        obtain ⟨hloI, hhiI, hlam_box⟩ := clampEndpointsDI_mem hloI0 hhiI0 hlam_box0 hlam_S
        have hlo_nn : 0 ≤ max b.lamL.toReal loS.toReal :=
          b.lamL.toReal_nonneg.trans (le_max_left _ _)
        set loI : DInterval := ⟨loS, SInt.max loS (SInt.min hiS loI0.hi)⟩
        set hiI : DInterval := ⟨SInt.min hiS (SInt.max loS hiI0.lo), hiS⟩
        set lamI : DInterval := ⟨loS, hiS⟩
        have hlamI : lamI.mem ((spec.n : ℝ) * Mixture.signNoiseBudget P) := hlam_S
        set sI := DInterval.divNat lamI spec.n
        set ulI := DInterval.ofSRat uL
        set uhI := DInterval.ofSRat uU
        have hsI : sI.mem (Mixture.signNoiseBudget P) := by
          have hm := DInterval.mem_divNat hlamI hn1
          simpa [sI, mul_div_cancel_left₀ (Mixture.signNoiseBudget P) hn_pos.ne'] using hm
        have hulI := DInterval.mem_ofSRat huLv
        have huhI := DInterval.mem_ofSRat huUv
        have hu_m : (⟨ulI.lo, uhI.hi⟩ : DInterval).mem u :=
          ⟨hulI.1.trans hu_box.1, hu_box.2.trans huhI.2⟩
        cases hsrL : DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) with
        | none => rw [hsrL] at hleaf; simp at hleaf
        | some srLoD =>
          rw [hsrL] at hleaf
          cases hsrH : DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
          | none => rw [hsrH] at hleaf; simp at hleaf
          | some srHiD =>
            rw [hsrH] at hleaf; dsimp only at hleaf
            by_cases hsr_ord : SInt.ble ulI.lo uhI.hi = true
            · simp only [hsr_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
              set sr : DInterval := ⟨srLoD.lo, srHiD.hi⟩
              cases hsr_pg : sr.posGuard with
              | false => rw [hsr_pg] at hleaf; simp at hleaf
              | true =>
                simp only [hsr_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                set hRaw := DInterval.divPos
                  (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                    (DInterval.mulNat spec.n pI)) sr
                set hmHi := (DInterval.ofURat spec.hMinus).hi
                set hpHi := (DInterval.ofURat spec.hPlus).hi
                set hlS := SInt.max hRaw.lo (SInt.negate hmHi)
                set hhS := SInt.min hRaw.hi hpHi
                have hv_ord := hv_all _ hp_box
                have hsr_m : sr.mem (signScaleH P) := by
                  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
                    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                  have hh_eq : signScaleH P =
                      Real.sqrt ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) +
                        Mixture.signNoiseBudget P) := by
                    rw [signScaleH_eq_sqrt_totalVariance hP]; unfold Mixture.signTotalVariance
                    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - (P (Ioi (0 : ℝ)) : ℝ) by linarith only [hw]]
                  rw [hh_eq]
                  exact ⟨(DInterval.mem_sqrtChecked hsrL
                            (DInterval.mem_add (ptF_mem vlI.lo) (ptF_mem sI.lo))).1.trans
                          (Real.sqrt_le_sqrt (by linarith only [hvlI.1, hv_ord.1, hsI.1])),
                         (Real.sqrt_le_sqrt (by linarith only [hvhI.2, hv_ord.2, hsI.2])).trans
                          (DInterval.mem_sqrtChecked hsrH
                            (DInterval.mem_add (ptF_mem vhI.hi) (ptF_mem sI.hi))).2⟩
                have hH_mem_phase : (⟨hlS, hhS⟩ : DInterval).mem H := by
                  have hH_eq : H =
                      ((k : ℝ) + u - (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) / signScaleH P := by
                    field_simp [(signScaleH_pos hP).ne']; linarith only [hku]
                  have hhR := DInterval.mem_divPos hsr_pg
                    (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat k) hu_m)
                      (DInterval.mem_mulNat spec.n (hpI_all _ hp_box))) hsr_m
                  rw [← hH_eq] at hhR
                  have hhm_m := (DInterval.mem_ofURat hhMinus_v).2
                  have hhp_m := (DInterval.mem_ofURat hhPlus_v).2
                  refine ⟨?_, ?_⟩
                  · change hlS.toReal ≤ H
                    dsimp [hlS]; rw [SInt.toReal_max, SInt.toReal_negate]
                    exact max_le hhR.1 (by linarith only [hyp.h_bounds.1, hhm_m])
                  · change H ≤ hhS.toReal
                    dsimp [hhS]; rw [SInt.toReal_min]
                    exact le_min hhR.2 (hyp.h_bounds.2.trans hhp_m)
                split at hleaf
                · exfalso
                  have hlt := (SInt.blt_iff_toReal_lt hhS hlS).mp hleaf
                  linarith only [hH_mem_phase.1, hH_mem_phase.2, hlt]
                · by_cases hh_ord : SInt.ble hlS hhS = true
                  · simp only [hh_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                    cases hqCap : quadraticCapFiniteDI spec.n spec.dCap spec.quads ⟨hlS, hhS⟩ with
                    | none => rw [hqCap] at hleaf; simp at hleaf
                    | some dCapS =>
                      rw [hqCap] at hleaf; dsimp only at hleaf
                      have hdDef_le : supportGapDefect P ≤ dCapS.toReal :=
                        quadraticCapFiniteDI_sound hn1 hdCap_v hH_mem_phase
                          hyp.defect_le hyp.quad_bound hqCap
                      split at hleaf
                      · exfalso
                        have hlt := (SInt.blt_iff_toReal_lt dCapS SInt.zero).mp hleaf
                        rw [SInt.toReal_zero] at hlt
                        linarith only [hP.supportGapDefect_nonneg, hdDef_le, hlt]
                      · by_cases hdCap_nn : SInt.ble SInt.zero dCapS = true
                        · simp only [hdCap_nn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                          exact checkSlimLeafStage3DI_sound hn1 hyp hcap_v hcap_nn
                            hlamM_pos hlamM_v hd0_v hrhoLo_v hrhoHi_v hrNeg_v hrPos_v
                            ho0_v ho1_v hga_v hgb_v hbc_v hgc_pos hgc_v hhc_v
                            hk hpLp hpLv hpUv hpLU hpU99 hlo_nn hal_nn hah_le1 ha0Lv ha0Uv
                            hp_box hlam_box hα_box hu_box ha0_box hα0 hα1 hku
                            hpl_nn hplI hpuI hpI_all hvl_nn hvlI hvhI hv_all hvh_q
                            hloI hhiI hlamI halI hahI halphaI hsI hulI huhI
                            hsr_m hdDef_le (ofURat_hi_lt_one_of_le_99_100 hpUv hpU99) hleaf
                        · simp [hdCap_nn] at hleaf
                  · simp [hh_ord] at hleaf
            · simp [hsr_ord] at hleaf
  · simp [hg0] at hleaf

theorem checkFiniteLeafDI_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {b : Box5Shift} {cert : FiniteLeafCert} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hleaf : checkFiniteLeafDI spec k b cert = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  rw [checkFiniteLeafDI_eq_slim] at hleaf
  exact checkSlimLeafDI_sound hyp hα0 hα1 hku hb_mem hleaf

/-- **General-`n` tree soundness (`checkFiniteTreeAux_sound`):**
structural induction over `tree : FiniteCountTree` combining `splitBox5ShiftMid_sound` and
`checkFiniteLeafDI_sound`. -/
theorem checkFiniteTreeAux_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    ∀ (tree : FiniteCountTree) {curBox : Box5Shift},
      curBox.commonValid →
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) →
      checkFiniteTreeAux spec k curBox tree = true →
      Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal
  | .leaf cert, curBox, _, hmem, htree => by
    unfold checkFiniteTreeAux at htree
    cases hleaf : checkFiniteLeafDI spec k curBox cert with
    | false => rw [hleaf] at htree; simp [forceCountBool] at htree
    | true => exact checkFiniteLeafDI_sound hyp hα0 hα1 hku hmem hleaf
  | .split axis left right, curBox, hcv, hmem, htree => by
    unfold checkFiniteTreeAux at htree
    cases hsp : splitBox5ShiftMid curBox axis with
    | none => rw [hsp] at htree; simp at htree
    | some lr =>
      rcases lr with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      cases hokL : checkFiniteTreeAux spec k lBox left with
      | false => rw [hokL] at htree; simp [forceCountBool] at htree
      | true =>
        rw [hokL] at htree
        simp only [forceCountBool, Bool.cond_true, ↓reduceIte] at htree
        cases hokR : checkFiniteTreeAux spec k rBox right with
        | false => rw [hokR] at htree; simp at htree
        | true =>
          obtain ⟨hcvL, hcvR, hor⟩ := splitBox5ShiftMid_sound hcv hmem hsp
          rcases hor with hmemL | hmemR
          · exact checkFiniteTreeAux_sound hyp hα0 hα1 hku left hcvL hmemL hokL
          · exact checkFiniteTreeAux_sound hyp hα0 hα1 hku right hcvR hmemR hokR

/-- **Root-list dispatch soundness (`checkFiniteRootsAux_sound`):**
any list `roots` passing `checkFiniteRootsAux spec rootBox idx roots = true` supplies a certified
`FiniteCountTree` for every count `k ∈ [idx, spec.n]`. -/
theorem checkFiniteRootsAux_sound (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    ∀ (idx : Nat) (roots : List FiniteCountTree) (k : Nat),
      idx ≤ k → k ≤ spec.n →
      checkFiniteRootsAux spec rootBox idx roots = true →
      ∃ t : FiniteCountTree, checkFiniteTreeAux spec k rootBox t = true
  | idx, [], k, hge, hle, haux => by
    unfold checkFiniteRootsAux at haux
    have heq := Nat.eq_of_beq_eq_true haux
    change idx = spec.n + 1 at heq
    omega
  | idx, t :: ts, k, hge, hle, haux => by
    unfold checkFiniteRootsAux at haux
    have hble : Nat.ble idx spec.n = true := Nat.ble_eq_true_of_le (hge.trans hle)
    rw [hble] at haux; simp only [↓reduceIte] at haux
    cases hok : checkFiniteTreeAux spec idx rootBox t with
    | false => rw [hok] at haux; simp [forceCountBool] at haux
    | true =>
      rw [hok] at haux
      simp only [forceCountBool, Bool.cond_true, ↓reduceIte] at haux
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨t, hok⟩
      · exact checkFiniteRootsAux_sound spec rootBox (idx + 1) ts k hlt hle haux

end IrreducibleCountSoundness

/-- Nearest-count `(k, u)` and positive-variance share `α ∈ [0, 1]` root-box witness under `FiniteCountHyp`. -/
theorem finite_rootBox_witness {spec : FiniteCountSpec}
    (hspec_v : spec.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H) :
    spec.rootBoxShift.commonValid ∧
    ∃ (k : Nat) (α u : ℝ),
      k ≤ spec.n ∧
      (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
        (1 - α) * Mixture.signNoiseBudget P ∧
      (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
        α * Mixture.signNoiseBudget P ∧
      (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u ∧
      spec.rootBoxShift.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) := by
  have hP := hyp.std
  obtain ⟨hn2, _, _, _, _, _, _, _, _,
          hlamM_pos, _, _, _, _,
          _, _, _, _, _, _,
          _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _,
          hcov_lam, hcov_hm, hcov_hp, hroot_cv⟩ := finite_spec_valid_props hspec_v
  have hn_pos : (0 : ℝ) < (spec.n : ℝ) := Nat.cast_pos.mpr (by omega)
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hs_decomp : (1 - p) * s0 + p * s1 = s := by
    dsimp [s, s0, s1]; unfold Mixture.signNoiseBudget
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hs0_nn : 0 ≤ (1 - p) * s0 :=
    mul_nonneg (by linarith only [hp_ioo.2]) (integral_nonneg fun _ => sq_nonneg _)
  have hs1_nn : 0 ≤ p * s1 :=
    mul_nonneg hp_ioo.1.le (integral_nonneg fun _ => sq_nonneg _)
  have hs_nn : 0 ≤ s := by linarith only [hs_decomp, hs0_nn, hs1_nn]
  -- 1. Construct `α ∈ [0, 1]`:
  set α : ℝ := if s = 0 then 0 else p * s1 / s
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := by
    dsimp [α]
    split_ifs with hs0_eq
    · exact ⟨le_rfl, zero_le_one⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0_eq)
      exact ⟨div_nonneg hs1_nn hs_pos.le, (div_le_one hs_pos).mpr (by linarith only [hs_decomp, hs0_nn])⟩
  have hα1 : p * s1 = α * s := by
    dsimp [α]
    split_ifs with hs0_eq
    · rw [hs0_eq] at hs_decomp ⊢
      linarith only [hs_decomp, hs0_nn, hs1_nn]
    · exact (div_mul_cancel₀ _ hs0_eq).symm
  have hα0 : (1 - p) * s0 = (1 - α) * s := by
    linarith only [hs_decomp, hα1, show (1 - α) * s = s - α * s by ring]
  -- 2. Prove `0 < signScaleH P < 1` and `z ∈ [0, n]`:
  have hh_lt_one : signScaleH P < 1 := by
    have hh2 : (signScaleH P) ^ 2 = p * (1 - p) + s := by
      rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
      rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
    have hpq_qtr : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hs_lt : s < 3 / 4 := by
      have h1 : (spec.n : ℝ) * s < 3 * (spec.n : ℝ) / 4 :=
        lt_of_le_of_lt hyp.lam_max hcov_lam
      have h2 : (spec.n : ℝ) * (s - 3 / 4) < 0 := by linarith only [h1]
      by_contra hge
      have hnn : 0 ≤ (spec.n : ℝ) * (s - 3 / 4) :=
        mul_nonneg hn_pos.le (by linarith only [not_lt.mp hge])
      linarith only [h2, hnn]
    have hh2_lt : (signScaleH P) ^ 2 < 1 := by linarith only [hh2, hpq_qtr, hs_lt]
    nlinarith [signScaleH_pos hP, hh2_lt]
  set z := (spec.n : ℝ) * p + signScaleH P * H
  have hz_lo : 0 ≤ z := by
    have hh_pos := signScaleH_pos hP
    have h1 : -spec.hMinus.toReal ≤ signScaleH P * H := by
      have hm1 : signScaleH P * (-spec.hMinus.toReal) ≤ signScaleH P * H :=
        mul_le_mul_of_nonneg_left hyp.h_bounds.1 hh_pos.le
      have hm2 : -spec.hMinus.toReal ≤ signScaleH P * (-spec.hMinus.toReal) := by
        have := mul_le_mul_of_nonneg_right hh_lt_one.le spec.hMinus.toReal_nonneg
        linarith only [this]
      exact hm2.trans hm1
    have hnp : (spec.n : ℝ) * spec.pL.toReal ≤ (spec.n : ℝ) * p :=
      mul_le_mul_of_nonneg_left hyp.prob_mem.1 hn_pos.le
    dsimp [z]
    linarith only [hcov_hm, hnp, h1]
  have hz_hi : z ≤ (spec.n : ℝ) := by
    have hh_pos := signScaleH_pos hP
    have h1 : signScaleH P * H ≤ spec.hPlus.toReal := by
      calc
        signScaleH P * H ≤ signScaleH P * spec.hPlus.toReal :=
          mul_le_mul_of_nonneg_left hyp.h_bounds.2 hh_pos.le
        _ ≤ 1 * spec.hPlus.toReal :=
          mul_le_mul_of_nonneg_right hh_lt_one.le spec.hPlus.toReal_nonneg
        _ = spec.hPlus.toReal := one_mul _
    have hnp : (spec.n : ℝ) * p ≤ (spec.n : ℝ) * spec.pU.toReal :=
      mul_le_mul_of_nonneg_left hyp.prob_mem.2 hn_pos.le
    dsimp [z]
    linarith only [hcov_hp, hnp, h1]
  -- 3. Construct nearest count `k ≤ spec.n` and `u ∈ [-1/2, 1/2]`:
  set k_int : ℤ := ⌊z + 1 / 2⌋
  have hk_int_nn : 0 ≤ k_int := Int.floor_nonneg.mpr (by linarith only [hz_lo])
  set k : ℕ := Int.toNat k_int
  have hk_cast_int : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_int_nn
  have hk_cast_real : (k : ℝ) = (k_int : ℝ) := by exact_mod_cast hk_cast_int
  have hfl_le : (k : ℝ) ≤ z + 1 / 2 := by rw [hk_cast_real]; exact Int.floor_le (z + 1 / 2)
  have hfl_lt : z + 1 / 2 < (k : ℝ) + 1 := by rw [hk_cast_real]; exact Int.lt_floor_add_one (z + 1 / 2)
  have hk_le_n : k ≤ spec.n := by
    have hlt_r : (k : ℝ) < ((spec.n + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [hfl_le, hz_hi]
    have hlt_n : k < spec.n + 1 := by exact_mod_cast hlt_r
    omega
  set u := z - (k : ℝ)
  have hku : (spec.n : ℝ) * p + signScaleH P * H = (k : ℝ) + u := by dsimp [z, u]; ring
  have hu_mem : u ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by dsimp [u]; linarith only [hfl_le], by dsimp [u]; linarith only [hfl_lt]⟩
  -- 4. Verify `spec.rootBoxShift.mem`:
  obtain ⟨g, hgL, hgR, hcanon, ha0_nn, ha1_nn, _, _, _, _, _, _⟩ :=
    finite_canonical_inward_props hyp
  have ha0_le_d0 : canonicalNegInward P ≤ spec.d0.toReal := by
    have haff := hyp.inward_affine g hgL hgR
    rw [← hcanon] at haff
    have hlamM_pos_r : 0 < spec.lamMax.toReal := URat.toReal_pos_of_pos hlamM_pos
    have hq_nn : 0 ≤ ((spec.n : ℝ) * s) / spec.lamMax.toReal :=
      div_nonneg (mul_nonneg hn_pos.le hs_nn) hlamM_pos_r.le
    have h1 : spec.d0.toReal * (1 - ((spec.n : ℝ) * s) / spec.lamMax.toReal) ≤ spec.d0.toReal := by
      have := mul_nonneg spec.d0.toReal_nonneg hq_nn
      linarith only [this,
        show spec.d0.toReal * (1 - ((spec.n : ℝ) * s) / spec.lamMax.toReal) =
          spec.d0.toReal - spec.d0.toReal * (((spec.n : ℝ) * s) / spec.lamMax.toReal) by ring]
    linarith only [ha1_nn, haff, h1]
  have hroot_mem : spec.rootBoxShift.mem p ((spec.n : ℝ) * s) α u (canonicalNegInward P) := by
    unfold FiniteCountSpec.rootBoxShift Box5Shift.mem
    refine ⟨hyp.prob_mem, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, hyp.lam_max⟩
      unfold URat.toReal; simp only [Nat.cast_zero, zero_div]
      exact mul_nonneg hn_pos.le hs_nn
    · refine ⟨?_, ?_⟩
      · unfold URat.toReal; norm_num; exact hα_mem.1
      · unfold URat.toReal; norm_num; exact hα_mem.2
    · rw [uShiftToSRat_toReal rfl, uShiftToSRat_toReal rfl]
      refine ⟨?_, ?_⟩
      · unfold URat.toReal; norm_num; linarith only [hu_mem.1]
      · unfold URat.toReal; norm_num; linarith only [hu_mem.2]
    · refine ⟨?_, ha0_le_d0⟩
      unfold URat.toReal; simp only [Nat.cast_zero, zero_div]
      exact ha0_nn
  exact ⟨hroot_cv, k, α, u, hk_le_n, hα0, hα1, hku, hroot_mem⟩

theorem checkFiniteCountForest_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List FiniteCountTree}
    (hforest : checkFiniteCountForest spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkFiniteCountForest at hforest
  simp only [Bool.and_eq_true, and_assoc] at hforest
  rcases hforest with ⟨hspec_v, _, hroots⟩
  obtain ⟨hroot_cv, k, α, u, hk_le_n, hα0, hα1, hku, hroot_mem⟩ :=
    finite_rootBox_witness hspec_v hyp
  obtain ⟨t, ht_ok⟩ := checkFiniteRootsAux_sound spec spec.rootBoxShift 0 roots k
    (Nat.zero_le k) hk_le_n hroots
  exact checkFiniteTreeAux_sound hyp hα0 hα1 hku t hroot_cv hroot_mem ht_ok

/--Strict `< esseenConstant` wrapper around `checkFiniteCountForest_sound` whenever
`spec.scoreCap ≤ 409732183701 / 1000000000000`. -/
theorem checkFiniteCountForest_lt_esseenConstant {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List FiniteCountTree}
    (hcap_lt : URat.leVal spec.scoreCap ⟨409732183701, 1000000000000⟩ = true)
    (hforest : checkFiniteCountForest spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) < esseenConstant := by
  have hle := checkFiniteCountForest_sound hyp hforest
  have hspec_v : spec.valid = true := by
    unfold checkFiniteCountForest at hforest
    simp only [Bool.and_eq_true, and_assoc] at hforest
    exact hforest.1
  obtain ⟨_, _, hcap_v, _⟩ := finite_spec_valid_props hspec_v
  have hcap_le : spec.scoreCap.toReal ≤ (409732183701 / 1000000000000 : ℝ) :=
    (URat.toReal_le_of_leVal hcap_v rfl hcap_lt).trans_eq (by unfold URat.toReal; norm_num)
  exact (hle.trans hcap_le).trans_lt esseenConstant_gt_409732183701_div_1000000000000

/-! ## 5. Formal Corrupted & Incomplete-Cover Rejection Controls -/

def sampleBadFiniteSpec : FiniteCountSpec :=
  { n := 30
  , scoreCap := ⟨4097319, 10000000⟩
  , pL := ⟨39, 100⟩
  , pU := ⟨40, 100⟩
  , lamMax := ⟨1, 5⟩
  , d0 := ⟨1, 5⟩
  , rhoLo := ⟨1, 1⟩
  , rhoHi := ⟨11, 10⟩
  , rNeg := ⟨11, 5⟩
  , rPos := ⟨12, 5⟩
  , outer0 := ⟨6, 5⟩
  , outer1 := ⟨7, 5⟩
  , hMinus := ⟨2, 1⟩
  , hPlus := ⟨2, 1⟩
  , dCap := ⟨2, 1⟩
  , bCharge := ⟨0, 1⟩
  , gCharge := ⟨1, 1⟩
  , hCharge := ⟨1, 20⟩
  , gapA := ⟨1, 10⟩
  , gapB := ⟨1, 10⟩
  , quads := []
  , thetaHiOpt := none
  , betaOpt := none
  , useAlloc := true }

/-- Malformed, incomplete, or unsound count-forest certificates are rejected by
`checkFiniteCountForest`, `splitBox5ShiftMid`, `checkFiniteLeafDI`, and `FiniteCountSpec.valid`:
1. Empty forest `[]` (`false`).
2. Incomplete forest of length `30` instead of `31` (`false`).
3. Out-of-range split axis `5` (`none`).
4. Unjustified `.fast` claim on unsplit root box (`false`).
5. Unjustified `.emptyPhase` claim at `k = 12` where `H = 0` is feasible (`false`).
6. Invalid `FiniteCountSpec` violating nearest-count `signScaleH < 1` coverage (`false`). -/
theorem checkFiniteCountForest_rejects_corrupted :
    sampleBadFiniteSpec.valid = true ∧
    checkFiniteCountForest sampleBadFiniteSpec [] = false ∧
    checkFiniteCountForest sampleBadFiniteSpec
      (List.replicate 30 (.leaf ⟨[], [], .fast⟩)) = false ∧
    splitBox5ShiftMid sampleBadFiniteSpec.rootBoxShift 5 = none ∧
    checkFiniteLeafDI sampleBadFiniteSpec 15 sampleBadFiniteSpec.rootBoxShift
      ⟨[], [], .fast⟩ = false ∧
    checkFiniteLeafDI sampleBadFiniteSpec 12 sampleBadFiniteSpec.rootBoxShift
      ⟨[], [], .emptyPhase⟩ = false ∧
    ({ sampleBadFiniteSpec with lamMax := ⟨30, 1⟩ } : FiniteCountSpec).valid = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BerryEsseen

end

