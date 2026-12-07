module

public import BerryEsseen.Certificates.FiveGeneralCountDefs
public import BerryEsseen.Certificates.FiveCount002Certs

/-!
# Soundness of the General Five-Summand Count-Forest Checker (`0 < pL ≤ pU ≤ 99 / 100`)

Proves `checkGeneral5LeafDI_sound`, `splitBox5GenChecked_sound`, `checkGeneral5TreeAux_sound`, and
`checkGeneral5Forest_sound` for any valid `spec : General5CountSpec` across `(0, 99 / 100]` and
arbitrary third-moment bands `[ρLo, ρHi]` (`B0`, `BN`, `B2`, `B3`), together with corrupted
certificate rejection tests.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. General Five-Summand Count Localization Hypothesis -/

/-- Acquired localization and resource-pricing hypotheses on `(P, H)` for `spec : General5CountSpec`. -/
structure General5CountHyp (spec : General5CountSpec) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  std : StandardizedLaw P
  supp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-spec.gapA.toReal) spec.gapB.toReal
  mean_lo : spec.mLo.toReal ≤ halfAbsMean P
  mean_hi : halfAbsMean P ≤ spec.mHi.toReal
  abs_H_le : |H| ≤ spec.hMax.toReal
  defect_le : supportGapDefect P ≤ spec.dCap.toReal
  supp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.rNeg.toReal) spec.rPos.toReal
  gamma_hi : thirdSignedMoment P ≤ spec.gammaHi.toReal
  rho_lo : spec.rhoLo.toReal ≤ thirdAbsoluteMoment P
  rho_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal
  lam_max : 5 * Mixture.signNoiseBudget P ≤ spec.lamTight.toReal
  inward_budget : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    spec.bCharge.toReal +
      spec.gCharge.toReal * (negNormInward P (-g.left) + posNormInward P g.right) +
      spec.hCharge.toReal * (5 * Mixture.signNoiseBudget P) ≤ supportGapDefect P
  inward_affine : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    negNormInward P (-g.left) + posNormInward P g.right ≤
      spec.rootBox.a0U.toReal *
        (1 - (5 * Mixture.signNoiseBudget P) / spec.rootBox.lamU.toReal)

private theorem ptG_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

/-! ## 2. General `Box5.validGen`, `pU ≤ 99 / 100`, and Non-Monotone `p (1 - p)` Enclosure -/

private theorem nat_mul_defG (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_defG (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_defG (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_div_defG (a b : Nat) : Nat.div a b = a / b := rfl

private theorem sint_neg_false_of_posG {s : SInt} (hs : 0 < s.toReal) : s.neg = false := by
  rcases s with ⟨neg, mag⟩
  cases neg
  · rfl
  · exfalso
    unfold SInt.toReal SInt.toInt at hs
    simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hs
    have hnn : 0 ≤ (mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
    linarith

private theorem nonnegDI_invPosG (a : DInterval) : NonnegDI (DInterval.invPos a) := by
  unfold DInterval.invPos; exact ⟨rfl, rfl⟩

private theorem nonnegDI_sqG {a : DInterval} (ha : NonnegDI a) : NonnegDI (DInterval.sq a) := by
  unfold DInterval.sq; rw [ha.1, ha.2]; exact ⟨rfl, rfl⟩

private theorem nonnegDI_powAuxG : ∀ (fuel : Nat) {a : DInterval} (_ : NonnegDI a) (n : Nat),
    NonnegDI (DInterval.powAux fuel a n)
  | 0, _, _, _ => nonnegDI_ofNat 1
  | fuel + 1, a, ha, n => by
    unfold DInterval.powAux
    split_ifs
    · exact nonnegDI_ofNat 1
    · exact ha
    · exact nonnegDI_powAuxG fuel (nonnegDI_sqG ha) (Nat.div n 2)
    · exact nonnegDI_mul (nonnegDI_powAuxG fuel (nonnegDI_sqG ha) (Nat.div n 2)) ha

private theorem nonnegDI_powG {a : DInterval} (ha : NonnegDI a) (n : Nat) :
    NonnegDI (DInterval.pow a n) :=
  nonnegDI_powAuxG n ha n

private theorem nonnegDI_mulNatG (k : Nat) {a : DInterval} (ha : NonnegDI a) :
    NonnegDI (DInterval.mulNat k a) := ⟨ha.1, ha.2⟩

theorem ofURat_hi_lt_one_of_le_99_100 {q : URat}
    (hq : q.valid = true) (hle : q.toReal ≤ 99 / 100) :
    (DInterval.ofURat q).hi.toReal < 1 := by
  have hd_pos_r : (0 : ℝ) < (q.den : ℝ) := q.den_pos_of_valid hq
  have hd1 : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  have hmul_r : (q.num : ℝ) * 100 ≤ 99 * (q.den : ℝ) :=
    (div_le_div_iff₀ hd_pos_r (by norm_num)).mp hle
  have hmul_n : q.num * 100 ≤ 99 * q.den := by exact_mod_cast hmul_r
  have hnum_lt : (q.den - 1) + prawitzGridScale * q.num < q.den * prawitzGridScale := by
    unfold prawitzGridScale; omega
  have hdiv_lt : ((q.den - 1) + prawitzGridScale * q.num) / q.den < prawitzGridScale :=
    Nat.div_lt_of_lt_mul hnum_lt
  unfold DInterval.ofURat SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_defG, nat_add_defG, nat_sub_defG,
    nat_div_defG, Int.cast_natCast]
  rw [div_lt_one prawitzGridScale_pos]
  exact_mod_cast hdiv_lt

theorem nonnegDI_one_sub_ofURat_99_100 {q : URat}
    (hq : q.valid = true) (hle : q.toReal ≤ 99 / 100) :
    NonnegDI (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q)) := by
  have hhi_lt : (DInterval.ofURat q).hi.toReal < 1 := ofURat_hi_lt_one_of_le_99_100 hq hle
  have hlo_m := DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hq)
  rw [Nat.cast_one] at hlo_m
  set subI := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q)
  have hlo_pos : 0 < subI.lo.toReal := by
    have hpos : 0 < 1 - (DInterval.ofURat q).hi.toReal := by linarith
    have heq : subI.lo.toReal = 1 - (DInterval.ofURat q).hi.toReal := by
      change (SInt.add (DInterval.ofNat 1).lo (SInt.negate (DInterval.ofURat q).hi)).toReal = _
      rw [SInt.toReal_add, SInt.toReal_negate, DInterval.toReal_ofNat_lo, Nat.cast_one]
      ring
    rwa [heq]
  have hhi_pos : 0 < subI.hi.toReal := lt_of_lt_of_le (by linarith [q.toReal_nonneg]) hlo_m.2
  exact ⟨sint_neg_false_of_posG hlo_pos, sint_neg_false_of_posG hhi_pos⟩

private theorem binom5MassBoundsDI_lo_nonneg_99_100 {pl pu : URat}
    (hpl : pl.valid = true) (hpu : pu.valid = true)
    (hpl_le : pl.toReal ≤ 99 / 100) (hpu_le : pu.toReal ≤ 99 / 100) (k : Nat) :
    0 ≤ (binom5MassBoundsDI pl pu k).1.toReal := by
  have hterm : ∀ {q : URat}, q.valid = true → q.toReal ≤ 99 / 100 →
      0 ≤ (binom5TermDI (DInterval.ofURat q) k).lo.toReal := by
    intro q hqv hql
    have hsub_nn := nonnegDI_one_sub_ofURat_99_100 hqv hql
    have hterm_nn : NonnegDI (binom5TermDI (DInterval.ofURat q) k) :=
      nonnegDI_mulNatG _ (nonnegDI_mul (nonnegDI_powG (nonnegDI_ofURat q) k)
        (nonnegDI_powG hsub_nn (5 - k)))
    exact hterm_nn.lo_nonneg
  unfold binom5MassBoundsDI
  dsimp only
  rw [SInt.toReal_min]
  exact le_min (hterm hpl hpl_le) (hterm hpu hpu_le)

theorem box5_validGen_props {b : Box5} (hv : b.validGen = true) :
    b.pL.pos = true ∧ b.pL.valid = true ∧ b.pU.valid = true ∧
    b.pL.toReal ≤ b.pU.toReal ∧ b.pU.toReal ≤ 99 / 100 ∧
    b.lamL.valid = true ∧ b.lamU.valid = true ∧ b.lamL.toReal ≤ b.lamU.toReal ∧
    b.alL.valid = true ∧ b.alU.valid = true ∧
    0 ≤ b.alL.toReal ∧ b.alL.toReal ≤ b.alU.toReal ∧ b.alU.toReal ≤ 1 ∧
    b.uL.valid = true ∧ b.uU.valid = true ∧
    (-1 / 2 : ℝ) ≤ b.uL.toReal ∧ b.uL.toReal ≤ b.uU.toReal ∧ b.uU.toReal ≤ 1 / 2 ∧
    b.a0L.valid = true ∧ b.a0U.valid = true ∧ b.a0L.toReal ≤ b.a0U.toReal := by
  unfold Box5.validGen at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpLp, hpUv⟩, hpLU⟩, hpU99⟩, hlamLv⟩, hlamUv⟩, hlamLU⟩,
    halLv⟩, halUv⟩, halLU⟩, halU1⟩, huLv⟩, huUv⟩, huL_ge⟩, huLU⟩, huU_le⟩, ha0Lv⟩, ha0Uv⟩, ha0LU⟩
  have hpLv := URat.valid_of_pos hpLp
  exact ⟨hpLp, hpLv, hpUv,
    URat.toReal_le_of_leVal hpLv hpUv hpLU,
    (URat.toReal_le_of_leVal hpUv rfl hpU99).trans_eq (by unfold URat.toReal; norm_num),
    hlamLv, hlamUv, URat.toReal_le_of_leVal hlamLv hlamUv hlamLU,
    halLv, halUv, b.alL.toReal_nonneg,
    URat.toReal_le_of_leVal halLv halUv halLU,
    (URat.toReal_le_of_leVal halUv rfl halU1).trans_eq (by unfold URat.toReal; norm_num),
    huLv, huUv,
    (by unfold SRat.toReal; norm_num : (-1 / 2 : ℝ) = (⟨true, 1, 2⟩ : SRat).toReal).trans_le
      (SRat.toReal_le_of_leVal rfl huLv huL_ge),
    SRat.toReal_le_of_leVal huLv huUv huLU,
    (SRat.toReal_le_of_leVal huUv rfl huU_le).trans_eq (by unfold SRat.toReal; norm_num),
    ha0Lv, ha0Uv, URat.toReal_le_of_leVal ha0Lv ha0Uv ha0LU⟩

private theorem gen_spec_valid_props {spec : General5CountSpec} (hv : spec.valid = true) :
    spec.scoreCap.pos = true ∧ spec.scoreCap.valid = true ∧
    spec.rootBox.validGen = true ∧
    spec.rootBox.lamU.pos = true ∧ spec.rootBox.lamU.valid = true ∧
    spec.rootBox.a0U.pos = true ∧ spec.rootBox.a0U.valid = true ∧
    spec.rhoLo.pos = true ∧ spec.rhoLo.valid = true ∧
    1 ≤ spec.rhoLo.toReal ∧
    spec.rhoHi.pos = true ∧ spec.rhoHi.valid = true ∧
    spec.rhoLo.toReal ≤ spec.rhoHi.toReal ∧
    spec.rNeg.pos = true ∧ spec.rNeg.valid = true ∧
    spec.rPos.pos = true ∧ spec.rPos.valid = true ∧
    spec.mLo.pos = true ∧ spec.mLo.valid = true ∧
    spec.mHi.pos = true ∧ spec.mHi.valid = true ∧
    spec.gammaHi.valid = true ∧
    spec.gapA.pos = true ∧ spec.gapA.valid = true ∧
    spec.gapB.pos = true ∧ spec.gapB.valid = true ∧
    spec.hMax.valid = true ∧ spec.dCap.valid = true ∧ spec.lamTight.valid = true ∧
    spec.bCharge.valid = true ∧
    spec.gCharge.pos = true ∧ spec.gCharge.valid = true ∧
    spec.hCharge.valid = true := by
  unfold General5CountSpec.valid at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hroot⟩, hlamUp⟩, ha0Up⟩, hrlp⟩, hrl1⟩, hrhp⟩, hrlh⟩,
    hrnp⟩, hrpp⟩, hmlp⟩, hmhp⟩, hghv⟩, hgap⟩, hgbp⟩, hhmv⟩, hdcv⟩, hltv⟩, hbcv⟩, hgcp⟩, hhcv⟩
  have hrlv := URat.valid_of_pos hrlp
  have hrhv := URat.valid_of_pos hrhp
  exact ⟨hcap, URat.valid_of_pos hcap, hroot,
    hlamUp, URat.valid_of_pos hlamUp, ha0Up, URat.valid_of_pos ha0Up,
    hrlp, hrlv,
    (by unfold URat.toReal; norm_num : (1 : ℝ) = (⟨1, 1⟩ : URat).toReal).trans_le
      (URat.toReal_le_of_leVal rfl hrlv hrl1),
    hrhp, hrhv, URat.toReal_le_of_leVal hrlv hrhv hrlh,
    hrnp, URat.valid_of_pos hrnp, hrpp, URat.valid_of_pos hrpp,
    hmlp, URat.valid_of_pos hmlp, hmhp, URat.valid_of_pos hmhp,
    hghv, hgap, URat.valid_of_pos hgap, hgbp, URat.valid_of_pos hgbp,
    hhmv, hdcv, hltv, hbcv, hgcp, URat.valid_of_pos hgcp, hhcv⟩

private theorem qtrDI_exact :
    (DInterval.ofURat ⟨1, 4⟩).lo.toReal = 1 / 4 ∧
    (DInterval.ofURat ⟨1, 4⟩).hi.toReal = 1 / 4 := by
  unfold DInterval.ofURat SInt.toReal SInt.toInt prawitzGridScale
  simp only [nat_mul_defG, nat_add_defG, nat_sub_defG, nat_div_defG]
  norm_num

private theorem dinterval_add_hi_toReal (a b : DInterval) :
    (DInterval.add a b).hi.toReal = a.hi.toReal + b.hi.toReal := by
  simp [DInterval.add, SInt.toReal_add]

private theorem sint_min_neg_false {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.min a b).neg = false := by
  unfold SInt.min; split_ifs <;> assumption

private theorem sint_max_neg_false {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.max a b).neg = false := by
  unfold SInt.max; split_ifs <;> assumption

private theorem urat_leVal_iff_toReal_le {a b : URat} (ha : a.valid = true) (hb : b.valid = true) :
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
    simp only [nat_mul_defG]
    exact Nat.ble_eq_true_of_le hmul_n

/-- Non-monotone enclosure of `x (1 - x)` on `[pL, pU] ⊆ (0, 99 / 100]`. -/
private theorem general_variance_bounds_sound {pL pU : URat}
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
    ⟨sint_min_neg_false hvL_nn.1 hvR_nn.1, sint_min_neg_false hvL_nn.2 hvR_nn.2⟩
  have hvlI_m : vlI.mem vL := by
    refine ⟨?_, ?_⟩
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.1 hvR_m.1
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.2 hvR_m.2
  have hhalf_eq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by unfold URat.toReal; norm_num
  have hstrad_iff :
      (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true ↔
        (pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal) := by
    rw [Bool.and_eq_true, urat_leVal_iff_toReal_le hpLv rfl, urat_leVal_iff_toReal_le rfl hpUv,
        hhalf_eq]
  have hpq_quarter : ∀ t : ℝ, t * (1 - t) ≤ 1 / 4 := fun t => by
    nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨hvl_nn, ?_, hvlI_m, ?_, ?_, ?_⟩
  · split_ifs
    · exact hqtr_nn
    · exact ⟨sint_min_neg_false hqtr_nn.2 (sint_max_neg_false hvL_nn.1 hvR_nn.1),
             sint_min_neg_false hqtr_nn.2 (sint_max_neg_false hvL_nn.2 hvR_nn.2)⟩
  · by_cases hst : pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal
    · have hb : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true := hstrad_iff.mpr hst
      simp only [hb, hst, and_self, ↓reduceIte]
      exact ⟨qtrDI_exact.1.le, qtrDI_exact.2.ge⟩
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
        rw [SInt.toReal_min, SInt.toReal_max, qtrDI_exact.2]
        exact le_min (max_le (hpq_quarter _) (hpq_quarter _)) (max_le_max hvL_m.2 hvR_m.2)
  · split_ifs
    · exact qtrDI_exact.2.le
    · change (SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)).toReal ≤ 1 / 4
      rw [SInt.toReal_min, qtrDI_exact.2]
      exact min_le_left _ _
  · intro x hx
    refine ⟨?_, ?_⟩
    · rcases le_total x (1 / 2) with hx_lo | hx_hi
      · have h1 : pL.toReal * (1 - pL.toReal) ≤ x * (1 - x) := pq_mono_below_half hx.1 hx_lo
        exact (min_le_left _ _).trans h1
      · have h1 : pU.toReal * (1 - pU.toReal) ≤ x * (1 - x) := by
          have hd : x * (1 - x) - pU.toReal * (1 - pU.toReal) =
              (pU.toReal - x) * (x + pU.toReal - 1) := by ring
          nlinarith [hx.2, hx_hi]
        exact (min_le_right _ _).trans h1
    · split_ifs with hst
      · exact hpq_quarter x
      · rcases lt_or_ge pU.toReal (1 / 2) with hpU_lt | hpU_ge
        · have h1 : x * (1 - x) ≤ pU.toReal * (1 - pU.toReal) :=
            pq_mono_below_half hx.2 hpU_lt.le
          exact h1.trans (le_max_right _ _)
        · have hpL_gt : 1 / 2 < pL.toReal := by
            by_contra hle; exact hst ⟨not_lt.mp hle, hpU_ge⟩
          have h1 : x * (1 - x) ≤ pL.toReal * (1 - pL.toReal) := by
            have hd : pL.toReal * (1 - pL.toReal) - x * (1 - x) =
                (x - pL.toReal) * (x + pL.toReal - 1) := by ring
            nlinarith [hx.1, hpL_gt]
          exact h1.trans (le_max_left _ _)

/-! ## 3. Canonical Central Gap and Sub-Lemmas for `checkGeneral5LeafDI_sound` -/

theorem general5_canonical_inward_props {spec : General5CountSpec}
    (hga_pos : spec.gapA.pos = true) (hgb_pos : spec.gapB.pos = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H) :
    ∃ (g : BoundedSupportGap P),
      g.left < 0 ∧ 0 < g.right ∧
      canonicalNegInward P = negNormInward P (-g.left) ∧
      0 ≤ canonicalNegInward P ∧
      0 ≤ posNormInward P g.right ∧
      canonicalNegInward P ≤ (P (Ioi (0 : ℝ)) : ℝ) - spec.gapA.toReal * signScaleH P ∧
      posNormInward P g.right ≤ (1 - (P (Ioi (0 : ℝ)) : ℝ)) - spec.gapB.toReal * signScaleH P ∧
      spec.gapA.toReal + spec.gapB.toReal ≤ -g.left + g.right ∧
      canonicalNegInward P + posNormInward P g.right = 1 - (-g.left + g.right) * signScaleH P ∧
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
  have hga : 0 < spec.gapA.toReal := URat.toReal_pos_of_pos hga_pos
  have hgb : 0 < spec.gapB.toReal := URat.toReal_pos_of_pos hgb_pos
  have hzero : (0 : ℝ) ∉ (P : Measure ℝ).support := fun hz =>
    hyp.supp_gap 0 hz ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, huniq⟩ := hP.existsUnique_boundedSupportGap_at_zero hzero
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
    exact hyp.supp_gap g.left g.left_mem ⟨not_le.mp hlt, hg.1.trans hgb⟩
  have hgR_ge : spec.gapB.toReal ≤ g.right := by
    by_contra hgt
    exact hyp.supp_gap g.right g.right_mem ⟨(by linarith : -spec.gapA.toReal < 0).trans hg.2, not_le.mp hgt⟩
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
  refine ⟨g, hg.1, hg.2, hcanon, ?_, ha1_nn, ?_, ?_, by linarith, ?_, ?_, hB1, ?_, ?_⟩
  · rwa [hcanon]
  · rw [hcanon, ha0_eq]
    have : spec.gapA.toReal * h ≤ (-g.left) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    linarith
  · rw [ha1_eq]
    have : spec.gapB.toReal * h ≤ g.right * h :=
      mul_le_mul_of_nonneg_right hgR_ge hh_pos.le
    linarith
  · rw [hcanon, ha0_eq, ha1_eq]; ring
  · rwa [hcanon]
  · intro σ hσ1 hσ
    dsimp only; rw [hcanon]
    have hsh := physical_defect_sharp_scalar hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ1 hσ
    dsimp only at hsh; rwa [hD_id] at hsh
  · intro σ hσ
    dsimp only; rw [hcanon]
    have hhp := physical_defect_halfplane hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ
    dsimp only at hhp; rwa [hD_id] at hhp

private theorem general5_emptyMean_absurd {spec : General5CountSpec}
    (hml_v : spec.mLo.valid = true) (hmh_v : spec.mHi.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    {vlI vhI sI : DInterval} {vL vU : ℝ}
    (hvl_nn : NonnegDI vlI) (hvh_nn : NonnegDI vhI)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_ord : vL ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∧
      (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vU)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hbr : (match DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩),
                  DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
            | some denMh, some denMl =>
              if denMh.posGuard && denMl.posGuard then
                let mhS := (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi
                let mlS := (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo
                SInt.blt mhS (DInterval.ofURat spec.mLo).lo ||
                SInt.blt (DInterval.ofURat spec.mHi).hi mlS
              else false
            | _, _ => false) = true) : False := by
  have hP := hyp.std
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hvs_eq : v + s = Mixture.signTotalVariance P := by
    unfold Mixture.signTotalVariance; dsimp [v, p, s]; rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hv_pos : 0 < v + s := by rw [hvs_eq]; exact Mixture.signTotalVariance_pos hP
  have hs_real_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hv_real_nn : 0 ≤ v := hvl_nn.lo_nonneg.trans (hvlI.1.trans hv_ord.1)
  have hm_eq : halfAbsMean P = v / Real.sqrt (v + s) := by
    rw [(halfAbsMean_eq_pq_div_signScaleH hP).1, signScaleH_eq_sqrt_totalVariance hP, hvs_eq]
  cases hd1 : DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩) with
  | none => rw [hd1] at hbr; simp at hbr
  | some denMh =>
    rw [hd1] at hbr
    cases hd2 : DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
    | none => rw [hd2] at hbr; simp at hbr
    | some denMl =>
      rw [hd2] at hbr; dsimp only at hbr
      by_cases hpg : (denMh.posGuard && denMl.posGuard) = true
      · simp only [hpg, ↓reduceIte, Bool.or_eq_true] at hbr
        simp only [Bool.and_eq_true] at hpg
        have hd1_m := DInterval.mem_sqrtChecked hd1 (DInterval.mem_add (ptG_mem vhI.lo) (ptG_mem sI.lo))
        have hd2_m := DInterval.mem_sqrtChecked hd2 (DInterval.mem_add (ptG_mem vlI.hi) (ptG_mem sI.hi))
        have hd1_pos : 0 < Real.sqrt (vhI.lo.toReal + sI.lo.toReal) :=
          lt_of_lt_of_le ((DInterval.posGuard_iff denMh).mp hpg.1) hd1_m.1
        rcases hbr with hlo_br | hhi_br
        · have hm_ub : halfAbsMean P ≤ (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi.toReal := by
            rw [hm_eq]
            have hstep1 : v / Real.sqrt (v + s) ≤ vU / Real.sqrt (vU + s) :=
              v_div_sqrt_v_add_s_mono hv_real_nn hv_ord.2 hs_real_nn le_rfl
                (by linarith [hv_pos, hv_ord.2]) hv_pos
            have hstep2 : vU / Real.sqrt (vU + s) ≤ vhI.hi.toReal / Real.sqrt (vU + s) :=
              div_le_div_of_nonneg_right hvhI.2 (Real.sqrt_nonneg _)
            have hstep3 : vhI.hi.toReal / Real.sqrt (vU + s) ≤
                vhI.hi.toReal / Real.sqrt (vhI.lo.toReal + sI.lo.toReal) :=
              div_le_div_of_nonneg_left hvh_nn.hi_nonneg hd1_pos
                (Real.sqrt_le_sqrt (add_le_add hvhI.1 hsI.1))
            exact (hstep1.trans (hstep2.trans hstep3)).trans
              (DInterval.mem_divPos hpg.1 (ptG_mem vhI.hi) hd1_m).2
          have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlo_br
          have hml_m := (DInterval.mem_ofURat hml_v).1
          linarith [hyp.mean_lo]
        · have hm_lb : (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo.toReal ≤ halfAbsMean P := by
            rw [hm_eq]
            rcases eq_or_lt_of_le hvl_nn.lo_nonneg with hvl0 | hvl_pos
            · have hm := (DInterval.mem_divPos hpg.2 (ptG_mem vlI.lo) hd2_m).1
              rw [← hvl0, zero_div] at hm
              exact hm.trans (div_nonneg hv_real_nn (Real.sqrt_nonneg _))
            · have hvL_pos : 0 < vL + s := by linarith [hvlI.1]
              have hstep0 := (DInterval.mem_divPos hpg.2 (ptG_mem vlI.lo) hd2_m).1
              have hstep1 : vlI.lo.toReal / Real.sqrt (vlI.hi.toReal + sI.hi.toReal) ≤
                  vlI.lo.toReal / Real.sqrt (vL + s) :=
                div_le_div_of_nonneg_left hvl_nn.lo_nonneg (Real.sqrt_pos.mpr hvL_pos)
                  (Real.sqrt_le_sqrt (add_le_add hvlI.2 hsI.2))
              have hstep2 : vlI.lo.toReal / Real.sqrt (vL + s) ≤ vL / Real.sqrt (vL + s) :=
                div_le_div_of_nonneg_right hvlI.1 (Real.sqrt_nonneg _)
              have hstep3 : vL / Real.sqrt (vL + s) ≤ v / Real.sqrt (v + s) :=
                v_div_sqrt_v_add_s_mono (hvl_pos.le.trans hvlI.1) hv_ord.1 hs_real_nn le_rfl
                  hv_pos hvL_pos
              exact hstep0.trans (hstep1.trans (hstep2.trans hstep3))
          have hlt := (SInt.blt_iff_toReal_lt _ _).mp hhi_br
          have hmh_m := (DInterval.mem_ofURat hmh_v).2
          linarith [hyp.mean_hi]
      · simp [hpg] at hbr

private theorem general_leaf_planes_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rhoHi : URat} (hrhoHi_v : rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    {b : Box5} {plI puI vlI vhI sI s0 s1 h3HiD h3LoD : DInterval}
    {o0S o1S a0lS a0S a1S dS dCapS rhoLoS xlS xhS ylS yhS c0uS c1uS : SInt}
    {a0 a1 : ℝ}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hs_nn : 0 ≤ sI.lo.toReal)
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
    (_hrho_pos : 0 < rhoLoS.toReal)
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
    let pm := (b.pL.toReal + b.pU.toReal) / 2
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
    filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1], hx.2⟩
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
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hh3L_m := DInterval.mem_sqrtChecked hh3L
    (DInterval.mem_pow (DInterval.mem_add (ptG_mem vlI.lo) (ptG_mem sI.lo)) 3)
  have hh3L_pos : 0 < h3LoD.lo.toReal := (DInterval.posGuard_iff ⟨h3LoD.lo, h3LoD.lo⟩).mp hh3L_pg
  have hh3L_le : h3LoD.lo.toReal ≤ h ^ 3 := by
    have hsq_eq : Real.sqrt ((h ^ 2) ^ 3) = h ^ 3 := by
      rw [show (h ^ 2) ^ 3 = (h ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
    rw [← hsq_eq]
    have hlo_nn : 0 ≤ vlI.lo.toReal + sI.lo.toReal := add_nonneg hvl_nn hs_nn
    exact hh3L_m.1.trans (Real.sqrt_le_sqrt (pow_le_pow_left₀ hlo_nn (by linarith [hh2_eq, hvl, hsI.1]) 3))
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
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem puI.hi)) (ptG_mem c0uS)
      rw [Nat.cast_one] at hm
      have hneg : c0uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c0uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - puI.hi.toReal) * c0uS.toReal := by
        nlinarith only [hpI_box.2, hneg]
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem plI.lo)) (ptG_mem c0uS)
      rw [Nat.cast_one] at hm
      have hnn : 0 ≤ c0uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c0uS SInt.zero).mpr (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - plI.lo.toReal) * c0uS.toReal :=
        mul_le_mul_of_nonneg_right (by linarith only [hpI_box.1]) hnn
      linarith only [h1, h2, hm.2]
  have hpC1u_ge : p * m1 ≤ (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
    dsimp [pC1u]
    split_ifs with hc_neg
    · have hm := DInterval.mem_mul (ptG_mem plI.lo) (ptG_mem c1uS)
      have hneg : c1uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c1uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ plI.lo.toReal * c1uS.toReal := by nlinarith only [hpI_box.1, hneg]
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul (ptG_mem puI.hi) (ptG_mem c1uS)
      have hnn : 0 ≤ c1uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c1uS SInt.zero).mpr (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ puI.hi.toReal * c1uS.toReal :=
        mul_le_mul_of_nonneg_right hpI_box.2 hnn
      linarith only [h1, h2, hm.2]
  have hv12_lo : vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤ v * (1 - 2 * v) :=
    (v_one_sub_two_v_mem_Icc hvl_nn (hvh.trans hvh_q) ⟨hvl, le_rfl⟩).1
  have hv12_hi : v * (1 - 2 * v) ≤ vhI.hi.toReal * (1 - 2 * vhI.hi.toReal) :=
    (v_one_sub_two_v_mem_Icc (hvl_nn.trans hvl) hvh_q ⟨le_rfl, hvh⟩).2
  have hv3s_lo : 3 * vlI.lo.toReal * (s0.lo.toReal + s1.lo.toReal) ≤ 3 * v * (s0_r + s1_r) := by
    nlinarith only [mul_le_mul hvl (add_le_add hs0.1 hs1.1) (add_nonneg hs0_nn hs1_nn) (hvl_nn.trans hvl)]
  have hv3s_hi : 3 * v * (s0_r + s1_r) ≤ 3 * vhI.hi.toReal * (s0.hi.toReal + s1.hi.toReal) := by
    nlinarith only [mul_le_mul hvh (add_le_add hs0.2 hs1.2)
      (add_nonneg (hs0_nn.trans hs0.1) (hs1_nn.trans hs1.1)) ((hvl_nn.trans hvl).trans hvh)]
  have hbaseHi_m := DInterval.mem_add
    (DInterval.mem_mul (ptG_mem vhI.hi)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptG_mem vhI.hi))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem vhI.hi))
      (DInterval.mem_add (ptG_mem s0.hi) (ptG_mem s1.hi)))
  have hbaseLo_m := DInterval.mem_add
    (DInterval.mem_mul (ptG_mem vlI.lo)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptG_mem vlI.lo))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem vlI.lo))
      (DInterval.mem_add (ptG_mem s0.lo) (ptG_mem s1.lo)))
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
      rw [SInt.toReal_maxZero]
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
      linarith [hbaseHi_m.2, hv12_hi, hv3s_hi, hqC0u_ge, hpC1u_ge]
    dsimp [rhohS]; rw [SInt.toReal_min]
    refine le_min (hρ_hi.trans (DInterval.mem_ofURat hrhoHi_v).2) ?_
    have hdiv_m := DInterval.mem_divPos hh3L_pg (ptG_mem rawHiPos) (ptG_mem h3LoD.lo)
    have h1 : thirdAbsoluteMoment P ≤ rawHiPos.toReal / h3LoD.lo.toReal := by
      rw [le_div_iff₀ hh3L_pos]
      exact (mul_le_mul_of_nonneg_left hh3L_le hP.thirdAbsoluteMoment_pos.le).trans hraw_hi
    exact h1.trans hdiv_m.2
  set pm := (b.pL.toReal + b.pU.toReal) / 2
  set w := (b.pU.toReal - b.pL.toReal) / 2
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set wI := DInterval.divNat (DInterval.sub puI plI) 2
  have hpmI : pmI.mem pm := DInterval.mem_divNat (DInterval.mem_add hplI hpuI) (by decide)
  have hwI : wI.mem w := DInterval.mem_divNat (DInterval.mem_sub hpuI hplI) (by decide)
  have hp_pm : |p - pm| ≤ w := by
    dsimp [pm, w]; rw [abs_le]; exact ⟨by linarith [hp_box.1], by linarith [hp_box.2]⟩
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
      exact ⟨by linarith [hm0_m.1, hm1_m.1, neg_abs_le (xlS.toReal + ylS.toReal),
                          le_max_left |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|],
             by linarith [hm0_m.2, hm1_m.2, le_abs_self (xhS.toReal + yhS.toReal),
                          le_max_right |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|]⟩
    have hm := DInterval.mem_mul hwI (ptG_mem maxSumMag)
    rw [abs_mul]
    exact (mul_le_mul hp_pm hsum_abs (abs_nonneg _) (by dsimp [w]; linarith [hp_box.1, hp_box.2])).trans hm.2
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
      (DInterval.mem_sub (DInterval.mem_mul (ptG_mem rhoLoS) (ptG_mem h3LoD.lo))
        (DInterval.mem_mul (ptG_mem vhI.hi)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptG_mem vhI.hi)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem vhI.hi))
        (DInterval.mem_add (ptG_mem s0.hi) (ptG_mem s1.hi)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : rhoLoS.toReal * h3LoD.lo.toReal ≤ thirdAbsoluteMoment P * h ^ 3 :=
      mul_le_mul hrho_lo hh3L_le hh3L_pos.le hP.thirdAbsoluteMoment_pos.le
    linarith [hm.1, hrho_id, hv12_hi, hv3s_hi]
  have hth_ge : -(1 - p) * m0 + p * m1 ≤ thS.toReal := by
    have hm := DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptG_mem rhohS) (ptG_mem h3HiD.hi))
        (DInterval.mem_mul (ptG_mem vlI.lo)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptG_mem vlI.lo)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem vlI.lo))
        (DInterval.mem_add (ptG_mem s0.lo) (ptG_mem s1.lo)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : thirdAbsoluteMoment P * h ^ 3 ≤ rhohS.toReal * h3HiD.hi.toReal :=
      mul_le_mul hrho_le_rhohS hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
        (hP.thirdAbsoluteMoment_pos.le.trans hrho_le_rhohS)
    linarith [hm.2, hrho_id, hv12_lo, hv3s_lo]
  set basePlanes : List (DInterval × DInterval × DInterval) :=
    [ (cxRho, cyRho, ⟨stripHiS, stripHiS⟩)
    , (DInterval.neg cxRho, DInterval.neg cyRho, ⟨SInt.negate stripLoS, SInt.negate stripLoS⟩) ]
  have hbase_valid : PlaneListValid m0 m1 basePlanes := by
    intro pl hpl
    obtain ⟨herr1, herr2⟩ := abs_le.mp herrRho
    rcases List.mem_cons.mp hpl with rfl | hpl2
    · refine ⟨-(1 - pm), pm, stripHiS.toReal, hcxRho, hcyRho, ptG_mem stripHiS, ?_⟩
      dsimp [stripHiS]; rw [SInt.toReal_add]
      linarith [hth_ge, hLrho_split]
    · rcases List.mem_singleton.mp hpl2 with rfl
      refine ⟨1 - pm, -pm, (SInt.negate stripLoS).toReal, ?_, DInterval.mem_neg hcyRho,
        ptG_mem (SInt.negate stripLoS), ?_⟩
      · simpa using DInterval.mem_neg hcxRho
      · dsimp [stripLoS]; rw [SInt.toReal_negate, SInt.toReal_sub]
        linarith [htl_le, hLrho_split]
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
        have hm := DInterval.mem_divPos ho0_pg (ptG_mem s0.lo) (ptG_mem o0S)
        have hdiv : s0.lo.toReal / o0S.toReal ≤ a0 := by
          rw [div_le_iff₀ ho0_pos]
          have : s0_r ≤ o0S.toReal * a0 :=
            (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_pos.le ha0_nn hbdd0).1
          linarith only [hs0.1, this]
        exact hm.1.trans hdiv
      have hl1D_le : l1D.toReal ≤ a1 := by
        have ho1_pg : (⟨o1S, o1S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr ho1_pos
        have hm := DInterval.mem_divPos ho1_pg (ptG_mem s1.lo) (ptG_mem o1S)
        have hdiv : s1.lo.toReal / o1S.toReal ≤ a1 := by
          rw [div_le_iff₀ ho1_pos]
          have : s1_r ≤ a1 * o1S.toReal :=
            (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1_nn ho1_pos.le hbdd1).1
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
          hco1 hco2 hco3 hco4 (ptG_mem plI.lo) (ptG_mem puI.hi)
        rw [hbin_eq] at hbin_min
        refine (hbin_min p hpI_box).trans_eq ?_
        unfold bernoulliDefectSq; ring
      clear_value coBin
      have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
        simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem puI.hi)
      have hc0D_m : c0D.mem (3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem plI.lo))
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 3)))
          (DInterval.mem_mulNat 6 (ptG_mem a0S))
        push_cast at hm; exact hm
      have hc1D_m : c1D.mem (3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 hqLo_m)
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (DInterval.mem_mulNat 6 (ptG_mem a1S))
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
            (DInterval.mem_add (ptG_mem binLo)
              (DInterval.mem_mul (DInterval.mem_mulNat 6 (ptG_mem vlI.lo)) (ptG_mem inwMin)))
            (DInterval.mem_mul (DInterval.mem_mul hqLo_m (ptG_mem s0.lo)) hc0D_m))
          (DInterval.mem_mul (DInterval.mem_mul (ptG_mem plI.lo) (ptG_mem s1.lo)) hc1D_m)
        rw [Nat.cast_ofNat] at hm
        have hinw_t : 6 * vlI.lo.toReal * inwMin.toReal ≤ 6 * v * inwardConcaveF a0 a1 := by
          nlinarith only [mul_le_mul hvl hinw_le hinw_nn (hvl_nn.trans hvl)]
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
          exact ⟨by linarith [hm0_m.1, neg_abs_le xlS.toReal, le_max_left |xlS.toReal| |xhS.toReal|],
                 by linarith [hm0_m.2, le_abs_self xhS.toReal, le_max_right |xlS.toReal| |xhS.toReal|]⟩
        have hm1_abs : |m1| ≤ maxM1.toReal := by
          dsimp [maxM1]; simp only [SInt.toReal_max, SInt.toReal_absVal]; rw [abs_le]
          exact ⟨by linarith [hm1_m.1, neg_abs_le ylS.toReal, le_max_left |ylS.toReal| |yhS.toReal|],
                 by linarith [hm1_m.2, le_abs_self yhS.toReal, le_max_right |ylS.toReal| |yhS.toReal|]⟩
        have hm := DInterval.mem_add
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)) hwI)
            (ptG_mem maxM0))
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hwI)
            (ptG_mem maxM1))
        have hw_nn : 0 ≤ w := by dsimp [w]; linarith [hp_box.1, hp_box.2]
        have he0 : |(σ + 1) * (p - pm) * m0| ≤ (σ + 1) * w * maxM0.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith)) hm0_abs
            (abs_nonneg m0) (by positivity)
        have he1 : |(σ - 1) * (p - pm) * m1| ≤ (σ - 1) * w * maxM1.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith)) hm1_abs
            (abs_nonneg m1) (by positivity)
        linarith [neg_abs_le ((σ + 1) * (p - pm) * m0), neg_abs_le ((σ - 1) * (p - pm) * m1),
                  he0, he1, hm.2]
      clear_value errD maxM0 maxM1
      set axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
      set byD := DInterval.mul (DInterval.sub ssLo one) pmI
      set upperD := DInterval.add
        (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ ⟨h3HiD.hi, h3HiD.hi⟩) ⟨baseDef.lo, baseDef.lo⟩)
        ⟨errD.hi, errD.hi⟩
      refine ⟨-(σ + 1) * (1 - pm), (σ - 1) * pm, upperD.hi.toReal, ?_, ?_, ptG_mem upperD.hi, ?_⟩
      · have hm := DInterval.mem_mul
          (DInterval.mem_neg (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
        simpa [axD] using hm
      · have hm := DInterval.mem_mul
          (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hpmI
        simpa [byD] using hm
      · have hup_m := DInterval.mem_add
          (DInterval.mem_sub (DInterval.mem_mul (ptG_mem dCapS) (ptG_mem h3HiD.hi)) (ptG_mem baseDef.lo))
          (ptG_mem errD.hi)
        have hDh3 : supportGapDefect P * h ^ 3 ≤ dCapS.toReal * h3HiD.hi.toReal :=
          mul_le_mul hdDef_le hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
            (hP.supportGapDefect_nonneg.trans hdDef_le)
        have hsplit : -(σ + 1) * (1 - pm) * m0 + (σ - 1) * pm * m1 =
            (-(σ + 1) * (1 - p) * m0 + (σ - 1) * p * m1) -
              ((σ + 1) * (p - pm) * m0 + (σ - 1) * (p - pm) * m1) := by ring
        linarith [hup_m.2, hDh3, hhp_σ, hbaseDef_le, hsplit, herrD_ge]
    · exact hbase_valid

/-! ## 4. Stage 4, Stage 3, Leaf, Split, Tree, and Forest Soundness -/

section IrreducibleSoundness

attribute [local irreducible]
  bernstein4BoundsDI
  buildGeneralLeafPlanesDI buildLeafQuarticBaseBDI
  binom5TermDI binom5MassBoundsDI binom5CumHiAux
  inwardMinDI applySharpCutsDI boxSharpLowerDI
  incomingPerCount5DI normalLowerDI centeredBinomGauss5DI
  boundedCubicLoDI cubicUpperHiDI
  checkDualEmptyDI evalDualLinearHiDI
  checkNormPiece5
  sigma10DI sqrt5DI quarticKDI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

private theorem checkGeneral5LeafStage4ModeDI_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H u a0 a1 : ℝ}
    (hrhoLo_v : spec.rhoLo.valid = true) (hρ_lo_spec : spec.rhoLo.toReal ≤ thirdAbsoluteMoment P)
    (hrhoHi_v : spec.rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {mode : GenLeafMode}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI vlI vhI sI ulI uhI s0 s1 vInt h3HiD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS
     normLoS centHiS : SInt}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hs_nn : 0 ≤ sI.lo.toReal) (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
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
    (hvInt_m : vInt.mem (Mixture.signCountVariance P 5 k))
    (hbk_nn : 0 ≤ bkLo.toReal) (hbk_le : bkLo.toReal ≤ signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k)
    (hcheap_b : 1 - cheapS.toReal ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
        {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hcum_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) ≤ cumBkHi.toReal)
    (hnorm_b : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt 5 * signScaleH P)))
    (hcent_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt 5 * signScaleH P)) ≤ centHiS.toReal)
    (hinc_tot : (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) ≤
      incS.toReal -
        gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt 5 * signScaleH P)))
    (hinc_aff : (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) ≤
      incLeftS.toReal -
        gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt 5 * signScaleH P)) +
        (incLipS.toReal - gaussLipS.toReal) * (u - b.uL.toReal))
    (hleaf : checkGeneral5LeafStage4ModeDI spec k mode plI puI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩
      sI ulI uhI s0 s1 vInt ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ a0lS a0S a1S o0S o1S dS dCapS h3HiD.hi rhoLoS
      bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal := by
  unfold checkGeneral5LeafStage4ModeDI at hleaf
  dsimp only at hleaf
  set one := DInterval.ofNat 1
  set rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  cases hrho_pg : rhoLoPt.posGuard with
  | false => rw [hrho_pg] at hleaf; simp at hleaf
  | true =>
    simp only [hrho_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    have hrho_pos : 0 < rhoLoS.toReal := (DInterval.posGuard_iff rhoLoPt).mp hrho_pg
    set multHiS := (DInterval.divPos ⟨sqrt5DI.hi, sqrt5DI.hi⟩ rhoLoPt).hi
    set capDI := DInterval.ofURat spec.scoreCap
    set a0Pt : DInterval := ⟨a0S, a0S⟩
    set a1Pt : DInterval := ⟨a1S, a1S⟩
    set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
    set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
    set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
    set o0 : DInterval := ⟨o0S, o0S⟩
    set o1 : DInterval := ⟨o1S, o1S⟩
    have hcapDI := DInterval.mem_ofURat hcap_v
    have hmult_ge : Real.sqrt 5 / thirdAbsoluteMoment P ≤ multHiS.toReal := by
      have hm := DInterval.mem_divPos hrho_pg (ptG_mem sqrt5DI.hi) (ptG_mem rhoLoS)
      have h1 : Real.sqrt 5 / thirdAbsoluteMoment P ≤ sqrt5DI.hi.toReal / rhoLoS.toReal :=
        (div_le_div_of_nonneg_right mem_sqrt5DI.2 hP.thirdAbsoluteMoment_pos.le).trans
          (div_le_div_of_nonneg_left ((Real.sqrt_nonneg 5).trans mem_sqrt5DI.2) hrho_pos hrho_lo)
      exact h1.trans hm.2
    have hscore_pos_mult : 0 < Real.sqrt 5 / thirdAbsoluteMoment P :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) hP.thirdAbsoluteMoment_pos
    cases mode with
    | emptyMean => simp at hleaf
    | emptyPhase => simp at hleaf
    | emptyPhaseResource => simp at hleaf
    | emptySupportVar => simp at hleaf
    | emptySharpBox => simp at hleaf
    | emptyRho => simp at hleaf
    | emptyVarId => simp at hleaf
    | emptyRhoUpper =>
      exfalso
      dsimp only at hleaf
      cases hc0u : cubicUpperHiDI s0 o0S with
      | none => rw [hc0u] at hleaf; simp at hleaf
      | some c0uS =>
        rw [hc0u] at hleaf
        cases hc1u : cubicUpperHiDI s1 o1S with
        | none => rw [hc1u] at hleaf; simp at hleaf
        | some c1uS =>
          rw [hc1u] at hleaf
          cases hh3L : DInterval.sqrtChecked
              (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
          | none => rw [hh3L] at hleaf; simp at hleaf
          | some h3LoD =>
            rw [hh3L] at hleaf; dsimp only at hleaf
            set h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
            cases hh3L_pg : h3LoPt.posGuard with
            | false => rw [hh3L_pg] at hleaf; simp at hleaf
            | true =>
              simp only [hh3L_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bool.or_eq_true] at hleaf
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
              have hh2_eq : h ^ 2 = v + s := by
                have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                  dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
                rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
              have hh3L_m := DInterval.mem_sqrtChecked hh3L
                (DInterval.mem_pow (DInterval.mem_add (ptG_mem vlI.lo) (ptG_mem sI.lo)) 3)
              have hh3L_pos : 0 < h3LoD.lo.toReal := (DInterval.posGuard_iff h3LoPt).mp hh3L_pg
              have hh3L_le : h3LoD.lo.toReal ≤ h ^ 3 := by
                have hsq_eq : Real.sqrt ((h ^ 2) ^ 3) = h ^ 3 := by
                  rw [show (h ^ 2) ^ 3 = (h ^ 3) ^ 2 by ring,
                      Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
                rw [← hsq_eq]
                exact hh3L_m.1.trans (Real.sqrt_le_sqrt (pow_le_pow_left₀ (add_nonneg hvl_nn hs_nn)
                  (by linarith [hh2_eq, hvl, hsI.1]) 3))
              set qC0u := if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
                          else DInterval.sub one ⟨plI.lo, plI.lo⟩
              set pC1u : DInterval := if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩
                                      else ⟨puI.hi, puI.hi⟩
              have hqC0u_ge : -(1 - p) * m0 ≤ (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal := by
                dsimp [qC0u]; split_ifs with hc_neg
                · have hm := DInterval.mem_mul
                    (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem puI.hi)) (ptG_mem c0uS)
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
                    (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem plI.lo)) (ptG_mem c0uS)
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
                · have hm := DInterval.mem_mul (ptG_mem plI.lo) (ptG_mem c1uS)
                  have hneg : c1uS.toReal < 0 := by
                    have := (SInt.blt_iff_toReal_lt c1uS SInt.zero).mp hc_neg
                    rwa [SInt.toReal_zero] at this
                  have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
                  have h2 : p * c1uS.toReal ≤ plI.lo.toReal * c1uS.toReal :=
                    mul_le_mul_of_nonpos_right hpI_box.1 hneg.le
                  linarith only [hm.2, h1, h2]
                · have hm := DInterval.mem_mul (ptG_mem puI.hi) (ptG_mem c1uS)
                  have hnn : 0 ≤ c1uS.toReal := by
                    by_contra hlt
                    exact hc_neg ((SInt.blt_iff_toReal_lt c1uS SInt.zero).mpr
                      (by rw [SInt.toReal_zero]; linarith only [hlt]))
                  have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
                  have h2 : p * c1uS.toReal ≤ puI.hi.toReal * c1uS.toReal :=
                    mul_le_mul_of_nonneg_right hpI_box.2 hnn
                  linarith only [hm.2, h1, h2]
              have hv12_hi : v * (1 - 2 * v) ≤ vhI.hi.toReal * (1 - 2 * vhI.hi.toReal) :=
                (v_one_sub_two_v_mem_Icc (hvl_nn.trans hvl) hvh_q ⟨le_rfl, hvh⟩).2
              have hv3s_hi : 3 * v * (s0_r + s1_r) ≤ 3 * vhI.hi.toReal * (s0.hi.toReal + s1.hi.toReal) := by
                have hm := mul_le_mul hvh (add_le_add hs0_m.2 hs1_m.2)
                  (add_nonneg (hs0_nn.trans hs0_m.1) (hs1_nn.trans hs1_m.1))
                  ((hvl_nn.trans hvl).trans hvh)
                linarith only [hm]
              have hbaseHi_m := DInterval.mem_add
                (DInterval.mem_mul (ptG_mem vhI.hi)
                  (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (ptG_mem vhI.hi))))
                (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptG_mem vhI.hi))
                  (DInterval.mem_add (ptG_mem s0.hi) (ptG_mem s1.hi)))
              rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hbaseHi_m
              set rawHi := DInterval.add
                (DInterval.add
                  (DInterval.add
                    (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                    (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
                  (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
                (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
              have hraw_ge : thirdAbsoluteMoment P * h ^ 3 ≤ rawHi.hi.toReal := by
                have hexact : rawHi.hi.toReal =
                    (DInterval.add
                      (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                      (DInterval.mul (DInterval.mulNat 3 vhHi)
                        (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).hi.toReal +
                    (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal +
                    (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
                  dsimp [rawHi]; rw [dinterval_add_hi_toReal, dinterval_add_hi_toReal]
                rw [hexact, rho_mul_signScaleH_cube_eq hP]
                linarith only [hbaseHi_m.2, hv12_hi, hv3s_hi, hqC0u_ge, hpC1u_ge]
              have hrh3_pos : 0 < thirdAbsoluteMoment P * h ^ 3 :=
                mul_pos hP.thirdAbsoluteMoment_pos (pow_pos (signScaleH_pos hP) 3)
              rcases hleaf with hneg_raw | hdiv_lt
              · have hlt := (SInt.blt_iff_toReal_lt rawHi.hi SInt.zero).mp hneg_raw
                rw [SInt.toReal_zero] at hlt
                linarith
              · set rawHiPos := SInt.maxZero rawHi.hi
                have hraw_pos : thirdAbsoluteMoment P * h ^ 3 ≤ rawHiPos.toReal := by
                  dsimp [rawHiPos]; rw [SInt.toReal_maxZero]
                  exact hraw_ge.trans (le_max_right 0 _)
                have hdiv_m := DInterval.mem_divPos hh3L_pg (ptG_mem rawHiPos) (ptG_mem h3LoD.lo)
                have h1 : thirdAbsoluteMoment P ≤ rawHiPos.toReal / h3LoD.lo.toReal := by
                  rw [le_div_iff₀ hh3L_pos]
                  exact (mul_le_mul_of_nonneg_left hh3L_le hP.thirdAbsoluteMoment_pos.le).trans hraw_pos
                have hlt := (SInt.blt_iff_toReal_lt _ _).mp hdiv_lt
                have hrl_m := (DInterval.mem_ofURat hrhoLo_v).1
                linarith [h1, hdiv_m.2, hlt, hrl_m, hρ_lo_spec]
    | fast =>
      dsimp only at hleaf
      set ownLossLo := (DInterval.mul ⟨bkLo, bkLo⟩ ⟨SInt.sub one.lo cheapS, SInt.sub one.lo cheapS⟩).lo
      set d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
      set d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
      set diffFast := SInt.maxZero (SInt.min d1 d2)
      have hown_le : ownLossLo.toReal ≤
          signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
              (Mixture.positiveSignNoise P) 5).real
              {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} := by
        have hm := DInterval.mem_mul (ptG_mem bkLo) (ptG_mem (SInt.sub one.lo cheapS))
        rw [SInt.toReal_sub, DInterval.toReal_ofNat_lo, Nat.cast_one] at hm
        rcases le_or_gt 0 (1 - cheapS.toReal) with hc_nn | hc_neg
        · exact hm.1.trans (mul_le_mul hbk_le hcheap_b hc_nn (hbk_nn.trans hbk_le))
        · exact hm.1.trans ((mul_nonpos_of_nonneg_of_nonpos hbk_nn hc_neg.le).trans
            (mul_nonneg (hbk_nn.trans hbk_le) measureReal_nonneg))
      have hraw_count := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
      change rawSumCDF P 5 H ≤
        (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) -
        signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k *
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
            {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} +
        ∑ j ∈ Finset.Ico (k + 1) 6,
          signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
              {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u - ((j : ℝ) - (k : ℝ))} at hraw_count
      have hH_sr : H / Real.sqrt 5 =
          ((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P) := by
        field_simp [(signScaleH_pos hP).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
        linarith [hku]
      have hdiff_le : rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤ diffFast.toReal := by
        rw [hH_sr]
        dsimp [diffFast, d1, d2]
        simp only [SInt.toReal_maxZero, SInt.toReal_min, SInt.toReal_sub, SInt.toReal_add]
        refine le_trans ?_ (le_max_right 0 _)
        exact le_min
          (by linarith [hraw_count, hcum_b, hown_le, hinc_tot, hnorm_b])
          (by linarith [hraw_count, hcent_b, hown_le, hinc_tot])
      have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
      have hm := DInterval.mem_mul (ptG_mem multHiS) (ptG_mem diffFast)
      rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0 with hd_np | hd_pos
      · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
      · exact (mul_le_mul hmult_ge hdiff_le hd_pos.le
          (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))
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
                  rw [hyh] at hleaf
                  cases hc0u : cubicUpperHiDI s0 o0S with
                  | none => rw [hc0u] at hleaf; simp at hleaf
                  | some c0uS =>
                    rw [hc0u] at hleaf
                    cases hh3L : DInterval.sqrtChecked
                        (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                    | none => rw [hh3L] at hleaf; simp at hleaf
                    | some h3LoD =>
                      rw [hh3L] at hleaf; dsimp only at hleaf
                      by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS &&
                          (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard) = true
                      · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                        simp only [Bool.and_eq_true] at hxy_g
                        rcases hplB : buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1
                            o0 o1 h3HiPt rhoLoPt ⟨h3LoD.lo, h3LoD.lo⟩ a0lS a0S a1S dS dCapS
                            xlS xhS ylS yhS c0uS yhS with ⟨planes, _⟩
                        rw [hplB] at hleaf; dsimp only at hleaf
                        set baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        obtain ⟨hm0_m, hm1_m, _, _, _, hplanes_v⟩ :=
                          general_leaf_planes_sound hP hrhoHi_v hρ_hi hp_box hplI hpuI
                            hvl_nn hvl hvh hvh_q hs_nn hsI hs0_nn hs0_m hs1_nn hs1_m
                            ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                            hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hrho_pos hhp
                            hxl hxh hyl hyh hc0u hyh hh3L hxy_g.2 hplB
                        have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                            -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
                          filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
                        have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                            -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
                          filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1, ha1_le], hx.2⟩
                        obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                          leaf_quartic_bernstein_bound hP hk (Nat.le_of_ble_eq_true haa_g.1) hku
                            hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                            hulI huhI hu_box hs0_m hs1_m hvInt_m
                            ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                            hbdd0S hbdd1S hdQ_pg
                        have hstep_le : ∀ i : Fin 5,
                            bReal i +
                              (((5 - k : ℕ) : ℝ) * bkLo.toReal *
                                (a0S.toReal - o0S.toReal -
                                  4 * (b.uL.toReal + (i.val : ℝ) / 4 *
                                    (b.uU.toReal - b.uL.toReal))) /
                                (outgoingQuarticK * (⟨aa20, 20⟩ : URat).toReal ^ 4)) *
                                (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
                              ((k : ℝ) * bkLo.toReal *
                                (o1S.toReal - a1S.toReal -
                                  4 * (b.uL.toReal + (i.val : ℝ) / 4 *
                                    (b.uU.toReal - b.uL.toReal))) /
                                (outgoingQuarticK * (⟨aa20, 20⟩ : URat).toReal ^ 4)) *
                                (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
                            (evalCoupledBernstein5Hi k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                              planes baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ dw).toReal := by
                          intro i
                          obtain ⟨hcxi, hcyi⟩ := hcxy_m i
                          have hdual := evalDualLinearHiDI_sound hm0_m hm1_m hplanes_v hcxi hcyi
                            (bS := baseB.get i.val) (ws := dw.get i.val)
                          have hbi := hb_le i
                          unfold evalCoupledBernstein5Hi
                          dsimp only
                          simp only [SInt.toReal_max]
                          fin_cases i
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_left _ _).trans ((le_max_left _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _))))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans ((le_max_left _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _))))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _)))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans (le_max_left _ _))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              (le_max_right _ _)
                        have hdiff_mc := hbern_le.trans
                          (bernsteinExpansion4_le_of_forall_le hstep_le ht_mem)
                        have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
                        rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0
                            with hd_np | hd_pos
                        · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                        · set mc := evalCoupledBernstein5Hi k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                            planes baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ dw
                          have hmp_ge : rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤
                              (SInt.maxZero mc).toReal := by
                            rw [SInt.toReal_maxZero]
                            exact hdiff_mc.trans (le_max_right 0 _)
                          have hm := DInterval.mem_mul (ptG_mem multHiS) (ptG_mem (SInt.maxZero mc))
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
                  rw [hyh] at hleaf
                  cases hc0u : cubicUpperHiDI s0 o0S with
                  | none => rw [hc0u] at hleaf; simp at hleaf
                  | some c0uS =>
                    rw [hc0u] at hleaf
                    cases hh3L : DInterval.sqrtChecked
                        (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                    | none => rw [hh3L] at hleaf; simp at hleaf
                    | some h3LoD =>
                      rw [hh3L] at hleaf; dsimp only at hleaf
                      by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS &&
                          (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard) = true
                      · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                        simp only [Bool.and_eq_true] at hxy_g
                        rcases hplB : buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1
                            o0 o1 h3HiPt rhoLoPt ⟨h3LoD.lo, h3LoD.lo⟩ a0lS a0S a1S dS dCapS
                            xlS xhS ylS yhS c0uS yhS with ⟨planes, offsetLoS⟩
                        rw [hplB] at hleaf; dsimp only at hleaf
                        simp only [Bool.and_eq_true] at hleaf
                        rcases hleaf with ⟨hok1, hok2⟩
                        set baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        obtain ⟨hm0_m, hm1_m, hcxRho_m, hcyRho_m, hoffset_le, hplanes_v⟩ :=
                          general_leaf_planes_sound hP hrhoHi_v hρ_hi hp_box hplI hpuI
                            hvl_nn hvl hvh hvh_q hs_nn hsI hs0_nn hs0_m hs1_nn hs1_m
                            ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                            hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hrho_pos hhp
                            hxl hxh hyl hyh hc0u hyh hh3L hxy_g.2 hplB
                        have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                            -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
                          filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
                        have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                            -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
                          filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1, ha1_le], hx.2⟩
                        obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                          leaf_quartic_bernstein_bound hP hk (Nat.le_of_ble_eq_true haa_g.1) hku
                            hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                            hulI huhI hu_box hs0_m hs1_m hvInt_m
                            ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                            hbdd0S hbdd1S hdQ_pg
                        set pm := (b.pL.toReal + b.pU.toReal) / 2
                        set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
                        set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
                        set L_rho := -(1 - pm) * m0 + pm * m1
                        set pmI := DInterval.divNat (DInterval.add plI puI) 2
                        set swI := DInterval.sub (DInterval.mul h3HiPt rhoLoPt) ⟨offsetLoS, offsetLoS⟩
                        have hsw_m : swI.mem (h3HiD.hi.toReal * rhoLoS.toReal - offsetLoS.toReal) :=
                          DInterval.mem_sub
                            (DInterval.mem_mul (ptG_mem h3HiD.hi) (ptG_mem rhoLoS))
                            (ptG_mem offsetLoS)
                        have hsq5_hi_nn : 0 ≤ sqrt5DI.hi.toReal :=
                          (Real.sqrt_nonneg 5).trans mem_sqrt5DI.2
                        rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0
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
                                ptG_mem swI.hi, by dsimp [L_rho] at hpiece1; linarith [hsw_m.2]⟩
                            cases p1 with
                            | empty ws =>
                              exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp1_valid hok1)
                            | active dw =>
                              have hall := checkNormPiece5_sound_false hok1 hm0_m hm1_m hp1_valid
                                hsq5_hi_nn (ptG_mem sqrt5DI.hi) hcapDI hb_le hcxy_m
                              have hsum_le := bernsteinExpansion4_le_of_forall_le
                                (fun i => le_of_sub_nonpos (hall i)) ht_mem
                              have hmul_sum : sqrt5DI.hi.toReal *
                                  (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤
                                  spec.scoreCap.toReal * rhoLoS.toReal := by
                                have := mul_le_mul_of_nonneg_left hbern_le hsq5_hi_nn
                                dsimp only at this
                                have h2 : ∀ (f : Fin 5 → ℝ),
                                    sqrt5DI.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                      ∑ i : Fin 5, (sqrt5DI.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                  intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                                rw [h2] at this
                                linarith
                              rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
                              calc
                                Real.sqrt 5 * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5))
                                  ≤ sqrt5DI.hi.toReal *
                                      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) :=
                                    mul_le_mul_of_nonneg_right mem_sqrt5DI.2 hd_pos.le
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
                                DInterval.mem_neg hcyRho_m, ptG_mem (SInt.negate swI.lo), ?_⟩
                              rw [SInt.toReal_negate]; dsimp [L_rho] at hpiece2; linarith [hsw_m.1]
                            cases p2 with
                            | empty ws =>
                              exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp2_valid hok2)
                            | active dw =>
                              set invH3 := DInterval.invPos h3HiPt
                              set c_r := capDI.lo.toReal * invH3.lo.toReal
                              have hcDen_m : (DInterval.mul ⟨capDI.lo, capDI.lo⟩
                                  ⟨invH3.lo, invH3.lo⟩).mem c_r :=
                                DInterval.mem_mul (ptG_mem capDI.lo) (ptG_mem invH3.lo)
                              have hall := checkNormPiece5_sound_true hok2 hm0_m hm1_m hp2_valid
                                hsq5_hi_nn (ptG_mem sqrt5DI.hi) hcDen_m hcxRho_m hcyRho_m hb_le hcxy_m
                              have hsum_le := bernsteinExpansion4_le_of_forall_le
                                (fun i => le_of_sub_nonpos (hall i)) ht_mem
                              have hmul_sum : sqrt5DI.hi.toReal *
                                  (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤
                                  c_r * (offsetLoS.toReal + L_rho) := by
                                have := mul_le_mul_of_nonneg_left hbern_le hsq5_hi_nn
                                dsimp only at this
                                have h2 : ∀ (f : Fin 5 → ℝ),
                                    sqrt5DI.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                      ∑ i : Fin 5, (sqrt5DI.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                  intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                                rw [h2] at this
                                dsimp [L_rho]; linarith
                              have hh3Hi_pos : 0 < h3HiD.hi.toReal :=
                                (DInterval.posGuard_iff h3HiPt).mp hh3_pg
                              have hinv_m := DInterval.mem_invPos hh3_pg (ptG_mem h3HiD.hi)
                              have hc_le : c_r ≤ spec.scoreCap.toReal * (1 / h3HiD.hi.toReal) :=
                                mul_le_mul hcapDI.1 hinv_m.1 (nonnegDI_invPosG h3HiPt).lo_nonneg hcap_nn
                              have hden_nn : 0 ≤ offsetLoS.toReal + L_rho := by
                                have : 0 < h3HiD.hi.toReal * rhoLoS.toReal := mul_pos hh3Hi_pos hrho_pos
                                linarith [hpiece2]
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
                                Real.sqrt 5 * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5))
                                  ≤ sqrt5DI.hi.toReal *
                                      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) :=
                                    mul_le_mul_of_nonneg_right mem_sqrt5DI.2 hd_pos.le
                                _ ≤ c_r * (offsetLoS.toReal + L_rho) := hmul_sum
                                _ ≤ spec.scoreCap.toReal * thirdAbsoluteMoment P := hc_prod
                      · simp [hxy_g] at hleaf
      · simp [haa_g] at hleaf

attribute [local irreducible] checkGeneral5LeafStage4ModeDI

private theorem checkGeneral5LeafStage4DI_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H α u a0 a1 : ℝ}
    (hrhoLo_v : spec.rhoLo.valid = true) (hρ_lo_spec : spec.rhoLo.toReal ≤ thirdAbsoluteMoment P)
    (hrhoHi_v : spec.rhoHi.valid = true) (hρ_hi : thirdAbsoluteMoment P ≤ spec.rhoHi.toReal)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {hiU : URat} {mode : GenLeafMode}
    (hpLp : b.pL.pos = true) (hpLv : b.pL.valid = true) (hpUv : b.pU.valid = true)
    (hpLU : b.pL.toReal ≤ b.pU.toReal) (hpU99 : b.pU.toReal ≤ 99 / 100)
    (_hlamLv : b.lamL.valid = true) (_hhiUv : hiU.valid = true)
    (hal0 : 0 ≤ b.alL.toReal) (halU1 : b.alU.toReal ≤ 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal)
    (hα_box : α ∈ Icc b.alL.toReal b.alU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 h3HiD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS : SInt} {vL vU : ℝ}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (_hpu_lt1 : puI.hi.toReal < 1)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hloI : loI.mem b.lamL.toReal) (hhiI : hiI.mem hiU.toReal)
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem b.alL.toReal) (hahI : ahI.mem b.alU.toReal)
    (halphaI : alphaI.mem α)
    (hs_nn : 0 ≤ sI.lo.toReal) (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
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
    (hst4 : checkGeneral5LeafStage4DI spec k b mode
      plI puI pI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩ loI hiI lamI alI ahI alphaI ulI uhI
      sI s0 s1 ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ a0lS a0S a1S o0S o1S dS dCapS h3HiD.hi rhoLoS = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal := by
  unfold checkGeneral5LeafStage4DI at hst4
  dsimp only at hst4
  set one := DInterval.ofNat 1
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
  set nVl := DInterval.mulNat 5 vlLo
  set nVh := DInterval.mulNat 5 vhHi
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  cases hnV_pg : nV.posGuard with
  | false => rw [hnV_pg] at hst4; simp at hst4
  | true =>
    simp only [hnV_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst4
    set p := (P (Ioi (0 : ℝ)) : ℝ)
    set s := Mixture.signNoiseBudget P
    set lam := 5 * s
    set sr := Real.sqrt 5 * signScaleH P
    set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
    have hp_pos : 0 < p := (URat.toReal_pos_of_pos hpLp).trans_le hp_box.1
    have hq_pos : 0 < 1 - p := by linarith [hp_box.2, hpU99]
    have hnVl_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, 5 * vlI.lo.toReal ≤ 5 * (x * (1 - x)) := by
      intro x hx; linarith [(hv_all x hx).1, hvlI.1]
    have hnVh_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, 5 * (x * (1 - x)) ≤ 5 * vhI.hi.toReal := by
      intro x hx; linarith [(hv_all x hx).2, hvhI.2]
    have hnVl_m : nVl.mem (5 * vlI.lo.toReal) := by
      simpa [nVl, vlLo] using DInterval.mem_mulNat 5 (ptG_mem vlI.lo)
    have hnVh_m : nVh.mem (5 * vhI.hi.toReal) := by
      simpa [nVh, vhHi] using DInterval.mem_mulNat 5 (ptG_mem vhI.hi)
    have hnV_m : nV.mem (5 * (p * (1 - p))) :=
      ⟨hnVl_m.1.trans (hnVl_all p hp_box), (hnVh_all p hp_box).trans hnVh_m.2⟩
    have hVk_id : Mixture.signCountVariance P 5 k =
        lam * (1 + ((k : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p)))) := by
      rw [Mixture.signCountVariance_eq_budget P 5 k hk]
      have hs_diff : s1_r - s0_r = s * (α - p) / (p * (1 - p)) := by
        have hs0_d : s0_r = (1 - α) * s / (1 - p) := by field_simp [hq_pos.ne']; linarith [hα0]
        have hs1_d : s1_r = α * s / p := by field_simp [hp_pos.ne']; linarith [hα1]
        rw [hs0_d, hs1_d]; field_simp [hp_pos.ne', hq_pos.ne']; ring
      rw [hs_diff]; dsimp [lam]; field_simp [hp_pos.ne', hq_pos.ne']; ring
    set vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI)) nV))
    set vLo := SInt.maxZero vRaw.lo
    set vHi := vRaw.hi
    set vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
    have hvRaw_m : vRaw.mem (Mixture.signCountVariance P 5 k) := by
      rw [hVk_id]
      exact DInterval.mem_mul hlamI
        (DInterval.mem_add (by simpa [one] using DInterval.mem_ofNat 1)
          (DInterval.mem_divPos hnV_pg
            (DInterval.mem_mul
              (DInterval.mem_sub (DInterval.mem_ofNat k) (DInterval.mem_mulNat 5 (hpI_all p hp_box)))
              (DInterval.mem_sub halphaI (hpI_all p hp_box))) hnV_m))
    have hvSum_m : vSum.mem (Mixture.signCountVariance P 5 k) := by
      unfold Mixture.signCountVariance
      exact DInterval.mem_add (DInterval.mem_mulNat (5 - k) hs0_m) (DInterval.mem_mulNat k hs1_m)
    have hVk_nn : 0 ≤ Mixture.signCountVariance P 5 k := by
      unfold Mixture.signCountVariance
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
        (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
    have hvLo_le : vLo.toReal ≤ Mixture.signCountVariance P 5 k := by
      dsimp [vLo]; rw [SInt.toReal_maxZero]; exact max_le hVk_nn hvRaw_m.1
    split at hst4
    · exfalso
      simp only [Bool.or_eq_true] at hst4
      rcases hst4 with h1 | h2
      · have hlt := (SInt.blt_iff_toReal_lt vHi vSum.lo).mp h1
        linarith [hvRaw_m.2, hvSum_m.1]
      · have hlt := (SInt.blt_iff_toReal_lt vSum.hi vLo).mp h2
        linarith [hvLo_le, hvSum_m.2]
    · by_cases hv_ord : (SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) = true
      · simp only [hv_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst4
        set vInt : DInterval := ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩
        have hvInt_m : vInt.mem (Mixture.signCountVariance P 5 k) := by
          refine ⟨?_, ?_⟩
          · dsimp [vInt]; rw [SInt.toReal_max]; exact max_le hvLo_le hvSum_m.1
          · dsimp [vInt]; rw [SInt.toReal_min]; exact le_min hvRaw_m.2 hvSum_m.2
        set cheapOpt : Option SInt :=
          if SInt.blt uhI.hi SInt.zero then
            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
            if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
          else some one.lo
        set a1Pt : DInterval := ⟨a1S, a1S⟩
        set numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
        set denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
        cases hcheap : cheapOpt with
        | none => rw [hcheap] at hst4; simp at hst4
        | some cheapS =>
          rw [hcheap] at hst4
          cases hinc : incomingPerCount5DI k b.pL b.pU plI puI pI loI hiI lamI alI ahI alphaI
              ulI uhI s0 s1 ⟨o0S, o0S⟩ a1Pt nVl nVh with
          | none => rw [hinc] at hst4; simp at hst4
          | some incQuad =>
            rcases incQuad with ⟨incS, incLeftS, incLipS, gaussLipS⟩
            rw [hinc] at hst4
            cases hnorm : normalLowerDI numNorm denNorm with
            | none => rw [hnorm] at hst4; simp at hst4
            | some normLoS =>
              rw [hnorm] at hst4
              cases hcent : centeredBinomGauss5DI k b.pL b.pU plI puI pI loI hiI ulI nVl nVh with
              | none => rw [hcent] at hst4; simp at hst4
              | some centHiS =>
                rw [hcent] at hst4; dsimp only at hst4
                have hcheap_bound : 1 - cheapS.toReal ≤
                    μ_pair.real {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} := by
                  have hWm : Measurable (fun ω : Fin 5 → ℝ × ℝ =>
                      commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)) :=
                    measurable_commonNoiseSum
                      (fun i => measurable_fst.comp (measurable_pi_apply i))
                      (fun i => measurable_snd.comp (measurable_pi_apply i)) k
                  have hcompl := closedProbability_eq_one_sub_strict (μ := μ_pair) hWm u
                  dsimp [cheapOpt] at hcheap
                  by_cases huh_neg : SInt.blt uhI.hi SInt.zero = true
                  · simp only [huh_neg, ↓reduceIte] at hcheap
                    by_cases hden_pg : (DInterval.add ⟨vInt.hi, vInt.hi⟩
                        (DInterval.sq ⟨uhI.hi, uhI.hi⟩)).posGuard = true
                    · simp only [hden_pg, ↓reduceIte] at hcheap
                      injection hcheap with h'; subst h'
                      have huh_lt0 : uhI.hi.toReal < 0 := by
                        have := (SInt.blt_iff_toReal_lt uhI.hi SInt.zero).mp huh_neg
                        rwa [SInt.toReal_zero] at this
                      have hu_lt0 : u < 0 := (hu_box.2.trans huhI.2).trans_lt huh_lt0
                      have hcant := prob_commonNoiseSum_le_cantelli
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
                          (by linarith [hVk_nn, hvInt_m.2, huh_sq_pos]) (by linarith)
                      have hm := DInterval.mem_divPos hden_pg (ptG_mem vInt.hi)
                        (DInterval.mem_add (ptG_mem vInt.hi) (DInterval.mem_sq (ptG_mem uhI.hi)))
                      linarith [hcompl, hcant, hdiv_le, hm.2]
                    · simp only [hden_pg, Bool.false_eq_true, ↓reduceIte] at hcheap; cases hcheap
                  · simp only [huh_neg, Bool.false_eq_true, ↓reduceIte] at hcheap
                    injection hcheap with h'; subst h'
                    rw [DInterval.toReal_ofNat_lo, Nat.cast_one, sub_self]
                    exact measureReal_nonneg
                have hcum := binom5CumHiAux_sound hplI b.pL.toReal_nonneg
                  (by linarith [hp_box.2, hpU99]) hp_box.1 (k + 1)
                have hsr_sq : sr ^ 2 = 5 * (p * (1 - p)) + lam := by
                  dsimp [sr, lam]
                  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                  rw [mul_pow, Real.sq_sqrt (by norm_num), signScaleH_sq_eq hP]
                  unfold Mixture.signTotalVariance
                  rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]; ring
                have hsr_pos : 0 < sr := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (signScaleH_pos hP)
                have hsr_eq_sqrt : Real.sqrt (5 * (p * (1 - p)) + lam) = sr := by
                  rw [← hsr_sq, Real.sqrt_sq hsr_pos.le]
                have hnum_m : numNorm.mem ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) := by
                  simpa [numNorm] using DInterval.mem_sub
                    (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat 5 hpuI)
                have hnum_le_p : (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal ≤ (k : ℝ) + b.uL.toReal - 5 * p := by
                  linarith [hp_box.2]
                have hnorm_bound : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) := by
                  dsimp [denNorm] at hnorm
                  split_ifs at hnorm with hn_pos hn_neg
                  · have hden_m := DInterval.mem_add hnVh_m hhiI
                    have hnl := normalLowerDI_sound hnorm hnum_m hden_m
                    have hn0 : 0 ≤ (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal := by
                      have hb := (SInt.ble_iff_toReal_le SInt.zero numNorm.lo).mp hn_pos
                      rw [SInt.toReal_zero] at hb; exact hb.trans hnum_m.1
                    have hden_ge : sr ≤ Real.sqrt (5 * vhI.hi.toReal + hiU.toReal) := by
                      rw [← hsr_eq_sqrt]
                      exact Real.sqrt_le_sqrt (by linarith [hnVh_all p hp_box, hlam_box.2])
                    have harg : ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) /
                          Real.sqrt (5 * vhI.hi.toReal + hiU.toReal) ≤
                        ((k : ℝ) + b.uL.toReal - 5 * p) / sr :=
                      (div_le_div_of_nonneg_left hn0 hsr_pos hden_ge).trans
                        (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)
                    exact hnl.trans (gaussianCDF_mono harg)
                  · have hden_m := DInterval.mem_add hnVl_m hloI
                    have hnl := normalLowerDI_sound hnorm hnum_m hden_m
                    have hn0 : (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal ≤ 0 := by
                      have hb := (SInt.ble_iff_toReal_le numNorm.hi SInt.zero).mp hn_neg
                      rw [SInt.toReal_zero] at hb; exact hnum_m.2.trans hb
                    have hden_pos : 0 < Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) := by
                      have hnV_pos : 0 < nVl.lo.toReal := (DInterval.posGuard_iff nV).mp hnV_pg
                      exact Real.sqrt_pos.mpr (by linarith [hnVl_m.1, b.lamL.toReal_nonneg])
                    have hden_le : Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) ≤ sr := by
                      rw [← hsr_eq_sqrt]
                      exact Real.sqrt_le_sqrt (by linarith [hnVl_all p hp_box, hlam_box.1])
                    have harg1 : ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) /
                          Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) ≤
                        ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) / sr := by
                      rw [div_le_div_iff₀ hden_pos hsr_pos]
                      exact mul_le_mul_of_nonpos_left hden_le hn0
                    exact hnl.trans (gaussianCDF_mono (harg1.trans
                      (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)))
                  · have hden_m : (⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩ : DInterval).mem (sr ^ 2) := by
                      rw [hsr_sq]
                      exact ⟨le_trans (DInterval.mem_add hnVl_m hloI).1 (by linarith [hnVl_all p hp_box, hlam_box.1]),
                             le_trans (by linarith [hnVh_all p hp_box, hlam_box.2]) (DInterval.mem_add hnVh_m hhiI).2⟩
                    have hnl := normalLowerDI_sound hnorm hnum_m hden_m
                    rw [Real.sqrt_sq hsr_pos.le] at hnl
                    exact hnl.trans (gaussianCDF_mono (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le))
                have hpU_lt1 : b.pU.toReal < 1 := by linarith only [hpU99]
                have hcent_bound := centeredBinomGauss5DI_sound hk hcent hpLp hpUv hpU_lt1 hp_box
                  hplI hpuI hpI_all b.lamL.toReal_nonneg hloI hhiI hlam_box hulI le_rfl
                  hnVl_m hnVl_all hnVh_m hnVh_all
                rw [hsr_eq_sqrt] at hcent_bound
                have hIn1_a1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x := by
                  filter_upwards [hB1_in] with x hx; linarith [ha1_le]
                obtain ⟨hinc_tot, hinc_aff⟩ := incomingPerCount5DI_sound hP hk hinc hpLv hpUv hpU_lt1 hp_box
                  hplI hpuI (hpI_all p hp_box) (hloI.1.trans hlam_box.1) hhiI hlam_box.2 hlamI
                  halI hahI hal0 halU1 hα_box halphaI hulI huhI hu_box hs0_m hs1_m
                  (ptG_mem o0S) (ptG_mem a1S) hOut0 hIn1_a1S hα0 hα1
                  hnVl_m (hnVl_all p hp_box) hnVh_m (hnVh_all p hp_box)
                have hbk_nn : 0 ≤ (binom5MassBoundsDI b.pL b.pU k).1.toReal :=
                  binom5MassBoundsDI_lo_nonneg_99_100 hpLv hpUv (hpLU.trans hpU99) hpU99 k
                have hbk_le := (binom5MassBoundsDI_sound hpLv hpUv (hpU99.trans (by norm_num)) hp_box hk).1
                have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0 := by
                  filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
                have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal := by
                  filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
                exact checkGeneral5LeafStage4ModeDI_sound hP hrhoLo_v hρ_lo_spec hrhoHi_v hρ_hi
                  hcap_v hcap_nn hk hp_box hu_box hku hplI hpuI hvl_nn
                  (hvlI.1.trans (hv_all p hp_box).1) ((hv_all p hp_box).2.trans hvhI.2)
                  hvh_q hs_nn hsI hulI huhI hs0_nn hs0_m hs1_nn hs1_m ho0_pos ho1_pos ha0_nn ha1_nn
                  ha0_in ha1_le ha_sum hbdd0 hbdd1 hdDef_le hh3_pg hh3_hi hrho_lo hhp
                  hvInt_m hbk_nn hbk_le hcheap_bound hcum hnorm_bound hcent_bound hinc_tot hinc_aff hst4
      · simp [hv_ord] at hst4

attribute [local irreducible] checkGeneral5LeafStage4DI

private theorem checkGeneral5LeafStage3DI_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    (hcap_v : spec.scoreCap.valid = true) (hcap_nn : 0 ≤ spec.scoreCap.toReal)
    (hlamU_pos : spec.rootBox.lamU.pos = true) (hlamU_v : spec.rootBox.lamU.valid = true)
    (ha0U_v : spec.rootBox.a0U.valid = true)
    (hrhoLo_v : spec.rhoLo.valid = true) (hrhoHi_v : spec.rhoHi.valid = true)
    (hrNeg_v : spec.rNeg.valid = true) (hrPos_v : spec.rPos.valid = true)
    (hmHi_v : spec.mHi.valid = true) (hgh_v : spec.gammaHi.valid = true)
    (hga_pos : spec.gapA.pos = true) (hga_v : spec.gapA.valid = true)
    (hgb_pos : spec.gapB.pos = true) (hgb_v : spec.gapB.valid = true)
    (hbc_v : spec.bCharge.valid = true)
    (hgc_pos : spec.gCharge.pos = true) (hgc_v : spec.gCharge.valid = true)
    (hhc_v : spec.hCharge.valid = true)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {hiU : URat}
    {sharpCuts : List (Bool × SInt)} {mode : GenLeafMode} {α u : ℝ}
    (hpLp : b.pL.pos = true) (hpLv : b.pL.valid = true) (hpUv : b.pU.valid = true)
    (hpLU : b.pL.toReal ≤ b.pU.toReal) (hpU99 : b.pU.toReal ≤ 99 / 100)
    (hlamLv : b.lamL.valid = true) (hhiUv : hiU.valid = true)
    (hal0 : 0 ≤ b.alL.toReal) (halU1 : b.alU.toReal ≤ 1)
    (ha0Lv : b.a0L.valid = true) (ha0Uv : b.a0U.valid = true)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal)
    (hα_box : α ∈ Icc b.alL.toReal b.alU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (ha0_box : canonicalNegInward P ∈ Icc b.a0L.toReal b.a0U.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval}
    {srLoS srHiS dCapS : SInt} {vL vU : ℝ}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvl_nn : NonnegDI vlI) (hs_nn : NonnegDI sI)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hloI : loI.mem b.lamL.toReal) (hhiI : hiI.mem hiU.toReal)
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem b.alL.toReal) (hahI : ahI.mem b.alU.toReal)
    (halphaI : alphaI.mem α)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
    (hsr_m : (⟨srLoS, srHiS⟩ : DInterval).mem (signScaleH P))
    (hsr_pg : (⟨srLoS, srHiS⟩ : DInterval).posGuard = true)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hpuI_lt1 : puI.hi.toReal < 1)
    (hst3 : checkGeneral5LeafStage3DI spec k b ⟨sharpCuts, mode⟩
      plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLoS srHiS dCapS = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal := by
  have hP := hyp.std
  unfold checkGeneral5LeafStage3DI at hst3
  dsimp only at hst3
  set one := DInterval.ofNat 1
  set o0S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHiS, srHiS⟩) ⟨plI.lo, plI.lo⟩).hi
  set o1S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHiS, srHiS⟩)
    (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  set o0 : DInterval := ⟨o0S, o0S⟩
  set o1 : DInterval := ⟨o1S, o1S⟩
  set ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  set ssSub1 := DInterval.sub ssLo one
  set oneSubP := DInterval.sub one pI
  set muI := DInterval.ofURat spec.mHi
  set mu3 := DInterval.mulNat 3 muI
  set rlI := DInterval.ofURat spec.rhoLo
  set lamUI := DInterval.ofURat spec.rootBox.lamU
  set a0UI := DInterval.ofURat spec.rootBox.a0U
  set gChI := DInterval.ofURat spec.gCharge
  by_cases hpg8 : (o0.posGuard && o1.posGuard && ssSub1.posGuard &&
      pI.posGuard && oneSubP.posGuard && mu3.posGuard &&
      lamUI.posGuard && gChI.posGuard) = true
  · simp only [hpg8, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
    simp only [Bool.and_eq_true] at hpg8
    rcases hpg8 with ⟨⟨⟨⟨⟨⟨⟨ho0_pg, ho1_pg⟩, hss1_pg⟩, hpI_pg⟩, hosp_pg⟩, hmu3_pg⟩, hlamU_pg⟩, hgCh_pg⟩
    set ghI := DInterval.ofSRat spec.gammaHi
    set priceLo := SInt.sub
      (SInt.max (DInterval.mul ssSub1 rlI).lo (DInterval.sub (DInterval.mul ssLo rlI) ghI).lo)
      dCapS
    set sq1 := (DInterval.sub (DInterval.mulNat 2 rlI)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo
    set sq2 := if SInt.blt SInt.zero priceLo then
        (DInterval.divPos (DInterval.mulNat 2 ⟨priceLo, priceLo⟩) mu3).lo
      else SInt.zero
    set sqLo := SInt.max SInt.zero (SInt.max sq1 sq2)
    cases hgap : DInterval.sqrtChecked ⟨sqLo, sqLo⟩ with
    | none => rw [hgap] at hst3; simp at hst3
    | some gapD =>
      rw [hgap] at hst3; dsimp only at hst3
      obtain ⟨g, hgL, hgR, hcanon, ha0_nn, ha1_nn, ha0_sign, ha1_sign, hgapAB_real, ha_sum_eq,
              hB0_in, hB1_in, hsharp, hhp⟩ :=
        general5_canonical_inward_props hga_pos hgb_pos hyp
      have ho0_ge : signScaleH P * spec.rNeg.toReal - (P (Ioi (0 : ℝ)) : ℝ) ≤ o0S.toReal := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_ofURat hrNeg_v) (ptG_mem srHiS))
          (ptG_mem plI.lo)
        have hprod : spec.rNeg.toReal * signScaleH P ≤ spec.rNeg.toReal * srHiS.toReal :=
          mul_le_mul_of_nonneg_left hsr_m.2 spec.rNeg.toReal_nonneg
        linarith [hm.2, hprod, hplI.1, hp_box.1]
      have ho1_ge : signScaleH P * spec.rPos.toReal - (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ o1S.toReal := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_ofURat hrPos_v) (ptG_mem srHiS))
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem puI.hi))
        rw [Nat.cast_one] at hm
        have hprod : spec.rPos.toReal * signScaleH P ≤ spec.rPos.toReal * srHiS.toReal :=
          mul_le_mul_of_nonneg_left hsr_m.2 spec.rPos.toReal_nonneg
        linarith [hm.2, hprod, hpuI.2, hp_box.2]
      obtain ⟨hOut0, hOut1⟩ := signNoise_outward_bounds_of_ae_Icc hP hyp.supp_mem ho0_ge ho1_ge
      obtain ⟨hsq1_real, hsq2_real⟩ := centralGap_sum_sq_ge hP g hgL hgR
      have hss1_m : ssSub1.mem (sigma10DI.lo.toReal - 1) := by
        simpa [ssSub1, ssLo, one] using DInterval.mem_sub (ptG_mem sigma10DI.lo) (DInterval.mem_ofNat 1)
      have hσ_lo1 : 0 < sigma10DI.lo.toReal - 1 := by linarith [sigma10DI_lo_gt_one]
      have hσ_le : sigma10DI.lo.toReal ≤ Real.sqrt 10 := mem_sigma10DI.1
      have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
      have hrlI_m := DInterval.mem_ofURat hrhoLo_v
      have hsq1_le : sq1.toReal ≤ (-g.left + g.right) ^ 2 := by
        have hm := DInterval.mem_sub (DInterval.mem_mulNat 2 hrlI_m)
          (DInterval.mem_divPos hss1_pg (DInterval.mem_mulNat 2 (ptG_mem dCapS)) hss1_m)
        rw [Nat.cast_ofNat] at hm
        have hdiv_ge : 2 * supportGapDefect P / (Real.sqrt 10 - 1) ≤
            2 * dCapS.toReal / (sigma10DI.lo.toReal - 1) :=
          (div_le_div_of_nonneg_left (by positivity) hσ_lo1 (by linarith)).trans
            (div_le_div_of_nonneg_right (by linarith) hσ_lo1.le)
        linarith [hm.1, hsq1_real, hyp.rho_lo]
      have hprice_le : priceLo.toReal ≤ (3 / 2 : ℝ) * halfAbsMean P * (-g.left + g.right) ^ 2 := by
        have hm1 := DInterval.mem_mul hss1_m hrlI_m
        have hm2 := DInterval.mem_sub
          (DInterval.mem_mul (ptG_mem sigma10DI.lo) hrlI_m) (DInterval.mem_ofSRat hgh_v)
        have hrl_nn : 0 ≤ spec.rhoLo.toReal := spec.rhoLo.toReal_nonneg
        have hmax_le : (SInt.max (DInterval.mul ssSub1 rlI).lo
            (DInterval.sub (DInterval.mul ssLo rlI) ghI).lo).toReal ≤
            max ((Real.sqrt 10 - 1) * thirdAbsoluteMoment P)
                (Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P) := by
          rw [SInt.toReal_max]
          refine max_le_max ?_ ?_
          · have : (sigma10DI.lo.toReal - 1) * spec.rhoLo.toReal ≤
                (Real.sqrt 10 - 1) * thirdAbsoluteMoment P :=
              mul_le_mul (by linarith) hyp.rho_lo hrl_nn (by linarith)
            linarith [hm1.1]
          · have hprod : sigma10DI.lo.toReal * spec.rhoLo.toReal ≤
                Real.sqrt 10 * thirdAbsoluteMoment P :=
              mul_le_mul hσ_le hyp.rho_lo hrl_nn (Real.sqrt_nonneg 10)
            linarith [hm2.1, hprod, hyp.gamma_hi]
        dsimp [priceLo]; rw [SInt.toReal_sub]
        linarith [hmax_le, hdDef_le, hsq2_real]
      have hsq2_le : sq2.toReal ≤ (-g.left + g.right) ^ 2 := by
        dsimp [sq2]
        split_ifs with hp_pos
        · have hp_gt0 : 0 < priceLo.toReal := by
            have := (SInt.blt_iff_toReal_lt SInt.zero priceLo).mp hp_pos
            rwa [SInt.toReal_zero] at this
          have hmu_m := DInterval.mem_mulNat 3 (DInterval.mem_ofURat hmHi_v)
          have hm_div := DInterval.mem_divPos hmu3_pg (DInterval.mem_mulNat 2 (ptG_mem priceLo)) hmu_m
          rw [Nat.cast_ofNat] at hm_div
          have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
          have h1 : 2 * priceLo.toReal / (((3 : ℕ) : ℝ) * spec.mHi.toReal) ≤
              2 * priceLo.toReal / (3 * halfAbsMean P) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by push_cast; linarith [hyp.mean_hi])
          have h2 : 2 * priceLo.toReal / (3 * halfAbsMean P) ≤ (-g.left + g.right) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [hprice_le]
          exact hm_div.1.trans (h1.trans h2)
        · rw [SInt.toReal_zero]; exact sq_nonneg _
      have hsqLo_le : sqLo.toReal ≤ (-g.left + g.right) ^ 2 := by
        dsimp [sqLo]; rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_zero]
        exact max_le (sq_nonneg _) (max_le hsq1_le hsq2_le)
      have hgap_m := DInterval.mem_sqrtChecked hgap (ptG_mem sqLo)
      have hgapD_le : gapD.lo.toReal ≤ -g.left + g.right := by
        have h1 := hgap_m.1.trans (Real.sqrt_le_sqrt hsqLo_le)
        rwa [Real.sqrt_sq (by linarith : 0 ≤ -g.left + g.right)] at h1
      set gapABLo := (DInterval.add (DInterval.ofURat spec.gapA) (DInterval.ofURat spec.gapB)).lo
      set gapLo := SInt.max gapABLo gapD.lo
      have hgapLo_le : gapLo.toReal ≤ -g.left + g.right := by
        dsimp [gapLo]; rw [SInt.toReal_max]
        refine max_le ?_ hgapD_le
        have hm := DInterval.mem_add (DInterval.mem_ofURat hga_v) (DInterval.mem_ofURat hgb_v)
        exact hm.1.trans hgapAB_real
      -- Resource budget & affine inward caps (`budgetHi`, `dBudS`, `dAffS`, `dGapS`):
      set loPt : DInterval := ⟨loI.lo, loI.lo⟩
      set budgetHi := (DInterval.sub
        (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
        (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi
      have hlo_le_lam : loI.lo.toReal ≤ 5 * Mixture.signNoiseBudget P := hloI.1.trans hlam_box.1
      have hbud_ge : spec.gCharge.toReal * (canonicalNegInward P + posNormInward P g.right) ≤
          budgetHi.toReal := by
        have hbud_real := hyp.inward_budget g hgL hgR
        rw [← hcanon] at hbud_real
        have hm := DInterval.mem_sub
          (DInterval.mem_sub (ptG_mem dCapS) (DInterval.mem_ofURat hbc_v))
          (DInterval.mem_mul (DInterval.mem_ofURat hhc_v) (ptG_mem loI.lo))
        have hhlam : spec.hCharge.toReal * loI.lo.toReal ≤
            spec.hCharge.toReal * (5 * Mixture.signNoiseBudget P) :=
          mul_le_mul_of_nonneg_left hlo_le_lam spec.hCharge.toReal_nonneg
        linarith [hm.2, hbud_real, hdDef_le, hhlam]
      have hgc_real_pos : 0 < spec.gCharge.toReal := URat.toReal_pos_of_pos hgc_pos
      split at hst3
      · exfalso
        have hlt := (SInt.blt_iff_toReal_lt budgetHi SInt.zero).mp hst3
        rw [SInt.toReal_zero] at hlt
        have hnn : 0 ≤ spec.gCharge.toReal * (canonicalNegInward P + posNormInward P g.right) :=
          mul_nonneg hgc_real_pos.le (add_nonneg ha0_nn ha1_nn)
        linarith
      · by_cases hbud_nn : SInt.ble SInt.zero budgetHi = true
        · simp only [hbud_nn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
          set dAffS := (DInterval.mul a0UI (DInterval.sub one (DInterval.divPos loPt lamUI))).hi
          set dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
          set dGapS := (DInterval.sub one (DInterval.mul ⟨gapLo, gapLo⟩ ⟨srLoS, srLoS⟩)).hi
          set dS := SInt.min dAffS (SInt.min dBudS dGapS)
          have hdAff_ge : canonicalNegInward P + posNormInward P g.right ≤ dAffS.toReal := by
            have haff_real := hyp.inward_affine g hgL hgR
            rw [← hcanon] at haff_real
            have hlamU_pos_r : 0 < spec.rootBox.lamU.toReal := URat.toReal_pos_of_pos hlamU_pos
            have hm := DInterval.mem_mul (DInterval.mem_ofURat ha0U_v)
              (DInterval.mem_sub (DInterval.mem_ofNat 1)
                (DInterval.mem_divPos hlamU_pg (ptG_mem loI.lo) (DInterval.mem_ofURat hlamU_v)))
            rw [Nat.cast_one] at hm
            have hdiv_le : loI.lo.toReal / spec.rootBox.lamU.toReal ≤
                (5 * Mixture.signNoiseBudget P) / spec.rootBox.lamU.toReal :=
              div_le_div_of_nonneg_right hlo_le_lam hlamU_pos_r.le
            have hmul_le : spec.rootBox.a0U.toReal *
                  (1 - (5 * Mixture.signNoiseBudget P) / spec.rootBox.lamU.toReal) ≤
                spec.rootBox.a0U.toReal * (1 - loI.lo.toReal / spec.rootBox.lamU.toReal) :=
              mul_le_mul_of_nonneg_left (by linarith) spec.rootBox.a0U.toReal_nonneg
            exact haff_real.trans (hmul_le.trans hm.2)
          have hdBud_ge : canonicalNegInward P + posNormInward P g.right ≤ dBudS.toReal := by
            have hm := DInterval.mem_divPos hgCh_pg (ptG_mem budgetHi) (DInterval.mem_ofURat hgc_v)
            have hdiv : canonicalNegInward P + posNormInward P g.right ≤
                budgetHi.toReal / spec.gCharge.toReal := by
              rw [le_div_iff₀ hgc_real_pos]; linarith [hbud_ge]
            exact hdiv.trans hm.2
          have hsrLo_pos : 0 < srLoS.toReal := (DInterval.posGuard_iff ⟨srLoS, srHiS⟩).mp hsr_pg
          have hdGap_ge : canonicalNegInward P + posNormInward P g.right ≤ dGapS.toReal := by
            rw [ha_sum_eq]
            have hm := DInterval.mem_sub (DInterval.mem_ofNat 1)
              (DInterval.mem_mul (ptG_mem gapLo) (ptG_mem srLoS))
            rw [Nat.cast_one] at hm
            have hprod_le : gapLo.toReal * srLoS.toReal ≤ (-g.left + g.right) * signScaleH P := by
              rcases le_or_gt 0 gapLo.toReal with hg0 | hgneg
              · exact mul_le_mul hgapLo_le hsr_m.1 hsrLo_pos.le (by linarith)
              · exact (mul_nonpos_of_nonpos_of_nonneg hgneg.le hsrLo_pos.le).trans
                  (mul_nonneg (by linarith) (signScaleH_pos hP).le)
            linarith [hm.2]
          have ha_sum : canonicalNegInward P + posNormInward P g.right ≤ dS.toReal := by
            dsimp [dS]; rw [SInt.toReal_min, SInt.toReal_min]
            exact le_min hdAff_ge (le_min hdBud_ge hdGap_ge)
          by_cases hdS_neg : SInt.blt dS SInt.zero = true
          · exfalso
            have hlt := (SInt.blt_iff_toReal_lt dS SInt.zero).mp hdS_neg
            rw [SInt.toReal_zero] at hlt
            linarith [ha0_nn, ha1_nn, ha_sum]
          · simp only [hdS_neg, Bool.false_eq_true, ↓reduceIte] at hst3
            set p := (P (Ioi (0 : ℝ)) : ℝ)
            set s := Mixture.signNoiseBudget P
            set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
            set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
            set a0 := canonicalNegInward P
            set a1 := posNormInward P g.right
            have hp_pos : 0 < p := (URat.toReal_pos_of_pos hpLp).trans_le hp_box.1
            have hq_pos : 0 < 1 - p := by linarith [hp_box.2, hpU99]
            have ho0_pos : 0 < o0S.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
            have ho1_pos : 0 < o1S.toReal := (DInterval.posGuard_iff o1).mp ho1_pg
            set s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
            set s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
            have hs0_eq_div : s0_r = s * (1 - α) / (1 - p) := by field_simp [hq_pos.ne']; linarith [hα0]
            have hs1_eq_div : s1_r = s * α / p := by field_simp [hp_pos.ne']; linarith [hα1]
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
              have hm := DInterval.mem_divPos ho0_pg (ptG_mem s0Init.lo) (ptG_mem o0S)
              have hdiv : s0Init.lo.toReal / o0S.toReal ≤ a0 := by
                rw [div_le_iff₀ ho0_pos]; linarith [hs0Init_m.1, hs0_LR]
              exact hm.1.trans hdiv
            have hl1_le : l1S.toReal ≤ a1 := by
              have hm := DInterval.mem_divPos ho1_pg (ptG_mem s1Init.lo) (ptG_mem o1S)
              have hdiv : s1Init.lo.toReal / o1S.toReal ≤ a1 := by
                rw [div_le_iff₀ ho1_pos]; linarith [hs1Init_m.1, hs1_LR]
              exact hm.1.trans hdiv
            have hsign0 : a0 ≤ sign0S.toReal := by
              have hm := DInterval.mem_sub (ptG_mem puI.hi)
                (DInterval.mem_mul (DInterval.mem_ofURat hga_v) (ptG_mem srLoS))
              have hprod : spec.gapA.toReal * srLoS.toReal ≤ spec.gapA.toReal * signScaleH P :=
                mul_le_mul_of_nonneg_left hsr_m.1 spec.gapA.toReal_nonneg
              linarith [hm.2, ha0_sign, hp_box.2, hpuI.2, hprod]
            have hsign1 : a1 ≤ sign1S.toReal := by
              have hm := DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptG_mem plI.lo))
                (DInterval.mem_mul (DInterval.mem_ofURat hgb_v) (ptG_mem srLoS))
              rw [Nat.cast_one] at hm
              have hprod : spec.gapB.toReal * srLoS.toReal ≤ spec.gapB.toReal * signScaleH P :=
                mul_le_mul_of_nonneg_left hsr_m.1 spec.gapB.toReal_nonneg
              linarith [hm.2, ha1_sign, hp_box.1, hplI.1, hprod]
            have ha0_cur : a0 ∈ Icc a0lS.toReal a0hS.toReal := by
              refine ⟨ha0l_le, ?_⟩
              dsimp [a0hS]; rw [SInt.toReal_min, SInt.toReal_min, SInt.toReal_sub]
              exact le_min (le_min (ha0_box.2.trans (DInterval.mem_ofURat ha0Uv).2)
                (by linarith [ha_sum, hl1_le])) hsign0
            have ha1_cur : a1 ∈ Icc l1S.toReal a1InitS.toReal := by
              refine ⟨hl1_le, ?_⟩
              dsimp [a1InitS]; rw [SInt.toReal_min, SInt.toReal_sub]
              exact le_min (by linarith [ha_sum, ha0l_le]) hsign1
            by_cases ha_ord : (SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) = true
            · simp only [ha_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
              set s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
              set s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
              have hs0Mid_m : (⟨s0Init.lo, s0Hi1⟩ : DInterval).mem s0_r := by
                refine ⟨hs0Init_m.1, ?_⟩
                dsimp [s0Hi1]; rw [SInt.toReal_min]
                refine le_min hs0Init_m.2 ?_
                have hm := DInterval.mem_mul (ptG_mem o0S) (ptG_mem a0hS)
                exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_cur.2 ho0_pos.le).trans hm.2)
              have hs1Mid_m : (⟨s1Init.lo, s1Hi1⟩ : DInterval).mem s1_r := by
                refine ⟨hs1Init_m.1, ?_⟩
                dsimp [s1Hi1]; rw [SInt.toReal_min]
                refine le_min hs1Init_m.2 ?_
                have hm := DInterval.mem_mul (ptG_mem o1S) (ptG_mem (SInt.sub dS a0lS))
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
                    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
                  have hpI_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
                    ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
                  have hvl_le : vlI.lo.toReal ≤ p * (1 - p) := hvlI.1.trans (hv_all p hp_box).1
                  have hvh_ge : p * (1 - p) ≤ vhI.hi.toReal := (hv_all p hp_box).2.trans hvhI.2
                  cases hcuts : applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                      a0lS l1S dS dCapS a0hS a1InitS sharpCuts with
                  | none => rw [hcuts] at hst3; simp at hst3
                  | some aPair =>
                    rcases aPair with ⟨a0S, a1S⟩
                    rw [hcuts] at hst3; dsimp (config := { zetaDelta := false }) only at hst3
                    obtain ⟨ha0_out, ha1_out⟩ := applySharpCutsDI_sound hcuts hpI_box hpuI_lt1.le
                      hvl_le hvh_ge hsI.2 hs0_nn hs0Mid_m.1 hs1_nn hs1Mid_m.1
                      (fun h0 => (ha0_z h0).1) (fun h0 => (ha1_z h0).1)
                      (signScaleH_pos hP) hh2_eq hD_nn hdDef_le ha0_cur ha1_cur ha_sum hsharp
                    split at hst3
                    · exfalso
                      cases hbsl : boxSharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                          a0lS a0S l1S a1S dS with
                      | none => rw [hbsl] at hst3; simp at hst3
                      | some vBsl =>
                        rw [hbsl] at hst3; dsimp only at hst3
                        have hv_le := boxSharpLowerDI_sound hbsl hpI_box hpuI_lt1.le hvl_le hvh_ge
                          hsI.2 hs0_nn hs0Mid_m.1 hs1_nn hs1Mid_m.1
                          (fun h0 => (ha0_z h0).1) (fun h0 => (ha1_z h0).1)
                          (signScaleH_pos hP) hh2_eq hD_nn ha0_out ha1_out ha_sum hsharp
                        have hlt := (SInt.blt_iff_toReal_lt dCapS vBsl).mp hst3
                        linarith [hv_le, hdDef_le]
                    · set a0Pt : DInterval := ⟨a0S, a0S⟩
                      set a1Pt : DInterval := ⟨a1S, a1S⟩
                      set s0Hi2 := SInt.min s0Hi1 (DInterval.mul o0 a0Pt).hi
                      set s1Hi2 := SInt.min s1Hi1 (DInterval.mul o1 a1Pt).hi
                      have hs0_m : (⟨s0Init.lo, s0Hi2⟩ : DInterval).mem s0_r := by
                        refine ⟨hs0Mid_m.1, ?_⟩
                        dsimp [s0Hi2]; rw [SInt.toReal_min]
                        refine le_min hs0Mid_m.2 ?_
                        have hm := DInterval.mem_mul (ptG_mem o0S) (ptG_mem a0S)
                        exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_out.2 ho0_pos.le).trans hm.2)
                      have hs1_m : (⟨s1Init.lo, s1Hi2⟩ : DInterval).mem s1_r := by
                        refine ⟨hs1Mid_m.1, ?_⟩
                        dsimp [s1Hi2]; rw [SInt.toReal_min]
                        refine le_min hs1Mid_m.2 ?_
                        have hm := DInterval.mem_mul (ptG_mem o1S) (ptG_mem a1S)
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
                            cases hh3 : DInterval.sqrtChecked
                                (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3) with
                            | none => rw [hh3] at hst3; simp at hst3
                            | some h3HiD =>
                              rw [hh3] at hst3; dsimp (config := { zetaDelta := false }) only at hst3
                              set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
                              by_cases hh3_pg2 : (h3HiPt.posGuard && vlLo.posGuard) = true
                              · simp only [hh3_pg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3
                                simp only [Bool.and_eq_true] at hh3_pg2
                                obtain ⟨hh3_hi, hrho_lo_one⟩ := leaf_rhoLo_sound hP hpI_box
                                  hvl_nn.lo_nonneg hvl_le hvh_ge hvh_q hsI hs0_m hs1_m
                                  ho0_pos.le ho1_pos.le ha0_nn ha1_nn ha0_out.2 ha1_out.2
                                  hbdd0 hbdd1 hc0 hc1 hh3 hh3_pg2.1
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
                                split at hst3
                                · exfalso
                                  have hlt := (SInt.blt_iff_toReal_lt _ rhoLoS).mp hst3
                                  have hm := (DInterval.mem_ofURat hrhoHi_v).2
                                  linarith [hyp.rho_hi, hrho_lo]
                                · exact checkGeneral5LeafStage4DI_sound hP hrhoLo_v hyp.rho_lo
                                    hrhoHi_v hyp.rho_hi hcap_v hcap_nn hk
                                    hpLp hpLv hpUv hpLU hpU99 hlamLv hhiUv hal0 halU1
                                    hp_box hlam_box hα_box hu_box hα0 hα1 hku
                                    hplI hpuI hpuI_lt1 hpI_all hvl_nn.lo_nonneg hvlI hvhI hv_all hvh_q
                                    hloI hhiI hlamI halI hahI halphaI hs_nn.lo_nonneg hsI
                                    hulI huhI (show 0 ≤ s0.lo.toReal from hs0_nn) hs0_m
                                    (show 0 ≤ s1.lo.toReal from hs1_nn) hs1_m ho0_pos ho1_pos
                                    ha0_nn ha1_nn ha0_out ha1_out.2 ha_sum
                                    hOut0 hB0_in hB1_in hOut1 hdDef_le hh3_pg2.1 hh3_hi hrho_lo hhp hst3
                              · simp [hh3_pg2] at hst3
                      · exfalso
                        simp only [Bool.and_eq_true, not_and_or] at hs2_ord
                        rcases hs2_ord with hbad0 | hbad1
                        · exact hbad0 ((SInt.ble_iff_toReal_le _ _).mpr (hs0_m.1.trans hs0_m.2))
                        · exact hbad1 ((SInt.ble_iff_toReal_le _ _).mpr (hs1_m.1.trans hs1_m.2))
                · simp [hs01_nn_b] at hst3
              · exfalso
                simp only [Bool.and_eq_true, not_and_or] at hs1_ord
                rcases hs1_ord with hbad0 | hbad1
                · exact hbad0 ((SInt.ble_iff_toReal_le _ _).mpr (hs0Mid_m.1.trans hs0Mid_m.2))
                · exact hbad1 ((SInt.ble_iff_toReal_le _ _).mpr (hs1Mid_m.1.trans hs1Mid_m.2))
            · exfalso
              simp only [Bool.and_eq_true, not_and_or] at ha_ord
              rcases ha_ord with hbad0 | hbad1
              · exact hbad0 ((SInt.ble_iff_toReal_le _ _).mpr (ha0_cur.1.trans ha0_cur.2))
              · exact hbad1 ((SInt.ble_iff_toReal_le _ _).mpr (ha1_cur.1.trans ha1_cur.2))
        · simp [hbud_nn] at hst3
  · simp [hpg8] at hst3

attribute [local irreducible] checkGeneral5LeafStage3DI

/-- **General leaf soundness (`checkGeneral5LeafDI_sound`):**
any leaf `(k, b, cert)` passing `checkGeneral5LeafDI spec k b cert = true` proves
`Real.sqrt 5 / thirdAbsoluteMoment P * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal`. -/
theorem checkGeneral5LeafDI_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    {k : Nat} {b : Box5} {cert : GenLeafCert} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P) α u (canonicalNegInward P))
    (hleaf : checkGeneral5LeafDI spec k b cert = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal := by
  have hP := hyp.std
  rcases cert with ⟨sharpCuts, mode⟩
  unfold checkGeneral5LeafDI at hleaf
  dsimp only at hleaf
  by_cases hg0 : (spec.valid && Nat.ble k 5 && b.validGen &&
      URat.leVal b.lamU spec.rootBox.lamU && URat.leVal b.a0U spec.rootBox.a0U) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨hspec_val, hk_b⟩, hb_val⟩, _⟩, _⟩
    have hk : k ≤ 5 := Nat.le_of_ble_eq_true hk_b
    obtain ⟨_, hcap_v, _, hlamU_pos, hlamU_v, _, ha0U_v,
            _, hrhoLo_v, _, _, hrhoHi_v, _,
            _, hrNeg_v, _, hrPos_v, _, hmLo_v, _, hmHi_v, hgh_v,
            hga_pos, hga_v, hgb_pos, hgb_v, hhMax_v, hdCap_v, hlamT_v,
            hbc_v, hgc_pos, hgc_v, hhc_v⟩ := gen_spec_valid_props hspec_val
    have hcap_nn : 0 ≤ spec.scoreCap.toReal := spec.scoreCap.toReal_nonneg
    obtain ⟨hpLp, hpLv, hpUv, hpLU, hpU99, hlamLv, hlamUv, _, halLv, halUv, hal0, _, halU1,
            huLv, huUv, _, _, _, ha0Lv, ha0Uv, _⟩ := box5_validGen_props hb_val
    rcases hb_mem with ⟨hp_box, hlam_box0, hα_box, hu_box, ha0_box⟩
    by_cases hlam_gt : URat.ltVal spec.lamTight b.lamL = true
    · exfalso
      have hlt := URat.toReal_lt_of_ltVal hlamT_v hlamLv hlam_gt
      linarith [hlam_box0.1, hyp.lam_max]
    · simp only [hlam_gt, Bool.false_eq_true, ↓reduceIte] at hleaf
      set hiU : URat := if URat.leVal b.lamU spec.lamTight then b.lamU else spec.lamTight
      have hhiUv : hiU.valid = true := by dsimp [hiU]; split_ifs <;> [exact hlamUv; exact hlamT_v]
      have hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal := by
        refine ⟨hlam_box0.1, ?_⟩
        dsimp [hiU]; split_ifs
        · exact hlam_box0.2
        · exact hyp.lam_max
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
      set loI := DInterval.ofURat b.lamL
      set hiI := DInterval.ofURat hiU
      set lamI := DInterval.hullURat b.lamL hiU
      set sI := DInterval.divNat lamI 5
      set alI := DInterval.ofURat b.alL
      set ahI := DInterval.ofURat b.alU
      set alphaI := DInterval.hullURat b.alL b.alU
      set ulI := DInterval.ofSRat b.uL
      set uhI := DInterval.ofSRat b.uU
      have hplI := DInterval.mem_ofURat hpLv
      have hpuI := DInterval.mem_ofURat hpUv
      have hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x :=
        fun _ hx => DInterval.mem_hullURat hpLv hpUv hx
      obtain ⟨hvl_nn, hvh_nn, hvlI, hvhI, hvh_q, hv_all⟩ :=
        general_variance_bounds_sound hpLv hpUv hpLU hpU99
      have hs_nn : NonnegDI sI := nonnegDI_divNat (nonnegDI_hullURat b.lamL hiU) 5
      have hlamI := DInterval.mem_hullURat hlamLv hhiUv hlam_box
      have hsI : sI.mem (Mixture.signNoiseBudget P) := by
        have hm := DInterval.mem_divNat hlamI (by decide : 1 ≤ 5)
        convert hm using 1; push_cast; ring
      have hulI := DInterval.mem_ofSRat huLv
      have huhI := DInterval.mem_ofSRat huUv
      have hu_m : (⟨ulI.lo, uhI.hi⟩ : DInterval).mem u :=
        ⟨hulI.1.trans hu_box.1, hu_box.2.trans huhI.2⟩
      split at hleaf
      · exact False.elim (general5_emptyMean_absurd hmLo_v hmHi_v hyp hvl_nn hvh_nn
          hvlI hvhI (hv_all _ hp_box) hsI hleaf)
      · have hrest := hleaf
        clear hleaf
        cases hsrL : DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) with
        | none => rw [hsrL] at hrest; simp at hrest
        | some srLoD =>
          rw [hsrL] at hrest
          cases hsrH : DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
          | none => rw [hsrH] at hrest; simp at hrest
          | some srHiD =>
            rw [hsrH] at hrest; dsimp only at hrest
            by_cases hsr_ord : SInt.ble ulI.lo uhI.hi = true
            · simp only [hsr_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
              set sr : DInterval := ⟨srLoD.lo, srHiD.hi⟩
              cases hsr_pg : sr.posGuard with
              | false => rw [hsr_pg] at hrest; simp at hrest
              | true =>
                simp only [hsr_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
                set hRaw := DInterval.divPos
                  (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                    (DInterval.mulNat 5 pI)) sr
                set hMaxHi := (DInterval.ofURat spec.hMax).hi
                set hlS := SInt.max hRaw.lo (SInt.negate hMaxHi)
                set hhS := SInt.min hRaw.hi hMaxHi
                have hv_ord := hv_all _ hp_box
                have hsr_m : sr.mem (signScaleH P) := by
                  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
                    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                  have hh_eq : signScaleH P =
                      Real.sqrt ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) +
                        Mixture.signNoiseBudget P) := by
                    rw [signScaleH_eq_sqrt_totalVariance hP]; unfold Mixture.signTotalVariance
                    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - (P (Ioi (0 : ℝ)) : ℝ) by linarith]
                  rw [hh_eq]
                  exact ⟨(DInterval.mem_sqrtChecked hsrL
                            (DInterval.mem_add (ptG_mem vlI.lo) (ptG_mem sI.lo))).1.trans
                          (Real.sqrt_le_sqrt (by linarith [hvlI.1, hv_ord.1, hsI.1])),
                         (Real.sqrt_le_sqrt (by linarith [hvhI.2, hv_ord.2, hsI.2])).trans
                          (DInterval.mem_sqrtChecked hsrH
                            (DInterval.mem_add (ptG_mem vhI.hi) (ptG_mem sI.hi))).2⟩
                have hH_mem_phase : hlS.toReal ≤ H ∧ H ≤ hhS.toReal := by
                  have hH_eq : H = ((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / signScaleH P := by
                    field_simp [(signScaleH_pos hP).ne']; linarith [hku]
                  have hhR := DInterval.mem_divPos hsr_pg
                    (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat k) hu_m)
                      (DInterval.mem_mulNat 5 (hpI_all _ hp_box))) hsr_m
                  rw [Nat.cast_ofNat, ← hH_eq] at hhR
                  have hm := (DInterval.mem_ofURat hhMax_v).2
                  obtain ⟨habs1, habs2⟩ := abs_le.mp (hyp.abs_H_le.trans hm)
                  refine ⟨?_, ?_⟩
                  · dsimp [hlS]; rw [SInt.toReal_max, SInt.toReal_negate]; exact max_le hhR.1 habs1
                  · dsimp [hhS]; rw [SInt.toReal_min]; exact le_min hhR.2 habs2
                split at hrest
                · exfalso
                  have hlt := (SInt.blt_iff_toReal_lt hhS hlS).mp hrest
                  linarith [hH_mem_phase.1, hH_mem_phase.2]
                · have hst3_outer := hrest
                  clear hrest
                  by_cases hh_ord : SInt.ble hlS hhS = true
                  · simp only [hh_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst3_outer
                    exact checkGeneral5LeafStage3DI_sound hyp hcap_v hcap_nn hlamU_pos hlamU_v ha0U_v
                      hrhoLo_v hrhoHi_v hrNeg_v hrPos_v hmHi_v hgh_v hga_pos hga_v hgb_pos hgb_v
                      hbc_v hgc_pos hgc_v hhc_v hk hpLp hpLv hpUv hpLU hpU99
                      hlamLv hhiUv hal0 halU1 ha0Lv ha0Uv hp_box hlam_box hα_box hu_box ha0_box
                      hα0 hα1 hku hplI hpuI hpI_all hvl_nn hs_nn hvlI hvhI hv_all hvh_q
                      (DInterval.mem_ofURat hlamLv) (DInterval.mem_ofURat hhiUv) hlamI
                      (DInterval.mem_ofURat halLv) (DInterval.mem_ofURat halUv)
                      (DInterval.mem_hullURat halLv halUv hα_box) hsI hulI huhI
                      hsr_m hsr_pg (hyp.defect_le.trans (DInterval.mem_ofURat hdCap_v).2)
                      (ofURat_hi_lt_one_of_le_99_100 hpUv hpU99) hst3_outer
                  · simp [hh_ord] at hst3_outer
            · simp [hsr_ord] at hrest
  · simp [hg0] at hleaf

/-- **General 5D subdivision soundness (`splitBox5GenChecked_sound`):**
any split passing `splitBox5GenChecked curBox axis cut = some (lBox, rBox)` covers `curBox.mem`
by `lBox.mem ∨ rBox.mem`. -/
theorem splitBox5GenChecked_sound {curBox lBox rBox : Box5} {axis : Nat} {cut : SRat}
    {p lam α u a0 : ℝ}
    (hsplit : splitBox5GenChecked curBox axis cut = some (lBox, rBox))
    (hmem : curBox.mem p lam α u a0) :
    lBox.mem p lam α u a0 ∨ rBox.mem p lam α u a0 := by
  unfold splitBox5GenChecked at hsplit
  by_cases hg : (curBox.validGen && cut.valid) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsplit
    rcases hmem with ⟨hp, hlam, hα, hu, ha0⟩
    rcases axis with _ | _ | _ | _ | _ | axis
    · by_cases hcn : cut.neg = true
      · simp [hcn] at hsplit
      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hsplit
        by_cases hord : (URat.leVal curBox.pL ⟨cut.num, cut.den⟩ &&
            URat.leVal ⟨cut.num, cut.den⟩ curBox.pU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total p (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨⟨hp.1, h1⟩, hlam, hα, hu, ha0⟩
          · exact Or.inr ⟨⟨h2, hp.2⟩, hlam, hα, hu, ha0⟩
        · simp [hord] at hsplit
    · by_cases hcn : cut.neg = true
      · simp [hcn] at hsplit
      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hsplit
        by_cases hord : (URat.leVal curBox.lamL ⟨cut.num, cut.den⟩ &&
            URat.leVal ⟨cut.num, cut.den⟩ curBox.lamU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total lam (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, ⟨hlam.1, h1⟩, hα, hu, ha0⟩
          · exact Or.inr ⟨hp, ⟨h2, hlam.2⟩, hα, hu, ha0⟩
        · simp [hord] at hsplit
    · by_cases hcn : cut.neg = true
      · simp [hcn] at hsplit
      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hsplit
        by_cases hord : (URat.leVal curBox.alL ⟨cut.num, cut.den⟩ &&
            URat.leVal ⟨cut.num, cut.den⟩ curBox.alU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total α (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, hlam, ⟨hα.1, h1⟩, hu, ha0⟩
          · exact Or.inr ⟨hp, hlam, ⟨h2, hα.2⟩, hu, ha0⟩
        · simp [hord] at hsplit
    · by_cases hord : (SRat.leVal curBox.uL cut && SRat.leVal cut curBox.uU) = true
      · simp only [hord, ↓reduceIte] at hsplit
        injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        rcases le_total u cut.toReal with h1 | h2
        · exact Or.inl ⟨hp, hlam, hα, ⟨hu.1, h1⟩, ha0⟩
        · exact Or.inr ⟨hp, hlam, hα, ⟨h2, hu.2⟩, ha0⟩
      · simp [hord] at hsplit
    · by_cases hcn : cut.neg = true
      · simp [hcn] at hsplit
      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hsplit
        by_cases hord : (URat.leVal curBox.a0L ⟨cut.num, cut.den⟩ &&
            URat.leVal ⟨cut.num, cut.den⟩ curBox.a0U) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total a0 (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, hlam, hα, hu, ⟨ha0.1, h1⟩⟩
          · exact Or.inr ⟨hp, hlam, hα, hu, ⟨h2, ha0.2⟩⟩
        · simp [hord] at hsplit
    · simp at hsplit
  · simp [hg] at hsplit

/-- **General tree soundness (`checkGeneral5TreeAux_sound`):**
structural induction over `tree : GenCountTree` combining `splitBox5GenChecked_sound` and
`checkGeneral5LeafDI_sound`. -/
theorem checkGeneral5TreeAux_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    ∀ (tree : GenCountTree) {curBox : Box5},
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P) α u (canonicalNegInward P) →
      checkGeneral5TreeAux spec k curBox tree = true →
      Real.sqrt 5 / thirdAbsoluteMoment P *
        (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal
  | .leaf box cert, curBox, hmem, htree => by
    unfold checkGeneral5TreeAux at htree
    simp only [Bool.and_eq_true] at htree
    cases hleaf : checkGeneral5LeafDI spec k curBox cert with
    | false => rw [hleaf] at htree; simp [forceCountBool] at htree
    | true => exact checkGeneral5LeafDI_sound hyp hα0 hα1 hku hmem hleaf
  | .split axis cut left right, curBox, hmem, htree => by
    unfold checkGeneral5TreeAux at htree
    cases hsp : splitBox5GenChecked curBox axis cut with
    | none => rw [hsp] at htree; simp at htree
    | some lr =>
      rcases lr with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      cases hokL : checkGeneral5TreeAux spec k lBox left with
      | false => rw [hokL] at htree; simp [forceCountBool] at htree
      | true =>
        rw [hokL] at htree
        simp only [forceCountBool, Bool.cond_true, ↓reduceIte] at htree
        cases hokR : checkGeneral5TreeAux spec k rBox right with
        | false => rw [hokR] at htree; simp at htree
        | true =>
          rcases splitBox5GenChecked_sound hsp hmem with hmemL | hmemR
          · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku left hmemL hokL
          · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku right hmemR hokR

/-- **General 6-root forest soundness (`checkGeneral5Forest_sound`):**
any 6-root forest `roots` passing `checkGeneral5Forest spec roots = true` proves the Berry–Esseen
score bound across all nearest counts `k ≤ 5` on `spec.rootBox`. -/
theorem checkGeneral5Forest_sound {spec : General5CountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    {roots : List (Nat × GenCountTree)}
    (hforest : checkGeneral5Forest spec roots = true)
    {k : Nat} (hk : k ≤ 5) {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hroot : spec.rootBox.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P)) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ spec.scoreCap.toReal := by
  unfold checkGeneral5Forest at hforest
  simp only [Bool.and_eq_true] at hforest
  rcases hforest with ⟨_, hforest⟩
  match roots with
  | [(k0, t0), (k1, t1), (k2, t2), (k3, t3), (k4, t4), (k5, t5)] =>
    simp only [Bool.and_eq_true] at hforest
    rcases hforest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩
    rcases k with _ | _ | _ | _ | _ | _ | k
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t0 hroot ht0
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t1 hroot ht1
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t2 hroot ht2
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t3 hroot ht3
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t4 hroot ht4
    · exact checkGeneral5TreeAux_sound hyp hα0 hα1 hku t5 hroot ht5
    · omega
  | [] => simp at hforest
  | [_] => simp at hforest
  | [_, _] => simp at hforest
  | [_, _, _] => simp at hforest
  | [_, _, _, _] => simp at hforest
  | [_, _, _, _, _] => simp at hforest
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hforest

end IrreducibleSoundness

/-! ## 5. Corrupted-Certificate Rejection Controls -/

def sampleBadGenSpec : General5CountSpec :=
  let rb : Box5 := ⟨⟨2, 5⟩, ⟨41, 100⟩, ⟨0, 1⟩, ⟨1, 5⟩, ⟨0, 1⟩, ⟨1, 1⟩,
                    ⟨true, 1, 2⟩, ⟨false, 1, 2⟩, ⟨0, 1⟩, ⟨1, 5⟩⟩
  { scoreCap := ⟨4097319, 10000000⟩
    rootBox := rb
    rhoLo := ⟨1, 1⟩
    rhoHi := ⟨11, 10⟩
    rNeg := ⟨9, 5⟩
    rPos := ⟨11, 5⟩
    mLo := ⟨9, 20⟩
    mHi := ⟨1, 2⟩
    gammaHi := ⟨false, 1, 2⟩
    gapA := ⟨1, 10⟩
    gapB := ⟨1, 10⟩
    hMax := ⟨2, 1⟩
    dCap := ⟨2, 1⟩
    lamTight := ⟨1, 5⟩
    bCharge := ⟨0, 1⟩
    gCharge := ⟨1, 1⟩
    hCharge := ⟨1, 1⟩ }

/-- Malformed / incomplete general forests (missing roots, out-of-range split cut, or bogus `.fast`
claim on wide root box) are rejected by `checkGeneral5Forest` / `checkGeneral5LeafDI`. -/
theorem checkGeneral5Forest_rejects_corrupted :
    checkGeneral5Forest sampleBadGenSpec [] = false ∧
    splitBox5GenChecked sampleBadGenSpec.rootBox 0 ⟨false, 9, 10⟩ = none ∧
    checkGeneral5LeafDI sampleBadGenSpec 2 sampleBadGenSpec.rootBox ⟨[], .fast⟩ = false :=
  ⟨rfl, rfl, rfl⟩

end BerryEsseen

end
