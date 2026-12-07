module

public import BerryEsseen.Certificates.CompactAcq10To11Defs
public import BerryEsseen.Certificates.CompactHigh10To11
public import BerryEsseen.Certificates.CompactOwnCap10To11
public import BerryEsseen.Certificates.FiniteAcqResourceCerts
import all BerryEsseen.Certificates.DirectSupportChecker
import all BerryEsseen.Certificates.FiveCount002InitialCerts
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Certificates.FiniteAcqBaseCerts
import all BerryEsseen.Certificates.FiniteAcqPairedCerts
import all BerryEsseen.Certificates.FiniteAcqInitCerts
import all BerryEsseen.Certificates.FiniteAcqResourceCerts
import all BerryEsseen.Probability.Floor47CellEngine
import all BerryEsseen.Probability.Floor40CentralCoarse
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-!
# Real Soundness of Compact Acquisition & Panel-Cover Verifiers for `n ∈ {10, 11}`

Establishes complete real soundness for `BerryEsseen.Certificates.CompactAcq10To11Defs`
at general floor `5 ≤ N ≤ n` with an externally certified high-frequency cap `hcHi`:

1. `pairedLowWithHighCapDI_sound`: pairs `fourierLowIntegral_le_uniform_paired_cert_of_ae_abs_le`
   with `abs_fourierRemainderE_le_floor_212_333` (`2 / π < 212 / 333`) and `hcHi` without any
   central-gap assumption.
2. `evalBox4WithHighCapDI_sound` and `checkInitChainWithHighCap_sound`: proves complete `Box4`
   conservation-contraction and `100`-panel export soundness at `5 ≤ ch.N ≤ n`.
3. `checkPanelFourierWithHighCap_sound`, `finiteQuickExcludeCert_valid1011_sound`,
   `panelStep1011_valid_sound`, and `checkCountPanelMatchesSpec1011_sound`: supports tight
   geometry support radii `(rNegGeom, rPosGeom)` below `2` while maintaining `2 ≤ Rmax` on
   `Floor47Cell`.
4. `checkSinglePanelEntry1011_acquires_spec` (for end-to-end single-panel pilots carrying the
   exact same `(P, H, n)` from acquisition to comparison) and `checkSharpPanelCover1011Discharged_sound`
   (for full probability-band discharges, including quartered panels with shared closed endpoints).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

open Floor47CellEngine Floor40CentralCoarse Floor40LeftResources

private theorem cond_none_eq_some {α : Type*} {c : Bool} {t : Option α} {v : α}
    (h : cond c t none = some v) : c = true ∧ t = some v := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem ptCA_mem (s : SInt) : (ptCA s).mem s.toReal := ⟨le_rfl, le_rfl⟩

section IrreducibleCompactAcq

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

set_option maxHeartbeats 800000 in
/-- Soundness of `pairedLowWithHighCapDI`: certifies `|fourierRemainderE P n H| ≤ kfHi + sfHi * |H|`
for all `n ≥ N ≥ 5` using an externally supplied high-frequency bound
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal`, with **no** central-gap hypothesis. -/
theorem pairedLowWithHighCapDI_sound {N : Nat} {RmaxI : DInterval}
    {McS etacS glS guS hcHi kfHi sfHi : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : N ≤ n) (H : ℝ)
    {R : ℝ} (hR_mem : RmaxI.mem R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM4 : fourthMoment P ≤ McS.toReal)
    (hE5 : fifthAbsoluteMoment P ≤ etacS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (h : pairedLowWithHighCapDI N RmaxI McS etacS glS guS hcHi = some (kfHi, sfHi)) :
    0 ≤ kfHi.toReal ∧ 0 ≤ sfHi.toReal ∧
      |fourierRemainderE P n H| ≤ kfHi.toReal + sfHi.toReal * |H| := by
  unfold pairedLowWithHighCapDI at h
  dsimp only at h
  obtain ⟨hg0, h⟩ := cond_none_eq_some h
  obtain ⟨sqMcM1, hsqMc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hg1, h⟩ := cond_none_eq_some h
  obtain ⟨hzc_ord, h⟩ := cond_none_eq_some h
  obtain ⟨j00, hj00, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j01, hj01, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j10, hj10, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j11, hj11, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqRatN, hsqRatN, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqrtNI, hsqN, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hab_pg, h⟩ := cond_none_eq_some h
  injection h with hPair
  rcases Prod.mk.inj hPair with ⟨hkf_eq, hsf_eq⟩
  let oneI := DInterval.ofNat 1
  let twoI := DInterval.ofNat 2
  let gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
  let gRawS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
  let gS := SInt.min gRawS sqMcM1.hi
  let g2I := DInterval.sq (ptCA gS)
  let gammaL2I := DInterval.sq (ptCA gammaLS)
  let rgDiffI := DInterval.sub RmaxI (ptCA gS)
  let aStarI := DInterval.divNat (DInterval.sub twoI (ptCA gammaL2I.lo)) 24
  let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptCA McS))
  let tqI := DInterval.divPos tenSub2M (DInterval.mulNat 2 rgDiffI)
  let tStarI : DInterval := ⟨SInt.min gS tqI.lo, SInt.min gS tqI.hi⟩
  let zLinHi := (DInterval.add (ptCA etacS) (DInterval.mulNat 10 (ptCA gS))).hi
  let zQuadHi := (DInterval.sub
    (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptCA McS) oneI))
      (DInterval.mul tenSub2M tStarI))
    (DInterval.mul rgDiffI (DInterval.sq tStarI))).hi
  let ZS := (DInterval.divNat (ptCA (SInt.maxZero (SInt.min zLinHi zQuadHi))) 120).hi
  let m1mG2Hi := SInt.maxZero (DInterval.sub (DInterval.sub (ptCA McS) oneI) (ptCA gammaL2I.lo)).hi
  let zLCand := (DInterval.divNat
    (DInterval.sub
      (DInterval.sub (DInterval.mulNat 8 (ptCA gammaLS)) (DInterval.pow (ptCA gammaLS) 3))
      (DInterval.mul (DInterval.add RmaxI (DInterval.mulNat 2 (ptCA gammaLS))) (ptCA m1mG2Hi)))
    120).lo
  let zLS := SInt.max (SInt.negate ZS) zLCand
  let zUS := ZS
  let cLS := SInt.maxZero
    (DInterval.divNat (DInterval.mul (DInterval.sub (DInterval.ofNat 3) (ptCA McS)) (ptCA gammaLS)) 144).lo
  let cUS := (DInterval.divNat
    (DInterval.mul (DInterval.sub twoI (ptCA gammaL2I.lo)) (ptCA gS)) 144).hi
  let ratN := DInterval.ofURat ⟨N, Nat.sub N 1⟩
  simp only [Bool.and_eq_true] at hg0 hg1 hab_pg
  rcases hg0 with ⟨⟨⟨⟨⟨⟨hN5_b, hR_pg⟩, hhc_nn_b⟩, hMc1_b⟩, hMc3_b⟩, hetac_nn_b⟩, _⟩
  rcases hg1 with ⟨⟨⟨hg2_b, hR2g_b⟩, h1gam_b⟩, hrg_pg⟩
  rcases hab_pg with ⟨⟨⟨ha0_pg, hb0_pg⟩, hdenA_pg⟩, hdenB_pg⟩
  have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
  have hN2 : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hhc_nn : 0 ≤ hcHi.toReal := sint_ble_zero hhc_nn_b
  have hMc3 : McS.toReal < 3 := ((SInt.blt_iff_toReal_lt _ _).mp hMc3_b).trans_le mem_three_natG.1
  have h4 := integrable_fourth_of_ae_abs_le hsupp
  have hsqMc_mem := DInterval.mem_sqrtChecked hsqMc
    (DInterval.mem_sub (ptCA_mem McS) mem_one_natG)
  have hγl0 : 0 ≤ gammaLS.toReal := by
    dsimp [gammaLS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hγl_le : gammaLS.toReal ≤ |thirdSignedMoment P| := by
    dsimp [gammaLS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
    exact max_le (abs_nonneg _) (max_le (hγ.1.trans (le_abs_self _))
      ((neg_le_neg hγ.2).trans (neg_le_abs _)))
  have hg_ge : |thirdSignedMoment P| ≤ gS.toReal := by
    dsimp [gS]; rw [SInt.toReal_min]
    refine le_min ?_ ?_
    · dsimp [gRawS]; rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_le_abs glS.toReal, hγ.1, le_max_left |glS.toReal| |guS.toReal|]
      · linarith [le_abs_self guS.toReal, hγ.2, le_max_right |glS.toReal| |guS.toReal|]
    · exact (hP.abs_thirdSignedMoment_le_sqrt_sub_one h4 hM4).2.trans hsqMc_mem.2
  have hg_nn : 0 ≤ gS.toReal := (abs_nonneg _).trans hg_ge
  have hg2_lt2 : gS.toReal ^ 2 < 2 :=
    (DInterval.mem_sq (ptCA_mem gS)).2.trans_lt
      (((SInt.blt_iff_toReal_lt _ _).mp hg2_b).trans_le mem_two_natG.1)
  have hR2g : 2 * gS.toReal < R := by
    have hm2 := (DInterval.mem_mulNat 2 (ptCA_mem gS)).2
    push_cast at hm2
    exact (hm2.trans_lt ((SInt.blt_iff_toReal_lt _ _).mp hR2g_b)).trans_le hR_mem.1
  have hR0 : 0 ≤ R := by linarith [hR2g, hg_nn]
  have hg_le_37 : gS.toReal ≤ 37 / 20 := by nlinarith [hg2_lt2, hg_nn]
  have hgam2_mem : gammaL2I.mem (gammaLS.toReal ^ 2) := DInterval.mem_sq (ptCA_mem gammaLS)
  have hrg_mem : rgDiffI.mem (R - gS.toReal) := DInterval.mem_sub hR_mem (ptCA_mem gS)
  have h2rg_pg := posGuard_mulNat_di (by decide : 1 ≤ 2) hrg_pg
  have h10m2M := DInterval.mem_sub mem_ten_natG (DInterval.mem_mulNat 2 (ptCA_mem McS))
  push_cast at h10m2M
  have htStar_mem := mem_minDI_G (ptCA_mem gS)
    (DInterval.mem_divPos h2rg_pg h10m2M (by simpa using DInterval.mem_mulNat 2 hrg_mem))
  have hZ_rect_le : pairedRectZ R McS.toReal etacS.toReal gS.toReal ≤ ZS.toReal := by
    unfold pairedRectZ
    have hm_lin := (DInterval.mem_add (ptCA_mem etacS)
      (by simpa using DInterval.mem_mulNat 10 (ptCA_mem gS))).2
    have hm_quad := (DInterval.mem_sub
      (DInterval.mem_add (DInterval.mem_mul hR_mem (DInterval.mem_sub (ptCA_mem McS) mem_one_natG))
        (DInterval.mem_mul h10m2M htStar_mem))
      (DInterval.mem_mul hrg_mem (DInterval.mem_sq htStar_mem))).2
    have hmin_le : min (etacS.toReal + 10 * gS.toReal)
        (R * (McS.toReal - 1) +
          (10 - 2 * McS.toReal) * min gS.toReal ((10 - 2 * McS.toReal) / (2 * (R - gS.toReal))) -
          (R - gS.toReal) * min gS.toReal ((10 - 2 * McS.toReal) / (2 * (R - gS.toReal))) ^ 2) ≤
        (SInt.maxZero (SInt.min zLinHi zQuadHi)).toReal := by
      rw [show (SInt.maxZero (SInt.min zLinHi zQuadHi)).toReal =
          max 0 (SInt.min zLinHi zQuadHi).toReal from SInt.toReal_maxZero _,
        show (SInt.min zLinHi zQuadHi).toReal = min zLinHi.toReal zQuadHi.toReal from SInt.toReal_min _ _]
      exact (min_le_min hm_lin hm_quad).trans (le_max_right (0 : ℝ) _)
    have hdiv := (DInterval.mem_divNat
      (ptCA_mem (SInt.maxZero (SInt.min zLinHi zQuadHi))) (by decide : 1 ≤ 120)).2
    push_cast at hdiv
    exact (div_le_div_of_nonneg_right hmin_le (by norm_num)).trans hdiv
  have hm1mG2_ge : McS.toReal - 1 - gammaLS.toReal ^ 2 ≤ m1mG2Hi.toReal := by
    rw [show m1mG2Hi.toReal = max 0 _ from SInt.toReal_maxZero _]
    refine le_trans ?_ (le_max_right (0 : ℝ) _)
    have hm := (DInterval.mem_sub (DInterval.mem_sub (ptCA_mem McS) mem_one_natG)
      (ptCA_mem gammaL2I.lo)).2
    linarith only [hm, hgam2_mem.1]
  have hzL_le : zLS.toReal ≤ pairedRectZL R McS.toReal etacS.toReal gammaLS.toReal gS.toReal := by
    unfold pairedRectZL; dsimp [zLS]; rw [SInt.toReal_max, SInt.toReal_negate]
    refine max_le_max (neg_le_neg hZ_rect_le) ?_
    have hdi := (DInterval.mem_divNat
      (DInterval.mem_sub
        (DInterval.mem_sub (DInterval.mem_mulNat 8 (ptCA_mem gammaLS))
          (DInterval.mem_pow (ptCA_mem gammaLS) 3))
        (DInterval.mem_mul
          (DInterval.mem_add hR_mem (DInterval.mem_mulNat 2 (ptCA_mem gammaLS)))
          (ptCA_mem m1mG2Hi)))
      (by decide : 1 ≤ 120)).1
    push_cast at hdi
    have hmul_v : (R + 2 * gammaLS.toReal) * (McS.toReal - 1 - gammaLS.toReal ^ 2) ≤
        (R + 2 * gammaLS.toReal) * m1mG2Hi.toReal :=
      mul_le_mul_of_nonneg_left hm1mG2_ge (by positivity)
    exact hdi.trans (div_le_div_of_nonneg_right (by linarith only [hmul_v]) (by norm_num))
  have hzU_ge : pairedRectZU R McS.toReal etacS.toReal gS.toReal ≤ zUS.toReal := hZ_rect_le
  have hcL_le : cLS.toReal ≤ pairedRectCL McS.toReal gammaLS.toReal := by
    unfold pairedRectCL; dsimp [cLS]; rw [SInt.toReal_maxZero]
    have hnn : 0 ≤ (3 - McS.toReal) * gammaLS.toReal / 144 :=
      div_nonneg (mul_nonneg (by linarith) hγl0) (by norm_num)
    refine max_le hnn ?_
    have hdi := (DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_sub mem_three_natG (ptCA_mem McS)) (ptCA_mem gammaLS))
      (by decide : 1 ≤ 144)).1
    push_cast at hdi; exact hdi
  have hcU_ge : pairedRectCU gammaLS.toReal gS.toReal ≤ cUS.toReal := by
    unfold pairedRectCU
    have hdi := (DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_sub mem_two_natG (ptCA_mem gammaL2I.lo)) (ptCA_mem gS))
      (by decide : 1 ≤ 144)).2
    push_cast at hdi
    have hmul_c : (2 - gammaLS.toReal ^ 2) * gS.toReal ≤ (2 - gammaL2I.lo.toReal) * gS.toReal :=
      mul_le_mul_of_nonneg_right (by linarith [hgam2_mem.1]) hg_nn
    exact (div_le_div_of_nonneg_right hmul_c (by norm_num)).trans hdi
  obtain ⟨_, ha_act, hz_act, hm6_act, σ, hσ, hzl_act, hzu_act, hcl_act, hcu_act, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM4 hMc3 hE5 hγl0 hγl_le hg_ge hg2_lt2 hR2g
  set juS := SInt.max (SInt.max j00 j01) (SInt.max j10 j11)
  have hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ juS.toReal := by
    rw [← pairedCancelNorm_mul_sign hσ]
    have hrect := pairedCancelNorm_le_rectMax
      (hzL_le.trans hzl_act) (hzu_act.trans hzU_ge)
      (hcL_le.trans hcl_act) (hcu_act.trans hcU_ge)
    dsimp [juS]
    rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_max]
    exact hrect.trans (max_le_max
      (max_le_max (pairedCancelBoundDI_sound hj00).2 (pairedCancelBoundDI_sound hj01).2)
      (max_le_max (pairedCancelBoundDI_sound hj10).2 (pairedCancelBoundDI_sound hj11).2))
  set m6_1 := (DInterval.mul RmaxI (ptCA etacS)).hi
  set m6_2 := (DInterval.add
    (DInterval.add (DInterval.ofNat 1) (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.sq g2I)))
    (DInterval.mul
      (DInterval.add
        (DInterval.add (DInterval.sq RmaxI) (DInterval.mulNat 2 (DInterval.mul RmaxI (ptCA gS))))
        (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
      (ptCA m1mG2Hi))).hi
  set m6S := SInt.maxZero (SInt.min m6_1 m6_2)
  have hg2_mem : g2I.mem (gS.toReal ^ 2) := DInterval.mem_sq (ptCA_mem gS)
  have hm6_rect_le : pairedRectM6 R McS.toReal etacS.toReal gammaLS.toReal gS.toReal ≤ m6S.toReal := by
    unfold pairedRectM6
    rw [show m6S.toReal = max 0 (SInt.min m6_1 m6_2).toReal from SInt.toReal_maxZero _,
      show (SInt.min m6_1 m6_2).toReal = min m6_1.toReal m6_2.toReal from SInt.toReal_min _ _]
    refine (min_le_min ?_ ?_).trans (le_max_right (0 : ℝ) _)
    · exact (DInterval.mem_mul hR_mem (ptCA_mem etacS)).2
    · have hm_q := (DInterval.mem_add
        (DInterval.mem_add mem_one_natG (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem)
          (DInterval.mem_sq hg2_mem)))
        (DInterval.mem_mul
          (DInterval.mem_add
            (DInterval.mem_add (DInterval.mem_sq hR_mem)
              (DInterval.mem_mulNat 2 (DInterval.mem_mul hR_mem (ptCA_mem gS))))
            (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem) mem_two_natG))
          (ptCA_mem m1mG2Hi))).2
      push_cast at hm_q
      have hmul_v : (R ^ 2 + 2 * R * gS.toReal + 3 * gS.toReal ^ 2 + 2) *
          (McS.toReal - 1 - gammaLS.toReal ^ 2) ≤
          ((R ^ 2 + 2 * (R * gS.toReal)) + (3 * gS.toReal ^ 2 + 2)) * m1mG2Hi.toReal := by
        rw [show (R ^ 2 + 2 * (R * gS.toReal)) + (3 * gS.toReal ^ 2 + 2) =
          R ^ 2 + 2 * R * gS.toReal + 3 * gS.toReal ^ 2 + 2 by ring]
        exact mul_le_mul_of_nonneg_left hm1mG2_ge (by positivity)
      linarith only [hm_q, hmul_v, show (gS.toReal ^ 2) ^ 2 = gS.toReal ^ 4 by ring]
  have hm6_bound : sixthMoment P ≤ m6S.toReal := hm6_act.trans hm6_rect_le
  have hm6_nn : 0 ≤ m6S.toReal := (sixthMoment_nonneg P).trans hm6_bound
  have hratN_mem : ratN.mem ((N : ℝ) / ((N : ℝ) - 1)) := by
    have hm := DInterval.mem_ofURat (q := ⟨N, Nat.sub N 1⟩)
      (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega))
    unfold URat.toReal at hm
    simp only [Nat.sub_eq] at hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hm
    exact hm
  have hsqRatN_mem := DInterval.mem_sqrtChecked hsqRatN hratN_mem
  set fNI := DInterval.mul ratN (ptCA sqRatN.hi)
  obtain ⟨hsqN_mem, hsqN_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
  have hsqN_lo_pos : 0 < sqrtNI.lo.toReal := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
  set a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
  set b0I := DInterval.divNat
    (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptCA McS))
      (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
  have ha0_pos : 0 < a0I.lo.toReal := (DInterval.posGuard_iff a0I).mp ha0_pg
  have hb0_pos : 0 < b0I.lo.toReal := (DInterval.posGuard_iff b0I).mp hb0_pg
  have ha0_le : a0I.lo.toReal ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
    have hm0 := (DInterval.mem_ofURat (q := ⟨Nat.sub N 1, Nat.mul 2 N⟩)
      (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by change 1 ≤ 2 * N; omega))).1
    unfold URat.toReal at hm0
    simp only [Nat.sub_eq, Nat.mul_eq] at hm0
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hm0
    exact hm0
  have hb0_le : b0I.lo.toReal ≤ (45 - McS.toReal) * (1 - 2 / (N : ℝ)) / 96 := by
    have hrat_mem := DInterval.mem_ofURat (q := ⟨Nat.sub N 2, N⟩)
      (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega))
    have hrat_eq : (⟨Nat.sub N 2, N⟩ : URat).toReal = 1 - 2 / (N : ℝ) := by
      unfold URat.toReal; simp only [Nat.sub_eq]
      push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
      field_simp [hNR_pos.ne']
    rw [hrat_eq] at hrat_mem
    have hm0 := (DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_sub (DInterval.mem_ofNat 45) (ptCA_mem McS)) hrat_mem)
      (by decide : 1 ≤ 96)).1
    push_cast at hm0; exact hm0
  have hz_hi : |fourierCoeffZ P| ≤ ZS.toReal := hz_act.trans hZ_rect_le
  set iUI := DInterval.ofURat ⟨251, 200⟩
  have hiU_mem : iUI.mem (251 / 200 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 200⟩) (by decide)
  let A_val : ℝ := (2 - gammaL2I.lo.toReal) / 24
  have haS_mem' : aStarI.mem A_val := by
    simpa [A_val] using DInterval.mem_divNat
      (DInterval.mem_sub mem_two_natG (ptCA_mem gammaL2I.lo)) (by decide : 1 ≤ 24)
  have ha_act_val : |fourierCoeffA P| ≤ A_val := by
    refine ha_act.trans ?_
    unfold pairedRectAStar; dsimp [A_val]
    linarith only [hgam2_mem.1]
  let F_val : ℝ := (N : ℝ) / ((N : ℝ) - 1) * sqRatN.hi.toReal
  have hfNI_mem : fNI.mem F_val := DInterval.mem_mul hratN_mem (ptCA_mem sqRatN.hi)
  have hf_val_ge : ((N : ℝ) / ((N : ℝ) - 1)) ^ ((3 : ℝ) / 2) ≤ F_val := by
    have hN_sub : 0 < (N : ℝ) - 1 := by linarith
    rw [rpow_three_halves_eq_mul_sqrt_low (div_nonneg hNR_pos.le hN_sub.le)]
    exact mul_le_mul_of_nonneg_left hsqRatN_mem.2 (div_nonneg hNR_pos.le hN_sub.le)
  have hlow := hP.fourierLowIntegral_le_uniform_paired_cert_of_ae_abs_le
    hsupp hN2 hNn_real H ha_act_val hz_hi hM4 hm6_bound hg_ge hg_le_37
    hf_val_ge hJ_u ha0_pos ha0_le hb0_pos hb0_le
  have hA_nn : 0 ≤ A_val := (abs_nonneg _).trans ha_act_val
  have hZ_nn : 0 ≤ ZS.toReal := (abs_nonneg _).trans hz_hi
  have hL0_nn := pairedLowL0_nonneg_of_bounds (by linarith) hf_val_ge hJ_u
    certFourierConstSqrtPi2_upper.le hA_nn hZ_nn hg_nn
  have hLH_nn := pairedLowLH_nonneg_of_bounds (by linarith) hf_val_ge
    certFourierConstSqrtPi2_upper.le hA_nn hZ_nn hg_nn
  have hL2_nn := pairedLowL2_nonneg_of_M6 A_val ZS.toReal hm6_nn gS.toReal ha0_pos hb0_pos
  have hrem'' := hP.abs_fourierRemainderE_le_floor_212_333
    hNR_pos hNn_real H hL0_nn hhc_nn hL2_nn hLH_nn hlow hhc
  have hl0_di := (DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_mul hfNI_mem (ptCA_mem juS))
      (DInterval.mem_mul
        (DInterval.mem_divNat (d := N - 1) (DInterval.mem_mul hfNI_mem hiU_mem) (by omega))
        (DInterval.mem_add
          (DInterval.mem_divNat
            (DInterval.mem_mulNat 35 (DInterval.mem_mul haS_mem' (DInterval.mem_pow (ptCA_mem gS) 3)))
            (by decide : 1 ≤ 48))
          (DInterval.mem_divNat
            (DInterval.mem_mulNat 35 (DInterval.mem_mul (ptCA_mem ZS) hg2_mem))
            (by decide : 1 ≤ 24)))))
    (DInterval.mem_mul
      (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 17280⟩) (by decide))
      (DInterval.mem_pow (ptCA_mem gS) 3))).2
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hl0_di
  set l0Hi := (DInterval.add
    (DInterval.add (DInterval.mul fNI (ptCA juS))
      (DInterval.mul (DInterval.divNat (DInterval.mul fNI iUI) (Nat.sub N 1))
        (DInterval.add
          (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul aStarI (DInterval.pow (ptCA gS) 3))) 48)
          (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul (ptCA ZS) g2I)) 24))))
    (DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptCA gS) 3))).hi
  have hl0_bound : pairedLowL0 F_val juS.toReal (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤
      l0Hi.toReal := by
    refine le_trans ?_ hl0_di
    unfold pairedLowL0
    exact le_of_eq (by ring)
  set e6I := DInterval.add
    (DInterval.add (DInterval.divNat (ptCA m6S) 720) (DInterval.divNat g2I 72))
    (DInterval.divNat (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩)
      (DInterval.divNat g2I 144)) 3) 5)
  have he6_mem : e6I.mem (pairedLowE m6S.toReal gS.toReal) := by
    unfold pairedLowE
    have hmE := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_divNat (ptCA_mem m6S) (by decide : 1 ≤ 720))
        (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 72)))
      (DInterval.mem_divNat
        (DInterval.mem_pow (DInterval.mem_add mem_half_uratG
          (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 144))) 3)
        (by decide : 1 ≤ 5))
    push_cast at hmE; exact hmE
  set b6I := DInterval.add aStarI (DInterval.add (DInterval.divNat (ptCA ZS) 2) (DInterval.divNat e6I 4))
  have hb6_mem : b6I.mem (pairedLowB A_val ZS.toReal m6S.toReal gS.toReal) := by
    unfold pairedLowB
    have hmB := DInterval.mem_add haS_mem'
      (DInterval.mem_add (DInterval.mem_divNat (ptCA_mem ZS) (by decide : 1 ≤ 2))
        (DInterval.mem_divNat he6_mem (by decide : 1 ≤ 4)))
    push_cast at hmB; rwa [← add_assoc] at hmB
  set l2Hi := (DInterval.add
    (DInterval.divPos e6I (DInterval.mulNat 2 (DInterval.sq (ptCA a0I.lo))))
    (DInterval.divPos (DInterval.sq b6I) (DInterval.mulNat 2 (DInterval.pow (ptCA b0I.lo) 3)))).hi
  have hl2_di := (DInterval.mem_add
    (DInterval.mem_divPos hdenA_pg he6_mem (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptCA_mem a0I.lo))))
    (DInterval.mem_divPos hdenB_pg (DInterval.mem_sq hb6_mem)
      (DInterval.mem_mulNat 2 (DInterval.mem_pow (ptCA_mem b0I.lo) 3)))).2
  push_cast at hl2_di
  have hl2_bound : pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal ≤
      l2Hi.toReal := hl2_di
  have h212_mem : (DInterval.ofURat ⟨212, 333⟩).mem (212 / 333 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨212, 333⟩) (by decide)
  have hsqN_lo_pg : (ptCA sqrtNI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hsqN_lo_pos
  have hkf_di := (DInterval.mem_mul h212_mem
    (DInterval.mem_add (ptCA_mem (SInt.add l0Hi hcHi))
      (DInterval.mem_divPos hsqN_lo_pg (ptCA_mem l2Hi) (ptCA_mem sqrtNI.lo)))).2
  rw [SInt.toReal_add] at hkf_di
  have hlh_di := (DInterval.mem_add
    (DInterval.mem_mul (DInterval.mem_mul hfNI_mem hiU_mem)
      (DInterval.mem_add haS_mem'
        (DInterval.mem_divNat (d := 2 * (N - 1))
          (DInterval.mem_mulNat 5 (DInterval.mem_mul (ptCA_mem ZS) (ptCA_mem gS)))
          (by omega))))
    (DInterval.mem_mul
      (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 4800⟩) (by decide))
      hg2_mem)).2
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hlh_di
  set lhHi := (DInterval.add
    (DInterval.mul (DInterval.mul fNI iUI)
      (DInterval.add aStarI
        (DInterval.divNat (DInterval.mulNat 5 (DInterval.mul (ptCA ZS) (ptCA gS)))
          (Nat.mul 2 (Nat.sub N 1)))))
    (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
  have hlh_bound : pairedLowLH F_val (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤ lhHi.toReal := by
    refine le_trans ?_ hlh_di
    unfold pairedLowLH
    exact le_of_eq (by ring)
  have hsf_di := (DInterval.mem_mul h212_mem (ptCA_mem lhHi)).2
  have hl2_div : pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal /
      Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
    (div_le_div_of_nonneg_left hL2_nn hsqN_lo_pos hsqN_mem.1).trans
      (div_le_div_of_nonneg_right hl2_bound hsqN_lo_pos.le)
  have hkf_bound : (212 / 333 : ℝ) *
      (pairedLowL0 F_val juS.toReal (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) +
        hcHi.toReal +
        pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal /
          Real.sqrt (N : ℝ)) ≤ kfHi.toReal :=
    ((mul_le_mul_of_nonneg_left (by linarith only [hl0_bound, hl2_div])
      (by norm_num)).trans hkf_di).trans_eq (congrArg SInt.toReal hkf_eq)
  have hsf_bound : (212 / 333 : ℝ) *
      pairedLowLH F_val (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤ sfHi.toReal :=
    ((mul_le_mul_of_nonneg_left hlh_bound (by norm_num)).trans hsf_di).trans_eq
      (congrArg SInt.toReal hsf_eq)
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_nonneg (by norm_num) (by positivity)).trans hkf_bound
  · exact (mul_nonneg (by norm_num) hLH_nn).trans hsf_bound
  · have hmulH := mul_le_mul_of_nonneg_right hsf_bound (abs_nonneg H)
    linarith only [hrem'', hkf_bound, hmulH]

private theorem evalBoxAllCorners1011_sound
    {P : ProbabilityMeasure ℝ} {N n : Nat} {H : ℝ}
    {KI : DInterval} {c0Lo ccapS phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS pv pb : SInt}
    (hN5 : 5 ≤ N) (hNn : N ≤ n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc0_pos : 0 < c0Lo.toReal) (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_le_ccap : optimalConstant n ≤ ccapS.toReal)
    (hK_lo_nn : 0 ≤ KI.lo.toReal)
    (hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hrl_pos : 0 < rlS.toReal) (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hphlo_nn : 0 ≤ phloS.toReal)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLoS.toReal kHiS.toReal)
    (hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal)
    (hAS_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ AS.toReal)
    (hgl_term : glTermS.toReal ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hsf_nn : 0 ≤ sfS.toReal)
    (hf_pair : |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H|)
    (hevA : evalBoxAllCorners1011 N KI
      (DInterval.add (ptFA (DInterval.ofURat ⟨40974, 100000⟩).hi) (DInterval.divNat (ptFA KI.lo) N))
      (DInterval.ofURat ⟨40974, 100000⟩).hi c0Lo ccapS phloS rlS glTermS qExtraS
      kLoS kHiS uloS uhiS AS kfS sfS = some (pv, pb)) :
    conservationRemainder P n H (optimalConstant n) ≤ pv.toReal ∧
    ∃ α_ch β_ch : ℝ,
      α_ch + β_ch * optimalConstant n ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
      conservationRemainder P n H (optimalConstant n) -
        qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ pb.toReal := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
  set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
  set splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
  let evalOneCorner := evalBoxOneCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS
  have hone_props : ∀ {cI : DInterval} {c_pt : ℝ} {vc bc : SInt},
      0 ≤ c_pt → cI.mem c_pt →
      evalOneCorner cI = some (vc, bc) →
      let linTot := SInt.add (linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS) sfS
      (∀ kk ∈ ({kLoS.toReal, kHiS.toReal} : Set ℝ),
        ∀ ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({uloS.toReal, uhiS.toReal} : Set ℝ),
          |c_pt * kk + ph * uv| + sfS.toReal ≤ linTot.toReal) ∧
      0 < c_pt * rlS.toReal + glTermS.toReal ∧
      0 < c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal ∧
      kfS.toReal + c_pt * AS.toReal +
        linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal)) ≤ vc.toReal ∧
      (∀ ch_pt : ℝ,
        KI.lo.toReal * rlS.toReal ≤ ch_pt ∧
        (N : ℝ) * (cI.lo.toReal - c40974Hi.toReal) * rlS.toReal ≤ ch_pt →
        kfS.toReal + c_pt * AS.toReal +
          linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal)) -
            ch_pt ≤ bc.toReal) := by
    intro cI c_pt vc bc hc_nn hc_m he1
    dsimp only [evalOneCorner, evalBoxOneCorner1011] at he1
    obtain ⟨hq_ok, he1⟩ := cond_none_eq_some he1
    rw [Bool.and_eq_true] at hq_ok
    injection he1 with hp_eq
    rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    set linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
    set linTot := SInt.add linHi sfS
    set qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
    set qbLo := SInt.add qLo qExtraS
    have hqLo_pos := sint_blt_zero hq_ok.1
    have hqbLo_pos := sint_blt_zero hq_ok.2
    have hqLo_le : qLo.toReal ≤ c_pt * rlS.toReal + glTermS.toReal := by
      have hm := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem rlS))
        (ptFA_mem glTermS)).1
      have hm1 := mul_le_mul_of_nonneg_right hc_m.1 hrl_pos.le
      linarith only [hm, hm1]
    have hqbLo_le : qbLo.toReal ≤ c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal := by
      dsimp [qbLo]; rw [SInt.toReal_add]; linarith only [hqLo_le]
    have hcA_ge : c_pt * AS.toReal ≤
        (SInt.max (DInterval.mul (ptFA cI.lo) (ptFA AS)).hi
          (DInterval.mul (ptFA cI.hi) (ptFA AS)).hi).toReal := by
      rw [SInt.toReal_max]
      have h1 := (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem AS)).2
      have h2 := (DInterval.mem_mul (ptFA_mem cI.hi) (ptFA_mem AS)).2
      by_cases hAS0 : 0 ≤ AS.toReal
      · exact (mul_le_mul_of_nonneg_right hc_m.2 hAS0).trans (h2.trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_right hc_m.1 (not_le.mp hAS0).le).trans
          (h1.trans (le_max_left _ _))
    have h4q_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqLo_pos
    have h4qb_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqbLo_pos
    have h4q_mem : (DInterval.mulNat 4 (ptFA qLo)).mem (4 * qLo.toReal) := by
      have h := DInterval.mem_mulNat 4 (ptFA_mem qLo)
      rw [Nat.cast_ofNat] at h; exact h
    have h4qb_mem : (DInterval.mulNat 4 (ptFA qbLo)).mem (4 * qbLo.toReal) := by
      have h := DInterval.mem_mulNat 4 (ptFA_mem qbLo)
      rw [Nat.cast_ofNat] at h; exact h
    have hdiv_q := (DInterval.mem_divPos h4q_pg (DInterval.mem_sq (ptFA_mem linTot)) h4q_mem).2
    have hdiv_qb := (DInterval.mem_divPos h4qb_pg (DInterval.mem_sq (ptFA_mem linTot)) h4qb_mem).2
    have hq_mono : linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal)) ≤
        (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qLo))).hi.toReal :=
      (div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (by norm_num : (0 : ℝ) < 4) hqLo_pos)
        (by linarith only [hqLo_le])).trans hdiv_q
    have hqb_mono : linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal)) ≤
        (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qbLo))).hi.toReal :=
      (div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (by norm_num : (0 : ℝ) < 4) hqbLo_pos)
        (by linarith only [hqbLo_le])).trans hdiv_qb
    refine ⟨?_, hqLo_pos.trans_le hqLo_le, hqbLo_pos.trans_le hqbLo_le, ?_, ?_⟩
    · intro kk hkk ph hph uv huv
      dsimp [linTot]; rw [SInt.toReal_add]
      linarith only [linCornerMaxSInt_sound hc_nn hc_m hphlo_nn kk hkk ph hph uv huv]
    · simp -zetaDelta only [SInt.toReal_add]
      linarith only [hcA_ge, hq_mono]
    · intro ch_pt ⟨hchK, hchN⟩
      set chLo := SInt.max KI.lo
        (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
      have hchLo_le : chLo.toReal * rlS.toReal ≤ ch_pt := by
        dsimp [chLo]; rw [SInt.toReal_max]
        have hsubN := (DInterval.mem_mulNat N
          (DInterval.mem_sub (ptFA_mem cI.lo) (ptFA_mem c40974Hi))).1
        have hmN := (mul_le_mul_of_nonneg_right hsubN hrl_pos.le).trans hchN
        by_cases hcmp : KI.lo.toReal ≤
            (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo.toReal
        · rwa [max_eq_right hcmp]
        · rwa [max_eq_left (not_le.mp hcmp).le]
      have hchTerm_le : (DInterval.mul (ptFA chLo) (ptFA rlS)).lo.toReal ≤ ch_pt :=
        (DInterval.mem_mul (ptFA_mem chLo) (ptFA_mem rlS)).1.trans hchLo_le
      simp -zetaDelta only [SInt.toReal_sub, SInt.toReal_add]
      linarith only [hcA_ge, hqb_mono, hchTerm_le]
  change evalBoxAllCorners1011 N KI splitI c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS
    kLoS kHiS uloS uhiS AS kfS sfS = some (pv, pb) at hevA
  unfold evalBoxAllCorners1011 at hevA
  obtain ⟨⟨v0, b0⟩, he0, hevA⟩ := Option.bind_eq_some_iff.mp hevA
  obtain ⟨⟨v1, b1⟩, he1, hevA⟩ := Option.bind_eq_some_iff.mp hevA
  dsimp only at hevA
  have hp0 := hone_props hc0_pos.le (ptFA_mem c0Lo) he0
  have hp1 := hone_props (hc0_pos.le.trans (hc_lo.trans hc_le_ccap)) (ptFA_mem ccapS) he1
  rw [show (ptFA c0Lo).lo = c0Lo from rfl] at hp0
  rw [show (ptFA ccapS).lo = ccapS from rfl] at hp1
  have hraw_both := (conservationRemainder_and_abs_H_two_corner_bounds (q_extra := 0)
    hc0_pos.le ⟨hc_lo, hc_le_ccap⟩ hphlo_nn hφ_mem hk1_mem hu_mem
    hsf_nn hf_pair hAS_bound hρ_lo hgl_term hp0.1 hp1.1).1
  set c_split := c40974Hi.toReal + KI.lo.toReal / (N : ℝ)
  have hsplit_mem : splitI.mem c_split :=
    DInterval.mem_add (ptFA_mem c40974Hi)
      (DInterval.mem_divNat (ptFA_mem KI.lo) (by omega : 1 ≤ N))
  have hc40974_gt_ce : esseenConstant < c40974Hi.toReal :=
    certConstCE_upper.trans_le mem_40974_uratG.2
  have hcsplit_pos : 0 ≤ c_split := by
    dsimp [c_split]
    have : 0 < c40974Hi.toReal := esseenConstant_pos.trans hc40974_gt_ce
    positivity
  have haff_K_valid : KI.lo.toReal * rlS.toReal + 0 * optimalConstant n ≤
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    rw [zero_mul, add_zero]
    exact mul_le_mul hK_lo_exc hρ_lo hrl_pos.le
      (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
  have haff_N_valid : c_split ≤ optimalConstant n →
      (-((N : ℝ) * c40974Hi.toReal * rlS.toReal)) +
        ((N : ℝ) * rlS.toReal) * optimalConstant n ≤
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    intro hcs_le_C
    have hC_ge : c40974Hi.toReal ≤ optimalConstant n := by
      dsimp [c_split] at hcs_le_C
      have hKdiv0 : 0 ≤ KI.lo.toReal / (N : ℝ) := by positivity
      linarith only [hcs_le_C, hKdiv0]
    have h1 : (N : ℝ) * (optimalConstant n - c40974Hi.toReal) ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) :=
      (mul_le_mul_of_nonneg_right hNn_real (sub_nonneg.mpr hC_ge)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hc40974_gt_ce]) hnR_pos.le)
    have h2 := mul_le_mul h1 hρ_lo hrl_pos.le
      (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
    linarith only [h2]
  have hsplit_id : (N : ℝ) * (c_split - c40974Hi.toReal) = KI.lo.toReal := by
    dsimp [c_split]; field_simp [hNR_pos.ne']; ring
  have hKrl_nn : 0 ≤ KI.lo.toReal * rlS.toReal := mul_nonneg hK_lo_nn hrl_pos.le
  have hN_mul_le : ∀ {x y : ℝ}, x ≤ y →
      (N : ℝ) * (x - c40974Hi.toReal) * rlS.toReal ≤ (N : ℝ) * (y - c40974Hi.toReal) * rlS.toReal :=
    fun hxy => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hNR_pos.le) hrl_pos.le
  by_cases hsp_in : (SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS) = true
  · simp -zetaDelta only [hsp_in, ↓reduceIte] at hevA
    obtain ⟨⟨vs, bs⟩, hes, hevA⟩ := Option.bind_eq_some_iff.mp hevA
    injection hevA with hpvpb
    rcases Prod.mk.inj hpvpb with ⟨rfl, rfl⟩
    have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤
        (SInt.max (SInt.max v0 v1) vs).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]
      exact (hraw_both (max v0.toReal v1.toReal) hp0.2.1 hp1.2.1
        (hp0.2.2.2.1.trans (le_max_left _ _))
        (hp1.2.2.2.1.trans (le_max_right _ _))).trans (le_max_left _ _)
    refine ⟨hraw_pv, ?_⟩
    have hps := hone_props hcsplit_pos hsplit_mem hes
    rcases le_total (optimalConstant n) c_split with hC_le_sp | hsp_le_C
    · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
      rw [SInt.toReal_max, SInt.toReal_max]
      rcases le_or_gt ccapS.toReal c_split with hccap_sp | hsp_ccap
      · have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
        have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
        have hb1_ok := hp1.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
        exact (conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
          (hb0_ok.trans (le_max_left _ _))
          (hb1_ok.trans (le_max_right _ _))).trans (le_max_left _ _)
      · have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
        have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
        have hbs_ok := hps.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c_split)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hsplit_mem.1⟩
        exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hC_le_sp⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hps.1 hp0.2.2.1 hps.2.2.1
          (hb0_ok.trans ((le_max_left _ _).trans (le_max_left _ _)))
          (hbs_ok.trans (le_max_right _ _))
    · refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
        (N : ℝ) * rlS.toReal, haff_N_valid hsp_le_C, ?_⟩
      rw [SInt.toReal_max, SInt.toReal_max]
      rcases le_or_gt c_split c0Lo.toReal with hsp_c0 | hc0_sp
      · have hccap_sp : c_split ≤ ccapS.toReal := hsp_le_C.trans hc_le_ccap
        have hb0_ok := hp0.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
            show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
           by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
        have hb1_ok := hp1.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hccap_sp,
            show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
           by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
        exact (conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
          (hb0_ok.trans (le_max_left _ _))
          (hb1_ok.trans (le_max_right _ _))).trans (le_max_left _ _)
      · have hccap_sp : c_split ≤ ccapS.toReal := hsp_le_C.trans hc_le_ccap
        have hbs_ok := hps.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split)
          ⟨by rw [← hsplit_id]; linarith only [show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring],
           by linarith only [hN_mul_le hsplit_mem.1,
            show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring]⟩
        have hb1_ok := hp1.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hccap_sp,
            show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
           by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
        exact conservation_budget_two_corner_bound hcsplit_pos ⟨hsp_le_C, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hps.1 hp1.1 hps.2.2.1 hp1.2.2.1
          (hbs_ok.trans (le_max_right _ _))
          (hb1_ok.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · simp -zetaDelta only [hsp_in, Bool.false_eq_true, ↓reduceIte] at hevA
    injection hevA with hpvpb
    rcases Prod.mk.inj hpvpb with ⟨rfl, rfl⟩
    have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤
        (SInt.max v0 v1).toReal := by
      rw [SInt.toReal_max]
      exact hraw_both (max v0.toReal v1.toReal) hp0.2.1 hp1.2.1
        (hp0.2.2.2.1.trans (le_max_left _ _))
        (hp1.2.2.2.1.trans (le_max_right _ _))
    refine ⟨hraw_pv, ?_⟩
    have hout_sp : c_split ≤ c0Lo.toReal ∨ ccapS.toReal ≤ c_split := by
      by_contra hboth
      push Not at hboth
      have hb1 : SInt.blt c0Lo splitI.hi = true :=
        (SInt.blt_iff_toReal_lt _ _).mpr (hboth.1.trans_le hsplit_mem.2)
      have hb2 : SInt.blt splitI.lo ccapS = true :=
        (SInt.blt_iff_toReal_lt _ _).mpr (hsplit_mem.1.trans_lt hboth.2)
      simp [hb1, hb2] at hsp_in
    rw [SInt.toReal_max]
    rcases hout_sp with hsp_c0 | hccap_sp
    · have hsp_C : c_split ≤ optimalConstant n := hsp_c0.trans hc_lo
      have hsp_ccap : c_split ≤ ccapS.toReal := hsp_C.trans hc_le_ccap
      refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
        (N : ℝ) * rlS.toReal, haff_N_valid hsp_C, ?_⟩
      have hb0_ok := hp0.2.2.2.2
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
        ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
          show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
         by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
      have hb1_ok := hp1.2.2.2.2
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
        ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_ccap,
          show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
         by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
      exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
        hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
        hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
        (hb0_ok.trans (le_max_left _ _))
        (hb1_ok.trans (le_max_right _ _))
    · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
      have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans (hc_le_ccap.trans hccap_sp)
      have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
        ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
      have hb1_ok := hp1.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
        ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
      exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
        hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
        hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
        (hb0_ok.trans (le_max_left _ _))
        (hb1_ok.trans (le_max_right _ _))

/-- Real invariant carried by `Box4ActivePre` from `evalBox4PreFourierDI` to `evalBox4PostFourierDI`. -/
private structure Box4ActivePreSound (P : ProbabilityMeasure ℝ) (rNegTrue rPosTrue : ℝ)
    (c0Lo : SInt) (pre : Box4ActivePre) : Prop where
  hc0_pos : 0 < c0Lo.toReal
  hrl_pos : 0 < pre.rlS.toReal
  hml_pos : 0 < pre.mlS.toReal
  hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc pre.plS.toReal pre.puS.toReal
  hρ : thirdAbsoluteMoment P ∈ Icc pre.rlS.toReal pre.ruS.toReal
  hβ : signedSecondMoment P ∈ Icc pre.blS.toReal pre.buS.toReal
  hγ : thirdSignedMoment P ∈ Icc pre.glS.toReal pre.guS.toReal
  hm : halfAbsMean P ∈ Icc pre.mlS.toReal pre.muS.toReal
  hb0_hi : posThirdMoment P ≤ pre.bsu0S.toReal
  hb1_hi : negThirdMoment P ≤ pre.bsu1S.toReal
  hM4_Mc : fourthMoment P ≤ pre.McS.toReal
  hM5_etac : fifthAbsoluteMoment P ≤ pre.etacS.toReal
  hgapOpt : GapEpOptSound P pre.gapEpOpt
  hk1_mem : k1Moment P ∈ Icc pre.ko.kLoS.toReal pre.ko.kHiS.toReal
  hu_mem : supportGapOmega P ∈ Icc pre.ko.uloS.toReal pre.ko.uhiS.toReal
  hko_d0 : 0 ≤ pre.ko.distS.toReal
  hko_d : pre.ko.distS.toReal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|
  hko_lv : pre.ko.lossValI.mem (pre.ko.distS.toReal ^ 2 / 4)
  hko_bj : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ pre.ko.bjS.toReal
  hko_ch : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ pre.ko.chargeUnlicS.toReal
  hko_dl0 : 0 ≤ pre.ko.dlowerBaseS.toReal
  hko_dl : pre.ko.dlowerBaseS.toReal ≤ supportGapDefect P

private theorem step_letFun_matchBoxPre {α : Type*} {v : α} {f : α → Box4PreResult}
    {kEmpty : Prop} {kActive : Box4ActivePre → Prop}
    (h : match f v with | .fail => True | .empty => kEmpty | .active pre => kActive pre) :
    match (have x := v; f x) with | .fail => True | .empty => kEmpty | .active pre => kActive pre := h

private theorem step_if_false_matchBoxPre {c : Bool} {e : Box4PreResult}
    {kEmpty : Prop} {kActive : Box4ActivePre → Prop}
    (hc : c = false)
    (he : match e with | .fail => True | .empty => kEmpty | .active pre => kActive pre) :
    match (if c = true then .empty else e) with
      | .fail => True | .empty => kEmpty | .active pre => kActive pre := by
  rw [hc]; exact he

private theorem step_noEmpty_matchBoxPre {r : Option GenGapEpResult}
    {e : Box4PreResult}
    {kEmpty : Prop} {kActive : Box4ActivePre → Prop}
    (hnot : r ≠ some GenGapEpResult.empty)
    (he : match e with | .fail => True | .empty => kEmpty | .active pre => kActive pre) :
    match (match r with
           | some GenGapEpResult.empty => Box4PreResult.empty
           | _ => e) with
      | .fail => True | .empty => kEmpty | .active pre => kActive pre := by
  rcases r with _ | (_ | ep)
  · exact he
  · exact False.elim (hnot rfl)
  · exact he

set_option maxHeartbeats 1600000 in
/-- Soundness of `evalBox4PreFourierDI`: certifies emptiness on `.empty` and `Box4ActivePreSound`
on `.active pre` at floor `5 ≤ N ≤ n`. -/
private theorem evalBox4PreFourierDI_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo : SInt}
    {dInOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n)
    {rNegTrue rPosTrue : ℝ}
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hd_in : DInSound N n P dInOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4PreFourierDI N KI RnegI RposI RmaxI c0Lo dInOpt box with
    | .fail => True
    | .empty => False
    | .active pre => Box4ActivePreSound P rNegTrue rPosTrue c0Lo pre := by
  unfold evalBox4PreFourierDI
  by_cases hg0 : (Nat.ble 5 N && box.valid && RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
      KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RmaxI.lo) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨hN5_b, hbv⟩, hRn_pg⟩, hRp_pg⟩, _⟩, _⟩, hc0_pos_b⟩, _⟩
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hrNeg_pos : 0 < rNegTrue := ((DInterval.posGuard_iff RnegI).mp hRn_pg).trans_le hRneg_mem.1
    have hrPos_pos : 0 < rPosTrue := ((DInterval.posGuard_iff RposI).mp hRp_pg).trans_le hRpos_mem.1
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
      ae_abs_le_max_of_ae_mem_Icc hsupp
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    have hc0_pos : 0 < c0Lo.toReal := sint_blt_zero hc0_pos_b
    have hbv_u := hbv; unfold Box4.valid at hbv_u
    simp only [Bool.and_eq_true] at hbv_u
    rcases hbv_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
      _⟩, _⟩, _⟩, _⟩
    rcases hmem with ⟨hρ0, hβ0, hγ0, hm0_raw⟩
    set oneI := DInterval.ofNat 1
    set halfI := DInterval.ofURat ⟨1, 2⟩
    set rlS := (DInterval.ofURat box.rl).lo
    set ruS := (DInterval.ofURat box.ru).hi
    set blS := (DInterval.ofSRat box.bl).lo
    set buS := (DInterval.ofSRat box.bu).hi
    set glS := (DInterval.ofSRat box.gl).lo
    set guS := (DInterval.ofSRat box.gu).hi
    set ml0S := (DInterval.ofURat box.ml).lo
    set muS := (DInterval.ofURat box.mu).hi
    have hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal :=
      ⟨(DInterval.mem_ofURat hrl_v).1.trans hρ0.1, hρ0.2.trans (DInterval.mem_ofURat hru_v).2⟩
    have hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal :=
      ⟨(DInterval.mem_ofSRat hbl_v).1.trans hβ0.1, hβ0.2.trans (DInterval.mem_ofSRat hbu_v).2⟩
    have hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal :=
      ⟨(DInterval.mem_ofSRat hgl_v).1.trans hγ0.1, hγ0.2.trans (DInterval.mem_ofSRat hgu_v).2⟩
    have hm0 : halfAbsMean P ∈ Icc ml0S.toReal muS.toReal :=
      ⟨(DInterval.mem_ofURat hml_v).1.trans hm0_raw.1, hm0_raw.2.trans (DInterval.mem_ofURat hmu_v).2⟩
    by_cases hg1 : (SInt.ble oneI.lo rlS && SInt.ble rlS ruS && SInt.ble blS buS &&
        SInt.ble glS guS && SInt.blt SInt.zero ml0S && SInt.ble ml0S muS) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨⟨⟨⟨hrl1_b, _⟩, _⟩, _⟩, hml0_pos_b⟩, _⟩
      have hrl_ge1 : 1 ≤ rlS.toReal := by
        have hble := (SInt.ble_iff_toReal_le _ _).mp hrl1_b
        rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at hble
      have hrl_pos : 0 < rlS.toReal := by linarith
      set asl0S := (DInterval.divNat (DInterval.add oneI (ptFA blS)) 2).lo
      set asu0S := (DInterval.divNat (DInterval.add oneI (ptFA buS)) 2).hi
      set asl1S := (DInterval.divNat (DInterval.sub oneI (ptFA buS)) 2).lo
      set asu1S := (DInterval.divNat (DInterval.sub oneI (ptFA blS)) 2).hi
      set bsl0S := (DInterval.divNat (DInterval.add (ptFA rlS) (ptFA glS)) 2).lo
      set bsu0S := (DInterval.divNat (DInterval.add (ptFA ruS) (ptFA guS)) 2).hi
      set bsl1S := (DInterval.divNat (DInterval.sub (ptFA rlS) (ptFA guS)) 2).lo
      set bsu1S := (DInterval.divNat (DInterval.sub (ptFA ruS) (ptFA glS)) 2).hi
      set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
      have ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal := by
        rw [posSecondMoment_eq hP]
        have hl := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptFA_mem blS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptFA_mem buS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal := by
        rw [negSecondMoment_eq hP]
        have hl := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptFA_mem buS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptFA_mem blS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
      have hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal := by
        have heq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
          linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
        rw [heq]
        have hl := (DInterval.mem_divNat (DInterval.mem_add (ptFA_mem rlS) (ptFA_mem glS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_add (ptFA_mem ruS) (ptFA_mem guS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hρ.1, hγ.1], by linarith [hρ.2, hγ.2]⟩
      have hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal := by
        have heq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
          linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
        rw [heq]
        have hl := (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem rlS) (ptFA_mem guS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem ruS) (ptFA_mem glS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hρ.1, hγ.2], by linarith [hρ.2, hγ.1]⟩
      have hbmin_nn : 0 ≤ bminS.toReal := by
        dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      have hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 := by
        have hle_abs : bminS.toReal ≤ |signedSecondMoment P| := by
          dsimp [bminS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
          exact max_le (abs_nonneg _) (max_le (hβ.1.trans (le_abs_self _))
            ((neg_le_neg hβ.2).trans (neg_le_abs _)))
        have h1 := pow_le_pow_left₀ hbmin_nn hle_abs 2; rwa [sq_abs] at h1
      by_cases hbsu_emp : (SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero) = true
      · simp only [hbsu_emp, ↓reduceIte]
        simp only [Bool.or_eq_true] at hbsu_emp
        rcases hbsu_emp with (hc | hc) | hc
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hb0.2, hP.pos_and_neg_thirdMoment_pos.1]
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hb1.2, hP.pos_and_neg_thirdMoment_pos.2]
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hρ.2, hP.thirdAbsoluteMoment_pos]
      · simp only [hbsu_emp, Bool.false_eq_true, ↓reduceIte]
        have hbsu0_pos : 0 < bsu0S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.1 hb0.2
        have hbsu1_pos : 0 < bsu1S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.2 hb1.2
        have hru_pos : 0 < ruS.toReal := lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hρ.2
        set mlRho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptFA bminS)))
          (DInterval.mulNat 2 (ptFA ruS))).lo
        set mlA0 := if SInt.ble SInt.zero asl0S then
          (DInterval.divPos (DInterval.sq (ptFA asl0S)) (ptFA bsu0S)).lo else SInt.zero
        set mlA1 := if SInt.ble SInt.zero asl1S then
          (DInterval.divPos (DInterval.sq (ptFA asl1S)) (ptFA bsu1S)).lo else SInt.zero
        set mlS := SInt.max (SInt.max ml0S mlRho) (SInt.max mlA0 mlA1)
        have hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal :=
          ⟨gen_box_tightened_ml_sound hP hru_pos hρ.2 hbmin_sq hm0.1 ha0.1 ha1.1
            hbsu0_pos hb0.2 hbsu1_pos hb1.2, hm0.2⟩
        have hml_pos : 0 < mlS.toReal := by
          dsimp [mlS]; rw [SInt.toReal_max, SInt.toReal_max]
          exact lt_of_lt_of_le (sint_blt_zero hml0_pos_b) ((le_max_left _ _).trans (le_max_left _ _))
        by_cases hmu_lt : SInt.blt muS mlS = true
        · simp only [hmu_lt, ↓reduceIte]
          linarith only [(SInt.blt_iff_toReal_lt _ _).mp hmu_lt, hm.1, hm.2]
        · simp only [hmu_lt, Bool.false_eq_true, ↓reduceIte]
          set m2Lo := (DInterval.sq (ptFA mlS)).lo
          set e1 := SInt.blt (DInterval.mul (ptFA oneI.hi) (ptFA asu0S)).hi m2Lo ||
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA SInt.zero)) (ptFA asu1S)).hi m2Lo ||
            SInt.blt (DInterval.divNat (DInterval.sub oneI (DInterval.sq (ptFA bminS))) 4).hi m2Lo
          set e2Pos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu0S)).hi (DInterval.sq (ptFA asl0S)).lo
          set e2Neg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu1S)).hi (DInterval.sq (ptFA asl1S)).lo
          set e2Cs := SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptFA muS) (ptFA ruS))).hi
            (DInterval.add oneI (DInterval.sq (ptFA bminS))).lo
          set e2CubPos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA oneI.hi) (DInterval.sq (ptFA bsu0S))).hi
              (DInterval.pow (ptFA asl0S) 3).lo
          set e2CubNeg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA SInt.zero)) (DInterval.sq (ptFA bsu1S))).hi
              (DInterval.pow (ptFA asl1S) 3).lo
          by_cases he12 : (e1 || e2Pos || e2Neg || e2Cs || e2CubPos || e2CubNeg) = true
          · simp only [he12, ↓reduceIte]
            have hp_le1 : (P : Measure ℝ).real (Ioi 0) ≤ oneI.hi.toReal :=
              measureReal_le_one.trans mem_one_natG.2
            have hm2_ge : m2Lo.toReal ≤ halfAbsMean P ^ 2 :=
              (DInterval.mem_sq (ptFA_mem mlS)).1.trans (pow_le_pow_left₀ hml_pos.le hm.1 2)
            simp only [e2Pos, e2Neg, e2Cs, e2CubPos, e2CubNeg, Bool.or_eq_true, Bool.and_eq_true] at he12
            rcases he12 with ((((he1_c | ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩) | hlt_b) |
                ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩
            · simp only [e1, Bool.or_eq_true] at he1_c
              rcases he1_c with (hcp | hcq) | hcb
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcp
                have hhi := (DInterval.mem_mul (ptFA_mem oneI.hi) (ptFA_mem asu0S)).2
                have hmul := mul_le_mul hp_le1 ha0.2 hP.pos_and_neg_secondMoment_pos.1.le
                  (by linarith [mem_one_natG.2])
                linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_pos_prob_mul_second, hmul]
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcq
                have hhi := (DInterval.mem_mul
                  (show (DInterval.sub oneI (ptFA SInt.zero)).mem (1 - SInt.zero.toReal) from
                    DInterval.mem_sub mem_one_natG (ptFA_mem SInt.zero)) (ptFA_mem asu1S)).2
                rw [SInt.toReal_zero, sub_zero] at hhi
                have hmul : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤ 1 * asu1S.toReal :=
                  mul_le_mul measureReal_le_one ha1.2 hP.pos_and_neg_secondMoment_pos.2.le zero_le_one
                linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_neg_prob_mul_second, hmul]
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcb
                have hhi := (DInterval.mem_divNat
                  (DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))) (by decide : 1 ≤ 4)).2
                push_cast at hhi
                linarith only [hlt, hm2_ge, hhi, hP.four_mul_halfAbsMean_sq_le.1, hbmin_sq]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_sq (ptFA_mem asl0S)).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 2)
              have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu0S)).2
              have hmul := mul_le_mul hm.2 hb0.2 hP.pos_and_neg_thirdMoment_pos.1.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, hP.posSecondMoment_sq_le, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_sq (ptFA_mem asl1S)).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 2)
              have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu1S)).2
              have hmul := mul_le_mul hm.2 hb1.2 hP.pos_and_neg_thirdMoment_pos.2.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, hP.negSecondMoment_sq_le, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))).1
              have hhi := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem ruS))).2
              push_cast at hhi
              have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
              have h1b : 1 + signedSecondMoment P ^ 2 ≤ 2 * (halfAbsMean P * thirdAbsoluteMoment P) := by
                have h1b' := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
                  hP.thirdAbsoluteMoment_pos)).mp hge
                linarith only [h1b']
              have hmul := mul_le_mul hm.2 hρ.2 hP.thirdAbsoluteMoment_pos.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, h1b, hbmin_sq, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have ha_pos := hP.pos_and_neg_secondMoment_pos.1
              have hbp_pos := hP.pos_and_neg_thirdMoment_pos.1
              have hm2 : halfAbsMean P ^ 2 ≤ oneI.hi.toReal * posSecondMoment P :=
                hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
                  (mul_le_mul_of_nonneg_right hp_le1 ha_pos.le)
              have ha4 : posSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * posThirdMoment P ^ 2 := by
                have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.posSecondMoment_sq_le 2
                linarith only [hp2, show (posSecondMoment P ^ 2) ^ 2 = posSecondMoment P ^ 4 by ring,
                  show (halfAbsMean P * posThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * posThirdMoment P ^ 2 by ring]
              have ha3 : posSecondMoment P ^ 3 ≤ oneI.hi.toReal * posThirdMoment P ^ 2 :=
                le_of_mul_le_mul_left (a := posSecondMoment P)
                  (by linarith only [ha4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (posThirdMoment P)),
                    show posSecondMoment P * posSecondMoment P ^ 3 = posSecondMoment P ^ 4 by ring,
                    show posSecondMoment P * (oneI.hi.toReal * posThirdMoment P ^ 2) =
                      (oneI.hi.toReal * posSecondMoment P) * posThirdMoment P ^ 2 by ring]) ha_pos
              have hlo := (DInterval.mem_pow (ptFA_mem asl0S) 3).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 3)
              have hhi := (DInterval.mem_mul (ptFA_mem oneI.hi) (DInterval.mem_sq (ptFA_mem bsu0S))).2
              have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbp_pos.le hb0.2 2)
                (by linarith [mem_one_natG.2] : 0 ≤ oneI.hi.toReal)
              linarith only [hlt, hlo, hhi, ha3, hrhs_le]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have han_pos := hP.pos_and_neg_secondMoment_pos.2
              have hbn_pos := hP.pos_and_neg_thirdMoment_pos.2
              have hm2 : halfAbsMean P ^ 2 ≤ 1 * negSecondMoment P :=
                hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
                  (mul_le_mul_of_nonneg_right measureReal_le_one han_pos.le)
              have han4 : negSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * negThirdMoment P ^ 2 := by
                have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.negSecondMoment_sq_le 2
                linarith only [hp2, show (negSecondMoment P ^ 2) ^ 2 = negSecondMoment P ^ 4 by ring,
                  show (halfAbsMean P * negThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * negThirdMoment P ^ 2 by ring]
              have han3 : negSecondMoment P ^ 3 ≤ 1 * negThirdMoment P ^ 2 :=
                le_of_mul_le_mul_left (a := negSecondMoment P)
                  (by linarith only [han4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (negThirdMoment P)),
                    show negSecondMoment P * negSecondMoment P ^ 3 = negSecondMoment P ^ 4 by ring,
                    show negSecondMoment P * (1 * negThirdMoment P ^ 2) =
                      (1 * negSecondMoment P) * negThirdMoment P ^ 2 by ring]) han_pos
              have hlo := (DInterval.mem_pow (ptFA_mem asl1S) 3).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 3)
              have hhi := (DInterval.mem_mul
                (show (DInterval.sub oneI (ptFA SInt.zero)).mem (1 : ℝ) by
                  simpa [SInt.toReal_zero] using DInterval.mem_sub mem_one_natG (ptFA_mem SInt.zero))
                (DInterval.mem_sq (ptFA_mem bsu1S))).2
              have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn_pos.le hb1.2 2) zero_le_one
              linarith only [hlt, hlo, hhi, han3, hrhs_le]
          · simp only [he12, Bool.false_eq_true, ↓reduceIte]
            set DU0I := DInterval.sub (DInterval.mul RposI (ptFA asu0S)) (ptFA bsl0S)
            set DU1I := DInterval.sub (DInterval.mul RnegI (ptFA asu1S)) (ptFA bsl1S)
            set denm0I := DInterval.sub (DInterval.mul RposI (ptFA muS)) (ptFA asl0S)
            set denm1I := DInterval.sub (DInterval.mul RnegI (ptFA muS)) (ptFA asl1S)
            have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
              filter_upwards [hsupp] with x hx _; exact hx.2
            have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
              filter_upwards [hsupp] with x hx _; linarith only [hx.1]
            have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
            have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
            by_cases he3 : (SInt.blt DU0I.hi SInt.zero || SInt.blt DU1I.hi SInt.zero ||
                SInt.blt denm0I.hi SInt.zero || SInt.blt denm1I.hi SInt.zero) = true
            · simp only [he3, ↓reduceIte]
              simp only [Bool.or_eq_true] at he3
              rcases he3 with ((hc | hc) | hc) | hc
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2, hhk0.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2, hhk1.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem muS)) (ptFA_mem asl0S)).2, hhk0.2.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem muS)) (ptFA_mem asl1S)).2, hhk1.2.2.1]
            · simp only [he3, Bool.false_eq_true, ↓reduceIte]
              by_cases hhk_pos : (SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                  SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                  SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) = true
              · simp only [hhk_pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true] at hhk_pos
                rcases hhk_pos with ⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hdm0_b⟩, hdm1_b⟩
                set denHk0 := DInterval.mul RposI (ptFA DU0I.hi)
                set denHk1 := DInterval.mul RnegI (ptFA DU1I.hi)
                by_cases hdenHk_ok : (denHk0.posGuard && denHk1.posGuard) = true
                · simp only [hdenHk_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [Bool.and_eq_true] at hdenHk_ok
                  set plCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu0S)).lo
                  set numHk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA mlS)) (ptFA asu0S)).lo
                  set plHk := (DInterval.add (DInterval.divPos (ptFA mlS) RposI)
                    (DInterval.divPos (DInterval.sq (ptFA numHk0)) denHk0)).lo
                  set plS := SInt.max SInt.zero (SInt.max plCs plHk)
                  set qlCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu1S)).lo
                  set numHk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA mlS)) (ptFA asu1S)).lo
                  set qlHk := (DInterval.add (DInterval.divPos (ptFA mlS) RnegI)
                    (DInterval.divPos (DInterval.sq (ptFA numHk1)) denHk1)).lo
                  set puS := SInt.min oneI.hi (DInterval.sub oneI (ptFA (SInt.max qlCs qlHk))).hi
                  have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
                    have hasu0_pos := sint_blt_zero hasu0_b
                    have hasu1_pos := sint_blt_zero hasu1_b
                    have hDU0_pos := sint_blt_zero hDU0_b
                    have hDU1_pos := sint_blt_zero hDU1_b
                    have hasu0_pg : (ptFA asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
                    have hasu1_pg : (ptFA asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
                    have hpl_cs : plCs.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                      have hm_div := (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                      refine hm_div.trans ((div_le_iff₀ hasu0_pos).mpr ?_)
                      have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                      have h2 := hP.halfAbsMean_sq_le_pos_prob_mul_second
                      have h3 := mul_le_mul_of_nonneg_left ha0.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Ioi 0))
                      linarith only [h1, h2, h3]
                    have hpl_hk : plHk.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                      have hp_hk := hhk0.2.2.2.2.1 DU0I.hi.toReal hDU0_pos
                        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2
                      have hnum_le : numHk0.toReal ≤ max 0 (rPosTrue * mlS.toReal - asu0S.toReal) := by
                        dsimp [numHk0]; rw [SInt.toReal_maxZero]
                        exact max_le_max le_rfl
                          (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                      have hsq_le := pow_le_pow_left₀
                        (by dsimp [numHk0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                      have hterm := (DInterval.mem_add
                        (DInterval.mem_divPos hRp_pg (ptFA_mem mlS) hRpos_mem)
                        (DInterval.mem_divPos hdenHk_ok.1 (DInterval.mem_sq (ptFA_mem numHk0))
                          (DInterval.mem_mul hRpos_mem (ptFA_mem DU0I.hi)))).1
                      have hq_le := div_le_div_of_nonneg_right hsq_le (mul_pos hrPos_pos hDU0_pos).le
                      linarith only [hterm, hq_le, hp_hk]
                    have hql_cs : qlCs.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                      have hm_div := (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                      refine hm_div.trans ((div_le_iff₀ hasu1_pos).mpr ?_)
                      have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                      have h2 := hP.halfAbsMean_sq_le_neg_prob_mul_second
                      have h3 := mul_le_mul_of_nonneg_left ha1.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Iio 0))
                      linarith only [h1, h2, h3]
                    have hql_hk : qlHk.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                      have hq_hk := hhk1.2.2.2.2.1 DU1I.hi.toReal hDU1_pos
                        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2
                      have hnum_le : numHk1.toReal ≤ max 0 (rNegTrue * mlS.toReal - asu1S.toReal) := by
                        dsimp [numHk1]; rw [SInt.toReal_maxZero]
                        exact max_le_max le_rfl
                          (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                      have hsq_le := pow_le_pow_left₀
                        (by dsimp [numHk1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                      have hterm := (DInterval.mem_add
                        (DInterval.mem_divPos hRn_pg (ptFA_mem mlS) hRneg_mem)
                        (DInterval.mem_divPos hdenHk_ok.2 (DInterval.mem_sq (ptFA_mem numHk1))
                          (DInterval.mem_mul hRneg_mem (ptFA_mem DU1I.hi)))).1
                      have hq_le := div_le_div_of_nonneg_right hsq_le (mul_pos hrNeg_pos hDU1_pos).le
                      linarith only [hterm, hq_le, hq_hk]
                    have hp_add_q : (P : Measure ℝ).real (Ioi 0) + (P : Measure ℝ).real (Iio 0) ≤ 1 := by
                      have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
                        measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
                      have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
                        rw [measureReal_compl measurableSet_Ioi, probReal_univ]
                      linarith only [hmono, hcompl]
                    refine ⟨?_, ?_⟩
                    · dsimp [plS]; rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_zero]
                      exact max_le measureReal_nonneg (max_le hpl_cs hpl_hk)
                    · dsimp [puS]; rw [SInt.toReal_min]
                      refine le_min (measureReal_le_one.trans mem_one_natG.2) ?_
                      have hsub := (DInterval.mem_sub mem_one_natG (ptFA_mem (SInt.max qlCs qlHk))).2
                      rw [SInt.toReal_max] at hsub
                      have hql_max := max_le hql_cs hql_hk
                      linarith only [hp_add_q, hql_max, hsub]
                  by_cases hpu_lt_pl : SInt.blt puS plS = true
                  · simp only [hpu_lt_pl, ↓reduceIte]
                    linarith only [hpb.1, hpb.2, (SInt.blt_iff_toReal_lt _ _).mp hpu_lt_pl]
                  · simp only [hpu_lt_pl, Bool.false_eq_true, ↓reduceIte]
                    by_cases hplpu_open : (SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) = true
                    · simp only [hplpu_open, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [Bool.and_eq_true] at hplpu_open
                      have hpl_pos := sint_blt_zero hplpu_open.1
                      have hpu_lt1 : puS.toReal < 1 :=
                        ((SInt.blt_iff_toReal_lt _ _).mp hplpu_open.2).trans_le mem_one_natG.1
                      set dlowerBaseS := SInt.maxZero
                        (DInterval.sub (DInterval.sub (DInterval.mul (ptFA sigma10DI.lo) (ptFA rlS)) (ptFA guS))
                          (DInterval.mulNat 6 (ptFA muS))).lo
                      have hdlower_base_le : dlowerBaseS.toReal ≤ supportGapDefect P := by
                        dsimp [dlowerBaseS]; rw [SInt.toReal_maxZero]
                        refine max_le hP.supportGapDefect_nonneg ?_
                        have hlo := (DInterval.mem_sub
                          (DInterval.mem_sub (DInterval.mem_mul (ptFA_mem sigma10DI.lo) (ptFA_mem rlS))
                            (ptFA_mem guS))
                          (DInterval.mem_mulNat 6 (ptFA_mem muS))).1
                        push_cast at hlo
                        have h1 := mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
                        linarith only [hlo, h1, hγ.2, hm.2, hP.supportGapDefect_ge_compulsory]
                      have hd_in_unw : DInUnwSound P dInOpt := by
                        cases dInOpt with
                        | none => trivial
                        | some dInS =>
                          have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
                            mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
                          exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
                      have he5d_f : evalE5d dInOpt dlowerBaseS = false := by
                        unfold evalE5d
                        cases hdOpt : dInOpt with
                        | none => rfl
                        | some dInS =>
                          rw [hdOpt] at hd_in_unw
                          exact Bool.eq_false_iff.mpr fun hlt =>
                            not_lt.mpr (hdlower_base_le.trans hd_in_unw)
                              ((SInt.blt_iff_toReal_lt _ _).mp hlt)
                      refine step_letFun_matchBoxPre (step_letFun_matchBoxPre
                        (step_if_false_matchBoxPre he5d_f ?_))
                      clear he5d_f
                      set denR := DInterval.add RmaxI halfI
                      set denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
                      by_cases hdenRB : (denR.posGuard && denB.posGuard) = true
                      · simp only [hdenRB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rw [Bool.and_eq_true] at hdenRB
                        set K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
                        set num5 := DInterval.add
                          (DInterval.add (DInterval.pow RmaxI 3) (DInterval.mulNat 2 (DInterval.sq RmaxI)))
                          (DInterval.add (DInterval.mulNat 3 RmaxI) (DInterval.ofURat ⟨3, 2⟩))
                        set K5I := DInterval.divPos num5 denR
                        set DL0Lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA asl0S)) (ptFA bsu0S)).lo
                        set DL1Lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA asl1S)) (ptFA bsu1S)).lo
                        set corr0S := (DInterval.divPos (DInterval.sq (ptFA DL0Lo)) (ptFA denm0I.hi)).lo
                        set corr1S := (DInterval.divPos (DInterval.sq (ptFA DL1Lo)) (ptFA denm1I.hi)).lo
                        set c4u0S := (DInterval.sub (DInterval.mul RposI (ptFA bsu0S)) (ptFA corr0S)).hi
                        set c4u1S := (DInterval.sub (DInterval.mul RnegI (ptFA bsu1S)) (ptFA corr1S)).hi
                        have hdenR_mem := DInterval.mem_add hRmax_mem mem_half_uratG
                        have hK4_mem := DInterval.mem_divPos hdenRB.1
                          (DInterval.mem_sq (DInterval.mem_add hRmax_mem mem_one_natG)) hdenR_mem
                        have hdm0_pos := sint_blt_zero hdm0_b
                        have hdm1_pos := sint_blt_zero hdm1_b
                        have hcorr0_le : corr0S.toReal ≤
                            (max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal)) ^ 2 / denm0I.hi.toReal := by
                          have hdl : DL0Lo.toReal ≤ max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal) := by
                            dsimp [DL0Lo]; rw [SInt.toReal_maxZero]
                            exact max_le_max le_rfl
                              (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asl0S)) (ptFA_mem bsu0S)).1
                          have hsq := pow_le_pow_left₀
                            (by dsimp [DL0Lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                          exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hdm0_pos)
                            (DInterval.mem_sq (ptFA_mem DL0Lo)) (ptFA_mem denm0I.hi)).1.trans
                            (div_le_div_of_nonneg_right hsq hdm0_pos.le)
                        have hcorr1_le : corr1S.toReal ≤
                            (max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal)) ^ 2 / denm1I.hi.toReal := by
                          have hdl : DL1Lo.toReal ≤ max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal) := by
                            dsimp [DL1Lo]; rw [SInt.toReal_maxZero]
                            exact max_le_max le_rfl
                              (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asl1S)) (ptFA_mem bsu1S)).1
                          have hsq := pow_le_pow_left₀
                            (by dsimp [DL1Lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                          exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hdm1_pos)
                            (DInterval.mem_sq (ptFA_mem DL1Lo)) (ptFA_mem denm1I.hi)).1.trans
                            (div_le_div_of_nonneg_right hsq hdm1_pos.le)
                        obtain ⟨hc4_pos_t, hc4_pos_u⟩ := hhk0.2.2.2.2.2.1 denm0I.hi.toReal corr0S.toReal
                          hdm0_pos
                          (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem muS)) (ptFA_mem asl0S)).2
                          hcorr0_le
                        obtain ⟨hc4_neg_t, hc4_neg_u⟩ := hhk1.2.2.2.2.2.1 denm1I.hi.toReal corr1S.toReal
                          hdm1_pos
                          (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem muS)) (ptFA_mem asl1S)).2
                          hcorr1_le
                        have hc4u0 : posFourthMoment P ≤ c4u0S.toReal :=
                          hc4_pos_u.trans
                            (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem bsu0S)) (ptFA_mem corr0S)).2
                        have hc4u1 : negFourthMoment P ≤ c4u1S.toReal :=
                          hc4_neg_u.trans
                            (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem bsu1S)) (ptFA_mem corr1S)).2
                        by_cases hc4_neg_emp : (SInt.blt c4u0S SInt.zero || SInt.blt c4u1S SInt.zero) = true
                        · simp only [hc4_neg_emp, ↓reduceIte]
                          rw [Bool.or_eq_true] at hc4_neg_emp
                          rcases hc4_neg_emp with hc | hc
                          · have hnn : 0 ≤ posFourthMoment P := integral_nonneg fun _ => by positivity
                            linarith only [hnn, hc4u0, sint_blt_neg hc]
                          · have hnn : 0 ≤ negFourthMoment P := integral_nonneg fun _ => by positivity
                            linarith only [hnn, hc4u1, sint_blt_neg hc]
                        · simp only [hc4_neg_emp, Bool.false_eq_true, ↓reduceIte]
                          set MradS := SInt.min (DInterval.mul RmaxI (ptFA ruS)).hi
                            (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptFA ruS) oneI))).hi
                          set diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
                          set McHankS := (DInterval.sub
                            (DInterval.divNat
                              (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptFA ruS)) diffTermI) 2)
                            (DInterval.add (ptFA corr0S) (ptFA corr1S))).hi
                          set McS := SInt.min MradS McHankS
                          have hMrad_le : compensatedRadialM4 (max rNegTrue rPosTrue) ruS.toReal ≤ MradS.toReal := by
                            unfold compensatedRadialM4; dsimp [MradS]; rw [SInt.toReal_min]
                            exact min_le_min (DInterval.mem_mul hRmax_mem (ptFA_mem ruS)).2
                              (DInterval.mem_add mem_one_natG (DInterval.mem_mul hK4_mem
                                (DInterval.mem_sub (ptFA_mem ruS) mem_one_natG))).2
                          have hM4_Mc : fourthMoment P ≤ McS.toReal := by
                            dsimp [McS]; rw [SInt.toReal_min]
                            refine le_min ((hP.fourthMoment_le_compensatedRadialM4 hsupp_sym hρ.2).trans hMrad_le) ?_
                            have hsum4 := (posFourthMoment_add_negFourthMoment h4).symm
                            have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
                              linarith only [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                            have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
                              linarith only [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                            have hlin_sum : rPosTrue * posThirdMoment P + rNegTrue * negThirdMoment P ≤
                                ((rPosTrue + rNegTrue) * ruS.toReal + (rPosTrue - rNegTrue) * thirdSignedMoment P) / 2 := by
                              rw [hbp_eq, hbn_eq]
                              have hid : rPosTrue * ((thirdAbsoluteMoment P + thirdSignedMoment P) / 2) +
                                  rNegTrue * ((thirdAbsoluteMoment P - thirdSignedMoment P) / 2) =
                                  ((rPosTrue + rNegTrue) * thirdAbsoluteMoment P +
                                   (rPosTrue - rNegTrue) * thirdSignedMoment P) / 2 := by ring
                              have h1 := mul_le_mul_of_nonneg_left hρ.2
                                (by linarith only [hrPos_pos, hrNeg_pos] : 0 ≤ rPosTrue + rNegTrue)
                              linarith only [hid, h1]
                            have hdi := (DInterval.mem_sub
                              (DInterval.mem_divNat
                                (DInterval.mem_add
                                  (DInterval.mem_mul (DInterval.mem_add hRpos_mem hRneg_mem) (ptFA_mem ruS))
                                  (DInterval.mem_mul (DInterval.mem_sub hRpos_mem hRneg_mem)
                                    (show (⟨glS, guS⟩ : DInterval).mem (thirdSignedMoment P) from hγ)))
                                (by decide : 1 ≤ 2))
                              (DInterval.mem_add (ptFA_mem corr0S) (ptFA_mem corr1S))).2
                            push_cast at hdi
                            linarith only [hsum4, hc4_pos_t, hc4_neg_t, hlin_sum, hdi]
                          obtain ⟨hdist0, hdist_le⟩ := gen_box_dist_le hrl_pos.le hρ hβ hγ
                          set rbLoS := SInt.min (DInterval.mul (ptFA rlS) (ptFA blS)).lo
                            (DInterval.mul (ptFA ruS) (ptFA blS)).lo
                          set rbHiS := SInt.max (DInterval.mul (ptFA rlS) (ptFA buS)).hi
                            (DInterval.mul (ptFA ruS) (ptFA buS)).hi
                          set distS := SInt.maxZero (SInt.max
                            (DInterval.sub (ptFA glS) (ptFA rbHiS)).lo
                            (DInterval.sub (ptFA rbLoS) (ptFA guS)).lo)
                          set gramLoS := (DInterval.add (DInterval.sq (ptFA rlS))
                            (DInterval.divPos (DInterval.sq (ptFA distS)) denB)).lo
                          set gammaLPearS := SInt.maxZero (SInt.max glS (SInt.negate guS))
                          set pearLoS := (DInterval.add oneI (DInterval.sq (ptFA gammaLPearS))).lo
                          by_cases hMc_emp : (SInt.blt McS oneI.lo || SInt.blt McS gramLoS || SInt.blt McS pearLoS) = true
                          · simp only [hMc_emp, ↓reduceIte]
                            simp only [Bool.or_eq_true] at hMc_emp
                            rcases hMc_emp with (hc | hc) | hc
                            · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc, mem_one_natG.1,
                                hP.one_le_fourthMoment h4, hM4_Mc]
                            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hc
                              have hgram := hP.fourthMoment_ge_gram_projection h4
                              have hdenb_mem := DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))
                              have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptFA_mem rlS))
                                (DInterval.mem_divPos hdenRB.2 (DInterval.mem_sq (ptFA_mem distS)) hdenb_mem)).1
                              have h1mb_pos : 0 < 1 - signedSecondMoment P ^ 2 := by
                                have habs := hP.abs_signedSecondMoment_lt_one
                                nlinarith only [habs, sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
                              have hdsq : distS.toReal ^ 2 ≤
                                  (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 := by
                                have h1 := pow_le_pow_left₀ hdist0 hdist_le 2; rwa [sq_abs] at h1
                              have hquot_le := (div_le_div_of_nonneg_left (sq_nonneg _) h1mb_pos
                                (by linarith only [hbmin_sq] : 1 - signedSecondMoment P ^ 2 ≤ 1 - bminS.toReal ^ 2)).trans
                                (div_le_div_of_nonneg_right hdsq h1mb_pos.le)
                              have hρ2_le := pow_le_pow_left₀ hrl_pos.le hρ.1 2
                              linarith only [hlt, hM4_Mc, hgram, hgram_lo, hquot_le, hρ2_le]
                            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hc
                              have hpear := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
                              have hγp0 : 0 ≤ gammaLPearS.toReal := by
                                dsimp [gammaLPearS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
                              have hγp_le : gammaLPearS.toReal ≤ |thirdSignedMoment P| := by
                                dsimp [gammaLPearS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
                                exact max_le (abs_nonneg _)
                                  (max_le (hγ.1.trans (le_abs_self _)) ((neg_le_neg hγ.2).trans (neg_le_abs _)))
                              have hsq := pow_le_pow_left₀ hγp0 hγp_le 2
                              rw [sq_abs] at hsq
                              have hplo := (DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptFA_mem gammaLPearS))).1
                              linarith only [hlt, hM4_Mc, hpear, hsq, hplo]
                          · simp only [hMc_emp, Bool.false_eq_true, ↓reduceIte]
                            set corr5_0S := (DInterval.divPos
                              (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo)))
                              (ptFA DU0I.hi)).lo
                            set corr5_1S := (DInterval.divPos
                              (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo)))
                              (ptFA DU1I.hi)).lo
                            set etaRadS := SInt.min (DInterval.mul RmaxI (ptFA MradS)).hi
                              (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptFA ruS) oneI))).hi
                            set etaHankS := (DInterval.sub
                              (DInterval.add (DInterval.mul RposI (ptFA c4u0S)) (DInterval.mul RnegI (ptFA c4u1S)))
                              (DInterval.add (ptFA corr5_0S) (ptFA corr5_1S))).hi
                            set etacS := SInt.min etaRadS (SInt.min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS)
                            have hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal := by
                              set rMaxTrue := max rNegTrue rPosTrue
                              have hrMax_nn : 0 ≤ rMaxTrue := hrPos_pos.le.trans (le_max_right _ _)
                              have hK5_mem : K5I.mem
                                  ((rMaxTrue ^ 3 + 2 * rMaxTrue ^ 2 + 3 * rMaxTrue + 3 / 2) / (rMaxTrue + 1 / 2)) := by
                                have hnum5 := DInterval.mem_add
                                  (DInterval.mem_add (DInterval.mem_pow hRmax_mem 3)
                                    (DInterval.mem_mulNat 2 (DInterval.mem_sq hRmax_mem)))
                                  (DInterval.mem_add (DInterval.mem_mulNat 3 hRmax_mem) mem_3_2_uratG)
                                push_cast at hnum5
                                simpa [K5I, num5, denR, add_assoc] using
                                  DInterval.mem_divPos hdenRB.1 hnum5 hdenR_mem
                              have hM5_rad : fifthAbsoluteMoment P ≤ etaRadS.toReal := by
                                have hm5 := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp_sym hρ.2
                                unfold compensatedRadialM5 at hm5
                                dsimp [etaRadS, oneI]; rw [SInt.toReal_min]
                                exact hm5.trans (min_le_min
                                  ((mul_le_mul_of_nonneg_left hMrad_le hrMax_nn).trans
                                    (DInterval.mem_mul hRmax_mem (ptFA_mem MradS)).2)
                                  (DInterval.mem_add mem_one_natG
                                    (DInterval.mem_mul hK5_mem (DInterval.mem_sub (ptFA_mem ruS) mem_one_natG))).2)
                              have hM5_RMc : fifthAbsoluteMoment P ≤ (DInterval.mul RmaxI (ptFA McS)).hi.toReal := by
                                have hm5_le_rm4 : fifthAbsoluteMoment P ≤ rMaxTrue * fourthMoment P := by
                                  unfold fifthAbsoluteMoment fourthMoment
                                  rw [← integral_const_mul]
                                  refine integral_mono_ae h5 (h4.const_mul rMaxTrue) ?_
                                  filter_upwards [hsupp_sym] with x hx
                                  have hpow : |x| ^ 5 = |x| * x ^ 4 := by
                                    have h4abs : |x| ^ 4 = x ^ 4 := by
                                      rw [← abs_pow]; exact abs_of_nonneg (by positivity)
                                    rw [pow_succ', h4abs]
                                  rw [hpow]; exact mul_le_mul_of_nonneg_right hx (by positivity)
                                exact (hm5_le_rm4.trans (mul_le_mul_of_nonneg_left hM4_Mc hrMax_nn)).trans
                                  (DInterval.mem_mul hRmax_mem (ptFA_mem McS)).2
                              have hM5_hk : fifthAbsoluteMoment P ≤ etaHankS.toReal := by
                                have hDU0_pos := sint_blt_zero hDU0_b
                                have hDU1_pos := sint_blt_zero hDU1_b
                                have hcorr5_0 : corr5_0S.toReal ≤
                                    (max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal)) ^ 2 / DU0I.hi.toReal := by
                                  set d5_0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo
                                  have hdl : d5_0.toReal ≤ max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal) := by
                                    dsimp [d5_0]; rw [SInt.toReal_maxZero]
                                    exact max_le_max le_rfl
                                      (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem bsl0S)) (ptFA_mem c4u0S)).1
                                  have hsq := pow_le_pow_left₀
                                    (by dsimp [d5_0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                                  exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hDU0_pos)
                                    (DInterval.mem_sq (ptFA_mem d5_0)) (ptFA_mem DU0I.hi)).1.trans
                                    (div_le_div_of_nonneg_right hsq hDU0_pos.le)
                                have hcorr5_1 : corr5_1S.toReal ≤
                                    (max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal)) ^ 2 / DU1I.hi.toReal := by
                                  set d5_1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo
                                  have hdl : d5_1.toReal ≤ max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal) := by
                                    dsimp [d5_1]; rw [SInt.toReal_maxZero]
                                    exact max_le_max le_rfl
                                      (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem bsl1S)) (ptFA_mem c4u1S)).1
                                  have hsq := pow_le_pow_left₀
                                    (by dsimp [d5_1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                                  exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hDU1_pos)
                                    (DInterval.mem_sq (ptFA_mem d5_1)) (ptFA_mem DU1I.hi)).1.trans
                                    (div_le_div_of_nonneg_right hsq hDU1_pos.le)
                                have hc5_0 := hhk0.2.2.2.2.2.2 DU0I.hi.toReal c4u0S.toReal corr5_0S.toReal
                                  hDU0_pos
                                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2
                                  hc4u0 hcorr5_0
                                have hc5_1 := hhk1.2.2.2.2.2.2 DU1I.hi.toReal c4u1S.toReal corr5_1S.toReal
                                  hDU1_pos
                                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2
                                  hc4u1 hcorr5_1
                                have hsum5 := (posFifthMoment_add_negFifthMoment h5).symm
                                have hdi := (DInterval.mem_sub
                                  (DInterval.mem_add (DInterval.mem_mul hRpos_mem (ptFA_mem c4u0S))
                                    (DInterval.mem_mul hRneg_mem (ptFA_mem c4u1S)))
                                  (DInterval.mem_add (ptFA_mem corr5_0S) (ptFA_mem corr5_1S))).2
                                linarith only [hsum5, hc5_0, hc5_1, hdi]
                              dsimp only [etacS]
                              rw [SInt.toReal_min etaRadS _,
                                SInt.toReal_min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS]
                              exact le_min hM5_rad (le_min hM5_RMc hM5_hk)
                            by_cases heta_emp : SInt.blt etacS oneI.lo = true
                            · simp only [heta_emp, ↓reduceIte]
                              linarith only [(SInt.blt_iff_toReal_lt _ _).mp heta_emp, mem_one_natG.1,
                                hP.one_le_fifthAbsoluteMoment h5, hM5_etac]
                            · simp only [heta_emp, Bool.false_eq_true, ↓reduceIte]
                              revert hd_in hd_in_unw
                              set gapEpRes : Option GenGapEpResult :=
                                match dInOpt with
                                | none => none
                                | some dInS =>
                                  computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
                                    bsl0S bsl1S rlS guS RposI RnegI dInS
                              intro hd_in hd_in_unw
                              have hgapEp_sound : GapEpResSound P gapEpRes := by
                                have hge_eq : gapEpRes = evalGapEpRes plS puS mlS muS asl0S asu0S asl1S asu1S
                                    bsl0S bsl1S rlS guS RposI RnegI dInOpt := rfl
                                rw [hge_eq]; unfold evalGapEpRes
                                cases hdOpt : dInOpt with
                                | none => trivial
                                | some dInS =>
                                  rw [hdOpt] at hd_in_unw
                                  dsimp only
                                  cases hcomp : computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S
                                      asl1S asu1S bsl0S bsl1S rlS guS RposI RnegI dInS with
                                  | none => trivial
                                  | some res =>
                                    have hcs := computeGenGapEndpointsDI_sound hP hRneg_mem hRpos_mem hsupp
                                      hpl_pos hpu_lt1 hpb hm ha0 ha1 hb0.1 hb1.1
                                      hrl_pos.le hρ hγ.2 hd_in_unw hcomp
                                    cases res with
                                    | empty => exact hcs
                                    | ok ep => exact hcs
                              have hgapRes_ne : gapEpRes ≠ some GenGapEpResult.empty := by
                                intro hemp; rw [hemp] at hgapEp_sound; exact hgapEp_sound
                              refine step_noEmpty_matchBoxPre hgapRes_ne ?_
                              revert hgapEp_sound hgapRes_ne
                              set gapEpOpt : Option GenGapEndpoints :=
                                match gapEpRes with
                                | some (.ok ep) => some ep
                                | _ => none
                              intro hgapEp_sound hgapRes_ne
                              have hgapOpt_sound : GapEpOptSound P gapEpOpt := by
                                have hgo_eq : gapEpOpt = evalGapEpOpt gapEpRes := rfl
                                rw [hgo_eq]; unfold evalGapEpOpt
                                rcases hgapRes : gapEpRes with _ | (_ | ep)
                                · trivial
                                · exact False.elim (hgapRes_ne hgapRes)
                                · rw [hgapRes] at hgapEp_sound; exact hgapEp_sound
                              set ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
                                asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
                              obtain ⟨hk1_mem, hu_mem, hko_d0, hko_d, hko_lv, _hko_gp, hko_bj,
                                hko_ch, hko_dl0, hko_dl⟩ :=
                                precomputeGenBox4KOmegaUnlic_sound hP hRneg_mem hsupp h4 hrl_pos
                                  (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
                                  hρ hβ hγ hm.2 ⟨mlS.toReal, hm.1⟩ ha0 ha1 hb0 hb1 hc4u0 hc4u1 hM4_Mc
                              by_cases hko_emp : (SInt.blt ko.kHiS ko.kLoS || SInt.blt ko.uhiS ko.uloS) = true
                              · simp -zetaDelta only [hko_emp, ↓reduceIte]
                                rw [Bool.or_eq_true] at hko_emp
                                rcases hko_emp with hc | hc
                                · linarith only [hk1_mem.1, hk1_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                                · linarith only [hu_mem.1, hu_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                              · simp -zetaDelta only [hko_emp, Bool.false_eq_true, ↓reduceIte]
                                exact ⟨hc0_pos, hrl_pos, hml_pos, hpb, hρ, hβ, hγ, hm, hb0.2, hb1.2,
                                  hM4_Mc, hM5_etac, hgapOpt_sound, hk1_mem, hu_mem, hko_d0, hko_d,
                                  hko_lv, hko_bj, hko_ch, hko_dl0, hko_dl⟩
                      · simp only [hdenRB, Bool.not_false, ↓reduceIte]
                    · simp only [hplpu_open, Bool.not_false, ↓reduceIte]
                · simp only [hdenHk_ok, Bool.not_false, ↓reduceIte]
              · simp only [hhk_pos, Bool.not_false, ↓reduceIte]
    · simp only [hg1, Bool.not_false, ↓reduceIte]
  · simp only [hg0, Bool.not_false, ↓reduceIte]

set_option maxHeartbeats 1600000 in
/-- Soundness of `evalBox4PostFourierDI` given `Box4ActivePreSound` and an external high-frequency
bound `hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal`. -/
private theorem evalBox4PostFourierDI_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt} {pre : Box4ActivePre}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K) (hK_lo_nn : 0 ≤ KI.lo.toReal)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    {rPosI_dummy : DInterval} (hRpos_mem : rPosI_dummy.mem rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hpre : Box4ActivePreSound P rNegTrue rPosTrue c0Lo pre) :
    match evalBox4PostFourierDI N hcHi KI RnegI RmaxI c0Lo capHi rawInOpt dInOpt pre with
    | .fail => True
    | .empty => False
    | .ok info =>
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) →
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Icc info.plS.toReal info.puS.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      fourthMoment P ≤ info.McS.toReal ∧
      fifthAbsoluteMoment P ≤ info.etacS.toReal ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) := by
  unfold evalBox4PostFourierDI
  dsimp only
  by_cases hg_top : (Nat.ble 5 N && SInt.ble SInt.zero hcHi) = true
  · simp only [hg_top, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.and_eq_true] at hg_top
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hg_top.1
    have hhc_nn : 0 ≤ hcHi.toReal := sint_ble_zero hg_top.2
    have hn_pos : 0 < n := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
      ae_abs_le_max_of_ae_mem_Icc hsupp
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    have hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant) :=
      hK_mem.1.trans hK_exc
    have hd_in_unw : DInUnwSound P dInOpt := by
      cases dInOpt with
      | none => trivial
      | some dInS =>
        have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
          mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
        exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
    rcases hpre with ⟨hc0_pos, hrl_pos, hml_pos, hpb, hρ, hβ, hγ, hm, hb0_hi, hb1_hi,
      hM4_Mc, hM5_etac, hgapOpt_sound, hk1_mem, hu_mem, hko_d0, hko_d,
      hko_lv, hko_bj, hko_ch, hko_dl0, hko_dl⟩
    set oneI := DInterval.ofNat 1
    cases hsqMc : DInterval.sqrtChecked (DInterval.sub (ptFA pre.McS) oneI) with
    | none => trivial
    | some sqMcM1 =>
    cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | none => trivial
    | some sqrtNI =>
      dsimp -zetaDelta only
      set gAbsHiS := SInt.min pre.ruS
        (SInt.min (SInt.max (SInt.absVal pre.glS) (SInt.absVal pre.guS)) sqMcM1.hi)
      have hsqMc_mem := DInterval.mem_sqrtChecked hsqMc
        (DInterval.mem_sub (ptFA_mem pre.McS) mem_one_natG)
      have hgAbs_ge : |thirdSignedMoment P| ≤ gAbsHiS.toReal := by
        dsimp [gAbsHiS]; rw [SInt.toReal_min, SInt.toReal_min]
        refine le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hρ.2)
          (le_min ?_ ((hP.abs_thirdSignedMoment_le_sqrt_sub_one h4 hM4_Mc).2.trans hsqMc_mem.2))
        rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_le_abs pre.glS.toReal, hγ.1, le_max_left |pre.glS.toReal| |pre.guS.toReal|]
        · linarith [le_abs_self pre.guS.toReal, hγ.2, le_max_right |pre.glS.toReal| |pre.guS.toReal|]
      cases h6 : sixthDI N RmaxI (ptFA pre.McS) (ptFA gAbsHiS) (ptFA pre.etacS) with
      | none => trivial
      | some lTriple =>
        rcases lTriple with ⟨l0Hi, lhHi, l2Hi⟩
        dsimp -zetaDelta only
        obtain ⟨hN2, hg37, _, hlh_nn, _,
          A_v, Z_v, M6_v, c0_v, c1_v, a0_v, b0_v,
          hA_v, hZ_v, hM6_v, hc0_v, hc1_v, ha0_pos, ha0_v,
          hb0_pos, hb0_v, hl0_v, hlh_v, hl2_v⟩ :=
          sixthDI_sound hP hsupp_sym hM4_Mc hgAbs_ge hM5_etac
            hRmax_mem (ptFA_mem pre.McS) (ptFA_mem gAbsHiS) (ptFA_mem pre.etacS) h6
        obtain ⟨hsqN_mem, hsqN_pg, _⟩ :=
          DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
        have hsqN_lo_pos := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
        set vPl := (DInterval.mul (ptFA pre.plS) (DInterval.sub oneI (ptFA pre.plS))).lo
        set vPu := (DInterval.mul (ptFA pre.puS) (DInterval.sub oneI (ptFA pre.puS))).lo
        set evLo := (DInterval.mulNat 2 (ptFA (SInt.min vPl vPu))).lo
        have hevLo_le : evLo.toReal ≤
            2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) := by
          set pAct := (P : Measure ℝ).real (Ioi 0)
          have hvPl : vPl.toReal ≤ pre.plS.toReal * (1 - pre.plS.toReal) :=
            (DInterval.mem_mul (ptFA_mem pre.plS)
              (DInterval.mem_sub mem_one_natG (ptFA_mem pre.plS))).1
          have hvPu : vPu.toReal ≤ pre.puS.toReal * (1 - pre.puS.toReal) :=
            (DInterval.mem_mul (ptFA_mem pre.puS)
              (DInterval.mem_sub mem_one_natG (ptFA_mem pre.puS))).1
          have hconc : min (pre.plS.toReal * (1 - pre.plS.toReal))
              (pre.puS.toReal * (1 - pre.puS.toReal)) ≤ pAct * (1 - pAct) := by
            by_cases hsum1 : pre.plS.toReal + pre.puS.toReal ≤ 1
            · refine (min_le_left _ _).trans ?_
              have hid_p : pAct * (1 - pAct) - pre.plS.toReal * (1 - pre.plS.toReal) =
                  (pAct - pre.plS.toReal) * (1 - pAct - pre.plS.toReal) := by ring
              have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.1)
                (by linarith only [hpb.2, hsum1] : 0 ≤ 1 - pAct - pre.plS.toReal)
              linarith only [hid_p, hnn_p]
            · refine (min_le_right _ _).trans ?_
              have hid_p : pAct * (1 - pAct) - pre.puS.toReal * (1 - pre.puS.toReal) =
                  (pre.puS.toReal - pAct) * (pAct + pre.puS.toReal - 1) := by ring
              have hgt : 1 < pre.plS.toReal + pre.puS.toReal := not_le.mp hsum1
              have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.2)
                (by linarith only [hpb.1, hgt] : 0 ≤ pAct + pre.puS.toReal - 1)
              linarith only [hid_p, hnn_p]
          have hm2 := (DInterval.mem_mulNat 2 (ptFA_mem (SInt.min vPl vPu))).1
          push_cast at hm2
          rw [SInt.toReal_min] at hm2
          have hmin := (min_le_min hvPl hvPu).trans hconc
          linarith only [hm2, hmin]
        revert hgapOpt_sound
        set hcEff : SInt :=
          match pre.gapEpOpt with
          | some ep =>
            let dGapLo := SInt.add ep.Al0S ep.Bl0S
            if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
               SInt.blt SInt.zero evLo && SInt.blt SInt.zero dGapLo then
              let mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
              match highBestDI false N (ptFA pre.McS) (ptFA evLo) (ptFA dGapLo)
                  (ptFA mevHi) windowPoolURats with
              | some hcGap => SInt.min hcHi hcGap
              | none => hcHi
            else hcHi
          | none => hcHi
        intro hgapOpt_sound
        have hhc_eff_bound : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
            hcEff.toReal ∧ 0 ≤ hcEff.toReal := by
          dsimp only [hcEff]
          cases hgo : pre.gapEpOpt with
          | none => exact ⟨hhc, hhc_nn⟩
          | some ep =>
            rw [hgo] at hgapOpt_sound
            obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
            dsimp only
            split_ifs with hgc_cond
            · simp only [Bool.and_eq_true] at hgc_cond
              rcases hgc_cond with ⟨⟨⟨_, _⟩, hev_pos_b⟩, _⟩
              set mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
              cases hhcG : highBestDI false N (ptFA pre.McS) (ptFA evLo)
                  (ptFA (SInt.add ep.Al0S ep.Bl0S)) (ptFA mevHi) windowPoolURats with
              | none => exact ⟨hhc, hhc_nn⟩
              | some hcGap =>
                rw [SInt.toReal_min]
                have hev_pos := sint_blt_zero hev_pos_b
                have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                  measure_Ioo_eq_zero_iff_ae_le_or_ge.mp
                    (by simpa only [neg_neg] using gc.measure_gap)
                have h0_atom := no_zero_atom_of_central_gap
                  (neg_pos.mpr hgcL) hgcR hgap_ae
                obtain ⟨hmass_o, _, hcond_o⟩ :=
                  hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0_atom
                have hd_ae_o : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0},
                    (SInt.add ep.Al0S ep.Bl0S).toReal ≤ |p.1 - p.2| := by
                  refine (ae_dist_ge_of_central_gap_strict_oppSign
                    (neg_pos.mpr hgcL).le hgcR.le hgap_ae).mono fun _ hp => ?_
                  rw [SInt.toReal_add]; linarith only [hAl_le, hBl_le, hp]
                have hmev_mem := DInterval.mem_divPos
                  ((DInterval.posGuard_iff (ptFA evLo)).mpr hev_pos) mem_two_natG (ptFA_mem evLo)
                have hmE_o : pairCondSqDist P {p : ℝ × ℝ | p.1 * p.2 < 0} ≤ mevHi.toReal := by
                  rw [hcond_o]
                  exact (hP.oppSign_pairCondSqDist_le_two_div hev_pos hevLo_le).trans hmev_mem.2
                obtain ⟨w, _, vG, _, hvG_le, _, _, _, hd_p, _, hr0, hr14,
                  hg1_g, hg3_g, hg5_g, hg6_g, hg1_opt_g, href_g⟩ :=
                  highBestDI_sound (ptFA_mem pre.McS) (ptFA_mem evLo)
                    (ptFA_mem (SInt.add ep.Al0S ep.Bl0S)) (ptFA_mem mevHi) hhcG
                rcases href_g with ⟨hg4_g, hv0, hv_ref⟩ | ⟨_, hv0, hv_bas⟩
                · exact ⟨le_min hhc
                    ((hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM4_Mc
                      measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                      hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g
                      hg1_opt_g hg4_g).trans (hv_ref.trans hvG_le)),
                    le_min hhc_nn (hv0.trans hvG_le)⟩
                · exact ⟨le_min hhc
                    ((hP.sqrt_mul_fourierHighIntegral_le_basic_floor h4 hM4_Mc
                      measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                      hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g).trans
                      (hv_bas.trans hvG_le)),
                    le_min hhc_nn (hv0.trans hvG_le)⟩
            · exact ⟨hhc, hhc_nn⟩
        set kfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
          (DInterval.add (ptFA (SInt.add l0Hi hcEff))
            (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
        set slopeHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptFA lhHi)).hi
        have h212_mem : (DInterval.ofURat ⟨212, 333⟩).mem (212 / 333 : ℝ) := by
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨212, 333⟩) (by decide)
        have hsl_nn : 0 ≤ slopeHi.toReal :=
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 212 / 333) hlh_nn).trans
            (DInterval.mem_mul h212_mem (ptFA_mem lhHi)).2
        have hf_base : |fourierRemainderE P n H| ≤ kfHi.toReal + slopeHi.toReal * |H| := by
          have h6_int := integrable_sixth_of_ae_abs_le hsupp_sym
          have hlow := hP.fourierLowIntegral_le_uniform_triangle h6_int
            hN2 hNn_real H hA_v hZ_v hM4_Mc hM6_v hgAbs_ge hg37
            hc0_v hc1_v ha0_pos ha0_v hb0_pos hb0_v
          have hlin_cap := hP.abs_fourierRemainderE_le_floor_212_333
            hNR_pos hNn_real H
            (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_v hc1_v
              ((abs_nonneg _).trans hZ_v) ((abs_nonneg _).trans hA_v)
              ((abs_nonneg _).trans hgAbs_ge))
            hhc_eff_bound.2
            (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
              gAbsHiS.toReal ha0_pos hb0_pos)
            (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_v
              ((abs_nonneg _).trans hA_v) gAbsHiS.toReal)
            hlow hhc_eff_bound.1
          have hkf_di := (DInterval.mem_mul h212_mem
            (DInterval.mem_add (ptFA_mem (SInt.add l0Hi hcEff))
              (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA sqrtNI.lo)).mpr hsqN_lo_pos)
                (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
          rw [SInt.toReal_add] at hkf_di
          have hsl_di := (DInterval.mem_mul h212_mem (ptFA_mem lhHi)).2
          have hl2_div : pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v /
              Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
            (div_le_div_of_nonneg_left
              (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
                gAbsHiS.toReal ha0_pos hb0_pos)
              hsqN_lo_pos hsqN_mem.1).trans
              (div_le_div_of_nonneg_right hl2_v hsqN_lo_pos.le)
          have hkf_step : (212 / 333 : ℝ) *
              (triangleLowL0 c0_v c1_v Z_v A_v gAbsHiS.toReal + hcEff.toReal +
                pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v / Real.sqrt (N : ℝ)) ≤
              kfHi.toReal :=
            (mul_le_mul_of_nonneg_left
              (by linarith only [hl0_v, hl2_div])
              (by norm_num : (0 : ℝ) ≤ 212 / 333)).trans hkf_di
          have hsl_step := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hlh_v (by norm_num)).trans hsl_di)
            (abs_nonneg H)
          linarith only [hlin_cap, hkf_step, hsl_step]
        set pfOpt : Option (SInt × SInt) :=
          pairedLowWithHighCapDI N RmaxI pre.McS pre.etacS pre.glS pre.guS hcEff
        have hpf_sound : match pfOpt with
            | none => True
            | some (pfKf, pfSf) =>
              0 ≤ pfSf.toReal ∧
                |fourierRemainderE P n H| ≤ pfKf.toReal + pfSf.toReal * |H| := by
          dsimp only [pfOpt]
          cases hpf_eq : pairedLowWithHighCapDI N RmaxI pre.McS pre.etacS pre.glS pre.guS hcEff with
          | none => trivial
          | some pfPair =>
            rcases pfPair with ⟨pfKf, pfSf⟩
            have hs := pairedLowWithHighCapDI_sound hP hNn H hRmax_mem hsupp_sym
              hM4_Mc hM5_etac hγ hhc_eff_bound.1 hpf_eq
            exact ⟨hs.2.1, hs.2.2⟩
        set wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
        set aUnlicFrom := fun (chS : SInt) =>
          (DInterval.sub
            (DInterval.sub
              (DInterval.add (DInterval.add (ptDI002 pre.ko.bjS) (ptDI002 chS))
                (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
              (DInterval.divNat (ptDI002 pre.rlS) 2))
            pre.ko.lossValI).hi
        have haUnlic_sound : ∀ chS : SInt,
            3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chS.toReal →
            3 * signedSecondMoment P * supportGapJ P / 2 +
                3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
              (aUnlicFrom chS).toReal := by
          intro chS hch
          have hcA := hP.constantTerm_le_Aconst h5 hrl_pos.le hρ hko_d0 hko_d hko_bj hch
          have hdi := (DInterval.mem_sub
            (DInterval.mem_sub
              (DInterval.mem_add
                (DInterval.mem_add (ptDI_memG pre.ko.bjS) (ptDI_memG chS))
                (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG pre.ruS) 3) (by decide : 1 ≤ 4)))
              (DInterval.mem_divNat (ptDI_memG pre.rlS) (by decide : 1 ≤ 2)))
            hko_lv).2
          push_cast at hdi
          exact hcA.trans hdi
        revert hd_in hd_in_unw hgapOpt_sound
        set licQuad : SInt × SInt × SInt × SInt :=
          match pre.gapEpOpt, dInOpt with
          | some ep, some dInS =>
            let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
            if wpI.posGuard && wmI.posGuard &&
               SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
               SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
              let dlowerNew := SInt.max pre.ko.dlowerBaseS ep.mqLoS
              let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS pre.rlS).hi
                (centralGapGAtRDI ep.AuS pre.ruS).hi
              let centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 pre.muS) (ptDI002 gMaxHi))
              let kpI := DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (ptDI002 pre.ruS) (ptDI002 ep.Bl0S)).hi))
              let kmI := DInterval.sq (DInterval.sub RnegI (ptDI002 pre.rlS))
              let tpS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu0S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
              let tmS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu1S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
              let coeffCS := (DInterval.divNat
                (DInterval.mulNat 3 (ptDI002 (SInt.max (DInterval.divPos kpI wpI).hi
                  (DInterval.divPos kmI wmI).hi))) 8).hi
              let outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
              let outer2S := (DInterval.divNat
                (DInterval.mulNat 3
                  (DInterval.add (DInterval.mul kpI (ptDI002 tpS))
                    (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
              let chNew := SInt.min pre.ko.chargeUnlicS
                (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi
              let wLoS := (DInterval.add
                (DInterval.divNat
                  (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo)) (ptDI002 pre.rlS)) 2)
                (ptDI002 pre.glS)).lo
              let wHiS := (DInterval.add
                (DInterval.divNat
                  (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 pre.ruS)) 2)
                (ptDI002 pre.guS)).hi
              let leadHiS := (DInterval.mul ⟨pre.blS, pre.buS⟩ ⟨wLoS, wHiS⟩).hi
              let AcentralS := (DInterval.sub
                (DInterval.sub
                  (DInterval.add
                    (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
                      (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
                    (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
                  (DInterval.divNat (ptDI002 pre.rlS) 2))
                pre.ko.lossValI).hi
              let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 pre.blS) 2) (ptDI002 coeffCS)).lo
              let dForPrice := if SInt.ble SInt.zero priceCentralS then dlowerNew else dInS
              let AcEffS := (DInterval.sub (ptDI002 AcentralS)
                (DInterval.mul (ptDI002 priceCentralS) (ptDI002 dForPrice))).hi
              (dlowerNew, SInt.min (aUnlicFrom chNew) AcEffS, ep.Al0S, ep.Bl0S)
            else
              (pre.ko.dlowerBaseS, aUnlicFrom pre.ko.chargeUnlicS, SInt.zero, SInt.zero)
          | _, _ =>
            (pre.ko.dlowerBaseS, aUnlicFrom pre.ko.chargeUnlicS, SInt.zero, SInt.zero)
        intro hd_in hd_in_unw hgapOpt_sound
        have hlic_sound :
            let (dlowerS, AS, Al0S, Bl0S) := licQuad
            0 ≤ dlowerS.toReal ∧ dlowerS.toReal ≤ supportGapDefect P ∧
            3 * signedSecondMoment P * supportGapJ P / 2 +
                3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
              AS.toReal ∧
            (0 < Al0S.toReal ∨ 0 < Bl0S.toReal →
              ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
                Al0S.toReal ≤ -g.left ∧ Bl0S.toReal ≤ g.right) := by
          dsimp -zeta -zetaDelta only [licQuad]
          cases hgo : pre.gapEpOpt with
          | none =>
            dsimp -zeta -zetaDelta only
            refine ⟨hko_dl0, hko_dl, haUnlic_sound pre.ko.chargeUnlicS hko_ch, ?_⟩
            rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
          | some ep =>
            cases hdOpt : dInOpt with
            | none =>
              dsimp -zeta -zetaDelta only
              refine ⟨hko_dl0, hko_dl, haUnlic_sound pre.ko.chargeUnlicS hko_ch, ?_⟩
              rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
            | some dInS =>
              rw [hgo] at hgapOpt_sound
              rw [hdOpt] at hd_in_unw
              dsimp -zetaDelta only
              by_cases hlic_if : (wpI.posGuard &&
                  (DInterval.add (ptDI002 sigma10DI.lo) oneI).posGuard &&
                  SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
                  SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hlic_if)]
                dsimp -zetaDelta only
                simp only [Bool.and_eq_true] at hlic_if
                rcases hlic_if with ⟨⟨⟨⟨⟨hwp_pg, hwm_pg⟩, _⟩, _⟩, _⟩, _⟩
                obtain ⟨hdl_nn, hdl_le, hch_new, hAc_bound⟩ :=
                  gen_box_licPack_sound hP hRneg_mem hRpos_mem hsupp
                    hrl_pos hρ hβ hγ hml_pos hm hb0_hi hb1_hi hko_d0 hko_d
                    hko_lv hko_ch hko_dl0 hko_dl hgapOpt_sound hwp_pg hwm_pg
                refine ⟨hdl_nn, hdl_le, ?_, ?_⟩
                · rw [SInt.toReal_min]
                  refine le_min (haUnlic_sound _ hch_new) (hAc_bound.trans ?_)
                  have hstep : ∀ (Ac pC : SInt),
                      Ac.toReal - pC.toReal * supportGapDefect P ≤
                        (DInterval.sub (ptDI002 Ac)
                          (DInterval.mul (ptDI002 pC)
                            (ptDI002 (if SInt.ble SInt.zero pC then
                              SInt.max pre.ko.dlowerBaseS ep.mqLoS else dInS)))).hi.toReal := by
                    intro Ac pC
                    set dP := if SInt.ble SInt.zero pC then
                      SInt.max pre.ko.dlowerBaseS ep.mqLoS else dInS
                    have hmul : pC.toReal * dP.toReal ≤ pC.toReal * supportGapDefect P := by
                      dsimp [dP]; split_ifs with hp_nn
                      · exact mul_le_mul_of_nonneg_left hdl_le (sint_ble_zero hp_nn)
                      · have hp_neg : pC.toReal < 0 := by
                          by_contra hge
                          exact hp_nn ((SInt.ble_iff_toReal_le SInt.zero pC).mpr
                            (by rw [SInt.toReal_zero]; exact not_lt.mp hge))
                        exact mul_le_mul_of_nonpos_left hd_in_unw hp_neg.le
                    have hdi := (DInterval.mem_sub (ptDI_memG Ac)
                      (DInterval.mem_mul (ptDI_memG pC) (ptDI_memG dP))).2
                    linarith only [hmul, hdi]
                  exact hstep _ _
                · intro _
                  obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
                  exact ⟨gc, hgcL, hgcR, hAl_le, hBl_le⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hlic_if)]
                dsimp -zetaDelta only
                refine ⟨hko_dl0, hko_dl, haUnlic_sound pre.ko.chargeUnlicS hko_ch, ?_⟩
                rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
        rcases hlic_eq : licQuad with ⟨dlowerS, AS, Al0S, Bl0S⟩
        rw [hlic_eq] at hlic_sound
        rcases hlic_sound with ⟨hdlower_nn, hdlower_le, hAS_bound, hgap_export⟩
        have hdlower_eq : licQuad.1 = dlowerS := congrArg Prod.fst hlic_eq
        have hAS_eq : licQuad.2.1 = AS := congrArg (fun p => p.2.1) hlic_eq
        revert hraw_in
        set mkCcapRes : SInt → Option (SInt × SInt) := fun dl =>
          match rawInOpt with
          | none => some (SInt.zero, capHi)
          | some rawInI =>
            let oneSub := DInterval.sub oneI
              (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
            if !oneSub.nonnegGuard then none
            else
              let phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
              let numE := DInterval.sub (DInterval.divNat rawInI N)
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dl)) 6)
              if SInt.blt numE.hi SInt.zero then some (phloS, SInt.negate oneI.hi)
              else
                let ccapE := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
                  (DInterval.divPos (ptFA numE.hi) (ptFA pre.rlS))).hi
                some (phloS, SInt.min capHi ccapE)
        intro hraw_in
        set ccapRes : Option (SInt × SInt) := mkCcapRes dlowerS
        have hccap_sound : match ccapRes with
            | none => True
            | some (phloS, ccapS) =>
              0 ≤ phloS.toReal ∧
              gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5) ∧
              optimalConstant n ≤ ccapS.toReal := by
          have hφ_hi : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ≤ 2 / 5 := by
            rw [gaussianPDFReal_normalized_threshold n hn_pos H]
            exact (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 0)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
              certConstPhi0_upper.le
          dsimp only [ccapRes, mkCcapRes]
          cases hrOpt : rawInOpt with
          | none =>
            dsimp only
            rw [SInt.toReal_zero]
            exact ⟨le_rfl, ⟨gaussianPDFReal_nonneg 0 1 _, hφ_hi⟩, hc_hi⟩
          | some rawInI =>
            rw [hrOpt] at hraw_in
            obtain ⟨rIn, hrIn_mem, hrIn_25, hr_le⟩ := hraw_in
            dsimp only
            split_ifs with hone_neg hnum_neg
            · trivial
            · exfalso
              simp only [Bool.not_eq_true', Bool.not_eq_false] at hone_neg
              set oneSub := DInterval.sub oneI
                (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
              set phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
              set numE := DInterval.sub (DInterval.divNat rawInI N)
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
              have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                have hm0 := DInterval.mem_sub mem_one_natG
                  (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                    (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
              have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (3988 / 10000 : ℝ) := by
                have hm0 := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
                simpa [URat.toReal, show (997 : ℝ) / 2500 = 3988 / 10000 by norm_num] using hm0
              have hph_le : phloS.toReal ≤ (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) :=
                (DInterval.mem_mul h997 (ptFA_mem oneSub.lo)).1.trans
                  (mul_le_mul_of_nonneg_left hone_mem.1 (by norm_num))
              have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains
                hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25
                hdlower_nn hdlower_le hrl_pos hρ.1
              have hnum_ge : rIn / (N : ℝ) -
                  (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) * dlowerS.toReal / 6 ≤
                  numE.hi.toReal := by
                have hdi := (DInterval.mem_sub
                  (DInterval.mem_divNat hrIn_mem (by omega : 1 ≤ N))
                  (DInterval.mem_divNat
                    (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem dlowerS))
                    (by decide : 1 ≤ 6))).2
                push_cast at hdi
                have hmul := mul_le_mul_of_nonneg_right hph_le hdlower_nn
                linarith only [hdi, hmul]
              linarith only [sint_blt_neg hnum_neg, hnum_ge, hexcl.1]
            · simp only [Bool.not_eq_true', Bool.not_eq_false] at hone_neg
              have hone_nn := sint_ble_zero hone_neg
              set oneSub := DInterval.sub oneI
                (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
              set phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
              set numE := DInterval.sub (DInterval.divNat rawInI N)
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
              have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                have hm0 := DInterval.mem_sub mem_one_natG
                  (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                    (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
              have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (997 / 2500 : ℝ) := by
                simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
              have hph_nn : 0 ≤ phloS.toReal :=
                mul_ofURat_pt_lo_nonneg ⟨997, 2500⟩ hone_nn
              have hph_le : phloS.toReal ≤ (997 / 2500 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) :=
                (DInterval.mem_mul h997 (ptFA_mem oneSub.lo)).1.trans
                  (mul_le_mul_of_nonneg_left hone_mem.1 (by norm_num))
              have hφ_lo : phloS.toReal ≤ gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) := by
                rw [gaussianPDFReal_normalized_threshold n hn_pos H]
                have hcons := conservation_positive_identity_of_attains hP n hn_pos H hatt
                have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
                have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
                  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
                have he_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
                  mul_nonneg (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce)) hP.thirdAbsoluteMoment_pos.le
                have hd_nn : 0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
                    Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by
                  positivity [gaussianPDFReal_nonneg 0 1 0, hP.supportGapDefect_nonneg]
                have hl_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                  positivity [hP.contactGapL_nonneg n H]
                have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
                have h25_le : (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ rIn := by
                  have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
                    nlinarith only [hce_gt, hP.thirdAbsoluteMoment_ge_one]
                  have hm_ce := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hce_rho hnR_pos.le) h1m_exp
                  linarith only [hcons, hr_le, he_nn, hd_nn, hl_nn, hm_ce,
                    show (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
                      (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
                      (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
                      (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) by ring]
                have hr_nn : 0 ≤ rIn := (mul_nonneg (by positivity) h1m_exp).trans h25_le
                have hexp_fl : 1 - 5 * rIn / (2 * (N : ℝ)) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
                  have h1 : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * rIn / (2 * (n : ℝ)) := by
                    rw [le_div_iff₀ (by positivity)]; linarith only [h25_le]
                  have h2 : 5 * rIn / (2 * (n : ℝ)) ≤ 5 * rIn / (2 * (N : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn_real])
                  linarith only [h1, h2]
                have h1m5_nn : 0 ≤ 1 - 5 * rIn / (2 * (N : ℝ)) := by
                  have hle1 : 5 * rIn / (2 * (N : ℝ)) ≤ 1 := by
                    rw [div_le_one (by positivity)]; linarith only [hrIn_25]
                  linarith only [hle1]
                exact hph_le.trans (mul_le_mul phi0_gt_997_div_2500.le hexp_fl h1m5_nn
                  (gaussianPDFReal_nonneg 0 1 0))
              have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains
                hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25
                hdlower_nn hdlower_le hrl_pos hρ.1
              have hnum_ge : rIn / (N : ℝ) -
                  (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) * dlowerS.toReal / 6 ≤
                  numE.hi.toReal := by
                have hdi := (DInterval.mem_sub
                  (DInterval.mem_divNat hrIn_mem (by omega : 1 ≤ N))
                  (DInterval.mem_divNat
                    (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem dlowerS))
                    (by decide : 1 ≤ 6))).2
                push_cast at hdi
                have hph_le' : phloS.toReal ≤ (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) := by
                  simpa [show (3988 : ℝ) / 10000 = 997 / 2500 by norm_num] using hph_le
                have hmul := mul_le_mul_of_nonneg_right hph_le' hdlower_nn
                linarith only [hdi, hmul]
              dsimp only
              rw [SInt.toReal_min]
              refine ⟨hph_nn, ⟨hφ_lo, hφ_hi⟩, le_min hc_hi ?_⟩
              have hccap_di := (DInterval.mem_add mem_40974_uratG
                (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA pre.rlS)).mpr hrl_pos)
                  (ptFA_mem numE.hi) (ptFA_mem pre.rlS))).2
              have hdiv_le := div_le_div_of_nonneg_right hnum_ge hrl_pos.le
              linarith only [hexcl.2, hdiv_le, hccap_di]
        refine step_optPair_matchEvalBox (y := ccapRes)
          (congrArg mkCcapRes hdlower_eq) fun phloS ccapS hccap => ?_
        rw [hccap] at hccap_sound
        rcases hccap_sound with ⟨hphlo_nn, hφ_mem, hc_le_ccap⟩
        refine step_ite_matchEvalBox (c2 := SInt.blt ccapS c0Lo) rfl
          (fun hccap_emp => ?_) (fun _ => ?_)
        · dsimp -zetaDelta only
          linarith only [(SInt.blt_iff_toReal_lt _ _).mp hccap_emp, hc_lo, hc_le_ccap]
        · revert hraw_in hd_in hd_in_unw
          set qExtraOpt : Option SInt :=
            match rawInOpt, dInOpt with
            | some rawInI, some dInS =>
              let oneSub := DInterval.sub oneI
                (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
              let ceTerm := DInterval.sub
                (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA pre.rlS))
                (DInterval.divNat (ptFA dInS) 15)
              if oneSub.posGuard && ceTerm.posGuard then
                some (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo
              else none
            | _, _ => some SInt.zero
          intro hd_in hd_in_unw hraw_in
          have hqExtra_sound : match qExtraOpt with
              | none => True
              | some qExtraS =>
                (conservationRemainder P n H (optimalConstant n) <
                  (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P →
                  (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
                    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
                    conservationRemainder P n H (optimalConstant n) -
                      qExtraS.toReal * H ^ 2) := by
            dsimp only [qExtraOpt]
            cases hrOpt : rawInOpt with
            | none =>
              dsimp only
              rw [SInt.toReal_zero, zero_mul, sub_zero]
              intro hfirst
              have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
              have hkap := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le)
                hP.supportGapDefect_nonneg
              have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                positivity [hP.contactGapL_nonneg n H]
              linarith only [hpp, hkap, hL_nn]
            | some rawInI =>
              cases hdOpt : dInOpt with
              | none =>
                dsimp only
                rw [SInt.toReal_zero, zero_mul, sub_zero]
                intro hfirst
                have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
                have hkap := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le)
                  hP.supportGapDefect_nonneg
                have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                  positivity [hP.contactGapL_nonneg n H]
                linarith only [hpp, hkap, hL_nn]
              | some dInS =>
                rw [hrOpt] at hraw_in; rw [hdOpt] at hd_in
                obtain ⟨rIn, hrIn_mem, hrIn_25, hr_le⟩ := hraw_in
                dsimp only
                split_ifs with hqe_pg
                · rw [Bool.and_eq_true] at hqe_pg
                  intro _
                  set oneSub := DInterval.sub oneI
                    (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                  set ceTerm := DInterval.sub
                    (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA pre.rlS))
                    (DInterval.divNat (ptFA dInS) 15)
                  have hone_pos := (DInterval.posGuard_iff oneSub).mp hqe_pg.1
                  have hce_pos := (DInterval.posGuard_iff ceTerm).mp hqe_pg.2
                  have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                    have hm0 := DInterval.mem_sub mem_one_natG
                      (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                        (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                    simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
                  have h4095 : (DInterval.ofURat ⟨4095, 10000⟩).mem (4095 / 10000 : ℝ) := by
                    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4095, 10000⟩) (by decide)
                  have hce_le : ceTerm.lo.toReal ≤
                      (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15 := by
                    have hm0 := (DInterval.mem_sub
                      (DInterval.mem_mul h4095 (ptFA_mem pre.rlS))
                      (DInterval.mem_divNat (ptFA_mem dInS) (by decide : 1 ≤ 15))).1
                    push_cast at hm0
                    have hm1 := mul_le_mul_of_nonneg_left hρ.1 (by norm_num : (0 : ℝ) ≤ 4095 / 10000)
                    linarith only [hm0, hm1]
                  have hqe_le : (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo.toReal ≤
                      extraPhaseCurvature rIn (N : ℝ) dInS.toReal (thirdAbsoluteMoment P) := by
                    unfold extraPhaseCurvature
                    have hdi := (DInterval.mem_divNat
                      (DInterval.mem_mul (ptFA_mem oneSub.lo) (ptFA_mem ceTerm.lo))
                      (by decide : 1 ≤ 2)).1
                    push_cast at hdi
                    have hmul := mul_le_mul hone_mem.1 hce_le hce_pos.le
                      (hone_pos.le.trans hone_mem.1)
                    linarith only [hdi, hmul]
                  have hqe_pos_act : 0 < extraPhaseCurvature rIn (N : ℝ) dInS.toReal (thirdAbsoluteMoment P) := by
                    unfold extraPhaseCurvature
                    exact mul_pos (mul_pos (by norm_num) (hone_pos.trans_le hone_mem.1))
                      (hce_pos.trans_le hce_le)
                  have href_bud := conservation_refined_budget_with_extra_curvature_of_attains
                    hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25 hd_in hqe_pos_act
                  have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                    positivity [hP.contactGapL_nonneg n H]
                  have hH2_mul := mul_le_mul_of_nonneg_right hqe_le (sq_nonneg H)
                  linarith only [href_bud, hL_nn, hH2_mul]
                · trivial
          refine step_opt_matchEvalBox (y := qExtraOpt) rfl fun qExtraS hqe => ?_
          rw [hqe] at hqExtra_sound
          set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
          set splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
          set glTermS := SInt.min
            (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA pre.glS)) 2).lo
            (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA pre.glS)) 2).lo
          have hgl_term : glTermS.toReal ≤
              thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 := by
            set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
            have hφ_nn : 0 ≤ φ := gaussianPDFReal_nonneg 0 1 _
            have h25_mem : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
              simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
            have h1 := (DInterval.mem_divNat (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem pre.glS))
              (by decide : 1 ≤ 2)).1
            have h2 := (DInterval.mem_divNat (DInterval.mem_mul h25_mem (ptFA_mem pre.glS))
              (by decide : 1 ≤ 2)).1
            push_cast at h1 h2
            dsimp [glTermS]; rw [SInt.toReal_min]
            have hmin_gl : min (phloS.toReal * pre.glS.toReal / 2) ((2 / 5 : ℝ) * pre.glS.toReal / 2) ≤
                pre.glS.toReal * φ / 2 := by
              by_cases hgl0 : 0 ≤ pre.glS.toReal
              · exact (min_le_left _ _).trans (by nlinarith only [hφ_mem.1, hgl0])
              · exact (min_le_right _ _).trans (by nlinarith only [hφ_mem.2, hgl0])
            exact (min_le_min h1 h2).trans
              (hmin_gl.trans (by nlinarith only [hγ.1, hφ_nn]))
          let mkEvalAllCorners := evalBoxAllCorners1011 N KI splitI c40974Hi
            c0Lo ccapS phloS pre.rlS glTermS qExtraS
            pre.ko.kLoS pre.ko.kHiS pre.ko.uloS pre.ko.uhiS
          let evalAllCorners := mkEvalAllCorners AS
          have hevalAll_sound : ∀ (kfS sfS pv pb : SInt),
              0 ≤ sfS.toReal →
              |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H| →
              evalAllCorners kfS sfS = some (pv, pb) →
              conservationRemainder P n H (optimalConstant n) ≤ pv.toReal ∧
              ∃ α_ch β_ch : ℝ,
                α_ch + β_ch * optimalConstant n ≤
                  (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                conservationRemainder P n H (optimalConstant n) -
                  qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ pb.toReal :=
            fun _ _ _ _ hsf_nn hf_pair hevA =>
              evalBoxAllCorners1011_sound hN5 hNn hc_ce hc0_pos hc_lo hc_le_ccap
                hK_lo_nn hK_lo_exc hrl_pos hρ.1 hphlo_nn hφ_mem hk1_mem hu_mem
                hAS_bound hgl_term hsf_nn hf_pair hevA
          refine step_optPair_matchEvalBox (y := evalAllCorners kfHi slopeHi)
            (congrArg (fun a => mkEvalAllCorners a kfHi slopeHi) hAS_eq)
            fun pvBase pbBase hevBase => ?_
          obtain ⟨hraw_base, hbud_base⟩ :=
            hevalAll_sound kfHi slopeHi pvBase pbBase hsl_nn hf_base hevBase
          revert hpf_sound
          set mkPvpb : SInt → SInt × SInt := fun aS =>
            match pfOpt with
            | none => (pvBase, pbBase)
            | some (pfKf, pfSf) =>
              match mkEvalAllCorners aS pfKf pfSf with
              | some (pvP, pbP) => (SInt.min pvBase pvP, SInt.min pbBase pbP)
              | none => (pvBase, pbBase)
          intro hpf_sound
          set pvpbFinal : SInt × SInt := mkPvpb AS
          have hfinal_sound :
              conservationRemainder P n H (optimalConstant n) ≤ pvpbFinal.1.toReal ∧
              ∃ α_ch β_ch : ℝ,
                α_ch + β_ch * optimalConstant n ≤
                  (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                conservationRemainder P n H (optimalConstant n) -
                  qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤
                  pvpbFinal.2.toReal := by
            dsimp only [pvpbFinal, mkPvpb]
            cases hpfo : pfOpt with
            | none => exact ⟨hraw_base, hbud_base⟩
            | some pfPair =>
              rcases pfPair with ⟨pfKf, pfSf⟩
              rw [hpfo] at hpf_sound
              dsimp -zeta -zetaDelta only
              cases hevP : mkEvalAllCorners AS pfKf pfSf with
              | none =>
                simpa -zeta -zetaDelta only [hevP] using
                  (⟨hraw_base, hbud_base⟩ : _ ∧ _)
              | some pvpbP =>
                rcases pvpbP with ⟨pvP, pbP⟩
                obtain ⟨hraw_P, hbud_P⟩ :=
                  hevalAll_sound pfKf pfSf pvP pbP hpf_sound.1 hpf_sound.2 hevP
                have hgoal_min :
                    conservationRemainder P n H (optimalConstant n) ≤
                      (SInt.min pvBase pvP).toReal ∧
                    ∃ α_ch β_ch : ℝ,
                      α_ch + β_ch * optimalConstant n ≤
                        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                      conservationRemainder P n H (optimalConstant n) -
                        qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤
                        (SInt.min pbBase pbP).toReal := by
                  rw [SInt.toReal_min, SInt.toReal_min]
                  refine ⟨le_min hraw_base hraw_P, ?_⟩
                  rcases le_total pbBase.toReal pbP.toReal with hle | hge
                  · rw [min_eq_left hle]; exact hbud_base
                  · rw [min_eq_right hge]; exact hbud_P
                simpa -zeta -zetaDelta only [hevP] using hgoal_min
          rcases hpvpb_eq : pvpbFinal with ⟨peakVal, peakBud⟩
          rw [hpvpb_eq] at hfinal_sound
          have hpvpb_goal : mkPvpb licQuad.2.1 = (peakVal, peakBud) :=
            (congrArg mkPvpb hAS_eq).trans hpvpb_eq
          obtain ⟨hraw_peak, α_ch, β_ch, hch_le_exc, hbud_peak⟩ := hfinal_sound
          set licBoundLo := (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA pre.rlS))).lo
          refine step_pvpb_matchEvalBox hpvpb_goal hlic_eq
            (fun hemp_bud => ?_) (fun _ => ?_)
          · rw [Bool.and_eq_true] at hemp_bud
            have hpb_neg := sint_blt_neg hemp_bud.1
            have hpv_lt := (SInt.blt_iff_toReal_lt _ _).mp hemp_bud.2
            have hlic_le : licBoundLo.toReal ≤
                (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
              have hm_di := (DInterval.mem_mulNat N
                (DInterval.mem_mul (ptFA_mem c0Lo) (ptFA_mem pre.rlS))).1
              have h1 : c0Lo.toReal * pre.rlS.toReal ≤
                  optimalConstant n * thirdAbsoluteMoment P :=
                mul_le_mul hc_lo hρ.1 hrl_pos.le (hc0_pos.le.trans hc_lo)
              have h2 := mul_le_mul hNn_real h1 (mul_nonneg hc0_pos.le hrl_pos.le) hnR_pos.le
              linarith only [hm_di, h2,
                show (n : ℝ) * (optimalConstant n * thirdAbsoluteMoment P) =
                  (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P by ring]
            have hfirst : conservationRemainder P n H (optimalConstant n) <
                (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P :=
              (hraw_peak.trans_lt hpv_lt).trans_le hlic_le
            have hbud_ge := hqExtra_sound hfirst
            have hD_term_nn : 0 ≤ (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
              positivity [hP.supportGapDefect_nonneg]
            linarith only [hpb_neg, hbud_peak, hch_le_exc, hbud_ge, hD_term_nn]
          · dsimp -zetaDelta only
            refine ⟨hraw_peak, ?_, hpb, hρ, hM4_Mc, hM5_etac, hgap_export⟩
            intro hraw_25
            have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
            have hfirst : conservationRemainder P n H (optimalConstant n) <
                (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
              have h1 : (2 / 5 : ℝ) * (N : ℝ) ≤ (2 / 5 : ℝ) * (n : ℝ) := by linarith only [hNn_real]
              have h2 : (2 / 5 : ℝ) * (n : ℝ) < (n : ℝ) * esseenConstant := by nlinarith only [hnR_pos, hce_gt]
              have h3 : (n : ℝ) * esseenConstant ≤
                  (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
                have hcρ : esseenConstant ≤ optimalConstant n * thirdAbsoluteMoment P := by
                  have hes_nn : 0 ≤ esseenConstant := by linarith only [hce_gt]
                  nlinarith only [hc_ce, hP.thirdAbsoluteMoment_ge_one, hes_nn]
                have hm_c := mul_le_mul_of_nonneg_left hcρ hnR_pos.le
                linarith only [hm_c]
              linarith only [hraw_peak, hraw_25, h1, h2, h3]
            have hbud_ge := hqExtra_sound hfirst
            have h997_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ peakBud.toReal := by
              linarith only [hbud_ge, hch_le_exc, hbud_peak]
            have hfac_mem : (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩).mem
                (15000 / (997 * (N : ℝ))) := by
              have hm_f := DInterval.mem_ofURat (q := ⟨15000, Nat.mul 997 N⟩)
                (by dsimp [URat.valid, Nat.mul]; exact Nat.ble_eq_true_of_le (by omega))
              unfold URat.toReal at hm_f
              simp only [Nat.mul_eq] at hm_f; push_cast at hm_f; exact hm_f
            have hd_di := (DInterval.mem_mul hfac_mem (ptFA_mem peakBud)).2
            have hND_le : (n : ℝ) * supportGapDefect P ≤
                (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) := by
              have hid : (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) =
                  (15000 / 997 : ℝ) * peakBud.toReal := by
                field_simp [hNR_pos.ne']
              rw [hid]
              linarith only [h997_le]
            exact hND_le.trans (mul_le_mul_of_nonneg_left hd_di hNR_pos.le)
  · simp only [hg_top, Bool.not_false, ↓reduceIte]

/-- Complete cell soundness of `evalBox4WithHighCapDI` at `5 ≤ N ≤ n`. -/
theorem evalBox4WithHighCapDI_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
    | .fail => True
    | .empty => False
    | .ok info =>
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) →
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Icc info.plS.toReal info.puS.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      fourthMoment P ≤ info.McS.toReal ∧
      fifthAbsoluteMoment P ≤ info.etacS.toReal ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) := by
  unfold evalBox4WithHighCapDI
  have hpre_res := evalBox4PreFourierDI_sound (KI := KI) (c0Lo := c0Lo) (N := N)
    hP hNn hRneg_mem hRpos_mem hRmax_mem hsupp hd_in hmem
  cases hp : evalBox4PreFourierDI N KI RnegI RposI RmaxI c0Lo dInOpt box with
  | empty => rw [hp] at hpre_res; exact hpre_res
  | fail => trivial
  | active pre =>
    rw [hp] at hpre_res
    have hK_nng : KI.nonnegGuard = true := by
      unfold evalBox4PreFourierDI at hp
      by_cases hg0 : (Nat.ble 5 N && box.valid && RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
          KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RmaxI.lo) = true
      · simp only [Bool.and_eq_true] at hg0; exact hg0.1.1.2
      · simp only [hg0, Bool.not_false, ↓reduceIte] at hp; cases hp
    exact evalBox4PostFourierDI_sound hP hNn hatt hc_ce hK_mem (sint_ble_zero hK_nng)
      hK_exc hc_lo hc_hi hRneg_mem hRmax_mem hsupp hRpos_mem hhc hraw_in hd_in hpre_res

private theorem checkInitTreeWithHighCap_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    {rawTargetS dTargetS : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
        rawTargetS dTargetS box tr = true →
      conservationRemainder P n H (optimalConstant n) ≤ rawTargetS.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dTargetS.toReal
  | .leafEmpty, box, hmem, htr => by
      unfold checkInitTreeWithHighCap at htr
      have hev := evalBox4WithHighCapDI_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hmem
      cases hres : evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkInitTreeWithHighCap at htr
      have hev := evalBox4WithHighCapDI_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hmem
      cases hres : evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
      | fail => simp [hres] at htr
      | empty => rw [hres] at hev; exact False.elim hev
      | ok info =>
        rw [hres] at htr hev
        rw [Bool.and_eq_true] at htr
        have hr_le := (SInt.ble_iff_toReal_le _ _).mp htr.1
        have hd_le := (SInt.ble_iff_toReal_le _ _).mp htr.2
        exact ⟨hev.1.trans hr_le,
          (hev.2.1 (hr_le.trans hraw_25)).trans
            (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N))⟩
  | .split axis mid left right, box, hmem, htr => by
      unfold checkInitTreeWithHighCap at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkInitTreeWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hraw_25 left hmL htr.1
        · exact checkInitTreeWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hraw_25 right hmR htr.2

private theorem checkInitExportTreeWithHighCap_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {panelExports : List (Nat × PanelBoxExport)}
    (hall_exp : panelExports.all (fun (k, ex) => Nat.blt k 100 && ex.valid) = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitExportTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
        rawTargetS dTargetS panelExports box tr = true →
      conservationRemainder P n H (optimalConstant n) ≤ rawTargetS.toReal ∧
      (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dTargetS.toReal ∧
      (∀ j : ℕ, j < 100 →
        (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
        ∃ e : PanelBoxExport,
          lookupPanelExport j panelExports = some e ∧
          e.valid = true ∧
          conservationRemainder P n H (optimalConstant n) ≤ e.rawHi.toReal ∧
          (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * e.dHi.toReal ∧
          thirdAbsoluteMoment P ∈ Icc e.rlLo.toReal e.ruHi.toReal ∧
          fourthMoment P ≤ e.McHi.toReal ∧
          fifthAbsoluteMoment P ≤ e.etacHi.toReal ∧
          (0 < e.alLo.toReal ∨ 0 < e.blLo.toReal →
            ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
              e.alLo.toReal ≤ -g.left ∧ e.blLo.toReal ≤ g.right))
  | .leafEmpty, box, hmem, htr => by
      unfold checkInitExportTreeWithHighCap at htr
      have hev := evalBox4WithHighCapDI_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hmem
      cases hres : evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkInitExportTreeWithHighCap at htr
      have hev := evalBox4WithHighCapDI_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hmem
      cases hres : evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
      | fail => simp [hres] at htr
      | empty => rw [hres] at hev; exact False.elim hev
      | ok info =>
        rw [hres] at htr hev
        simp only [Bool.and_eq_true] at htr
        rcases htr with ⟨⟨hr_b, hd_b⟩, hexp_b⟩
        rcases hev with ⟨hraw_i, hd_i_imp, hpb_i, hρ_i, hM4_i, hM5_i, hgap_i⟩
        have hr_le := (SInt.ble_iff_toReal_le _ _).mp hr_b
        have hd_le := (SInt.ble_iff_toReal_le _ _).mp hd_b
        have hd_i := hd_i_imp (hr_le.trans hraw_25)
        refine ⟨hraw_i.trans hr_le,
          hd_i.trans (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N)), ?_⟩
        intro j hj hp_j
        obtain ⟨e, hlk, he_r, he_d, he_al, he_bl, he_rl, he_ru, he_Mc, he_et⟩ :=
          checkLeafAgainstPanelExportsAux_sound 99 0 (Nat.zero_le j) (by omega) hpb_i hp_j hexp_b
        have hev_val := lookupPanelExport_valid hall_exp hlk
        have hev_u := hev_val; unfold PanelBoxExport.valid at hev_u
        simp only [Bool.and_eq_true] at hev_u
        rcases hev_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr_v, hd_v⟩, hal_v⟩, hbl_v⟩, hrl_p⟩, hru_p⟩, _⟩, _⟩, hMc_p⟩, het_p⟩
        have hrl_v := URat.valid_of_pos hrl_p
        have hru_v := URat.valid_of_pos hru_p
        have hMc_v := URat.valid_of_pos hMc_p
        have het_v := URat.valid_of_pos het_p
        refine ⟨e, hlk, hev_val,
          hraw_i.trans (he_r.trans (DInterval.mem_ofURat hr_v).1),
          hd_i.trans (mul_le_mul_of_nonneg_left (he_d.trans (DInterval.mem_ofURat hd_v).1) (Nat.cast_nonneg N)),
          ⟨(DInterval.mem_ofURat hrl_v).2.trans (he_rl.trans hρ_i.1),
           hρ_i.2.trans (he_ru.trans (DInterval.mem_ofURat hru_v).1)⟩,
          hM4_i.trans (he_Mc.trans (DInterval.mem_ofURat hMc_v).1),
          hM5_i.trans (he_et.trans (DInterval.mem_ofURat het_v).1), ?_⟩
        intro hal_or_bl
        have hal_le_Al : e.alLo.toReal ≤ info.Al0S.toReal :=
          (DInterval.mem_ofURat hal_v).2.trans he_al
        have hbl_le_Bl : e.blLo.toReal ≤ info.Bl0S.toReal :=
          (DInterval.mem_ofURat hbl_v).2.trans he_bl
        have hpos_i : 0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal := by
          rcases hal_or_bl with ha | hb
          · exact Or.inl (ha.trans_le hal_le_Al)
          · exact Or.inr (hb.trans_le hbl_le_Bl)
        obtain ⟨gc, hgcL, hgcR, hAl_g, hBl_g⟩ := hgap_i hpos_i
        exact ⟨gc, hgcL, hgcR, hal_le_Al.trans hAl_g, hbl_le_Bl.trans hBl_g⟩
  | .split axis mid left right, box, hmem, htr => by
      unfold checkInitExportTreeWithHighCap at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkInitExportTreeWithHighCap_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hraw_25 left hmL htr.1
        · exact checkInitExportTreeWithHighCap_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hhc hraw_in hd_in hraw_25 right hmR htr.2

private theorem checkInitStageWithHighCap_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {root : Box4} {curRaw curD nextRaw nextD : Option URat} {st : FiniteInitStageSpec}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hcur : StageCurSound N n P H curRaw curD)
    (hst : checkInitStageWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi root curRaw curD st =
      some (nextRaw, nextD)) :
    StageCurSound N n P H nextRaw nextD := by
  unfold checkInitStageWithHighCap at hst
  obtain ⟨htgt_ok, hst⟩ := guard_none_eq_some hst
  simp only [Bool.and_eq_true] at htgt_ok
  rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
  have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
  have hst := letFun_eq_elim (letFun_eq_elim hst)
  have hst : (match evalOkRawIn st.rawIn curRaw N, evalOkDIn st.dIn curD with
    | some rawInOpt, some dInOpt =>
      have rawTgtS := (DInterval.ofURat st.rawTarget).lo
      have dTgtS := (DInterval.ofURat st.dTarget).lo
      if checkInitTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
          rawTgtS dTgtS root st.tree = true then
        some (evalNextOpt curRaw st.rawTarget, evalNextOpt curD st.dTarget)
      else none
    | _, _ => none) = some (nextRaw, nextD) := hst
  rcases hokR : evalOkRawIn st.rawIn curRaw N with _ | rawInOpt
  · rw [hokR] at hst; cases hst
  rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
  · rw [hokR, hokD] at hst; cases hst
  rw [hokR, hokD] at hst
  have hst2 := letFun_eq_elim (letFun_eq_elim hst)
  clear hst
  have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
  have hdIn_ok := evalOkDIn_sound hcur.2 hokD
  obtain ⟨htr_ok, hst3⟩ := guard_pos_eq_some hst2
  have hp_eq := Option.some.inj hst3
  rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
  obtain ⟨hr_out, hd_out⟩ := checkInitTreeWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc
    hc_lo hc_hi hRneg_mem hRpos_mem hRmax_mem hsupp hhc
    hrawIn_ok hdIn_ok
    ((DInterval.mem_ofURat hrT_v).1.trans hrT_25) st.tree hroot htr_ok
  have hr_tgt : conservationRemainder P n H (optimalConstant n) ≤ st.rawTarget.toReal :=
    hr_out.trans (DInterval.mem_ofURat hrT_v).1
  have hd_tgt : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * st.dTarget.toReal :=
    hd_out.trans (mul_le_mul_of_nonneg_left (DInterval.mem_ofURat hdT_v).1 (Nat.cast_nonneg N))
  refine ⟨?_, ?_⟩
  · cases hcR : curRaw with
    | none => exact ⟨hrT_v, hrT_25, hr_tgt⟩
    | some rC =>
      have hcurR := hcur.1; rw [hcR] at hcurR
      dsimp only [evalNextOpt]; split_ifs with hle
      · exact hcurR
      · exact ⟨hrT_v, hrT_25, hr_tgt⟩
  · cases hcD : curD with
    | none => exact ⟨hdT_v, hd_tgt⟩
    | some dC =>
      have hcurD := hcur.2; rw [hcD] at hcurD
      dsimp only [evalNextOpt]; split_ifs with hle
      · exact hcurD
      · exact ⟨hdT_v, hd_tgt⟩

private theorem checkInitStageListWithHighCap_sound
    {N n : Nat} {hcHi : SInt} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {root : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    ∀ (stages : List FiniteInitStageSpec) {curRaw curD outRaw outD : Option URat},
      StageCurSound N n P H curRaw curD →
      checkInitStageListWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi root curRaw curD stages =
        some (outRaw, outD) →
      StageCurSound N n P H outRaw outD
  | [], _, _, _, _, hcur, h => by
      simp only [checkInitStageListWithHighCap, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hcur
  | st :: rest, curRaw, curD, outRaw, outD, hcur, h => by
      unfold checkInitStageListWithHighCap at h
      cases hst : checkInitStageWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi root curRaw curD st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rcases nxt with ⟨nextRaw, nextD⟩
        rw [hst] at h
        have hnxt := checkInitStageWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc hroot hcur hst
        exact checkInitStageListWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc hroot rest hnxt h

/-- **Complete real soundness of `checkInitChainWithHighCap hcap ch = true`:**
for any attaining maximizer `(P, H)` at `n ≥ ch.N` (`5 ≤ ch.N`) satisfying
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcap.toReal`, certifies both global
`(rawTarget, dTarget)` bounds and the `100`-panel export bundle. -/
theorem checkInitChainWithHighCap_sound {hcap : URat} {ch : FiniteInitChainSpec}
    (hch : checkInitChainWithHighCap hcap ch = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hhc_cap : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcap.toReal) :
    ch.finalStage.rawTarget.valid = true ∧
    ch.finalStage.dTarget.valid = true ∧
    ch.finalStage.rawTarget.toReal ≤ (2 / 5 : ℝ) * (ch.N : ℝ) ∧
    conservationRemainder P n H (optimalConstant n) ≤ ch.finalStage.rawTarget.toReal ∧
    (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * ch.finalStage.dTarget.toReal ∧
    (∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ e : PanelBoxExport,
        lookupPanelExport j ch.panelExports = some e ∧
        e.valid = true ∧
        conservationRemainder P n H (optimalConstant n) ≤ e.rawHi.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * e.dHi.toReal ∧
        thirdAbsoluteMoment P ∈ Icc e.rlLo.toReal e.ruHi.toReal ∧
        fourthMoment P ≤ e.McHi.toReal ∧
        fifthAbsoluteMoment P ≤ e.etacHi.toReal ∧
        (0 < e.alLo.toReal ∨ 0 < e.blLo.toReal →
          ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
            e.alLo.toReal ≤ -g.left ∧ e.blLo.toReal ≤ g.right)) := by
  unfold checkInitChainWithHighCap at hch
  rw [Bool.and_eq_true] at hch
  obtain ⟨hhdr, hbody⟩ := hch
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN5_b, hhcap_p⟩, hK_v⟩, hrN_p⟩, hrP_p⟩, hcap_p⟩, _⟩, _⟩, hroot_b⟩, hall_exp⟩
  have hN5 : 5 ≤ ch.N := Nat.le_of_ble_eq_true hN5_b
  have hhcap_v := URat.valid_of_pos hhcap_p
  have hrN_v := URat.valid_of_pos hrN_p
  have hrP_v := URat.valid_of_pos hrP_p
  have hcap_v := URat.valid_of_pos hcap_p
  let hcHi := (DInterval.ofURat hcap).hi
  let KI := DInterval.ofURat ch.K
  let RnegI := DInterval.ofURat ch.rNeg
  let RposI := DInterval.ofURat ch.rPos
  let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
  let RmaxI := DInterval.ofURat RmaxUR
  let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
  let capHi := (DInterval.ofURat ch.cap).hi
  have hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal :=
    hhc_cap.trans (DInterval.mem_ofURat hhcap_v).2
  have hK_mem : KI.mem ch.K.toReal := DInterval.mem_ofURat hK_v
  have hRneg_mem : RnegI.mem ch.rNeg.toReal := DInterval.mem_ofURat hrN_v
  have hRpos_mem : RposI.mem ch.rPos.toReal := DInterval.mem_ofURat hrP_v
  have hRmax_mem : RmaxI.mem (max ch.rNeg.toReal ch.rPos.toReal) := by
    dsimp [RmaxI, RmaxUR]; split_ifs with hle
    · rw [max_eq_left (URat.toReal_le_of_leVal hrP_v hrN_v hle)]
      exact hRneg_mem
    · have hge : ch.rNeg.toReal ≤ ch.rPos.toReal := by
        by_contra hgt
        exact hle ((urat_leVal_iff_toReal_le hrP_v hrN_v).mpr (not_le.mp hgt).le)
      rw [max_eq_right hge]
      exact hRpos_mem
  have hc0_le : c0Lo.toReal ≤ optimalConstant n := by
    have h4097 : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
    have hdi := (DInterval.mem_add h4097 (DInterval.mem_divNat hK_mem (by omega : 1 ≤ ch.N))).1
    linarith only [hdi, certConstCE_lower, hc_lo_K]
  have hcap_ge : optimalConstant n ≤ capHi.toReal :=
    hc_cap.trans (DInterval.mem_ofURat hcap_v).2
  obtain ⟨_, hroot_mem⟩ := checkMomentRootBox_sound hroot_b hP hρ_root
  have hbody := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
    (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim hbody)))))))
  cases hlist : checkInitStageListWithHighCap ch.N hcHi KI RnegI RposI RmaxI c0Lo capHi
      ch.root none none ch.stages with
  | none => rw [hlist] at hbody; cases hbody
  | some curPair =>
    rcases curPair with ⟨curRaw, curD⟩
    rw [hlist] at hbody
    have hcur := checkInitStageListWithHighCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc0_le hcap_ge
      hRneg_mem hRpos_mem hRmax_mem hsupp hhc hroot_mem ch.stages ⟨trivial, trivial⟩ hlist
    let fst := ch.finalStage
    have hbody := letFun_eq_elim hbody
    obtain ⟨htgt_ok, hbody⟩ := guard_false_eq_true hbody
    simp only [Bool.and_eq_true] at htgt_ok
    rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
    have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
    have hbody := letFun_eq_elim (letFun_eq_elim hbody)
    have hbody : (match evalOkRawIn fst.rawIn curRaw ch.N, evalOkDIn fst.dIn curD with
      | some rawInOpt, some dInOpt =>
        checkInitExportTreeWithHighCap ch.N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
          (DInterval.ofURat fst.rawTarget).lo (DInterval.ofURat fst.dTarget).lo
          ch.panelExports ch.root fst.tree
      | _, _ => false) = true := hbody
    rcases hokR : evalOkRawIn fst.rawIn curRaw ch.N with _ | rawInOpt
    · rw [hokR] at hbody; cases hbody
    rcases hokD : evalOkDIn fst.dIn curD with _ | dInOpt
    · rw [hokR, hokD] at hbody; cases hbody
    rw [hokR, hokD] at hbody
    have hbody2 : checkInitExportTreeWithHighCap ch.N hcHi KI RnegI RposI RmaxI c0Lo capHi
        rawInOpt dInOpt (DInterval.ofURat fst.rawTarget).lo (DInterval.ofURat fst.dTarget).lo
        ch.panelExports ch.root fst.tree = true := hbody
    clear hbody
    have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
    have hdIn_ok := evalOkDIn_sound hcur.2 hokD
    obtain ⟨hr_out, hd_out, hpanels⟩ := checkInitExportTreeWithHighCap_sound hall_exp hP hNn hatt hc_ce
      hK_mem hK_exc hc0_le hcap_ge hRneg_mem hRpos_mem hRmax_mem hsupp hhc
      hrawIn_ok hdIn_ok
      ((DInterval.mem_ofURat hrT_v).1.trans hrT_25) fst.tree hroot_mem hbody2
    exact ⟨hrT_v, hdT_v, hrT_25,
      hr_out.trans (DInterval.mem_ofURat hrT_v).1,
      hd_out.trans (mul_le_mul_of_nonneg_left (DInterval.mem_ofURat hdT_v).1 (Nat.cast_nonneg ch.N)),
      hpanels⟩

/-! ## Soundness of `PanelFourier1011`, `PanelStep1011`, `FiniteQuickExcludeCert.valid1011`, and Covers -/

/-- Soundness of `checkPanelFourierWithHighCap`: certifies `|fourierRemainderE P n H| ≤ kF + sF * |H|`
for all `n ≥ N ≥ 5` given `Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal` or central-gap
parameters `(twoSLo, gapSum)`. -/
theorem checkPanelFourierWithHighCap_sound {N : Nat} {hcHi : SInt}
    {R M eta gl gu twoSLo gapSum kF sF : ℚ} {mode : PanelFourier1011}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : N ≤ n) (H : ℝ)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (R : ℝ))
    (hM : fourthMoment P ≤ (M : ℝ))
    (heta : fifthAbsoluteMoment P ≤ (eta : ℝ))
    (hγ : thirdSignedMoment P ∈ Icc (gl : ℝ) (gu : ℝ))
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (htwoS : (twoSLo : ℝ) ≤ 2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)))
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hgapSum : (gapSum : ℝ) ≤ -g.left + g.right)
    (hchk : checkPanelFourierWithHighCap N hcHi R M eta gl gu twoSLo gapSum kF sF mode = true) :
    0 ≤ (sF : ℝ) ∧ |fourierRemainderE P n H| ≤ (kF : ℝ) + (sF : ℝ) * |H| := by
  cases mode with
  | paired Rmax Mc etac glU guU =>
    unfold checkPanelFourierWithHighCap at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hRm_p, hMc_p⟩, het_p⟩, hgl_v⟩, hgu_v⟩, _⟩, hdec⟩, hpf_b⟩ := hchk
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hR_le, hM_le, heta_le, hgl_le, hgu_le⟩ := hdec
    cases hpf : pairedLowWithHighCapDI N (DInterval.ofURat Rmax)
        (DInterval.ofURat Mc).hi (DInterval.ofURat etac).hi
        (DInterval.ofSRat glU).lo (DInterval.ofSRat guU).hi hcHi with
    | none => rw [hpf] at hpf_b; cases hpf_b
    | some pair =>
      rcases pair with ⟨kfS, sfS⟩
      rw [hpf, Bool.and_eq_true] at hpf_b
      have hRm_v := URat.valid_of_pos hRm_p
      have hMc_v := URat.valid_of_pos hMc_p
      have het_v := URat.valid_of_pos het_p
      have hS_rm : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rmax.toReal := by
        have hRR : (R : ℝ) ≤ Rmax.toReal := by rw [← uratToRat_cast]; exact_mod_cast hR_le
        exact hS.mono fun _ hx => hx.trans hRR
      have hM_hi : fourthMoment P ≤ (DInterval.ofURat Mc).hi.toReal :=
        (hM.trans (by rw [← uratToRat_cast]; exact_mod_cast hM_le)).trans
          (DInterval.mem_ofURat hMc_v).2
      have het_hi : fifthAbsoluteMoment P ≤ (DInterval.ofURat etac).hi.toReal :=
        (heta.trans (by rw [← uratToRat_cast]; exact_mod_cast heta_le)).trans
          (DInterval.mem_ofURat het_v).2
      have hγ_s : thirdSignedMoment P ∈
          Icc (DInterval.ofSRat glU).lo.toReal (DInterval.ofSRat guU).hi.toReal :=
        ⟨(DInterval.mem_ofSRat hgl_v).1.trans
          ((by rw [← sratToRat_cast]; exact_mod_cast hgl_le : glU.toReal ≤ (gl : ℝ)).trans hγ.1),
         hγ.2.trans ((by rw [← sratToRat_cast]; exact_mod_cast hgu_le : (gu : ℝ) ≤ guU.toReal).trans
          (DInterval.mem_ofSRat hgu_v).2)⟩
      obtain ⟨_, hsf_nn, hrem⟩ := pairedLowWithHighCapDI_sound hP hNn H
        (DInterval.mem_ofURat hRm_v) hS_rm hM_hi het_hi hγ_s hhc hpf
      have hkf_q := sintLeRat_sound hpf_b.1
      have hsf_q := sintLeRat_sound hpf_b.2
      exact ⟨hsf_nn.trans hsf_q,
        hrem.trans (by linarith only [hkf_q, mul_le_mul_of_nonneg_right hsf_q (abs_nonneg H)])⟩
  | unpaired Rmax Mc gU etac =>
    unfold checkPanelFourierWithHighCap at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hRm_p, hMc_p⟩, hgU_v⟩, het_p⟩, hhc_nn_b⟩, hdec⟩, hrest⟩ := hchk
    rw [decide_eq_true_eq] at hdec
    obtain ⟨hR_le, hM_le, hg_le, heta_le⟩ := hdec
    cases h6 : sixthDI N (DInterval.ofURat Rmax) (DInterval.ofURat Mc)
        (DInterval.ofURat gU) (DInterval.ofURat etac) with
    | none => rw [h6] at hrest; cases hrest
    | some lTriple =>
    cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | none => rw [h6, hsqN] at hrest; cases hrest
    | some sqrtNI =>
      rcases lTriple with ⟨l0Hi, lhHi, l2Hi⟩
      rw [h6, hsqN] at hrest
      have hrest := letFun_eq_elim (letFun_eq_elim hrest)
      rw [Bool.and_eq_true] at hrest
      have hkf_le := sintLeRat_sound hrest.1
      have hsf_le := sintLeRat_sound hrest.2
      have hRm_v := URat.valid_of_pos hRm_p
      have hMc_v := URat.valid_of_pos hMc_p
      have het_v := URat.valid_of_pos het_p
      have hhc_nn : 0 ≤ hcHi.toReal := sint_ble_zero hhc_nn_b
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
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
      obtain ⟨hsqN_mem, hsqN_pg, _⟩ :=
        DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
      have hsqN_lo_pos := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
      have h212_mem : (DInterval.ofURat ⟨212, 333⟩).mem (212 / 333 : ℝ) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨212, 333⟩) (by decide)
      have h6_int := integrable_sixth_of_ae_abs_le hS_rm
      have hlow := hP.fourierLowIntegral_le_uniform_triangle h6_int
        hN2 hNn_real H hA_v hZ_v hM_mc hM6_v hg_abs hg37
        hc0_v hc1_v ha0_pos ha0_v hb0_pos hb0_v
      have hlin_cap := hP.abs_fourierRemainderE_le_floor_212_333
        hNR_pos hNn_real H
        (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_v hc1_v
          ((abs_nonneg _).trans hZ_v) ((abs_nonneg _).trans hA_v)
          ((abs_nonneg _).trans hg_abs))
        hhc_nn
        (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
          gU.toReal ha0_pos hb0_pos)
        (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_v
          ((abs_nonneg _).trans hA_v) gU.toReal)
        hlow hhc
      have hkf_di := (DInterval.mem_mul h212_mem
        (DInterval.mem_add (ptFA_mem (SInt.add l0Hi hcHi))
          (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA sqrtNI.lo)).mpr hsqN_lo_pos)
            (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
      rw [SInt.toReal_add] at hkf_di
      have hsl_di := (DInterval.mem_mul h212_mem (ptFA_mem lhHi)).2
      have hl2_div : pairedLowL2 A_v Z_v M6_v gU.toReal a0_v b0_v /
          Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
        (div_le_div_of_nonneg_left
          (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
            gU.toReal ha0_pos hb0_pos)
          hsqN_lo_pos hsqN_mem.1).trans
          (div_le_div_of_nonneg_right hl2_v hsqN_lo_pos.le)
      have hkf_step : (212 / 333 : ℝ) *
          (triangleLowL0 c0_v c1_v Z_v A_v gU.toReal + hcHi.toReal +
            pairedLowL2 A_v Z_v M6_v gU.toReal a0_v b0_v / Real.sqrt (N : ℝ)) ≤
          (kF : ℝ) :=
        ((mul_le_mul_of_nonneg_left (by linarith only [hl0_v, hl2_div])
          (by norm_num : (0 : ℝ) ≤ 212 / 333)).trans hkf_di).trans hkf_le
      have hsl_step : (212 / 333 : ℝ) * triangleLowLH c0_v A_v gU.toReal ≤ (sF : ℝ) :=
        ((mul_le_mul_of_nonneg_left hlh_v (by norm_num)).trans hsl_di).trans hsf_le
      have hsl_nn : 0 ≤ (sF : ℝ) :=
        ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 212 / 333) hlh_nn).trans hsl_di).trans hsf_le
      exact ⟨hsl_nn, by linarith only [hlin_cap, hkf_step, mul_le_mul_of_nonneg_right hsl_step (abs_nonneg H)]⟩
  | gapMode mode =>
    exact checkPanelFourierMode_sound hP hNn H hS hM heta hγ htwoS hgL hgR hgapSum hchk

end IrreducibleCompactAcq

private theorem finiteGeomFrame_valid_mono_radii {e : CentralGeomEnv} {rNegG rPosG rNeg rPos : ℚ}
    {s : FiniteGeomFrame}
    (hv : s.valid e rNegG rPosG = true) (hrN : rNegG ≤ rNeg) (hrP : rPosG ≤ rPos) :
    s.valid e rNeg rPos = true := by
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hrN0, hrP0, h9, h10⟩ := hv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, lt_of_lt_of_le hrN0 hrN, lt_of_lt_of_le hrP0 hrP, h9, h10⟩

/-- Soundness of `FiniteQuickExcludeCert.valid1011`: refutes any attaining `(P, H)` at `n ≥ qe.N ≥ 5`
whose support lies in `[-(rNegGeom : ℝ), rPosGeom]`. -/
theorem finiteQuickExcludeCert_valid1011_sound {rNegGeom rPosGeom alInit blInit : ℚ}
    {qe : FiniteQuickExcludeCert}
    (hqe : qe.valid1011 rNegGeom rPosGeom alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : qe.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + (qe.K : ℝ) / (qe.N : ℝ) ≤ optimalConstant n)
    (hc_cap : optimalConstant n ≤ (qe.cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (qe.pl : ℝ) (qe.pu : ℝ))
    (hsuppG : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNegGeom : ℝ)) (rPosGeom : ℝ))
    (hD : supportGapDefect P ≤ (qe.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (qe.raw : ℝ))
    (hrl : (qe.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hru : thirdAbsoluteMoment P ≤ (qe.ruBox : ℝ))
    (hMc : fourthMoment P ≤ (qe.McBox : ℝ))
    (hgap_init : 0 < alInit ∨ 0 < blInit →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    False := by
  unfold FiniteQuickExcludeCert.valid1011 at hqe
  simp only [Bool.and_eq_true] at hqe
  obtain ⟨⟨henvV, hhdr⟩, hfBody⟩ := hqe
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨hN5, _, _, _, hrNG_le, hrPG_le, _, _, hpl_eq, hpu_eq, hD_eq, _, _, hrawN⟩ := hhdr
  have hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(qe.rNeg : ℝ)) (qe.rPos : ℝ) :=
    hsuppG.mono fun _ hx =>
      ⟨by linarith only [hx.1, show (rNegGeom : ℝ) ≤ qe.rNeg by exact_mod_cast hrNG_le],
       hx.2.trans (by exact_mod_cast hrPG_le)⟩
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
    have hEncL := finiteGeomFrame_accepted_sound hP hL hR henvV hp_env hD_env hsuppG f0 fRest hacc hEnc0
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

set_option maxHeartbeats 800000 in
/-- Complete soundness of `PanelStep1011.valid`: establishes both tight geometry support
`∀ᵐ x ∂P, x ∈ [-st11.rNegNextGeom, st11.rPosNextGeom]` and `st11.base` next-step bounds. -/
theorem panelStep1011_valid_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcHi : SInt} {alInit blInit : ℚ} {st11 : PanelStep1011}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hst : st11.valid tbl cRay S e q hcHi alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : st11.base.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (st11.base.K : ℝ) / (st11.base.N : ℝ) ≤ optimalConstant n)
    (hK_exc : (st11.base.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (st11.base.cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st11.base.pl : ℝ) (st11.base.pu : ℝ))
    (hsuppG : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st11.rNegGeom : ℝ)) (st11.rPosGeom : ℝ))
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hD : supportGapDefect P ≤ (st11.base.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (st11.base.raw : ℝ))
    (hrlBox : (st11.base.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st11.base.ruBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st11.base.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st11.base.etacBox : ℝ))
    (hgap_init : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    let st := st11.base
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
    (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st11.rNegNextGeom : ℝ)) (st11.rPosNextGeom : ℝ)) ∧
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
  set st := st11.base
  unfold PanelStep1011.valid FinitePanelStep.cornersCheck at hst
  change (let last := st.lastFrame
    let m0 := momentCellAt st.cell st.sqrtCert
    let m := st.moment
    _) = true at hst
  dsimp only at hst
  generalize hm0_gen : momentCellAt st.cell st.sqrtCert = m0_val at hst
  generalize hm_gen : st.moment = m at hst ⊢
  have hm_dout_eq : m.dout = (momentCellAt st.cell st.sqrtCert).dout := by
    rw [← hm_gen]; rfl
  have hc1_eq : st.c1 = min st.cap (40974 / 100000 + st.raw / ((st.N : ℚ) * m.rmin)) := by
    unfold FinitePanelStep.c1; rw [hm_gen]
  simp only [Bool.and_eq_true] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, hkOk⟩, hfMode⟩, hrayN⟩, hrayP⟩, hcc⟩ := hst
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨hN5, hK0, _, _, _, hrNG_le, hrPG_le, hD_lt, hpl_eq, hpu_eq, hD_eq,
    hf0_al0, hf0_alI, hf0_bl0, hf0_blI, hv0, hth0, hin0, _, _, _⟩ := hhdr
  rw [decide_eq_true_eq] at hchecks
  obtain ⟨hθ13, hrmin1, _, _, _, _, _, hc0_le_c1, _, _, hrawN, hqex_pos⟩ := hchecks
  have hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNeg : ℝ)) (st.rPos : ℝ) :=
    hsuppG.mono fun _ hx =>
      ⟨by linarith only [hx.1, show (st11.rNegGeom : ℝ) ≤ st.rNeg by exact_mod_cast hrNG_le],
       hx.2.trans (by exact_mod_cast hrPG_le)⟩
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
  have hEncL := finiteGeomFrame_accepted_sound hP hgL hgR henvV hp_env hD_env hsuppG
    st.f0 st.fRest hacc hEnc0
  have hlastV := finiteGeomFrame_valid_mono_radii
    (finiteGeomFrame_last_valid st.f0 st.fRest hacc) hrNG_le hrPG_le
  have hS_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (st.Rmax : ℝ) := by
    have hcast : (st.Rmax : ℝ) = max (st.rNeg : ℝ) (st.rPos : ℝ) := Rat.cast_max _ _
    rw [hcast]; exact ae_abs_le_max_of_ae_mem_Icc hsupp
  have hm := finitePanelStep_moment_encloses hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hrlBox hruBox hMcBox hetacBox
  rw [hm_gen] at hm
  have hm0 := momentCellAt_encloses hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩
  simp only [hθ13, ↓reduceIte, decide_eq_true_eq] at hkOk
  rw [← hm0_gen] at hkOk
  have hsHi_le_vHi : st.sqrtCert.sHi ≤ st.env.vHi := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    rw [hsV.2.1]; dsimp [st, FinitePanelStep.cell]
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
  obtain ⟨_, hE⟩ := checkPanelFourierWithHighCap_sound hP hNn H hS_sym hm.fourth hm.fifth hm.gamma
    hhc htwoS_le hgL hgR hgapSum hfMode
  have hN0 : 0 < st.N := lt_of_lt_of_le (by decide : 0 < 5) hN5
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
  have hK_reb : ∀ {cL cR : ℚ}, cR ≤ st.cSplit → cL ≤ cR →
      ∀ c' ∈ ([cL, cR] : List ℚ), ∀ r' ∈ ([m.rmin, m.Rho] : List ℚ),
        max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) ≤
          ((st.K : ℝ) + 0 * (c' : ℝ)) * (r' : ℝ) := by
    intro cL cR hcR_sp hcLR c' hc' r' _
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
    intro cL cR hsp_cL hcLR c' hc' r' _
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
  have hsupp_next_geom : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st11.rNegNextGeom : ℝ)) (st11.rPosNextGeom : ℝ) := by
    have hneg_ae : ∀ᵐ x ∂(P : Measure ℝ), -(st11.rNegNextGeom : ℝ) ≤ x := by
      unfold PanelStep1011.rNegNextGeom
      cases hrN_eq : st.rNegNext40 with
      | none => exact hsuppG.mono fun _ hx => hx.1
      | some trip =>
        rcases trip with ⟨R40, rhoU, bNegU⟩
        rw [hrN_eq] at hrayN
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayN
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbNeg_le⟩, hray_ok⟩ := hrayN
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : -signedSecondMoment P ≤ bNegU.toReal :=
          (neg_le_neg hm.beta.1).trans (by rw [← sratToRat_cast]; exact_mod_cast hbNeg_le)
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayNegWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    have hpos_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ (st11.rPosNextGeom : ℝ) := by
      unfold PanelStep1011.rPosNextGeom
      cases hrP_eq : st.rPosNext40 with
      | none => exact hsuppG.mono fun _ hx => hx.2
      | some trip =>
        rcases trip with ⟨R40, rhoU, bPosU⟩
        rw [hrP_eq] at hrayP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayP
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbPos_le⟩, hray_ok⟩ := hrayP
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : signedSecondMoment P ≤ bPosU.toReal :=
          hm.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbPos_le)
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayPosWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    exact hneg_ae.and hpos_ae
  have hnextG_le_base : st11.rNegNextGeom ≤ st.rNegNext ∧ st11.rPosNextGeom ≤ st.rPosNext := by
    unfold PanelStep1011.rNegNextGeom PanelStep1011.rPosNextGeom
      FinitePanelStep.rNegNext FinitePanelStep.rPosNext
    constructor
    · cases st.rNegNext40 with
      | none => exact hrNG_le
      | some _ => exact le_rfl
    · cases st.rPosNext40 with
      | none => exact hrPG_le
      | some _ => exact le_rfl
  have hsupp_next : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ) :=
    hsupp_next_geom.mono fun _ hx =>
      ⟨by linarith only [hx.1, show (st11.rNegNextGeom : ℝ) ≤ st.rNegNext by exact_mod_cast hnextG_le_base.1],
       hx.2.trans (by exact_mod_cast hnextG_le_base.2)⟩
  exact ⟨hmain.1, hmain.2, hsupp_next_geom, hsupp_next, hm,
    ⟨g, hgL, hgR, hEncL, max_le hal_g hEncL.2.2.1, max_le hbl_g hEncL.2.2.2⟩,
    fun pos hray => (hbranch pos hray).2.2⟩

private theorem stepPanelCarry1011_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcHi : SInt} {N n : ℕ} {K cap pl pu : ℚ} {cur next : PanelCarry} {st11 : PanelStep1011}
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
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hcur : PanelCarrySound P n H cur)
    (hstep : stepPanelCarry1011 tbl cRay S e q hcHi N K cap pl pu cur st11 = some next) :
    PanelCarrySound P n H next := by
  unfold stepPanelCarry1011 at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond
  injection hstep with hnext_eq; subst hnext_eq
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hst_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hD_le, hraw_le,
    hrl_le, hru_le, hMc_le, hetac_le⟩ := hcond
  have hst_v' := hst_v; unfold PanelStep1011.valid at hst_v'
  dsimp only at hst_v'
  simp only [Bool.and_eq_true] at hst_v'
  have hhdr := hst_v'.1.1.1.1.1.1.1.1.2; rw [decide_eq_true_eq] at hhdr
  have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN5 : 5 ≤ st11.base.N := hhdr.1
  obtain ⟨hraw_nxt, hW_nxt, hsuppG_nxt, _, hm_nxt, ⟨g, hgL, hgR, _, hal_m, hbl_m⟩, _⟩ :=
    panelStep1011_valid_sound htbl hscale hst_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K hK_exc hc_cap hp
      (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ st11.rNegGeom by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      hhc
      (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
      (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
      ((by exact_mod_cast hrl_le : (st11.base.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
      (hcur.1.2.trans (by exact_mod_cast hru_le))
      (hcur.2.1.trans (by exact_mod_cast hMc_le))
      (hcur.2.2.1.trans (by exact_mod_cast hetac_le))
      (hcur.2.2.2.2.2.2 (Or.inl hal_pos))
  refine ⟨?_, ?_, ?_, hsuppG_nxt, ?_, ?_, ?_⟩
  · constructor
    · rw [Rat.cast_max]; exact max_le hcur.1.1 hm_nxt.rho.1
    · rw [Rat.cast_min]; exact le_min hcur.1.2 hm_nxt.rho.2
  · rw [Rat.cast_min]; exact le_min hcur.2.1 hm_nxt.fourth
  · rw [Rat.cast_min]; exact le_min hcur.2.2.1 hm_nxt.fifth
  · rw [Rat.cast_min]; refine le_min hcur.2.2.2.2.1 ?_
    rw [Rat.cast_div, Rat.cast_natCast, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < st11.base.N))]
    have hm_n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) hP.supportGapDefect_nonneg
    linarith only [hm_n, hW_nxt, show (st11.base.WNext : ℝ) * 1 = st11.base.WNext by ring,
      show supportGapDefect P * (st11.base.N : ℝ) = (st11.base.N : ℝ) * supportGapDefect P by ring]
  · rw [Rat.cast_min]; exact le_min hcur.2.2.2.2.2.1 hraw_nxt
  · intro _; refine ⟨g, hgL, hgR, ?_, ?_⟩
    · rw [Rat.cast_max]; exact hal_m
    · rw [Rat.cast_max]; exact hbl_m

private theorem foldPanelStepList1011_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcHi : SInt} {N n : ℕ} {K cap pl pu : ℚ}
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
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal) :
    ∀ (steps : List PanelStep1011) {cur out : PanelCarry},
      PanelCarrySound P n H cur →
      foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu cur steps = some out →
      PanelCarrySound P n H out
  | [], _, _, hcur, h => by simp only [foldPanelStepList1011, Option.some.injEq] at h; subst h; exact hcur
  | st :: rest, cur, out, hcur, h => by
      unfold foldPanelStepList1011 at h
      cases hst : stepPanelCarry1011 tbl cRay S e q hcHi N K cap pl pu cur st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rw [hst] at h
        exact foldPanelStepList1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_K hK_exc hc_cap hp hhc rest
          (stepPanelCarry1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hc_lo_K hK_exc hc_cap hp hhc hcur hst) h

/-- Soundness of `checkCountPanelMatchesSpec1011`: turns `CountPanelSurvivor` on `finalStep11.base`
together with tight geometry support `[-finalStep11.rNegNextGeom, finalStep11.rPosNextGeom]` and
`last.gapLo ≤ signGap P` into `FiniteCountHyp spec P H` at sample size `n = spec.n`. -/
theorem checkCountPanelMatchesSpec1011_sound {P : ProbabilityMeasure ℝ} {n : ℕ} {H : ℝ}
    {cur : PanelCarry} {finalStep11 : PanelStep1011}
    {Hminus Hplus : URat} {quads : List FiniteQuadSpec} {spec : FiniteCountSpec}
    (hsurv : CountPanelSurvivor P n H cur finalStep11.base Hminus Hplus quads)
    (hsuppG : ∀ᵐ x ∂(P : Measure ℝ),
      x ∈ Icc (-(finalStep11.rNegNextGeom : ℝ)) (finalStep11.rPosNextGeom : ℝ))
    (hgLo_pos : 0 < finalStep11.base.lastFrame.gapLo)
    (hd_lo : (finalStep11.base.lastFrame.gapLo : ℝ) ≤ Mixture.signGap P)
    (hn_eq : spec.n = n)
    (hmatch : checkCountPanelMatchesSpec1011 cur finalStep11 Hminus Hplus quads spec = true)
    (hp_spec : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal)
    (hrho_spec : thirdAbsoluteMoment P ∈ Icc spec.rhoLo.toReal spec.rhoHi.toReal) :
    FiniteCountHyp spec P H := by
  subst hn_eq
  set st := finalStep11.base
  unfold checkCountPanelMatchesSpec1011 at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true] at hmatch
  obtain ⟨⟨⟨⟨hsp_v, hq_ok⟩, hth_ok⟩, hbe_ok⟩, hdec⟩ := hmatch
  rw [decide_eq_true_eq] at hdec
  obtain ⟨hNn, hgapA0, hgapA_le, hgapB0, hgapB_le, hrN_le, hrP_le, hout0_le, hout1_le,
    hHm_le, hHp_le, hdCap_le, hlam_le, hd0_le, hbCh_le, hgCh_le, hhCh_le⟩ := hdec
  obtain ⟨g0, ⟨hg0L, hg0R⟩, _⟩ := hsurv.gap
  obtain ⟨hal_g0, hbl_g0, _, _, hiP_pos, hvP_pos, h1mth_pos, hsHi_pos, hbud_g0⟩ :=
    hsurv.gap_bounds g0 hg0L hg0R
  have hP := hsurv.std
  obtain ⟨_, _, _, hno0, hno1⟩ := signNoise_support_of_ae_mem_Icc hP hsuppG g0 hg0L hg0R
  have hgLoR_pos : 0 < (st.lastFrame.gapLo : ℝ) := by exact_mod_cast hgLo_pos
  have hrNext_nn : 0 ≤ (finalStep11.rNegNextGeom : ℝ) ∧ 0 ≤ (finalStep11.rPosNextGeom : ℝ) := by
    have hm0 := integral_mono_ae (integrable_const (-(finalStep11.rNegNextGeom : ℝ))) hP.integrable_id
      (hsuppG.mono fun _ hx => hx.1)
    have hm1 := integral_mono_ae hP.integrable_id (integrable_const (finalStep11.rPosNextGeom : ℝ))
      (hsuppG.mono fun _ hx => hx.2)
    rw [hP.mean_zero, integral_const, probReal_univ, one_smul] at hm0 hm1
    exact ⟨by linarith only [hm0], hm1⟩
  have hno0_g0 : ∀ᵐ u ∂Mixture.negativeSignNoise P,
      -((finalStep11.rNegNextGeom / st.lastFrame.gapLo - st.pl : ℚ) : ℝ) ≤ u := by
    refine hno0.mono fun u hu => le_trans ?_ hu.1
    push_cast
    have hdiv := div_le_div_of_nonneg_left hrNext_nn.1 hgLoR_pos hd_lo
    linarith only [hdiv, hsurv.prob.1]
  have hno1_g0 : ∀ᵐ u ∂Mixture.positiveSignNoise P,
      u ≤ ((finalStep11.rPosNextGeom / st.lastFrame.gapLo - (1 - st.pu) : ℚ) : ℝ) := by
    refine hno1.mono fun u hu => hu.2.trans ?_
    push_cast
    have hdiv := div_le_div_of_nonneg_left hrNext_nn.2 hgLoR_pos hd_lo
    linarith only [hdiv, hsurv.prob.2]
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
    have hrN_R : (finalStep11.rNegNextGeom : ℝ) ≤ spec.rNeg.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrN_le
    have hrP_R : (finalStep11.rPosNextGeom : ℝ) ≤ spec.rPos.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrP_le
    exact hsuppG.mono fun _ hx => ⟨by linarith only [hx.1, hrN_R], hx.2.trans hrP_R⟩
  have hout0_R : ((finalStep11.rNegNextGeom / st.lastFrame.gapLo - st.pl : ℚ) : ℝ) ≤ spec.outer0.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hout0_le
  have hout1_R : ((finalStep11.rPosNextGeom / st.lastFrame.gapLo - (1 - st.pu) : ℚ) : ℝ) ≤ spec.outer1.toReal := by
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
    obtain ⟨_, _, ha, hb, _⟩ := hP.supportGapDefect_ge_joint_and_simultaneous g0 hg0L hg0R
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
    std := hP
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
      have hg_eq : g' = g0 := ExistsUnique.unique hsurv.gap ⟨hg'L, hg'R⟩ ⟨hg0L, hg0R⟩
      subst hg_eq; exact hinward_bud_g0
    inward_affine := fun g' hg'L hg'R => by
      have hg_eq : g' = g0 := ExistsUnique.unique hsurv.gap ⟨hg'L, hg'R⟩ ⟨hg0L, hg0R⟩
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
        rw [hbe] at hbe_ok; rw [decide_eq_true_eq] at hbe_ok
        exact ⟨(by rw [← sratToRat_cast]; exact_mod_cast hbe_ok.1 : bl.toReal ≤ (st.moment.betaLo : ℝ)).trans hsurv.beta.1,
          hsurv.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbe_ok.2)⟩
  }

private theorem specsCoverRect1011Aux_sound :
    ∀ (fuel : Nat) {pl pu rl ru : ℚ} {specs : List FiniteCountSpec} {p r : ℝ},
      specsCoverRect1011Aux fuel pl pu rl ru specs = true →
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
      unfold specsCoverRect1011Aux at hcov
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
        · exact specsCoverRect1011Aux_sound fuel hsub.1.2 ⟨hp.1, hpm⟩ hr
        · exact specsCoverRect1011Aux_sound fuel hsub.2 ⟨hmp, hp.2⟩ hr
      · obtain ⟨sp, _, hsub⟩ := List.any_eq_true.mp hc3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
        rcases le_total r (uratToRat sp.rhoHi : ℝ) with hrm | hmr
        · exact specsCoverRect1011Aux_sound fuel hsub.1.2 hp ⟨hr.1, hrm⟩
        · exact specsCoverRect1011Aux_sound fuel hsub.2 hp ⟨hmr, hr.2⟩

private theorem panelEntries1011CoverAux_sound {curPu pEnd : ℚ} {p : ℝ} :
    ∀ (rest : List PanelEntry1011),
      panelEntries1011CoverAux curPu pEnd rest = true →
      p ≤ (pEnd : ℝ) →
      p ≤ (curPu : ℝ) ∨ ∃ en ∈ rest, p ∈ Icc (en.pl : ℝ) (en.pu : ℝ)
  | [], hcov, hle => by
      simp only [panelEntries1011CoverAux, decide_eq_true_eq] at hcov
      exact Or.inl (hle.trans (by exact_mod_cast hcov))
  | en :: rest, hcov, hle => by
      simp only [panelEntries1011CoverAux, Bool.and_eq_true, decide_eq_true_eq] at hcov
      rcases le_or_gt p (curPu : ℝ) with hp_le | hp_gt
      · exact Or.inl hp_le
      · rcases panelEntries1011CoverAux_sound rest hcov.2 hle with hp_pu | ⟨en', hen', hp_en'⟩
        · exact Or.inr ⟨en, List.Mem.head _, ⟨by rw [hcov.1]; exact hp_gt.le, hp_pu⟩⟩
        · exact Or.inr ⟨en', List.Mem.tail _ hen', hp_en'⟩

/-- Soundness of `checkPanelCert1011` on `[pl, pu]`. -/
theorem checkPanelCert1011_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcHi : SInt} {N n : ℕ} {K cap pl pu rNeg0 rPos0 : ℚ} {exp : PanelBoxExport} {cert : PanelCert1011}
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
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hexp_raw : conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal)
    (hexp_D : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * exp.dHi.toReal)
    (hexp_rho : thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal)
    (hexp_Mc : fourthMoment P ≤ exp.McHi.toReal)
    (hexp_etac : fifthAbsoluteMoment P ≤ exp.etacHi.toReal)
    (hexp_gap : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right)
    (hchk : checkPanelCert1011 tbl cRay S e q hcHi N K cap pl pu rNeg0 rPos0 exp cert = true) :
    match cert with
    | .quickExclude _ _ _ => False
    | .chainQuickExclude _ _ _ _ => False
    | .chain steps finalStep11 outcome =>
      ∃ cur : PanelCarry,
        foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps = some cur ∧
        (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(finalStep11.rNegNextGeom : ℝ)) (finalStep11.rPosNextGeom : ℝ)) ∧
        0 < finalStep11.base.lastFrame.gapLo ∧
        (finalStep11.base.lastFrame.gapLo : ℝ) ≤ Mixture.signGap P ∧
        PanelOutcomeRealProp P n H cur finalStep11.base outcome := by
  have hd_init : supportGapDefect P ≤ (uratToRat exp.dHi : ℝ) := by
    rw [uratToRat_cast]
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
    · cases cert with
      | quickExclude rNegG rPosG qe =>
        unfold checkPanelCert1011 at hchk
        rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hqeV := hchk.1; unfold FiniteQuickExcludeCert.valid1011 at hqeV
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqeV
        omega
      | chainQuickExclude steps rNegG rPosG qe =>
        unfold checkPanelCert1011 at hchk; dsimp only at hchk
        cases hf : foldPanelStepList1011 tbl cRay S e q hcHi 0 K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
        | none => rw [hf] at hchk; cases hchk
        | some cur =>
          rw [hf] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hqeV := hchk.1; unfold FiniteQuickExcludeCert.valid1011 at hqeV
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hqeV
          omega
      | chain steps finalStep11 outcome =>
        unfold checkPanelCert1011 at hchk; dsimp only at hchk
        cases hf : foldPanelStepList1011 tbl cRay S e q hcHi 0 K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
        | none => rw [hf] at hchk; cases hchk
        | some cur =>
          rw [hf] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hfV := hchk.1.1; unfold PanelStep1011.valid at hfV; dsimp only at hfV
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
  | quickExclude rNegG rPosG qe =>
    unfold checkPanelCert1011 at hchk; dsimp only at hchk
    rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le, hrl_le, hru_le, hMc_le⟩ := hchk
    exact finiteQuickExcludeCert_valid1011_sound hqe_v hP hNn hatt hc_ce hc_lo_K hc_cap hp
      (hsupp0.mono fun _ hx => ⟨by linarith only [hx.1, show (rNeg0 : ℝ) ≤ rNegG by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      (hd_init.trans (by exact_mod_cast hd_le))
      (hexp_raw.trans (by rw [← uratToRat_cast]; exact_mod_cast hraw_le))
      ((by rw [← uratToRat_cast]; exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ exp.rlLo.toReal).trans hexp_rho.1)
      (hexp_rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hru_le))
      (hexp_Mc.trans (by rw [← uratToRat_cast]; exact_mod_cast hMc_le))
      (hinit_sound.2.2.2.2.2.2)
  | chainQuickExclude steps rNegG rPosG qe =>
    unfold checkPanelCert1011 at hchk; dsimp only at hchk
    cases hfold : foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le, hrl_le, hru_le, hMc_le⟩ := hchk
      have hcur := foldPanelStepList1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hp hhc steps hinit_sound hfold
      exact finiteQuickExcludeCert_valid1011_sound hqe_v hP hNn hatt hc_ce hc_lo_K hc_cap hp
        (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ rNegG by exact_mod_cast hrN_le],
          hx.2.trans (by exact_mod_cast hrP_le)⟩)
        (hcur.2.2.2.2.1.trans (by exact_mod_cast hd_le))
        (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
        ((by exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
        (hcur.1.2.trans (by exact_mod_cast hru_le))
        (hcur.2.1.trans (by exact_mod_cast hMc_le))
        (hcur.2.2.2.2.2.2)
  | chain steps finalStep11 outcome =>
    unfold checkPanelCert1011 at hchk; dsimp only at hchk
    cases hfold : foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hf_v, hN_eq, hK_eq, hcap_eq, hpl_eq', hpu_eq', hrN_le, hrP_le, hD_le, hraw_le,
        hrl_le, hru_le, hMc_le, hetac_le⟩, hout_chk⟩ := hchk
      have hcur := foldPanelStepList1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hp hhc steps hinit_sound hfold
      have hf_v' := hf_v; unfold PanelStep1011.valid at hf_v'; dsimp only at hf_v'
      simp only [Bool.and_eq_true] at hf_v'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, _⟩, _⟩, _⟩, _⟩, hcc⟩ := hf_v'
      rw [decide_eq_true_eq] at hhdr
      rw [decide_eq_true_eq] at hchecks
      have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.2.2.1
      let finalStep := finalStep11.base
      have hsV : sqrtValidAt finalStep.cell finalStep.sqrtCert = true := by
        have : { finalStep.cell with theta := min finalStep.lastFrame.theta (1 / 3) } = finalStep.cell := by
          dsimp [FinitePanelStep.cell]; rw [min_eq_left hchecks.1]
        rwa [this] at hsV_min
      have hNn_f : finalStep.N ≤ n := hN_eq.symm ▸ hNn
      have hc_lo_Kf : esseenConstant + (finalStep.K : ℝ) / (finalStep.N : ℝ) ≤ optimalConstant n := by
        rw [hK_eq, hN_eq]; exact hc_lo_K
      have hK_excf : (finalStep.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant) := by
        rw [hK_eq]; exact hK_exc
      have hc_capf : optimalConstant n ≤ (finalStep.cap : ℝ) := by rw [hcap_eq]; exact hc_cap
      have hp_f : (P (Ioi 0) : ℝ) ∈ Icc (finalStep.pl : ℝ) (finalStep.pu : ℝ) := by
        rw [hpl_eq', hpu_eq']; exact hp
      obtain ⟨_, hW_nxt, hsuppG_nxt, hsupp_nxt, hm_nxt, ⟨g, hgL, hgR, hEncL, hal_m, hbl_m⟩, hcorner_env⟩ :=
        panelStep1011_valid_sound htbl hscale hf_v hP hNn_f hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_Kf hK_excf hc_capf hp_f
          (hcur.2.2.2.1.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ finalStep11.rNegGeom by exact_mod_cast hrN_le],
            hx.2.trans (by exact_mod_cast hrP_le)⟩)
          hhc
          (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
          (hcur.2.2.2.2.2.1.trans (by exact_mod_cast hraw_le))
          ((by exact_mod_cast hrl_le : (finalStep.rlBox : ℝ) ≤ cur.rlBox).trans hcur.1.1)
          (hcur.1.2.trans (by exact_mod_cast hru_le))
          (hcur.2.1.trans (by exact_mod_cast hMc_le))
          (hcur.2.2.1.trans (by exact_mod_cast hetac_le))
          (hcur.2.2.2.2.2.2 (Or.inl hal_pos))
      have hlastV_geom := finiteGeomFrame_last_valid finalStep.f0 finalStep.fRest hacc
      have hlastV_base := finiteGeomFrame_valid_mono_radii hlastV_geom
        hhdr.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.1
      have hp_env : (P (Ioi 0) : ℝ) ∈ Icc (finalStep.env.pl : ℝ) (finalStep.env.pu : ℝ) := by
        rw [hhdr.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.1]; exact hp_f
      obtain ⟨_, hd_loL, _, _⟩ := finiteGeomFrame_gap hP hgL hgR henvV hp_env hlastV_geom hEncL
      have hgLo_pos : 0 < finalStep.lastFrame.gapLo := by
        simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV_geom
        exact hlastV_geom.2.2.2.2.1
      have hout_prop := finitePanelStep_checkOutcome_sound hP hNn_f henvV
        hhdr.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.1
        hlastV_base hsV hcc hp_f
        hcur.2.2.2.2.1 (hcur.2.2.2.2.1.trans (by exact_mod_cast hD_le))
        hcur.1.1 hcur.1.2 hW_nxt hsupp_nxt hm_nxt hgL hgR hEncL hal_m hbl_m hcorner_env hout_chk
      exact ⟨cur, hfold, hsuppG_nxt, hgLo_pos, hd_loL, hout_prop⟩

/-- Soundness of a single `PanelEntry1011` checked against `ch.panelExports`. -/
theorem checkPanelEntry1011_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcHi : SInt} {ch : FiniteInitChainSpec} {en : PanelEntry1011}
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
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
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
    (hen : checkPanelEntry1011 tbl cRay S e q hcHi ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos)
      ch.panelExports en = true) :
    match en.cert with
    | .quickExclude _ _ _ => False
    | .chainQuickExclude _ _ _ _ => False
    | .chain steps finalStep11 outcome =>
      ∃ exp : PanelBoxExport, ∃ cur : PanelCarry,
        lookupPanelExport en.boxPanelIdx ch.panelExports = some exp ∧
        foldPanelStepList1011 tbl cRay S e q hcHi ch.N (uratToRat ch.K) (uratToRat ch.cap)
          en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps = some cur ∧
        (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(finalStep11.rNegNextGeom : ℝ)) (finalStep11.rPosNextGeom : ℝ)) ∧
        0 < finalStep11.base.lastFrame.gapLo ∧
        (finalStep11.base.lastFrame.gapLo : ℝ) ≤ Mixture.signGap P ∧
        PanelOutcomeRealProp P n H cur finalStep11.base outcome := by
  unfold checkPanelEntry1011 at hen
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
  | quickExclude rNegG rPosG qe =>
    rw [hce] at hlk_body
    exact checkPanelCert1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K' hK_exc' hc_cap' hp_en hsupp' hhc hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap
      hlk_body.2
  | chainQuickExclude steps rNegG rPosG qe =>
    rw [hce] at hlk_body
    exact checkPanelCert1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K' hK_exc' hc_cap' hp_en hsupp' hhc hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap
      hlk_body.2
  | chain steps finalStep11 outcome =>
    rw [hce] at hlk_body
    obtain ⟨cur, hfold, hsuppG_nxt, hgLo_pos, hd_lo, hout⟩ :=
      checkPanelCert1011_sound hP htbl hscale hNn hnLo hnHi hA
        hatt hc_ce hc_ray hq_ge hc_lo_K' hK_exc' hc_cap' hp_en hsupp' hhc
        hexp_raw hexp_D hexp_rho hexp_Mc hexp_etac hexp_gap hlk_body.2
    exact ⟨exp, cur, hlk, hfold, hsuppG_nxt, hgLo_pos, hd_lo, hout⟩

/-- **Single-panel acquisition theorem (carrying the exact same `(P, H, n)`):**
if `checkInitChainWithHighCap hcap ch = true`, `checkPanelEntry1011 ... en = true`, and
`checkSharpPanelEntry1011Discharged ... verifiedSpecs en = true`, then any attaining `(P, H)` at
sample size `n` on `[en.pl, en.pu] × [ch.root.rl, ch.root.ru]` satisfies `FiniteCountHyp sp P H`
for some `sp ∈ verifiedSpecs` with `sp.n = n` (or is directly excluded). -/
theorem checkSinglePanelEntry1011_acquires_spec
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q hcap : URat}
    {ch : FiniteInitChainSpec} {n : ℕ} {verifiedSpecs : List FiniteCountSpec}
    {en : PanelEntry1011}
    (hch : checkInitChainWithHighCap hcap ch = true)
    (hen_valid : checkPanelEntry1011 tbl cRay S e q (DInterval.ofURat hcap).hi ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos)
      ch.panelExports en = true)
    (hen_dis : checkSharpPanelEntry1011Discharged tbl cRay S e q hcap ch n verifiedSpecs en = true)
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
    (hhc_cap : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcap.toReal)
    (hp_en : (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ)) :
    ∃ sp ∈ verifiedSpecs, sp.n = n ∧ FiniteCountHyp sp P H := by
  unfold checkSharpPanelEntry1011Discharged at hen_dis
  rw [Bool.and_eq_true] at hen_dis
  obtain ⟨hhcap_p, hen_dis⟩ := hen_dis
  have hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ (DInterval.ofURat hcap).hi.toReal :=
    hhc_cap.trans (DInterval.mem_ofURat (URat.valid_of_pos hhcap_p)).2
  obtain ⟨_, _, _, _, _, hpanels⟩ := checkInitChainWithHighCap_sound hch hP hNn hatt hc_ce
    hc_lo_K hK_exc hc_cap hρ_root hsupp hhc_cap
  have hres := checkPanelEntry1011_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
    hc_lo_K hK_exc hc_cap hsupp hhc hpanels hp_en hen_valid
  dsimp only at hen_dis
  cases hce : en.cert with
  | quickExclude _ _ _ => rw [hce] at hres; exact False.elim hres
  | chainQuickExclude _ _ _ _ => rw [hce] at hres; exact False.elim hres
  | chain steps finalStep11 outcome =>
    rw [hce] at hres hen_dis
    obtain ⟨exp, cur, hlk, hfold, hsuppG_nxt, hgLo_pos, hd_lo, hout_prop⟩ := hres
    rw [hlk] at hen_dis; dsimp only at hen_dis
    rw [hfold] at hen_dis; dsimp only at hen_dis
    cases outcome with
    | exclude => exact False.elim hout_prop
    | toCount Hminus Hplus _ _ _ _ _ _ _ _ quads =>
      dsimp only at hen_dis
      have hρ_root_q : thirdAbsoluteMoment P ∈
          Icc (uratToRat ch.root.rl : ℝ) (uratToRat ch.root.ru : ℝ) := by
        rwa [uratToRat_cast, uratToRat_cast]
      have hρ_q : thirdAbsoluteMoment P ∈
          Icc ((max (uratToRat ch.root.rl) (max cur.rlBox finalStep11.base.moment.rmin) : ℚ) : ℝ)
            ((min (uratToRat ch.root.ru) (min cur.ruBox finalStep11.base.moment.Rho) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_max, Rat.cast_min, Rat.cast_min]
        exact ⟨max_le hρ_root_q.1 hout_prop.rho.1, le_min hρ_root_q.2 hout_prop.rho.2⟩
      obtain ⟨sp, hsp_filt, hp_sp, hρ_sp⟩ :=
        specsCoverRect1011Aux_sound 6 hen_dis hp_en hρ_q
      rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hsp_filt
      obtain ⟨hsp_mem, ⟨hsp_n, _⟩, hsp_match⟩ := hsp_filt
      exact ⟨sp, hsp_mem, hsp_n,
        checkCountPanelMatchesSpec1011_sound hout_prop hsuppG_nxt hgLo_pos hd_lo hsp_n hsp_match hp_sp hρ_sp⟩

/-- **End-to-end probability-band exclusion theorem for `n ∈ {10, 11}`:**
if `checkInitChainWithHighCap hcap ch = true`, `checkSharpPanelCover1011Discharged ... = true`, and
every `sp ∈ verifiedSpecs` forces the exact `(P, sp.n, H)` Berry-Esseen ratio below `esseenConstant`
under `FiniteCountHyp sp P H`, then no attaining `(P, H)` with `esseenConstant ≤ optimalConstant n`
can fall in `p(P) ∈ [pStart, pEnd]` and `ρ(P) ∈ [ch.root.rl, ch.root.ru]`. -/
theorem checkSharpPanelCover1011Discharged_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q hcap : URat}
    {ch : FiniteInitChainSpec} {n : ℕ} {pStart pEnd : ℚ}
    {entries : List PanelEntry1011} {verifiedSpecs : List FiniteCountSpec}
    (hch : checkInitChainWithHighCap hcap ch = true)
    (hdis : checkSharpPanelCover1011Discharged tbl cRay S e q hcap ch n pStart pEnd entries verifiedSpecs = true)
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
    (hhc_cap : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcap.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ))
    (hjobs : ∀ sp ∈ verifiedSpecs, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant) :
    False := by
  unfold checkSharpPanelCover1011Discharged at hdis
  rw [Bool.and_eq_true] at hdis
  obtain ⟨hcov, hall_dis⟩ := hdis
  unfold checkPanelCover1011 at hcov
  rw [Bool.and_eq_true] at hcov
  obtain ⟨_, hcov⟩ := hcov
  dsimp only at hcov
  cases entries with
  | nil => cases hcov
  | cons first rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨⟨hf_pl, _⟩, haux⟩, hall_valid⟩ := hcov
    have hex_en : ∃ en ∈ first :: rest, (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ) := by
      rcases panelEntries1011CoverAux_sound rest haux hp_band.2 with hp_f | ⟨en', hen', hp_en'⟩
      · exact ⟨first, List.Mem.head _, ⟨(by exact_mod_cast hf_pl : (first.pl : ℝ) ≤ pStart).trans hp_band.1, hp_f⟩⟩
      · exact ⟨en', List.Mem.tail _ hen', hp_en'⟩
    obtain ⟨en, hen_mem, hp_en⟩ := hex_en
    have hen_valid := List.all_eq_true.mp hall_valid en hen_mem
    have hen_dis := List.all_eq_true.mp hall_dis en hen_mem
    obtain ⟨sp, hsp_mem, hsp_n, hhyp⟩ :=
      checkSinglePanelEntry1011_acquires_spec hch hen_valid hen_dis hP hNn hnLo hnHi
        htbl hscale hA hatt hc_ce hc_ray hq_ge hc_lo_K hK_exc hc_cap hρ_root hsupp hhc_cap hp_en
    have hlt := hjobs sp hsp_mem hhyp
    rw [hsp_n, hatt] at hlt
    linarith only [hc_ce, hlt]

end FiniteAcq
end BerryEsseen
