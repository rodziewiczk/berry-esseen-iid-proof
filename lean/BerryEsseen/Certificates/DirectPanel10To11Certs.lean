module

public import BerryEsseen.Certificates.DirectPanel10To11Defs
public import BerryEsseen.Certificates.CompactAcq10To11Certs
import all BerryEsseen.Certificates.DirectSupportChecker
import all BerryEsseen.Certificates.FiveCount002InitialCerts
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Certificates.FiniteAcqBaseCerts
import all BerryEsseen.Certificates.FiniteAcqPairedCerts
import all BerryEsseen.Certificates.FiniteAcqInitCerts
import all BerryEsseen.Certificates.FiniteAcqResourceCerts
import all BerryEsseen.Certificates.CompactAcq10To11Certs
import all BerryEsseen.Probability.Floor47CellEngine
import all BerryEsseen.Probability.Floor40CentralCoarse
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-!
# Real Soundness of Direct Panel-Conditioned `Box4` & Resource-Plane Verifiers (`DirectPanel10To11Certs`)

Establishes complete real soundness for `BerryEsseen.Certificates.DirectPanel10To11Defs`:

1. **Certified root moment boxes (`rootBox1011_B0_mem`, `rootBox1011_BN_mem`)**:
   proves that every `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [1, 11/10]` (`B0`) or
   `[11/10, 23/20]` (`BN`) lies in the corresponding 4D moment box `(ρ, β, γ, m)`.
2. **Band ray-table & 16-bin negative-gap primitive soundness (`selectGenCellRnegDI_withTable_sound`,
   `selectGenCellRposDI_withTable_sound`, `panelMuCapSInt_sound`, `evalNegGapPot16DI_sound`)**:
   connects cellwise support-ray selection to `checkSignedSupportRayNegWithTable_sound` / `Pos` and
   proves the 16-subinterval bound via `negGapPrimitive_div_sq_le_subinterval`.
3. **Panel-conditioned `Box4` evaluator & tree soundness (`evalBox4RichDI_sound`,
   `evalBox4IterDI_sound`, `checkRichEmptyTree_sound`, `checkRichExportTree_sound`)**:
   proves local `(raw, D)` contraction, central-gap `Ω` tightening, 2/3-corner phase-quadratic
   domination, and signed `(hMinus, hPlus)` phase-root bounds.
4. **Scalar geometry & probability-cover soundness (`runDirectGeom1011_sound`,
   `checkDirectSurvivorMatchesSpec1011_sound`, `checkDirectSinglePanel_acquires_spec`,
   `checkDirectPanelCover1011Discharged_sound`)**:
   carries the exact same `(P, H, cfg.n)` from acquisition through `FiniteCountHyp` comparison,
   handling both unquartered panels and quartered panels with shared closed endpoints.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

open Floor47CellEngine Floor40CentralCoarse Floor40LeftResources

/-! ## 1. Certified `B0` and `BN` Root Moment Boxes for `StandardizedLaw P` -/

/-- Exact 4D root moment box on `B0` (`ρ ∈ [1, 11/10]`):
`β ∈ [-253257/1000000, 253257/1000000]`, `γ ∈ [-263/500, 263/500]`, `m ∈ [5/11, 1/2]`. -/
def rootBox1011_B0 : Box4 := {
  rl := ⟨1, 1⟩
  ru := ⟨11, 10⟩
  bl := ⟨true, 253257, 1000000⟩
  bu := ⟨false, 253257, 1000000⟩
  gl := ⟨true, 263, 500⟩
  gu := ⟨false, 263, 500⟩
  ml := ⟨5, 11⟩
  mu := ⟨1, 2⟩
}

/-- Exact 4D root moment box on `BN` (`ρ ∈ [11/10, 23/20]`):
`β ∈ [-307221/1000000, 307221/1000000]`, `γ ∈ [-13/20, 13/20]`, `m ∈ [10/23, 1/2]`. -/
def rootBox1011_BN : Box4 := {
  rl := ⟨11, 10⟩
  ru := ⟨23, 20⟩
  bl := ⟨true, 307221, 1000000⟩
  bu := ⟨false, 307221, 1000000⟩
  gl := ⟨true, 13, 20⟩
  gu := ⟨false, 13, 20⟩
  ml := ⟨10, 23⟩
  mu := ⟨1, 2⟩
}

/-- Every `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [1, 11/10]` lies in `rootBox1011_B0`. -/
theorem rootBox1011_B0_mem {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Icc (1 : ℝ) (11 / 10)) :
    rootBox1011_B0.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P) := by
  have hβ_lt : |signedSecondMoment P| < 253257 / 1000000 :=
    hP.abs_signedSecondMoment_lt_of_rho_le hρ.2 (by norm_num) (by norm_num)
  have hζ_lo : (967 / 1000 : ℝ) ≤ surrogateZeta P := by
    have hb_anti : surrogateB (11 / 10) ≤ surrogateZeta P :=
      (antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta
    unfold surrogateB at hb_anti
    have hsq : (3034 / 1000 : ℝ) ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2 + 8) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hb_anti, hsq]
  have hγ_sq : thirdSignedMoment P ^ 2 ≤ (263 / 500 : ℝ) ^ 2 := by
    have hsum := hP.thirdSignedMoment_sq_add_surrogateZeta_sq_le
    have hρ2 : thirdAbsoluteMoment P ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hρ.2 2
    have hζ2 : (967 / 1000 : ℝ) ^ 2 ≤ surrogateZeta P ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hζ_lo 2
    linarith only [hsum, hρ2, hζ2]
  have hγ_abs : |thirdSignedMoment P| ≤ 263 / 500 := by
    rw [← sq_abs] at hγ_sq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hγ_sq
  have hm_lo : (5 / 11 : ℝ) ≤ halfAbsMean P := by
    have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
    have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hge
    have h2 : thirdAbsoluteMoment P * halfAbsMean P ≤ (11 / 10 : ℝ) * halfAbsMean P :=
      mul_le_mul_of_nonneg_right hρ.2 hP.halfAbsMean_pos.le
    have hsq_nn : 0 ≤ signedSecondMoment P ^ 2 := sq_nonneg _
    linarith only [h1, h2, hsq_nn]
  have hm_hi : halfAbsMean P ≤ 1 / 2 := hP.four_mul_halfAbsMean_sq_le.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rootBox1011_B0, URat.toReal]; norm_num; exact hρ
  · simp only [rootBox1011_B0, SRat.toReal]; norm_num
    exact ⟨by linarith [(abs_lt.mp hβ_lt).1], by linarith [(abs_lt.mp hβ_lt).2]⟩
  · simp only [rootBox1011_B0, SRat.toReal]; norm_num
    exact abs_le.mp hγ_abs
  · simp only [rootBox1011_B0, URat.toReal]; norm_num; exact ⟨hm_lo, hm_hi⟩

/-- Every `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [11/10, 23/20]` lies in `rootBox1011_BN`. -/
theorem rootBox1011_BN_mem {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    rootBox1011_BN.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P) := by
  have hβ_lt : |signedSecondMoment P| < 307221 / 1000000 :=
    hP.abs_signedSecondMoment_lt_of_rho_le hρ.2 (by norm_num) (by norm_num)
  have hζ_lo : (1903 / 2000 : ℝ) ≤ surrogateZeta P := by
    have hb_anti : surrogateB (23 / 20) ≤ surrogateZeta P :=
      (antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta
    unfold surrogateB at hb_anti
    have hsq : (3053 / 1000 : ℝ) ≤ Real.sqrt ((23 / 20 : ℝ) ^ 2 + 8) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hb_anti, hsq]
  have hγ_sq : thirdSignedMoment P ^ 2 ≤ (13 / 20 : ℝ) ^ 2 := by
    have hsum := hP.thirdSignedMoment_sq_add_surrogateZeta_sq_le
    have hρ2 : thirdAbsoluteMoment P ^ 2 ≤ (23 / 20 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hρ.2 2
    have hζ2 : (1903 / 2000 : ℝ) ^ 2 ≤ surrogateZeta P ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hζ_lo 2
    linarith only [hsum, hρ2, hζ2]
  have hγ_abs : |thirdSignedMoment P| ≤ 13 / 20 := by
    rw [← sq_abs] at hγ_sq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hγ_sq
  have hm_lo : (10 / 23 : ℝ) ≤ halfAbsMean P := by
    have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
    have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hge
    have h2 : thirdAbsoluteMoment P * halfAbsMean P ≤ (23 / 20 : ℝ) * halfAbsMean P :=
      mul_le_mul_of_nonneg_right hρ.2 hP.halfAbsMean_pos.le
    have hsq_nn : 0 ≤ signedSecondMoment P ^ 2 := sq_nonneg _
    linarith only [h1, h2, hsq_nn]
  have hm_hi : halfAbsMean P ≤ 1 / 2 := hP.four_mul_halfAbsMean_sq_le.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rootBox1011_BN, URat.toReal]; norm_num; exact hρ
  · simp only [rootBox1011_BN, SRat.toReal]; norm_num
    exact ⟨by linarith [(abs_lt.mp hβ_lt).1], by linarith [(abs_lt.mp hβ_lt).2]⟩
  · simp only [rootBox1011_BN, SRat.toReal]; norm_num
    exact abs_le.mp hγ_abs
  · simp only [rootBox1011_BN, URat.toReal]; norm_num; exact ⟨hm_lo, hm_hi⟩

/-! ## 2. Cellwise Ray Tables, Panel Mean Cap, Bilinear Helper, and 16-Bin Primitive Cap -/

section IrreducibleDirectPanel

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

/-- Soundness of `selectGenCellRnegDI` when `negRays` is validated by `checkNegPosRayLists1011`. -/
private theorem selectGenCellRnegDI_withTable_sound
    {m_tbl nLo nHi H0_tbl n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {blS : SInt} {fb : DInterval} {rFb : ℝ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hru_v : ruBand.valid = true)
    (hρ_hi : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hβ_lo : blS.toReal ≤ signedSecondMoment P)
    (hfb_mem : fb.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, -rFb ≤ y) :
    ∀ (rays : List (SRat × Nat)),
      (rays.all fun (bLo, r40) =>
        bLo.valid &&
        checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat ruBand) S e q
          (DInterval.neg (DInterval.ofSRat bLo)) r40) = true →
      ∃ rNegTrue : ℝ,
        (selectGenCellRnegDI rays blS fb).mem rNegTrue ∧
        0 < rNegTrue ∧
        ∀ y ∈ (P : Measure ℝ).support, -rNegTrue ≤ y
  | [], _ => ⟨rFb, hfb_mem, hrFb_pos, hsupp_fb⟩
  | (bLo, r40) :: rest, hall => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨⟨hbLo_v, hrayN⟩, hrest⟩ := hall
      unfold selectGenCellRnegDI
      set radI := DInterval.ofURat ⟨r40, 40⟩
      by_cases hcond : (SInt.ble (DInterval.ofSRat bLo).hi blS && SInt.blt radI.hi fb.hi) = true
      · simp only [hcond, ↓reduceIte]
        rw [Bool.and_eq_true] at hcond
        have hbLo_mem := DInterval.mem_ofSRat hbLo_v
        have hneg_mem : (DInterval.neg (DInterval.ofSRat bLo)).mem (-bLo.toReal) :=
          DInterval.mem_neg hbLo_mem
        have hble := (SInt.ble_iff_toReal_le _ _).mp hcond.1
        have hneg_β : -signedSecondMoment P ≤ -bLo.toReal := by
          linarith only [hbLo_mem.2, hble, hβ_lo]
        have hru_mem := DInterval.mem_ofURat hru_v
        have hrad_v : (⟨r40, 40⟩ : URat).valid = true := rfl
        have hrad_mem : radI.mem ((r40 : ℝ) / 40) := by
          simpa [radI, URat.toReal] using DInterval.mem_ofURat (q := ⟨r40, 40⟩) hrad_v
        have hsupp_r : ∀ y ∈ (P : Measure ℝ).support, -((r40 : ℝ) / 40) < y := fun y hy =>
          checkSignedSupportRayNegWithTable_sound hP htbl hscale hrayN
            hnLo hnHi hA hatt hc_ray hq_ge hru_mem hneg_mem hρ_hi hneg_β hy
        have hr_pos : 0 < (r40 : ℝ) / 40 := by
          by_cases hr0 : r40 = 0
          · subst hr0
            exfalso
            have hpos_all : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x := by
              filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
              have := hsupp_r y hy; norm_num at this; exact this.le
            have hneg2 := hP.pos_and_neg_secondMoment_pos.2
            unfold negSecondMoment at hneg2
            have hae0 : ∀ᵐ x ∂(P : Measure ℝ).restrict (Iio 0), x ^ 2 ≤ 0 := by
              filter_upwards [ae_restrict_of_ae hpos_all,
                self_mem_ae_restrict measurableSet_Iio] with x hx hneg_x
              exfalso; rw [mem_Iio] at hneg_x; linarith
            linarith [integral_nonpos_of_ae hae0]
          · have : 0 < r40 := Nat.pos_of_ne_zero hr0
            positivity
        exact ⟨(r40 : ℝ) / 40, hrad_mem, hr_pos, fun y hy => (hsupp_r y hy).le⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact selectGenCellRnegDI_withTable_sound hP htbl hscale hnLo hnHi hA hatt hc_ray hq_ge
          hru_v hρ_hi hβ_lo hfb_mem hrFb_pos hsupp_fb rest hrest

/-- Soundness of `selectGenCellRposDI` when `posRays` is validated by `checkNegPosRayLists1011`. -/
private theorem selectGenCellRposDI_withTable_sound
    {m_tbl nLo nHi H0_tbl n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {buS : SInt} {fb : DInterval} {rFb : ℝ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hru_v : ruBand.valid = true)
    (hρ_hi : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hβ_hi : signedSecondMoment P ≤ buS.toReal)
    (hfb_mem : fb.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ≤ rFb) :
    ∀ (rays : List (SRat × Nat)),
      (rays.all fun (bHi, r40) =>
        bHi.valid &&
        checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat ruBand) S e q
          (DInterval.ofSRat bHi) r40) = true →
      ∃ rPosTrue : ℝ,
        (selectGenCellRposDI rays buS fb).mem rPosTrue ∧
        0 < rPosTrue ∧
        ∀ y ∈ (P : Measure ℝ).support, y ≤ rPosTrue
  | [], _ => ⟨rFb, hfb_mem, hrFb_pos, hsupp_fb⟩
  | (bHi, r40) :: rest, hall => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨⟨hbHi_v, hrayP⟩, hrest⟩ := hall
      unfold selectGenCellRposDI
      set radI := DInterval.ofURat ⟨r40, 40⟩
      by_cases hcond : (SInt.ble buS (DInterval.ofSRat bHi).lo && SInt.blt radI.hi fb.hi) = true
      · simp only [hcond, ↓reduceIte]
        rw [Bool.and_eq_true] at hcond
        have hbHi_mem := DInterval.mem_ofSRat hbHi_v
        have hble := (SInt.ble_iff_toReal_le _ _).mp hcond.1
        have hpos_β : signedSecondMoment P ≤ bHi.toReal :=
          hβ_hi.trans (hble.trans hbHi_mem.1)
        have hru_mem := DInterval.mem_ofURat hru_v
        have hrad_v : (⟨r40, 40⟩ : URat).valid = true := rfl
        have hrad_mem : radI.mem ((r40 : ℝ) / 40) := by
          simpa [radI, URat.toReal] using DInterval.mem_ofURat (q := ⟨r40, 40⟩) hrad_v
        have hsupp_r : ∀ y ∈ (P : Measure ℝ).support, y < (r40 : ℝ) / 40 := fun y hy =>
          checkSignedSupportRayPosWithTable_sound hP htbl hscale hrayP
            hnLo hnHi hA hatt hc_ray hq_ge hru_mem hbHi_mem hρ_hi hpos_β hy
        have hr_pos : 0 < (r40 : ℝ) / 40 := by
          by_cases hr0 : r40 = 0
          · subst hr0
            exfalso
            have hneg_all : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 := by
              filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
              have := hsupp_r y hy; norm_num at this; exact this.le
            have hpos2 := hP.pos_and_neg_secondMoment_pos.1
            unfold posSecondMoment at hpos2
            have hae0 : ∀ᵐ x ∂(P : Measure ℝ).restrict (Ioi 0), x ^ 2 ≤ 0 := by
              filter_upwards [ae_restrict_of_ae hneg_all,
                self_mem_ae_restrict measurableSet_Ioi] with x hx hpos_x
              exfalso; rw [mem_Ioi] at hpos_x; linarith
            linarith [integral_nonpos_of_ae hae0]
          · have : 0 < r40 := Nat.pos_of_ne_zero hr0
            positivity
        exact ⟨(r40 : ℝ) / 40, hrad_mem, hr_pos, fun y hy => (hsupp_r y hy).le⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact selectGenCellRposDI_withTable_sound hP htbl hscale hnLo hnHi hA hatt hc_ray hq_ge
          hru_v hρ_hi hβ_hi hfb_mem hrFb_pos hsupp_fb rest hrest

/-- Universal panel mean bound `halfAbsMean P ≤ √(p(1 - p))`, enclosed by `panelMuCapSInt`. -/
private theorem panelMuCapSInt_sound {pL pU : URat} {muCap : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hpL_v : pL.valid = true) (hpU_v : pU.valid = true)
    (hp_mem : (P (Ioi 0) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hcap : panelMuCapSInt pL pU = some muCap) :
    halfAbsMean P ≤ muCap.toReal := by
  unfold panelMuCapSInt at hcap; dsimp only at hcap
  set oneI := DInterval.ofNat 1
  set qtrI := DInterval.ofURat ⟨1, 4⟩
  set plI := DInterval.ofURat pL
  set puI := DInterval.ofURat pU
  set vLeft := DInterval.mul plI (DInterval.sub oneI plI)
  set vRight := DInterval.mul puI (DInterval.sub oneI puI)
  set vHiI : DInterval :=
    if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtrI
    else ⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
          SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩
  revert hcap
  cases hsq : DInterval.sqrtChecked vHiI <;> intro hcap
  · cases hcap
  · injection hcap with hmu_eq; subst hmu_eq
    set p := (P (Ioi 0) : ℝ)
    have hp_real : (P : Measure ℝ).real (Ioi 0) = p := (probMeasure_coe_eq_measureReal P (Ioi 0)).symm
    have hq_le : (P : Measure ℝ).real (Iio 0) ≤ 1 - p := by
      have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
        measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
      rw [measureReal_compl measurableSet_Ioi, probReal_univ, hp_real] at hmono
      exact hmono
    have hm2_pos := hP.halfAbsMean_sq_le_pos_prob_mul_second
    rw [hp_real] at hm2_pos
    have hm2_neg : halfAbsMean P ^ 2 ≤ (1 - p) * negSecondMoment P :=
      hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
        (mul_le_mul_of_nonneg_right hq_le hP.pos_and_neg_secondMoment_pos.2.le)
    have ha_sum : posSecondMoment P + negSecondMoment P = 1 := by
      rw [posSecondMoment_eq hP, negSecondMoment_eq hP]; ring
    have hp_oo := hP.real_positive_weight_mem_Ioo
    rw [hp_real] at hp_oo
    have hm2_pq : halfAbsMean P ^ 2 ≤ p * (1 - p) := by
      have h1 := mul_le_mul_of_nonneg_left hm2_pos (by linarith [hp_oo.2] : 0 ≤ 1 - p)
      have h2 := mul_le_mul_of_nonneg_left hm2_neg hp_oo.1.le
      nlinarith only [h1, h2, ha_sum]
    have hqtr_mem : qtrI.mem (1 / 4 : ℝ) := by
      simpa [qtrI, URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 4⟩) (by decide)
    have hvL_mem : vLeft.mem (pL.toReal * (1 - pL.toReal)) :=
      DInterval.mem_mul (DInterval.mem_ofURat hpL_v)
        (DInterval.mem_sub mem_one_natG (DInterval.mem_ofURat hpL_v))
    have hvR_mem : vRight.mem (pU.toReal * (1 - pU.toReal)) :=
      DInterval.mem_mul (DInterval.mem_ofURat hpU_v)
        (DInterval.mem_sub mem_one_natG (DInterval.mem_ofURat hpU_v))
    have hpq_qtr : p * (1 - p) ≤ 1 / 4 := by
      have : (p - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith only [this]
    have hvHi_ex : ∃ vHiR : ℝ, p * (1 - p) ≤ vHiR ∧ vHiI.mem vHiR := by
      dsimp only [vHiI]
      split_ifs with hmid
      · exact ⟨1 / 4, hpq_qtr, hqtr_mem⟩
      · have hmax_mem : (⟨SInt.max vLeft.lo vRight.lo, SInt.max vLeft.hi vRight.hi⟩ : DInterval).mem
            (max (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))) :=
          mem_maxDI_G hvL_mem hvR_mem
        have hmin_mem : (⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩ : DInterval).mem
            (min qtrI.hi.toReal (max (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal)))) :=
          mem_minDI_G (ptFA_mem qtrI.hi) hmax_mem
        refine ⟨_, le_min (hpq_qtr.trans hqtr_mem.2) ?_, hmin_mem⟩
        have hnot_mid : pU.toReal < 1 / 2 ∨ 1 / 2 < pL.toReal := by
          by_contra hboth
          push Not at hboth
          have hb1 : URat.leVal pL ⟨1, 2⟩ = true := by
            by_contra h1
            unfold URat.leVal at h1
            have hgt : 1 * pL.den < pL.num * 2 :=
              Nat.lt_of_not_le (fun h => h1 (Nat.ble_eq_true_of_le h))
            have hgtR : (1 : ℝ) * (pL.den : ℝ) < (pL.num : ℝ) * 2 := by exact_mod_cast hgt
            have hd_pos : (0 : ℝ) < pL.den := pL.den_pos_of_valid hpL_v
            have hdiv : (1 / 2 : ℝ) < pL.toReal := by
              unfold URat.toReal; rw [div_lt_div_iff₀ (by norm_num) hd_pos]; linarith
            linarith [hboth.2, hdiv]
          have hb2 : URat.leVal ⟨1, 2⟩ pU = true := by
            by_contra h2
            unfold URat.leVal at h2
            have hgt : pU.num * 2 < 1 * pU.den :=
              Nat.lt_of_not_le (fun h => h2 (Nat.ble_eq_true_of_le h))
            have hgtR : (pU.num : ℝ) * 2 < 1 * (pU.den : ℝ) := by exact_mod_cast hgt
            have hd_pos : (0 : ℝ) < pU.den := pU.den_pos_of_valid hpU_v
            have hdiv : pU.toReal < 1 / 2 := by
              unfold URat.toReal; rw [div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
            linarith [hboth.1, hdiv]
          simp [hb1, hb2] at hmid
        rcases hnot_mid with hpu_lt | hpl_gt
        · refine le_trans ?_ (le_max_right _ _)
          have hid : pU.toReal * (1 - pU.toReal) - p * (1 - p) =
              (pU.toReal - p) * (1 - p - pU.toReal) := by ring
          nlinarith only [hid, hp_mem.2, hpu_lt]
        · refine le_trans ?_ (le_max_left _ _)
          have hid : pL.toReal * (1 - pL.toReal) - p * (1 - p) =
              (p - pL.toReal) * (p + pL.toReal - 1) := by ring
          nlinarith only [hid, hp_mem.1, hpl_gt]
    obtain ⟨vHiR, hpq_le, hvHi_mem⟩ := hvHi_ex
    have hsq_mem := DInterval.mem_sqrtChecked hsq hvHi_mem
    have hm_le_sq : halfAbsMean P ≤ Real.sqrt (p * (1 - p)) := by
      rw [← Real.sqrt_sq hP.halfAbsMean_pos.le]
      exact Real.sqrt_le_sqrt hm2_pq
    exact (hm_le_sq.trans (Real.sqrt_le_sqrt hpq_le)).trans hsq_mem.2

/-- Soundness of `rectProductUpperSInt` on `[aL, aU] × [bL, bU]`. -/
private theorem rectProductUpperSInt_sound {aL aU bL bU : SInt} {x y : ℝ}
    (hx : x ∈ Icc aL.toReal aU.toReal) (hy : y ∈ Icc bL.toReal bU.toReal) :
    x * y ≤ (rectProductUpperSInt aL aU bL bU).toReal := by
  unfold rectProductUpperSInt
  simp only [SInt.toReal_max]
  have hp00 := (DInterval.mem_mul (ptFA_mem aL) (ptFA_mem bL)).2
  have hp01 := (DInterval.mem_mul (ptFA_mem aL) (ptFA_mem bU)).2
  have hp10 := (DInterval.mem_mul (ptFA_mem aU) (ptFA_mem bL)).2
  have hp11 := (DInterval.mem_mul (ptFA_mem aU) (ptFA_mem bU)).2
  have hstep_y : ∀ a : ℝ, a * y ≤ max (a * bL.toReal) (a * bU.toReal) := by
    intro a
    by_cases ha : 0 ≤ a
    · exact (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 (not_le.mp ha).le).trans (le_max_left _ _)
  have hstep_x : x * y ≤ max (aL.toReal * y) (aU.toReal * y) := by
    by_cases hy0 : 0 ≤ y
    · exact (mul_le_mul_of_nonneg_right hx.2 hy0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx.1 (not_le.mp hy0).le).trans (le_max_left _ _)
  exact hstep_x.trans (max_le
    ((hstep_y aL.toReal).trans ((max_le_max hp00 hp01).trans (le_max_left _ _)))
    ((hstep_y aU.toReal).trans ((max_le_max hp10 hp11).trans (le_max_right _ _))))

/-- Recursive induction step for `evalNegGapPot16Aux`. -/
private theorem evalNegGapPot16Aux_sound
    {Rpt rPt span vStarI r3Term rrHalf rPlusR : DInterval}
    {RmaxHi : SInt} {R r : ℝ}
    (hr_pos : 0 < r) (hrR : r ≤ R)
    (hR_eq : RmaxHi.toReal = R)
    (hvStar_mem : vStarI.mem (2 * (R + r) / 3))
    (hr3_mem : r3Term.mem (r ^ 3 * (2 * R - r)))
    (hrr_mem : rrHalf.mem (R * r / 2))
    (hrPR_mem : rPlusR.mem (R + r)) :
    ∀ (rem step : Nat) (v0 acc out : SInt),
      r ≤ v0.toReal → v0.toReal ≤ R → 0 ≤ acc.toReal →
      evalNegGapPot16Aux Rpt rPt span vStarI r3Term rrHalf rPlusR RmaxHi step rem v0 acc = some out →
      0 ≤ out.toReal ∧ (rem ≠ 0 →
        ∀ v ∈ Icc v0.toReal R, max (negGapPrimitive R r v / v ^ 2) 0 ≤ out.toReal)
  | 0, _, _, acc, out, _, _, hacc0, heq => by
      unfold evalNegGapPot16Aux at heq
      injection heq with hout; subst hout
      exact ⟨hacc0, fun hne => False.elim (hne rfl)⟩
  | rem' + 1, step, v0, acc, out, hv0_r, hv0_R, hacc0, heq => by
      unfold evalNegGapPot16Aux at heq
      set denV0 := DInterval.mulNat 12 (DInterval.sq (ptFA v0))
      by_cases hden : denV0.posGuard = true
      · simp only [hden, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
        set nextStep := Nat.add step 1
        set v1 : SInt :=
          if Nat.beq rem' 0 then RmaxHi
          else SInt.min RmaxHi
            (SInt.max v0 (DInterval.add rPt (DInterval.divNat (DInterval.mulNat nextStep span) 16)).lo)
        set vcI : DInterval :=
          ⟨SInt.min (SInt.max vStarI.lo v0) v1, SInt.min (SInt.max vStarI.hi v0) v1⟩
        set quadI := DInterval.sub
          (DInterval.sub (DInterval.divNat (DInterval.mul rPlusR vcI) 3)
            (DInterval.divNat (DInterval.sq vcI) 4))
          rrHalf
        set recI := DInterval.divPos r3Term denV0
        set subHi := SInt.maxZero (DInterval.add quadI recI).hi
        have hv0_pos : 0 < v0.toReal := hr_pos.trans_le hv0_r
        have hv1_bds : v0.toReal ≤ v1.toReal ∧ v1.toReal ≤ R := by
          dsimp [v1]; split_ifs with hrem0
          · exact ⟨hv0_R.trans_eq hR_eq.symm, hR_eq.le⟩
          · rw [SInt.toReal_min, SInt.toReal_max]
            exact ⟨le_min (hv0_R.trans_eq hR_eq.symm) (le_max_left _ _),
              (min_le_left _ _).trans hR_eq.le⟩
        have hsub0 : 0 ≤ subHi.toReal := by
          dsimp [subHi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
        have hacc_next0 : 0 ≤ (SInt.max acc subHi).toReal := by
          rw [SInt.toReal_max]; exact hacc0.trans (le_max_left _ _)
        have hih := evalNegGapPot16Aux_sound hr_pos hrR hR_eq hvStar_mem hr3_mem hrr_mem hrPR_mem
          rem' nextStep v1 (SInt.max acc subHi) out (hv0_r.trans hv1_bds.1) hv1_bds.2 hacc_next0 heq
        have hacc_le_out : (SInt.max acc subHi).toReal ≤ out.toReal := by
          clear hih
          -- Monotonicity of `acc` along `evalNegGapPot16Aux`:
          suffices hmono : ∀ (rm st : Nat) (vv ac ot : SInt),
              evalNegGapPot16Aux Rpt rPt span vStarI r3Term rrHalf rPlusR RmaxHi st rm vv ac = some ot →
              ac.toReal ≤ ot.toReal from hmono rem' nextStep v1 (SInt.max acc subHi) out heq
          intro rm
          induction rm with
          | zero =>
            intro _ _ ac ot h0; unfold evalNegGapPot16Aux at h0; injection h0 with h0'; subst h0'; exact le_rfl
          | succ rm' ih =>
            intro st vv ac ot hs
            unfold evalNegGapPot16Aux at hs
            by_cases hd' : (DInterval.mulNat 12 (DInterval.sq (ptFA vv))).posGuard = true
            · simp only [hd', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
              exact (le_max_left ac.toReal _).trans
                ((SInt.toReal_max ac _).symm.le.trans (ih _ _ _ _ hs))
            · simp only [hd', Bool.not_false, ↓reduceIte] at hs; cases hs
        have hsub_bound : ∀ v ∈ Icc v0.toReal v1.toReal,
            max (negGapPrimitive R r v / v ^ 2) 0 ≤ subHi.toReal := by
          intro v hv_sub
          have hprim := negGapPrimitive_div_sq_le_subinterval hr_pos hrR hv0_pos hv_sub
          set vc := min (max (2 * (R + r) / 3) v0.toReal) v1.toReal
          have hvc_mem : vcI.mem vc :=
            mem_minDI_G (mem_maxDI_G hvStar_mem (ptFA_mem v0)) (ptFA_mem v1)
          have hquad_mem := DInterval.mem_sub
            (DInterval.mem_sub
              (DInterval.mem_divNat (DInterval.mem_mul hrPR_mem hvc_mem) (by decide : 1 ≤ 3))
              (DInterval.mem_divNat (DInterval.mem_sq hvc_mem) (by decide : 1 ≤ 4)))
            hrr_mem
          have hden_mem : denV0.mem (12 * v0.toReal ^ 2) := by
            simpa [denV0] using DInterval.mem_mulNat 12 (DInterval.mem_sq (ptFA_mem v0))
          have hrec_mem := DInterval.mem_divPos hden hr3_mem hden_mem
          have hsum_hi := (DInterval.mem_add hquad_mem hrec_mem).2
          push_cast at hsum_hi
          dsimp [subHi]; rw [SInt.toReal_maxZero]
          refine max_le ((le_trans ?_ hsum_hi).trans (le_max_right 0 _)) (le_max_left 0 _)
          linarith only [hprim]
        refine ⟨hih.1, fun _ v hv => ?_⟩
        rcases le_or_gt v v1.toReal with hv_le1 | hv_gt1
        · exact (hsub_bound v ⟨hv.1, hv_le1⟩).trans
            ((le_max_right acc.toReal subHi.toReal).trans
              ((SInt.toReal_max acc subHi).symm.le.trans hacc_le_out))
        · cases rem' with
          | zero =>
            have hv1_eq : v1.toReal = R := by
              dsimp [v1]; exact hR_eq
            linarith only [hv.2, hv_gt1, hv1_eq]
          | succ r'' =>
            exact hih.2 (Nat.succ_ne_zero r'') v ⟨hv_gt1.le, hv.2⟩
      · simp only [hden, Bool.not_false, ↓reduceIte] at heq; cases heq

/-- Complete soundness of `evalNegGapPot16DI`. -/
theorem evalNegGapPot16DI_sound {RmaxHi rlS gamS : SInt}
    (heval : evalNegGapPot16DI RmaxHi rlS = some gamS) :
    0 < rlS.toReal ∧ 0 ≤ gamS.toReal ∧
      ∀ v ∈ Icc rlS.toReal RmaxHi.toReal,
        max (negGapPrimitive RmaxHi.toReal rlS.toReal v / v ^ 2) 0 ≤ gamS.toReal := by
  unfold evalNegGapPot16DI at heval
  by_cases hrl : SInt.blt SInt.zero rlS = true
  · simp only [hrl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hrl_pos : 0 < rlS.toReal := sint_blt_zero hrl
    by_cases hlt : SInt.blt RmaxHi rlS = true
    · simp only [hlt, ↓reduceIte] at heval
      injection heval with h0; subst h0
      rw [SInt.toReal_zero]
      refine ⟨hrl_pos, le_rfl, fun v hv => ?_⟩
      linarith only [(SInt.blt_iff_toReal_lt _ _).mp hlt, hv.1, hv.2]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at heval
      have hrR : rlS.toReal ≤ RmaxHi.toReal := by
        by_contra hgt
        exact hlt ((SInt.blt_iff_toReal_lt _ _).mpr (not_le.mp hgt))
      set R := RmaxHi.toReal
      set r := rlS.toReal
      have hvStar_mem : (DInterval.divNat (DInterval.mulNat 2
          (DInterval.add (ptFA RmaxHi) (ptFA rlS))) 3).mem (2 * (R + r) / 3) := by
        have hm := DInterval.mem_divNat
          (DInterval.mem_mulNat 2 (DInterval.mem_add (ptFA_mem RmaxHi) (ptFA_mem rlS)))
          (by decide : 1 ≤ 3)
        push_cast at hm; exact hm
      have hr3_mem : (DInterval.mul (DInterval.pow (ptFA rlS) 3)
          (DInterval.sub (DInterval.mulNat 2 (ptFA RmaxHi)) (ptFA rlS))).mem
          (r ^ 3 * (2 * R - r)) := by
        have hm := DInterval.mem_mul (DInterval.mem_pow (ptFA_mem rlS) 3)
          (DInterval.mem_sub (DInterval.mem_mulNat 2 (ptFA_mem RmaxHi)) (ptFA_mem rlS))
        push_cast at hm; exact hm
      have hrr_mem : (DInterval.divNat (DInterval.mul (ptFA RmaxHi) (ptFA rlS)) 2).mem (R * r / 2) := by
        have hm := DInterval.mem_divNat (DInterval.mem_mul (ptFA_mem RmaxHi) (ptFA_mem rlS))
          (by decide : 1 ≤ 2)
        push_cast at hm; exact hm
      have hrPR_mem : (DInterval.add (ptFA RmaxHi) (ptFA rlS)).mem (R + r) :=
        DInterval.mem_add (ptFA_mem RmaxHi) (ptFA_mem rlS)
      have haux := evalNegGapPot16Aux_sound hrl_pos hrR rfl hvStar_mem hr3_mem hrr_mem hrPR_mem
        16 0 rlS SInt.zero gamS le_rfl hrR (by rw [SInt.toReal_zero]) heval
      exact ⟨hrl_pos, haux.1, haux.2 (by decide)⟩
  · simp only [hrl, Bool.not_false, ↓reduceIte] at heval; cases heval

/-! ## 3. 2/3-Corner Phase-Quadratic & Signed-Root Soundness (`evalAllQuadCorners1011_sound`) -/

/-- Evaluates a `BoxQuadSInt` at raw threshold `H : ℝ`. -/
def boxQuadVal (q : BoxQuadSInt) (H : ℝ) : ℝ :=
  q.a.toReal + (if 0 ≤ H then q.fPlus.toReal else q.fMinus.toReal) * |H| -
    q.qBudget.toReal * H ^ 2

private theorem quad_root_upper_of_nonpos {q b a u : ℝ}
    (hq : 0 < q) (_hb : 0 ≤ b) (ha : 0 ≤ a) (_hu : 0 ≤ u)
    (hineq : q * u ^ 2 - b * u - a ≤ 0) :
    u ≤ (b + Real.sqrt (b ^ 2 + 4 * q * a)) / (2 * q) := by
  have hsq : (2 * q * u - b) ^ 2 ≤ b ^ 2 + 4 * q * a := by
    nlinarith only [hineq, hq]
  have hrt : 2 * q * u - b ≤ Real.sqrt (b ^ 2 + 4 * q * a) :=
    (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs]))
  rw [le_div_iff₀ (by positivity)]
  linarith only [hrt]

set_option maxHeartbeats 800000 in
/-- Soundness of `evalOneQuadCorner1011` at a real `c_pt ≥ 0` enclosed by `cI`. -/
private theorem evalOneQuadCorner1011_sound
    {P : ProbabilityMeasure ℝ} {N n : Nat} {H c_pt : ℝ}
    {KI cI : DInterval}
    {c40974Hi phloS rlS glTermS qExtraS dlowerS kLoS kHiS uloS uhiS AS kfS sfS : SInt}
    {valC budC hmHi hpHi : SInt} {qc : BoxQuadSInt}
    (_hN_pos : 0 < N)
    (hc_nn : 0 ≤ c_pt) (hc_mem : cI.mem c_pt)
    (hrl_pos : 0 < rlS.toReal) (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hphlo_nn : 0 ≤ phloS.toReal)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLoS.toReal kHiS.toReal)
    (hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal)
    (hAS_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ AS.toReal)
    (hgl_term : glTermS.toReal ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (_hsf_nn : 0 ≤ sfS.toReal)
    (hf_pair : |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H|)
    (_hdlower_nn : 0 ≤ dlowerS.toReal)
    (hev : evalOneQuadCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS dlowerS
      kLoS kHiS uloS uhiS AS kfS sfS cI = some (valC, budC, qc, hmHi, hpHi)) :
    conservationRemainder P n H c_pt ≤ valC.toReal ∧
    (∀ ch_pt : ℝ,
      KI.lo.toReal * rlS.toReal ≤ ch_pt ∧
      (N : ℝ) * (cI.lo.toReal - c40974Hi.toReal) * rlS.toReal ≤ ch_pt →
      conservationRemainder P n H c_pt - qExtraS.toReal * H ^ 2 - ch_pt ≤ boxQuadVal qc H ∧
      conservationRemainder P n H c_pt - qExtraS.toReal * H ^ 2 - ch_pt ≤ budC.toReal ∧
      ((997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
          conservationRemainder P n H c_pt - qExtraS.toReal * H ^ 2 - ch_pt →
        -hmHi.toReal ≤ H ∧ H ≤ hpHi.toReal)) := by
  unfold evalOneQuadCorner1011 at hev
  obtain ⟨hgOk, hev⟩ := cond_none_eq_some hev
  rw [Bool.and_eq_true] at hgOk
  obtain ⟨sqM, hsqM, hev⟩ := Option.bind_eq_some_iff.mp hev
  obtain ⟨sqP, hsqP, hev⟩ := Option.bind_eq_some_iff.mp hev
  injection hev with htup
  rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
  rcases Prod.mk.inj htup2 with ⟨rfl, htup3⟩
  rcases Prod.mk.inj htup3 with ⟨rfl, htup4⟩
  rcases Prod.mk.inj htup4 with ⟨rfl, rfl⟩
  set twoFifthsI := DInterval.ofURat ⟨2, 5⟩
  set linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
  set linTot := SInt.add linHi sfS
  set ckHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA kHiS)).hi
    (DInterval.mul (ptFA cI.hi) (ptFA kHiS)).hi
  set puHi := SInt.max (DInterval.mul (ptFA phloS) (ptFA uhiS)).hi
    (DInterval.mul twoFifthsI (ptFA uhiS)).hi
  set fPlusS := SInt.add (SInt.add ckHi puHi) sfS
  set nckHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA (SInt.negate kLoS))).hi
    (DInterval.mul (ptFA cI.hi) (ptFA (SInt.negate kLoS))).hi
  set npuHi := SInt.max (DInterval.mul (ptFA phloS) (ptFA (SInt.negate uloS))).hi
    (DInterval.mul twoFifthsI (ptFA (SInt.negate uloS))).hi
  set fMinusS := SInt.add (SInt.add nckHi npuHi) sfS
  set qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
  set qbLo := SInt.add qLo qExtraS
  set cAHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA AS)).hi
    (DInterval.mul (ptFA cI.hi) (ptFA AS)).hi
  set chLo := SInt.max KI.lo
    (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
  set chTermLo := (DInterval.mul (ptFA chLo) (ptFA rlS)).lo
  set constHi := SInt.add kfS cAHi
  set aQuadHi := SInt.sub constHi chTermLo
  set dFloorTermLo :=
    (DInterval.mul (DInterval.ofURat ⟨Nat.mul 997 N, 15000⟩) (ptFA dlowerS)).lo
  set aPhaseHi := SInt.sub aQuadHi dFloorTermLo
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hqLo_pos : 0 < qLo.toReal := sint_blt_zero hgOk.1
  have hqbLo_pos : 0 < qbLo.toReal := sint_blt_zero hgOk.2
  have h25_mem : twoFifthsI.mem (2 / 5 : ℝ) := by
    simpa [twoFifthsI, URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
  have hq_act : qLo.toReal ≤ c_pt * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 := by
    have hm := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem rlS))
      (ptFA_mem glTermS)).1
    have hc_rl : cI.lo.toReal * rlS.toReal ≤ c_pt * thirdAbsoluteMoment P :=
      (mul_le_mul_of_nonneg_right hc_mem.1 hrl_pos.le).trans
        (mul_le_mul_of_nonneg_left hρ_lo hc_nn)
    linarith only [hm, hc_rl, hgl_term]
  have hqb_act : qbLo.toReal ≤
      c_pt * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 + qExtraS.toReal := by
    dsimp [qbLo]; rw [SInt.toReal_add]; linarith only [hq_act]
  have hcA_ge : c_pt * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤
      cAHi.toReal := by
    have h1 := mul_le_mul_of_nonneg_left hAS_bound hc_nn
    dsimp [cAHi]; rw [SInt.toReal_max]
    have hm1 := (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem AS)).2
    have hm2 := (DInterval.mem_mul (ptFA_mem cI.hi) (ptFA_mem AS)).2
    refine h1.trans ?_
    by_cases hAS0 : 0 ≤ AS.toReal
    · exact (mul_le_mul_of_nonneg_right hc_mem.2 hAS0).trans (hm2.trans (le_max_right _ _))
    · exact (mul_le_mul_of_nonpos_right hc_mem.1 (not_le.mp hAS0).le).trans
        (hm1.trans (le_max_left _ _))
  have hlin_signed : H * (c_pt * k1Moment P + φ * supportGapOmega P) + sfS.toReal * |H| ≤
      (if 0 ≤ H then fPlusS.toReal else fMinusS.toReal) * |H| := by
    have hφ_nn : 0 ≤ φ := hphlo_nn.trans hφ_mem.1
    by_cases hH0 : 0 ≤ H
    · simp only [hH0, ↓reduceIte, abs_of_nonneg hH0]
      have hck : c_pt * k1Moment P ≤ ckHi.toReal := by
        have h1 := mul_le_mul_of_nonneg_left hk1_mem.2 hc_nn
        dsimp [ckHi]; rw [SInt.toReal_max]
        have hm1 := (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem kHiS)).2
        have hm2 := (DInterval.mem_mul (ptFA_mem cI.hi) (ptFA_mem kHiS)).2
        refine h1.trans ?_
        by_cases hk0 : 0 ≤ kHiS.toReal
        · exact (mul_le_mul_of_nonneg_right hc_mem.2 hk0).trans (hm2.trans (le_max_right _ _))
        · exact (mul_le_mul_of_nonpos_right hc_mem.1 (not_le.mp hk0).le).trans
            (hm1.trans (le_max_left _ _))
      have hpu : φ * supportGapOmega P ≤ puHi.toReal := by
        have h1 := mul_le_mul_of_nonneg_left hu_mem.2 hφ_nn
        dsimp [puHi]; rw [SInt.toReal_max]
        have hm1 := (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem uhiS)).2
        have hm2 := (DInterval.mem_mul h25_mem (ptFA_mem uhiS)).2
        refine h1.trans ?_
        by_cases hu0 : 0 ≤ uhiS.toReal
        · exact (mul_le_mul_of_nonneg_right hφ_mem.2 hu0).trans (hm2.trans (le_max_right _ _))
        · exact (mul_le_mul_of_nonpos_right hφ_mem.1 (not_le.mp hu0).le).trans
            (hm1.trans (le_max_left _ _))
      have hfP_eq : fPlusS.toReal = ckHi.toReal + puHi.toReal + sfS.toReal := by
        dsimp [fPlusS]; rw [SInt.toReal_add, SInt.toReal_add]
      rw [hfP_eq]
      have hmH := mul_le_mul_of_nonneg_left (add_le_add hck hpu) hH0
      linarith only [hmH, show H * (ckHi.toReal + puHi.toReal) + sfS.toReal * H =
        (ckHi.toReal + puHi.toReal + sfS.toReal) * H by ring]
    · have hH_neg : H < 0 := not_le.mp hH0
      simp only [hH0, ↓reduceIte, abs_of_neg hH_neg]
      have hnck : -(c_pt * k1Moment P) ≤ nckHi.toReal := by
        have h1 : c_pt * (-k1Moment P) ≤ c_pt * (-kLoS.toReal) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hk1_mem.1) hc_nn
        dsimp [nckHi]; rw [SInt.toReal_max]
        have hm1 := (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem (SInt.negate kLoS))).2
        have hm2 := (DInterval.mem_mul (ptFA_mem cI.hi) (ptFA_mem (SInt.negate kLoS))).2
        rw [SInt.toReal_negate] at hm1 hm2
        refine (by linarith only [h1] : -(c_pt * k1Moment P) ≤ c_pt * (-kLoS.toReal)).trans ?_
        by_cases hk0 : 0 ≤ -kLoS.toReal
        · exact (mul_le_mul_of_nonneg_right hc_mem.2 hk0).trans (hm2.trans (le_max_right _ _))
        · exact (mul_le_mul_of_nonpos_right hc_mem.1 (not_le.mp hk0).le).trans
            (hm1.trans (le_max_left _ _))
      have hnpu : -(φ * supportGapOmega P) ≤ npuHi.toReal := by
        have h1 : φ * (-supportGapOmega P) ≤ φ * (-uloS.toReal) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hu_mem.1) hφ_nn
        dsimp [npuHi]; rw [SInt.toReal_max]
        have hm1 := (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem (SInt.negate uloS))).2
        have hm2 := (DInterval.mem_mul h25_mem (ptFA_mem (SInt.negate uloS))).2
        rw [SInt.toReal_negate] at hm1 hm2
        refine (by linarith only [h1] : -(φ * supportGapOmega P) ≤ φ * (-uloS.toReal)).trans ?_
        by_cases hu0 : 0 ≤ -uloS.toReal
        · exact (mul_le_mul_of_nonneg_right hφ_mem.2 hu0).trans (hm2.trans (le_max_right _ _))
        · exact (mul_le_mul_of_nonpos_right hφ_mem.1 (not_le.mp hu0).le).trans
            (hm1.trans (le_max_left _ _))
      have hfM_eq : fMinusS.toReal = nckHi.toReal + npuHi.toReal + sfS.toReal := by
        dsimp [fMinusS]; rw [SInt.toReal_add, SInt.toReal_add]
      rw [hfM_eq]
      have hmH := mul_le_mul_of_nonneg_right (add_le_add hnck hnpu) (neg_pos.mpr hH_neg).le
      linarith only [hmH,
        show H * (c_pt * k1Moment P + φ * supportGapOmega P) =
          (-(c_pt * k1Moment P) + -(φ * supportGapOmega P)) * (-H) by ring,
        show (nckHi.toReal + npuHi.toReal) * (-H) + sfS.toReal * (-H) =
          (nckHi.toReal + npuHi.toReal + sfS.toReal) * (-H) by ring]
  have hlin_abs : H * (c_pt * k1Moment P + φ * supportGapOmega P) + sfS.toReal * |H| ≤
      linTot.toReal * |H| := by
    have hcorner := linCornerMaxSInt_sound (klS := kLoS) (kuS := kHiS)
      (uloS := uloS) (uhiS := uhiS) hc_nn hc_mem hphlo_nn
    have hbilin : |c_pt * k1Moment P + φ * supportGapOmega P| ≤ linHi.toReal := by
      -- Convexity of `|c_pt * k + ph * u|` in `k ∈ [kLo, kHi]`, `ph ∈ [phlo, 2/5]`, `u ∈ [ulo, uhi]`:
      have step_u : ∀ k ph : ℝ, ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ) →
          k ∈ ({kLoS.toReal, kHiS.toReal} : Set ℝ) →
          |c_pt * k + ph * supportGapOmega P| ≤ linHi.toReal := by
        intro k ph hph hk
        have hph0 : 0 ≤ ph := by rcases hph with rfl | rfl <;> [exact hphlo_nn; norm_num]
        have hl := hcorner k hk ph hph uloS.toReal (Or.inl rfl)
        have hr := hcorner k hk ph hph uhiS.toReal (Or.inr rfl)
        exact abs_le.mpr ⟨by nlinarith [hu_mem.1, hph0, (abs_le.mp hl).1],
          by nlinarith [hu_mem.2, hph0, (abs_le.mp hr).2]⟩
      have step_ph : ∀ k : ℝ, k ∈ ({kLoS.toReal, kHiS.toReal} : Set ℝ) →
          |c_pt * k + φ * supportGapOmega P| ≤ linHi.toReal := by
        intro k hk
        have hl := step_u k phloS.toReal (Or.inl rfl) hk
        have hr := step_u k (2 / 5) (Or.inr rfl) hk
        rcases le_total 0 (supportGapOmega P) with hu0 | hu0
        · exact abs_le.mpr ⟨by nlinarith [hφ_mem.1, hu0, (abs_le.mp hl).1],
            by nlinarith [hφ_mem.2, hu0, (abs_le.mp hr).2]⟩
        · exact abs_le.mpr ⟨by nlinarith [hφ_mem.2, hu0, (abs_le.mp hr).1],
            by nlinarith [hφ_mem.1, hu0, (abs_le.mp hl).2]⟩
      have hl := step_ph kLoS.toReal (Or.inl rfl)
      have hr := step_ph kHiS.toReal (Or.inr rfl)
      exact abs_le.mpr ⟨by nlinarith [hk1_mem.1, hc_nn, (abs_le.mp hl).1],
        by nlinarith [hk1_mem.2, hc_nn, (abs_le.mp hr).2]⟩
    have hprod : H * (c_pt * k1Moment P + φ * supportGapOmega P) ≤ linHi.toReal * |H| := by
      calc H * (c_pt * k1Moment P + φ * supportGapOmega P)
          ≤ |H * (c_pt * k1Moment P + φ * supportGapOmega P)| := le_abs_self _
        _ = |c_pt * k1Moment P + φ * supportGapOmega P| * |H| := by rw [abs_mul, mul_comm]
        _ ≤ linHi.toReal * |H| := mul_le_mul_of_nonneg_right hbilin (abs_nonneg H)
    dsimp [linTot]; rw [SInt.toReal_add]; linarith only [hprod]
  have hcons_quad_raw : conservationRemainder P n H c_pt ≤
      constHi.toReal + linTot.toReal * |H| - qLo.toReal * H ^ 2 := by
    unfold conservationRemainder
    change c_pt * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
      H * (c_pt * k1Moment P + φ * supportGapOmega P) -
      H ^ 2 * (c_pt * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) +
      fourierRemainderE P n H ≤ _
    have hcH : constHi.toReal = kfS.toReal + cAHi.toReal := SInt.toReal_add _ _
    have hrem : fourierRemainderE P n H ≤ kfS.toReal + sfS.toReal * |H| :=
      (le_abs_self _).trans hf_pair
    have hq_H2 := mul_le_mul_of_nonneg_left hq_act (sq_nonneg H)
    linarith only [hcA_ge, hlin_abs, hrem, hq_H2, hcH]
  have hcons_signed : conservationRemainder P n H c_pt - qExtraS.toReal * H ^ 2 ≤
      constHi.toReal + (if 0 ≤ H then fPlusS.toReal else fMinusS.toReal) * |H| -
        qbLo.toReal * H ^ 2 := by
    unfold conservationRemainder
    change c_pt * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
      H * (c_pt * k1Moment P + φ * supportGapOmega P) -
      H ^ 2 * (c_pt * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) +
      fourierRemainderE P n H - qExtraS.toReal * H ^ 2 ≤ _
    have hcH : constHi.toReal = kfS.toReal + cAHi.toReal := SInt.toReal_add _ _
    have hrem : fourierRemainderE P n H ≤ kfS.toReal + sfS.toReal * |H| :=
      (le_abs_self _).trans hf_pair
    have hqb_H2 := mul_le_mul_of_nonneg_left hqb_act (sq_nonneg H)
    linarith only [hcA_ge, hlin_signed, hrem, hqb_H2, hcH]
  have hcons_bud_raw : conservationRemainder P n H c_pt - qExtraS.toReal * H ^ 2 ≤
      constHi.toReal + linTot.toReal * |H| - qbLo.toReal * H ^ 2 := by
    unfold conservationRemainder
    change c_pt * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) +
      H * (c_pt * k1Moment P + φ * supportGapOmega P) -
      H ^ 2 * (c_pt * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) +
      fourierRemainderE P n H - qExtraS.toReal * H ^ 2 ≤ _
    have hcH : constHi.toReal = kfS.toReal + cAHi.toReal := SInt.toReal_add _ _
    have hrem : fourierRemainderE P n H ≤ kfS.toReal + sfS.toReal * |H| :=
      (le_abs_self _).trans hf_pair
    have hqb_H2 := mul_le_mul_of_nonneg_left hqb_act (sq_nonneg H)
    linarith only [hcA_ge, hlin_abs, hrem, hqb_H2, hcH]
  have h4q_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqLo_pos
  have h4qb_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqbLo_pos
  have h4q_mem : (DInterval.mulNat 4 (ptFA qLo)).mem (4 * qLo.toReal) := by
    simpa using DInterval.mem_mulNat 4 (ptFA_mem qLo)
  have h4qb_mem : (DInterval.mulNat 4 (ptFA qbLo)).mem (4 * qbLo.toReal) := by
    simpa using DInterval.mem_mulNat 4 (ptFA_mem qbLo)
  have hdiv_q : linTot.toReal ^ 2 / (4 * qLo.toReal) ≤
      (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qLo))).hi.toReal :=
    (DInterval.mem_divPos h4q_pg (DInterval.mem_sq (ptFA_mem linTot)) h4q_mem).2
  have hdiv_qb : linTot.toReal ^ 2 / (4 * qbLo.toReal) ≤
      (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qbLo))).hi.toReal :=
    (DInterval.mem_divPos h4qb_pg (DInterval.mem_sq (ptFA_mem linTot)) h4qb_mem).2
  have hpeak_q : linTot.toReal * |H| - qLo.toReal * H ^ 2 ≤
      linTot.toReal ^ 2 / (4 * qLo.toReal) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs H]
    nlinarith only [sq_nonneg (2 * qLo.toReal * |H| - linTot.toReal)]
  have hpeak_qb : linTot.toReal * |H| - qbLo.toReal * H ^ 2 ≤
      linTot.toReal ^ 2 / (4 * qbLo.toReal) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs H]
    nlinarith only [sq_nonneg (2 * qbLo.toReal * |H| - linTot.toReal)]
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_add]
    linarith only [hcons_quad_raw, hpeak_q, hdiv_q]
  · intro ch_pt ⟨hchK, hchN⟩
    have hchLo_le : chLo.toReal * rlS.toReal ≤ ch_pt := by
      dsimp [chLo]; rw [SInt.toReal_max]
      have hsubN := (DInterval.mem_mulNat N
        (DInterval.mem_sub (ptFA_mem cI.lo) (ptFA_mem c40974Hi))).1
      have hmN := (mul_le_mul_of_nonneg_right hsubN hrl_pos.le).trans hchN
      by_cases hcmp : KI.lo.toReal ≤
          (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo.toReal
      · rwa [max_eq_right hcmp]
      · rwa [max_eq_left (not_le.mp hcmp).le]
    have hchTerm_le : chTermLo.toReal ≤ ch_pt :=
      (DInterval.mem_mul (ptFA_mem chLo) (ptFA_mem rlS)).1.trans hchLo_le
    have haQuad_eq : aQuadHi.toReal = constHi.toReal - chTermLo.toReal := SInt.toReal_sub _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold boxQuadVal; dsimp only
      linarith only [hcons_signed, hchTerm_le, haQuad_eq]
    · rw [SInt.toReal_add]
      linarith only [hcons_bud_raw, hpeak_qb, hdiv_qb, hchTerm_le, haQuad_eq]
    · intro hdFloor
      have hdFl_le : dFloorTermLo.toReal ≤ (997 * (N : ℝ) / 15000) * dlowerS.toReal := by
        have hv : (⟨Nat.mul 997 N, 15000⟩ : URat).valid = true := rfl
        have hm := DInterval.mem_ofURat (q := ⟨Nat.mul 997 N, 15000⟩) hv
        unfold URat.toReal at hm; simp only [Nat.mul_eq] at hm; push_cast at hm
        exact (DInterval.mem_mul hm (ptFA_mem dlowerS)).1
      have haPh_eq : aPhaseHi.toReal = aQuadHi.toReal - dFloorTermLo.toReal := SInt.toReal_sub _ _
      have haM0 : 0 ≤ (SInt.maxZero aPhaseHi).toReal := by
        rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      have haPh_le : aPhaseHi.toReal ≤ (SInt.maxZero aPhaseHi).toReal := by
        rw [SInt.toReal_maxZero]; exact le_max_right 0 _
      have h2qb_pg := posGuard_mulNat_pt (by decide : 1 ≤ 2) hqbLo_pos
      have h2qb_mem : (DInterval.mulNat 2 (ptFA qbLo)).mem (2 * qbLo.toReal) := by
        simpa using DInterval.mem_mulNat 2 (ptFA_mem qbLo)
      by_cases hH0 : 0 ≤ H
      · have hfP0 : 0 ≤ (SInt.maxZero fPlusS).toReal := by
          rw [SInt.toReal_maxZero]; exact le_max_left 0 _
        have hfP_le : fPlusS.toReal ≤ (SInt.maxZero fPlusS).toReal := by
          rw [SInt.toReal_maxZero]; exact le_max_right 0 _
        have hineq : qbLo.toReal * H ^ 2 - (SInt.maxZero fPlusS).toReal * H -
            (SInt.maxZero aPhaseHi).toReal ≤ 0 := by
          simp only [hH0, ↓reduceIte, abs_of_nonneg hH0] at hcons_signed
          have hmF := mul_le_mul_of_nonneg_right hfP_le hH0
          linarith only [hdFloor, hdFl_le, hcons_signed, hchTerm_le, haQuad_eq, haPh_eq, haPh_le, hmF]
        have hroot := quad_root_upper_of_nonpos hqbLo_pos hfP0 haM0 hH0 hineq
        have hdisc_mem : (DInterval.add (DInterval.sq (ptFA (SInt.maxZero fPlusS)))
            (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))).mem
            ((SInt.maxZero fPlusS).toReal ^ 2 + 4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal) := by
          have hm := DInterval.mem_add (DInterval.mem_sq (ptFA_mem (SInt.maxZero fPlusS)))
            (DInterval.mem_mulNat 4
              (DInterval.mem_mul (ptFA_mem qbLo) (ptFA_mem (SInt.maxZero aPhaseHi))))
          push_cast at hm
          simpa [mul_assoc] using hm
        have hsqP_mem := DInterval.mem_sqrtChecked hsqP hdisc_mem
        have hdivP := (DInterval.mem_divPos h2qb_pg
          (DInterval.mem_add (ptFA_mem (SInt.maxZero fPlusS)) (ptFA_mem sqP.hi)) h2qb_mem).2
        have hhp_ge : ((SInt.maxZero fPlusS).toReal +
            Real.sqrt ((SInt.maxZero fPlusS).toReal ^ 2 +
              4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal)) / (2 * qbLo.toReal) ≤
            (DInterval.divPos
              (DInterval.add (ptFA (SInt.maxZero fPlusS)) (ptFA sqP.hi))
              (DInterval.mulNat 2 (ptFA qbLo))).hi.toReal :=
          (div_le_div_of_nonneg_right (add_le_add le_rfl hsqP_mem.2) (by positivity)).trans hdivP
        have hhm_nn : 0 ≤ (DInterval.divPos
            (DInterval.add (ptFA (SInt.maxZero fMinusS)) (ptFA sqM.hi))
            (DInterval.mulNat 2 (ptFA qbLo))).hi.toReal := by
          have hfM0 : 0 ≤ (SInt.maxZero fMinusS).toReal := by
            rw [SInt.toReal_maxZero]; exact le_max_left 0 _
          have hdiscM_mem : (DInterval.add (DInterval.sq (ptFA (SInt.maxZero fMinusS)))
              (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))).mem
              ((SInt.maxZero fMinusS).toReal ^ 2 + 4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal) := by
            have hm := DInterval.mem_add (DInterval.mem_sq (ptFA_mem (SInt.maxZero fMinusS)))
              (DInterval.mem_mulNat 4
                (DInterval.mem_mul (ptFA_mem qbLo) (ptFA_mem (SInt.maxZero aPhaseHi))))
            push_cast at hm; simpa [mul_assoc] using hm
          have hsqM_mem := DInterval.mem_sqrtChecked hsqM hdiscM_mem
          have hdivM := (DInterval.mem_divPos h2qb_pg
            (DInterval.mem_add (ptFA_mem (SInt.maxZero fMinusS)) (ptFA_mem sqM.hi)) h2qb_mem).2
          have hnum0 : 0 ≤ (SInt.maxZero fMinusS).toReal + sqM.hi.toReal :=
            add_nonneg hfM0 ((Real.sqrt_nonneg _).trans hsqM_mem.2)
          exact (div_nonneg hnum0 (by positivity)).trans hdivM
        exact ⟨by linarith only [hH0, hhm_nn], hroot.trans hhp_ge⟩
      · have hH_neg : H < 0 := not_le.mp hH0
        have hu_pos : 0 ≤ -H := (neg_pos.mpr hH_neg).le
        have hfM0 : 0 ≤ (SInt.maxZero fMinusS).toReal := by
          rw [SInt.toReal_maxZero]; exact le_max_left 0 _
        have hfM_le : fMinusS.toReal ≤ (SInt.maxZero fMinusS).toReal := by
          rw [SInt.toReal_maxZero]; exact le_max_right 0 _
        have hineq : qbLo.toReal * (-H) ^ 2 - (SInt.maxZero fMinusS).toReal * (-H) -
            (SInt.maxZero aPhaseHi).toReal ≤ 0 := by
          simp only [hH0, ↓reduceIte, abs_of_neg hH_neg] at hcons_signed
          have hmF := mul_le_mul_of_nonneg_right hfM_le hu_pos
          have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
          rw [hsq_neg]
          linarith only [hdFloor, hdFl_le, hcons_signed, hchTerm_le, haQuad_eq, haPh_eq, haPh_le, hmF]
        have hroot := quad_root_upper_of_nonpos hqbLo_pos hfM0 haM0 hu_pos hineq
        have hdiscM_mem : (DInterval.add (DInterval.sq (ptFA (SInt.maxZero fMinusS)))
            (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))).mem
            ((SInt.maxZero fMinusS).toReal ^ 2 + 4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal) := by
          have hm := DInterval.mem_add (DInterval.mem_sq (ptFA_mem (SInt.maxZero fMinusS)))
            (DInterval.mem_mulNat 4
              (DInterval.mem_mul (ptFA_mem qbLo) (ptFA_mem (SInt.maxZero aPhaseHi))))
          push_cast at hm; simpa [mul_assoc] using hm
        have hsqM_mem := DInterval.mem_sqrtChecked hsqM hdiscM_mem
        have hdivM := (DInterval.mem_divPos h2qb_pg
          (DInterval.mem_add (ptFA_mem (SInt.maxZero fMinusS)) (ptFA_mem sqM.hi)) h2qb_mem).2
        have hhm_ge : ((SInt.maxZero fMinusS).toReal +
            Real.sqrt ((SInt.maxZero fMinusS).toReal ^ 2 +
              4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal)) / (2 * qbLo.toReal) ≤
            (DInterval.divPos
              (DInterval.add (ptFA (SInt.maxZero fMinusS)) (ptFA sqM.hi))
              (DInterval.mulNat 2 (ptFA qbLo))).hi.toReal :=
          (div_le_div_of_nonneg_right (add_le_add le_rfl hsqM_mem.2) (by positivity)).trans hdivM
        have hhp_nn : 0 ≤ (DInterval.divPos
            (DInterval.add (ptFA (SInt.maxZero fPlusS)) (ptFA sqP.hi))
            (DInterval.mulNat 2 (ptFA qbLo))).hi.toReal := by
          have hfP0 : 0 ≤ (SInt.maxZero fPlusS).toReal := by
            rw [SInt.toReal_maxZero]; exact le_max_left 0 _
          have hdiscP_mem : (DInterval.add (DInterval.sq (ptFA (SInt.maxZero fPlusS)))
              (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))).mem
              ((SInt.maxZero fPlusS).toReal ^ 2 + 4 * qbLo.toReal * (SInt.maxZero aPhaseHi).toReal) := by
            have hm := DInterval.mem_add (DInterval.mem_sq (ptFA_mem (SInt.maxZero fPlusS)))
              (DInterval.mem_mulNat 4
                (DInterval.mem_mul (ptFA_mem qbLo) (ptFA_mem (SInt.maxZero aPhaseHi))))
            push_cast at hm; simpa [mul_assoc] using hm
          have hsqP_mem := DInterval.mem_sqrtChecked hsqP hdiscP_mem
          have hdivP := (DInterval.mem_divPos h2qb_pg
            (DInterval.mem_add (ptFA_mem (SInt.maxZero fPlusS)) (ptFA_mem sqP.hi)) h2qb_mem).2
          have hnum0 : 0 ≤ (SInt.maxZero fPlusS).toReal + sqP.hi.toReal :=
            add_nonneg hfP0 ((Real.sqrt_nonneg _).trans hsqP_mem.2)
          exact (div_nonneg hnum0 (by positivity)).trans hdivP
        have hH_ge : -(DInterval.divPos
            (DInterval.add (ptFA (SInt.maxZero fMinusS)) (ptFA sqM.hi))
            (DInterval.mulNat 2 (ptFA qbLo))).hi.toReal ≤ H := by
          linarith only [hroot, hhm_ge]
        exact ⟨hH_ge, by linarith only [hH_neg, hhp_nn]⟩

/-- Affine interpolation lemma on `[cL, cR]` for `conservationRemainder P n H c - qEx * H^2 - (α + β * c)`. -/
private theorem affine_c_max_of_mem_Icc {P : ProbabilityMeasure ℝ} {n : Nat} {H qEx α β cL cR c : ℝ}
    (hc : c ∈ Icc cL cR) :
    conservationRemainder P n H c ≤
      max (conservationRemainder P n H cL) (conservationRemainder P n H cR) ∧
    conservationRemainder P n H c - qEx * H ^ 2 - (α + β * c) ≤
      max (conservationRemainder P n H cL - qEx * H ^ 2 - (α + β * cL))
        (conservationRemainder P n H cR - qEx * H ^ 2 - (α + β * cR)) := by
  rcases eq_or_lt_of_le (hc.1.trans hc.2) with hLR_eq | hLR_lt
  · have hc_eq : c = cL := le_antisymm (hc.2.trans hLR_eq.symm.le) hc.1
    subst hc_eq; exact ⟨le_max_left _ _, le_max_left _ _⟩
  · set t := (c - cL) / (cR - cL)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc.1) (sub_pos.mpr hLR_lt).le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (sub_pos.mpr hLR_lt)).mpr (sub_le_sub_right hc.2 cL)
      linarith only [this]
    have hsum1 : (1 - t) + t = 1 := by ring
    have hc_conv : (1 - t) * cL + t * cR = c := by
      dsimp [t]; field_simp [(sub_pos.mpr hLR_lt).ne']; ring
    have haff1 : conservationRemainder P n H c =
        (1 - t) * conservationRemainder P n H cL + t * conservationRemainder P n H cR := by
      unfold conservationRemainder
      rw [← hc_conv]; ring
    have haff2 : conservationRemainder P n H c - qEx * H ^ 2 - (α + β * c) =
        (1 - t) * (conservationRemainder P n H cL - qEx * H ^ 2 - (α + β * cL)) +
          t * (conservationRemainder P n H cR - qEx * H ^ 2 - (α + β * cR)) := by
      unfold conservationRemainder
      rw [← hc_conv]; ring
    constructor
    · rw [haff1]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (conservationRemainder P n H cL)
        (conservationRemainder P n H cR)) ht1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (conservationRemainder P n H cL)
        (conservationRemainder P n H cR)) ht0
      linarith only [h1, h2,
        show (1 - t) * max (conservationRemainder P n H cL) (conservationRemainder P n H cR) +
          t * max (conservationRemainder P n H cL) (conservationRemainder P n H cR) =
          max (conservationRemainder P n H cL) (conservationRemainder P n H cR) by
            rw [← add_mul, hsum1, one_mul]]
    · rw [haff2]
      set aL := conservationRemainder P n H cL - qEx * H ^ 2 - (α + β * cL)
      set aR := conservationRemainder P n H cR - qEx * H ^ 2 - (α + β * cR)
      set mLR := max aL aR
      have h1 := mul_le_mul_of_nonneg_left (le_max_left aL aR) ht1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right aL aR) ht0
      linarith only [h1, h2, show (1 - t) * mLR + t * mLR = mLR by rw [← add_mul, hsum1, one_mul]]

/-- Complete 2/3-corner soundness of `evalAllQuadCorners1011`. -/
private theorem evalAllQuadCorners1011_sound
    {P : ProbabilityMeasure ℝ} {N n : Nat} {H : ℝ}
    {KI : DInterval}
    {c0Lo ccapS phloS rlS glTermS qExtraS dlowerS kLoS kHiS uloS uhiS AS kfS sfS : SInt}
    {peakVal peakBud hmMax hpMax : SInt} {qc0 qcs qc1 : BoxQuadSInt}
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
    (hdlower_nn : 0 ≤ dlowerS.toReal)
    (hevA : evalAllQuadCorners1011 N KI
      (DInterval.add (ptFA (DInterval.ofURat ⟨40974, 100000⟩).hi) (DInterval.divNat (ptFA KI.lo) N))
      (DInterval.ofURat ⟨40974, 100000⟩).hi c0Lo ccapS phloS rlS glTermS qExtraS dlowerS
      kLoS kHiS uloS uhiS AS kfS sfS = some (peakVal, peakBud, qc0, qcs, qc1, hmMax, hpMax)) :
    conservationRemainder P n H (optimalConstant n) ≤ peakVal.toReal ∧
    ∃ α_ch β_ch : ℝ,
      α_ch + β_ch * optimalConstant n ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
      conservationRemainder P n H (optimalConstant n) -
        qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ peakBud.toReal ∧
      (∃ qi ∈ ([qc0, qcs, qc1] : List BoxQuadSInt),
        conservationRemainder P n H (optimalConstant n) -
          qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ boxQuadVal qi H) ∧
      ((997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
          conservationRemainder P n H (optimalConstant n) -
            qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) →
        -hmMax.toReal ≤ H ∧ H ≤ hpMax.toReal) := by
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
  set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
  set splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
  change evalAllQuadCorners1011 N KI splitI c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS dlowerS
    kLoS kHiS uloS uhiS AS kfS sfS = some (peakVal, peakBud, qc0, qcs, qc1, hmMax, hpMax) at hevA
  unfold evalAllQuadCorners1011 at hevA
  obtain ⟨⟨v0, b0, qc0', hm0, hp0⟩, he0, hevA⟩ := Option.bind_eq_some_iff.mp hevA
  obtain ⟨⟨v1, b1, qc1', hm1, hp1⟩, he1, hevA⟩ := Option.bind_eq_some_iff.mp hevA
  dsimp only at hevA
  have hp0_s := evalOneQuadCorner1011_sound hN_pos hc0_pos.le (ptFA_mem c0Lo)
    hrl_pos hρ_lo hphlo_nn hφ_mem hk1_mem hu_mem hAS_bound hgl_term hsf_nn hf_pair hdlower_nn he0
  have hp1_s := evalOneQuadCorner1011_sound hN_pos (hc0_pos.le.trans (hc_lo.trans hc_le_ccap))
    (ptFA_mem ccapS) hrl_pos hρ_lo hphlo_nn hφ_mem hk1_mem hu_mem hAS_bound hgl_term hsf_nn
    hf_pair hdlower_nn he1
  rw [show (ptFA c0Lo).lo = c0Lo from rfl] at hp0_s
  rw [show (ptFA ccapS).lo = ccapS from rfl] at hp1_s
  have hraw01 : conservationRemainder P n H (optimalConstant n) ≤ max v0.toReal v1.toReal :=
    (affine_c_max_of_mem_Icc (qEx := 0) (α := 0) (β := 0) ⟨hc_lo, hc_le_ccap⟩).1.trans
      (max_le_max hp0_s.1 hp1_s.1)
  set c_split := c40974Hi.toReal + KI.lo.toReal / (N : ℝ)
  have hsplit_mem : splitI.mem c_split :=
    DInterval.mem_add (ptFA_mem c40974Hi) (DInterval.mem_divNat (ptFA_mem KI.lo) (by omega : 1 ≤ N))
  have hc40974_gt_ce : esseenConstant < c40974Hi.toReal :=
    certConstCE_upper.trans_le mem_40974_uratG.2
  have hcsplit_pos : 0 ≤ c_split := by
    have : 0 < c40974Hi.toReal := esseenConstant_pos.trans hc40974_gt_ce
    dsimp [c_split]; positivity
  have haff_K_valid : KI.lo.toReal * rlS.toReal + 0 * optimalConstant n ≤
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
    rw [zero_mul, add_zero]
    exact mul_le_mul hK_lo_exc hρ_lo hrl_pos.le (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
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
    have h2 := mul_le_mul h1 hρ_lo hrl_pos.le (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
    linarith only [h2]
  have hsplit_id : (N : ℝ) * (c_split - c40974Hi.toReal) = KI.lo.toReal := by
    dsimp [c_split]; field_simp [hNR_pos.ne']; ring
  have hKrl_nn : 0 ≤ KI.lo.toReal * rlS.toReal := mul_nonneg hK_lo_nn hrl_pos.le
  have hN_mul_le : ∀ {x y : ℝ}, x ≤ y →
      (N : ℝ) * (x - c40974Hi.toReal) * rlS.toReal ≤ (N : ℝ) * (y - c40974Hi.toReal) * rlS.toReal :=
    fun hxy => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hNR_pos.le) hrl_pos.le
  -- Helper packaging 2-endpoint affine deduction on `[cL, cR]`:
  have two_ep_pack : ∀ {cL cR α β bL bR hmL hpL hmR hpR : ℝ} {qL qR : BoxQuadSInt},
      optimalConstant n ∈ Icc cL cR →
      (conservationRemainder P n H cL - qExtraS.toReal * H ^ 2 - (α + β * cL) ≤ boxQuadVal qL H ∧
       conservationRemainder P n H cL - qExtraS.toReal * H ^ 2 - (α + β * cL) ≤ bL ∧
       ((997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
         conservationRemainder P n H cL - qExtraS.toReal * H ^ 2 - (α + β * cL) →
         -hmL ≤ H ∧ H ≤ hpL)) →
      (conservationRemainder P n H cR - qExtraS.toReal * H ^ 2 - (α + β * cR) ≤ boxQuadVal qR H ∧
       conservationRemainder P n H cR - qExtraS.toReal * H ^ 2 - (α + β * cR) ≤ bR ∧
       ((997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
         conservationRemainder P n H cR - qExtraS.toReal * H ^ 2 - (α + β * cR) →
         -hmR ≤ H ∧ H ≤ hpR)) →
      qL ∈ ([qc0, qcs, qc1] : List BoxQuadSInt) →
      qR ∈ ([qc0, qcs, qc1] : List BoxQuadSInt) →
      bL ≤ peakBud.toReal → bR ≤ peakBud.toReal →
      hmL ≤ hmMax.toReal → hmR ≤ hmMax.toReal →
      hpL ≤ hpMax.toReal → hpR ≤ hpMax.toReal →
      conservationRemainder P n H (optimalConstant n) -
        qExtraS.toReal * H ^ 2 - (α + β * optimalConstant n) ≤ peakBud.toReal ∧
      (∃ qi ∈ ([qc0, qcs, qc1] : List BoxQuadSInt),
        conservationRemainder P n H (optimalConstant n) -
          qExtraS.toReal * H ^ 2 - (α + β * optimalConstant n) ≤ boxQuadVal qi H) ∧
      ((997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
          conservationRemainder P n H (optimalConstant n) -
            qExtraS.toReal * H ^ 2 - (α + β * optimalConstant n) →
        -hmMax.toReal ≤ H ∧ H ≤ hpMax.toReal) := by
    intro cL cR α β bL bR hmL hpL hmR hpR qL qR hc_in hL hR hqL_m hqR_m hbL hbR hhmL hhmR hhpL hhpR
    have hmax := (affine_c_max_of_mem_Icc (P := P) (n := n) (H := H)
      (qEx := qExtraS.toReal) (α := α) (β := β) hc_in).2
    refine ⟨hmax.trans (max_le (hL.2.1.trans hbL) (hR.2.1.trans hbR)), ?_, ?_⟩
    · rcases le_total
        (conservationRemainder P n H cL - qExtraS.toReal * H ^ 2 - (α + β * cL))
        (conservationRemainder P n H cR - qExtraS.toReal * H ^ 2 - (α + β * cR)) with hle | hle
      · rw [max_eq_right hle] at hmax
        exact ⟨qR, hqR_m, hmax.trans hR.1⟩
      · rw [max_eq_left hle] at hmax
        exact ⟨qL, hqL_m, hmax.trans hL.1⟩
    · intro hdFl
      rcases le_total
        (conservationRemainder P n H cL - qExtraS.toReal * H ^ 2 - (α + β * cL))
        (conservationRemainder P n H cR - qExtraS.toReal * H ^ 2 - (α + β * cR)) with hle | hle
      · rw [max_eq_right hle] at hmax
        obtain ⟨h1, h2⟩ := hR.2.2 (hdFl.trans hmax)
        exact ⟨by linarith only [h1, hhmR], h2.trans hhpR⟩
      · rw [max_eq_left hle] at hmax
        obtain ⟨h1, h2⟩ := hL.2.2 (hdFl.trans hmax)
        exact ⟨by linarith only [h1, hhmL], h2.trans hhpL⟩
  by_cases hsp_in : (SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS) = true
  · simp -zetaDelta only [hsp_in, ↓reduceIte] at hevA
    obtain ⟨⟨vs, bs, qcs', hms, hps⟩, hes, hevA⟩ := Option.bind_eq_some_iff.mp hevA
    injection hevA with htup
    rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
    rcases Prod.mk.inj htup2 with ⟨rfl, htup3⟩
    rcases Prod.mk.inj htup3 with ⟨rfl, htup4⟩
    rcases Prod.mk.inj htup4 with ⟨rfl, htup5⟩
    rcases Prod.mk.inj htup5 with ⟨rfl, htup6⟩
    rcases Prod.mk.inj htup6 with ⟨rfl, rfl⟩
    have hps_s := evalOneQuadCorner1011_sound hN_pos hcsplit_pos hsplit_mem
      hrl_pos hρ_lo hphlo_nn hφ_mem hk1_mem hu_mem hAS_bound hgl_term hsf_nn hf_pair hdlower_nn hes
    have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤
        (SInt.max (SInt.max v0 v1) vs).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact hraw01.trans (le_max_left _ _)
    refine ⟨hraw_pv, ?_⟩
    have hmem0 : qc0' ∈ ([qc0', qcs', qc1'] : List BoxQuadSInt) := by simp
    have hmems : qcs' ∈ ([qc0', qcs', qc1'] : List BoxQuadSInt) := by simp
    have hmem1 : qc1' ∈ ([qc0', qcs', qc1'] : List BoxQuadSInt) := by simp
    have hb0_le : b0.toReal ≤ (SInt.max (SInt.max b0 b1) bs).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hb1_le : b1.toReal ≤ (SInt.max (SInt.max b0 b1) bs).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hbs_le : bs.toReal ≤ (SInt.max (SInt.max b0 b1) bs).toReal := by
      rw [SInt.toReal_max]; exact le_max_right _ _
    have hhm0_le : hm0.toReal ≤ (SInt.max (SInt.max hm0 hm1) hms).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hhm1_le : hm1.toReal ≤ (SInt.max (SInt.max hm0 hm1) hms).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hhms_le : hms.toReal ≤ (SInt.max (SInt.max hm0 hm1) hms).toReal := by
      rw [SInt.toReal_max]; exact le_max_right _ _
    have hhp0_le : hp0.toReal ≤ (SInt.max (SInt.max hp0 hp1) hps).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hhp1_le : hp1.toReal ≤ (SInt.max (SInt.max hp0 hp1) hps).toReal := by
      rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hhps_le : hps.toReal ≤ (SInt.max (SInt.max hp0 hp1) hps).toReal := by
      rw [SInt.toReal_max]; exact le_max_right _ _
    rcases le_total (optimalConstant n) c_split with hC_le_sp | hsp_le_C
    · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
      have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
      have h0_inst := hp0_s.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
        ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
      rcases le_or_gt ccapS.toReal c_split with hccap_sp | hsp_ccap
      · have h1_inst := hp1_s.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
        exact two_ep_pack ⟨hc_lo, hc_le_ccap⟩ h0_inst h1_inst hmem0 hmem1
          hb0_le hb1_le hhm0_le hhm1_le hhp0_le hhp1_le
      · have hs_inst := hps_s.2 (KI.lo.toReal * rlS.toReal + 0 * c_split)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hsplit_mem.1⟩
        exact two_ep_pack ⟨hc_lo, hC_le_sp⟩ h0_inst hs_inst hmem0 hmems
          hb0_le hbs_le hhm0_le hhms_le hhp0_le hhps_le
    · refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
        (N : ℝ) * rlS.toReal, haff_N_valid hsp_le_C, ?_⟩
      have hccap_sp : c_split ≤ ccapS.toReal := hsp_le_C.trans hc_le_ccap
      have h1_inst := hp1_s.2
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
        ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hccap_sp,
          show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
         by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
      rcases le_or_gt c_split c0Lo.toReal with hsp_c0 | hc0_sp
      · have h0_inst := hp0_s.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
            show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
           by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
        exact two_ep_pack ⟨hc_lo, hc_le_ccap⟩ h0_inst h1_inst hmem0 hmem1
          hb0_le hb1_le hhm0_le hhm1_le hhp0_le hhp1_le
      · have hs_inst := hps_s.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split)
          ⟨by rw [← hsplit_id]; linarith only [show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring],
           by linarith only [hN_mul_le hsplit_mem.1,
            show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring]⟩
        exact two_ep_pack ⟨hsp_le_C, hc_le_ccap⟩ hs_inst h1_inst hmems hmem1
          hbs_le hb1_le hhms_le hhm1_le hhps_le hhp1_le
  · simp -zetaDelta only [hsp_in, Bool.false_eq_true, ↓reduceIte] at hevA
    injection hevA with htup
    rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
    rcases Prod.mk.inj htup2 with ⟨rfl, htup3⟩
    rcases Prod.mk.inj htup3 with ⟨rfl, htup4⟩
    rcases Prod.mk.inj htup4 with ⟨rfl, htup5⟩
    rcases Prod.mk.inj htup5 with ⟨rfl, htup6⟩
    rcases Prod.mk.inj htup6 with ⟨rfl, rfl⟩
    have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤ (SInt.max v0 v1).toReal := by
      rw [SInt.toReal_max]; exact hraw01
    refine ⟨hraw_pv, ?_⟩
    have hout_sp : c_split ≤ c0Lo.toReal ∨ ccapS.toReal ≤ c_split := by
      by_contra hboth; push Not at hboth
      have hb1 : SInt.blt c0Lo splitI.hi = true :=
        (SInt.blt_iff_toReal_lt _ _).mpr (hboth.1.trans_le hsplit_mem.2)
      have hb2 : SInt.blt splitI.lo ccapS = true :=
        (SInt.blt_iff_toReal_lt _ _).mpr (hsplit_mem.1.trans_lt hboth.2)
      simp [hb1, hb2] at hsp_in
    have hmem0 : qc0' ∈ ([qc0', qc1', qc1'] : List BoxQuadSInt) := by simp
    have hmem1 : qc1' ∈ ([qc0', qc1', qc1'] : List BoxQuadSInt) := by simp
    have hb0_le : b0.toReal ≤ (SInt.max b0 b1).toReal := by rw [SInt.toReal_max]; exact le_max_left _ _
    have hb1_le : b1.toReal ≤ (SInt.max b0 b1).toReal := by rw [SInt.toReal_max]; exact le_max_right _ _
    have hhm0_le : hm0.toReal ≤ (SInt.max hm0 hm1).toReal := by rw [SInt.toReal_max]; exact le_max_left _ _
    have hhm1_le : hm1.toReal ≤ (SInt.max hm0 hm1).toReal := by rw [SInt.toReal_max]; exact le_max_right _ _
    have hhp0_le : hp0.toReal ≤ (SInt.max hp0 hp1).toReal := by rw [SInt.toReal_max]; exact le_max_left _ _
    have hhp1_le : hp1.toReal ≤ (SInt.max hp0 hp1).toReal := by rw [SInt.toReal_max]; exact le_max_right _ _
    rcases hout_sp with hsp_c0 | hccap_sp
    · have hsp_C : c_split ≤ optimalConstant n := hsp_c0.trans hc_lo
      have hsp_ccap : c_split ≤ ccapS.toReal := hsp_C.trans hc_le_ccap
      refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
        (N : ℝ) * rlS.toReal, haff_N_valid hsp_C, ?_⟩
      have h0_inst := hp0_s.2
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
        ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
          show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
         by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
      have h1_inst := hp1_s.2
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
        ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_ccap,
          show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
         by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
            -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
      exact two_ep_pack ⟨hc_lo, hc_le_ccap⟩ h0_inst h1_inst hmem0 hmem1
        hb0_le hb1_le hhm0_le hhm1_le hhp0_le hhp1_le
    · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
      have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans (hc_le_ccap.trans hccap_sp)
      have h0_inst := hp0_s.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
        ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
      have h1_inst := hp1_s.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
        ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
      exact two_ep_pack ⟨hc_lo, hc_le_ccap⟩ h0_inst h1_inst hmem0 hmem1
        hb0_le hb1_le hhm0_le hhm1_le hhp0_le hhp1_le

/-! ## 4. Panel-Conditioned `Box4` Soundness (`evalRichPreDI_sound`, `evalRichPostDI_sound`) -/

private structure RichBoxPreSound (P : ProbabilityMeasure ℝ) (c0Lo : SInt)
    (pre : RichBoxPre) : Prop where
  hc0_pos : 0 < c0Lo.toReal
  hrl_pos : 0 < pre.rlS.toReal
  hml_pos : 0 < pre.mlS.toReal
  radii : ∃ rNegTrue rPosTrue : ℝ,
    pre.RnegI.mem rNegTrue ∧
    pre.RposI.mem rPosTrue ∧
    pre.RmaxI.mem (max rNegTrue rPosTrue) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
  hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc pre.plS.toReal pre.puS.toReal
  hρ : thirdAbsoluteMoment P ∈ Icc pre.rlS.toReal pre.ruS.toReal
  hβ : signedSecondMoment P ∈ Icc pre.blS.toReal pre.buS.toReal
  hγ : thirdSignedMoment P ∈ Icc pre.glS.toReal pre.guS.toReal
  hm : halfAbsMean P ∈ Icc pre.mlS.toReal pre.muS.toReal
  hb0_hi : posThirdMoment P ≤ pre.bsu0S.toReal
  hb1_hi : negThirdMoment P ≤ pre.bsu1S.toReal
  hm4_lo : pre.m4LoS.toReal ≤ fourthMoment P
  hM4_Mc : fourthMoment P ≤ pre.McS.toReal
  hM5_etac : fifthAbsoluteMoment P ≤ pre.etacS.toReal
  hgapOpt : GapEpOptSound P pre.gapEpOpt
  hk1_mem : k1Moment P ∈ Icc pre.ko0.kLoS.toReal pre.ko0.kHiS.toReal
  hu_mem : supportGapOmega P ∈ Icc pre.ko0.uloS.toReal pre.ko0.uhiS.toReal
  hko_d0 : 0 ≤ pre.ko0.distS.toReal
  hko_d : pre.ko0.distS.toReal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|
  hko_lv : pre.ko0.lossValI.mem (pre.ko0.distS.toReal ^ 2 / 4)
  hko_bj : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ pre.ko0.bjS.toReal
  hch_eff : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ pre.chUnlicEff.toReal
  hko_dl0 : 0 ≤ pre.ko0.dlowerBaseS.toReal
  hko_dl : pre.ko0.dlowerBaseS.toReal ≤ supportGapDefect P

private theorem step_noEmpty_matchRichPre {r : Option GenGapEpResult}
    {e : RichPreResult} {kEmpty : Prop} {kActive : RichBoxPre → Prop}
    (hnot : r ≠ some GenGapEpResult.empty)
    (he : match e with | .fail => True | .empty => kEmpty | .active pre => kActive pre) :
    match (match r with
           | some GenGapEpResult.empty => RichPreResult.empty
           | _ => e) with
      | .fail => True | .empty => kEmpty | .active pre => kActive pre := by
  rcases r with _ | (_ | ep)
  · exact he
  · exact False.elim (hnot rfl)
  · exact he

/-- Linear `halfAbsMean` cap `2 * a * (2 * R + a) * m ≤ (R - rl + 2 * a) + R * a^2` (`C45`). -/
private theorem linMuAt_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} {RmaxI : DInterval} {rlS mu0S : SInt} (aU : URat)
    (ha_pos : aU.pos = true)
    (hR_mem : RmaxI.mem R) (hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hm_mu0 : halfAbsMean P ≤ mu0S.toReal) :
    let aI := DInterval.ofURat aU
    let numI := DInterval.add
      (DInterval.add (DInterval.sub RmaxI (ptFA rlS)) (DInterval.mulNat 2 aI))
      (DInterval.mul RmaxI (DInterval.sq aI))
    let denI := DInterval.mulNat 2
      (DInterval.mul aI (DInterval.add (DInterval.mulNat 2 RmaxI) aI))
    halfAbsMean P ≤ (if denI.posGuard then (DInterval.divPos numI denI).hi else mu0S).toReal := by
  dsimp only
  split_ifs with hden_pg
  · have ha_v := URat.valid_of_pos ha_pos
    have ha_gt0 : 0 < aU.toReal := aU.toReal_pos_of_pos ha_pos
    have ha_mem := DInterval.mem_ofURat ha_v
    set a := aU.toReal
    have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp_sym
    have hden_pos : 0 < 2 * (a * (2 * R + a)) := by positivity
    -- Integrate `0 ≤ (|x| - a)^2 * (R - |x|)` against `P`:
    have hae_nn : ∀ᵐ x ∂(P : Measure ℝ),
        0 ≤ -|x| ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * |x| + R * a ^ 2 := by
      filter_upwards [hsupp_sym] with x hx
      have hc := certAtlasA1LinearM_nonneg a hx
      rwa [sq_abs] at hc
    have hint1 : Integrable (fun x : ℝ => -|x| ^ 3) (P : Measure ℝ) :=
      hP.integrable_abs_cube.neg
    have hint2 : Integrable (fun x : ℝ => (R + 2 * a) * x ^ 2) (P : Measure ℝ) :=
      hP.integrable_sq.const_mul _
    have hint3 : Integrable (fun x : ℝ => -(a * (2 * R + a)) * |x|) (P : Measure ℝ) :=
      hP.integrable_id.norm.const_mul _
    have hint4 : Integrable (fun _ : ℝ => R * a ^ 2) (P : Measure ℝ) := integrable_const _
    have hint_all : Integrable
        (fun x : ℝ => -|x| ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * |x| + R * a ^ 2)
        (P : Measure ℝ) := by
      have hfun : (fun x : ℝ => -|x| ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * |x| + R * a ^ 2) =
          (fun x : ℝ => ((-|x| ^ 3 + (R + 2 * a) * x ^ 2) + -(a * (2 * R + a)) * |x|) + R * a ^ 2) := by
        ext x; ring
      rw [hfun]
      exact ((hint1.add hint2).add hint3).add hint4
    have hint_ge0 := integral_nonneg_of_ae hae_nn
    have hval : (∫ x : ℝ, (-|x| ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * |x| + R * a ^ 2)
        ∂(P : Measure ℝ)) =
        -thirdAbsoluteMoment P + (R + 2 * a) - 2 * (a * (2 * R + a)) * halfAbsMean P + R * a ^ 2 := by
      have hI12 : Integrable (fun x : ℝ => -|x| ^ 3 + (R + 2 * a) * x ^ 2) (P : Measure ℝ) :=
        hint1.add hint2
      have hI123 : Integrable
          (fun x : ℝ => (-|x| ^ 3 + (R + 2 * a) * x ^ 2) + -(a * (2 * R + a)) * |x|)
          (P : Measure ℝ) :=
        hI12.add hint3
      have hfun : (fun x : ℝ => -|x| ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * |x| + R * a ^ 2) =
          (fun x : ℝ => ((-|x| ^ 3 + (R + 2 * a) * x ^ 2) + -(a * (2 * R + a)) * |x|) + R * a ^ 2) := by
        ext x; ring
      rw [hfun, integral_add hI123 hint4, integral_add hI12 hint3, integral_add hint1 hint2,
        integral_neg, integral_const_mul, integral_const_mul, integral_const,
        probReal_univ, one_smul]
      have hsq1 : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 1 := hP.second_moment_one
      have habs_m : (∫ x : ℝ, |x| ∂(P : Measure ℝ)) = 2 * halfAbsMean P :=
        hP.integral_abs_eq_two_mul_halfAbsMean
      change -thirdAbsoluteMoment P + (R + 2 * a) * (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) +
        -(a * (2 * R + a)) * (∫ x : ℝ, |x| ∂(P : Measure ℝ)) + R * a ^ 2 = _
      rw [hsq1, habs_m]; ring
    rw [hval] at hint_ge0
    have hm_le : halfAbsMean P ≤ ((R - rlS.toReal) + 2 * a + R * a ^ 2) / (2 * (a * (2 * R + a))) := by
      rw [le_div_iff₀ hden_pos]
      linarith only [hint_ge0, hρ_lo]
    have hnum_mem := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_sub hR_mem (ptFA_mem rlS))
        (DInterval.mem_mulNat 2 ha_mem))
      (DInterval.mem_mul hR_mem (DInterval.mem_sq ha_mem))
    have hden_mem := DInterval.mem_mulNat 2
      (DInterval.mem_mul ha_mem (DInterval.mem_add (DInterval.mem_mulNat 2 hR_mem) ha_mem))
    push_cast at hnum_mem hden_mem
    exact hm_le.trans (DInterval.mem_divPos hden_pg hnum_mem hden_mem).2
  · exact hm_mu0

set_option maxHeartbeats 1600000 in
/-- Soundness of `evalRichPreDI` at floor `5 ≤ N ≤ n`. -/
private theorem evalRichPreDI_sound
    {m_tbl nLo nHi H0_tbl N n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo : SInt}
    {dInOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal)
    (hd_in : DInSound N n P dInOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalRichPreDI N KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo dInOpt box with
    | .fail => True
    | .empty => False
    | .active pre => RichBoxPreSound P c0Lo pre := by
  unfold evalRichPreDI; dsimp -iota -proj -zetaDelta only
  by_cases hg0 : (Nat.ble 5 N && box.valid && RfbI.posGuard &&
      KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RfbI.lo &&
      SInt.ble SInt.zero pL_lo && SInt.ble pL_lo pU_hi && SInt.ble pU_hi (DInterval.ofNat 1).hi) = true
  · simp -proj -zetaDelta only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨⟨hN5_b, hbv⟩, _⟩, _⟩, hc0_pos_b⟩, _⟩, hpL_nn_b⟩, hpLpU_b⟩, hpU_le1_b⟩
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hc0_pos : 0 < c0Lo.toReal := sint_blt_zero hc0_pos_b
    have hpL_nn : 0 ≤ pL_lo.toReal := sint_ble_zero hpL_nn_b
    have hpLpU : pL_lo.toReal ≤ pU_hi.toReal := (SInt.ble_iff_toReal_le _ _).mp hpLpU_b
    have hpU_nn : 0 ≤ pU_hi.toReal := hpL_nn.trans hpLpU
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
    set gl0S := (DInterval.ofSRat box.gl).lo
    set gu0S := (DInterval.ofSRat box.gu).hi
    set ml0S := (DInterval.ofURat box.ml).lo
    set muBoxS := (DInterval.ofURat box.mu).hi
    have hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal :=
      ⟨(DInterval.mem_ofURat hrl_v).1.trans hρ0.1, hρ0.2.trans (DInterval.mem_ofURat hru_v).2⟩
    have hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal :=
      ⟨(DInterval.mem_ofSRat hbl_v).1.trans hβ0.1, hβ0.2.trans (DInterval.mem_ofSRat hbu_v).2⟩
    have hγ0_s : thirdSignedMoment P ∈ Icc gl0S.toReal gu0S.toReal :=
      ⟨(DInterval.mem_ofSRat hgl_v).1.trans hγ0.1, hγ0.2.trans (DInterval.mem_ofSRat hgu_v).2⟩
    have hm0_box : halfAbsMean P ∈ Icc ml0S.toReal muBoxS.toReal :=
      ⟨(DInterval.mem_ofURat hml_v).1.trans hm0_raw.1, hm0_raw.2.trans (DInterval.mem_ofURat hmu_v).2⟩
    by_cases hg1 : (SInt.ble oneI.lo rlS && SInt.ble rlS ruS && SInt.ble blS buS &&
        SInt.ble gl0S gu0S && SInt.blt SInt.zero ml0S && SInt.ble ml0S muBoxS) = true
    · simp -proj -zetaDelta only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨⟨⟨⟨hrl1_b, _⟩, _⟩, _⟩, hml0_pos_b⟩, _⟩
      have hrl_ge1 : 1 ≤ rlS.toReal := by
        have hble := (SInt.ble_iff_toReal_le _ _).mp hrl1_b
        rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at hble
      have hrl_pos : 0 < rlS.toReal := by linarith
      set RnegI := selectGenCellRnegDI negRays blS RfbI
      set RposI := selectGenCellRposDI posRays buS RfbI
      set RmaxI : DInterval := ⟨SInt.max RnegI.lo RposI.lo, SInt.max RnegI.hi RposI.hi⟩
      have hrays_u := hrays; unfold checkNegPosRayLists1011 at hrays_u
      simp only [Bool.and_eq_true] at hrays_u
      rcases hrays_u with ⟨⟨⟨⟨⟨⟨_, hruB_pos⟩, _⟩, _⟩, _⟩, hneg_all⟩, hpos_all⟩
      have hruB_v := URat.valid_of_pos hruB_pos
      obtain ⟨rNegTrue, hRneg_mem, hrNeg_pos, hrNeg_s⟩ :=
        selectGenCellRnegDI_withTable_sound hP htbl hscale hnLo hnHi hA hatt hc_ray hq_ge
          hruB_v hρ_band hβ.1 hfb_mem hrFb_pos (fun y hy => (hsupp_fb y hy).1) negRays hneg_all
      obtain ⟨rPosTrue, hRpos_mem, hrPos_pos, hrPos_s⟩ :=
        selectGenCellRposDI_withTable_sound hP htbl hscale hnLo hnHi hA hatt hc_ray hq_ge
          hruB_v hρ_band hβ.2 hfb_mem hrFb_pos (fun y hy => (hsupp_fb y hy).2) posRays hpos_all
      have hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue := by
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        exact ⟨hrNeg_s y hy, hrPos_s y hy⟩
      have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
        ae_abs_le_max_of_ae_mem_Icc hsupp
      have hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue) := mem_maxDI_G hRneg_mem hRpos_mem
      have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
      have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
      by_cases hg2 : (RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
          SInt.ble oneI.lo RmaxI.lo) = true
      · simp -zetaDelta only [hg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true] at hg2
        rcases hg2 with ⟨⟨⟨hRn_pg, hRp_pg⟩, _⟩, _⟩
        set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
        set denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
        set denR := DInterval.add RmaxI halfI
        have hbmin_nn : 0 ≤ bminS.toReal := by
          dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
        have hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 := by
          have hle_abs : bminS.toReal ≤ |signedSecondMoment P| := by
            dsimp [bminS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
            exact max_le (abs_nonneg _) (max_le (hβ.1.trans (le_abs_self _))
              ((neg_le_neg hβ.2).trans (neg_le_abs _)))
          have h1 := pow_le_pow_left₀ hbmin_nn hle_abs 2; rwa [sq_abs] at h1
        have hdenB_mem : denB.mem (1 - bminS.toReal ^ 2) :=
          DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))
        by_cases hdenB_pg : denB.posGuard = true
        · simp -zetaDelta only [hdenB_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hdenR_pg : denR.posGuard = true
          · simp -zetaDelta only [hdenR_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set mu0S := SInt.min muBoxS muPanelCap
            have hm_mu0 : halfAbsMean P ≤ mu0S.toReal := by
              dsimp [mu0S]; rw [SInt.toReal_min]; exact le_min hm0_box.2 hm_panel
            set muSqCapS : SInt := evalMuSqCapDI denB mu0S
            have hm_muSq : halfAbsMean P ≤ muSqCapS.toReal := by
              dsimp only [muSqCapS, evalMuSqCapDI]
              cases hsqB : DInterval.sqrtChecked denB with
              | none => exact hm_mu0
              | some sqB =>
                have hsqB_mem := DInterval.mem_sqrtChecked hsqB hdenB_mem
                have h4m2 : (2 * halfAbsMean P) ^ 2 ≤ 1 - bminS.toReal ^ 2 := by
                  linarith only [hP.four_mul_halfAbsMean_sq_le.1, hbmin_sq,
                    show (2 * halfAbsMean P) ^ 2 = 4 * halfAbsMean P ^ 2 by ring]
                have h2m_le : 2 * halfAbsMean P ≤ sqB.hi.toReal := by
                  rw [← Real.sqrt_sq (by linarith [hP.halfAbsMean_pos] : 0 ≤ 2 * halfAbsMean P)]
                  exact (Real.sqrt_le_sqrt h4m2).trans hsqB_mem.2
                have hdiv := (DInterval.mem_divNat (ptFA_mem sqB.hi) (by decide : 1 ≤ 2)).2
                push_cast at hdiv; linarith only [h2m_le, hdiv]
            set linMuAt : URat → SInt := fun aU =>
              let aI := DInterval.ofURat aU
              let numI := DInterval.add
                (DInterval.add (DInterval.sub RmaxI (ptFA rlS)) (DInterval.mulNat 2 aI))
                (DInterval.mul RmaxI (DInterval.sq aI))
              let denI := DInterval.mulNat 2
                (DInterval.mul aI (DInterval.add (DInterval.mulNat 2 RmaxI) aI))
              if denI.posGuard then (DInterval.divPos numI denI).hi else mu0S
            set muS := SInt.min mu0S (SInt.min muSqCapS (SInt.min (linMuAt ⟨9, 10⟩) (linMuAt ⟨1, 1⟩)))
            have hm_muS : halfAbsMean P ≤ muS.toReal := by
              change halfAbsMean P ≤
                (SInt.min mu0S (SInt.min muSqCapS (SInt.min (linMuAt ⟨9, 10⟩) (linMuAt ⟨1, 1⟩)))).toReal
              rw [SInt.toReal_min mu0S _, SInt.toReal_min muSqCapS _, SInt.toReal_min (linMuAt ⟨9, 10⟩) _]
              exact le_min hm_mu0 (le_min hm_muSq
                (le_min (linMuAt_sound hP ⟨9, 10⟩ (by decide) hRmax_mem hsupp_sym hρ.1 hm_mu0)
                        (linMuAt_sound hP ⟨1, 1⟩ (by decide) hRmax_mem hsupp_sym hρ.1 hm_mu0)))
            by_cases hmu_emp : (SInt.blt muS ml0S || !SInt.blt SInt.zero muS) = true
            · simp -zetaDelta only [hmu_emp, ↓reduceIte]
              rw [Bool.or_eq_true] at hmu_emp
              rcases hmu_emp with hc | hc
              · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc, hm0_box.1, hm_muS]
              · simp only [Bool.not_eq_true'] at hc
                have hle0 : muS.toReal ≤ 0 := by
                  by_contra hgt
                  exact Bool.false_ne_true (hc.symm.trans
                    ((SInt.blt_iff_toReal_lt SInt.zero muS).mpr
                      (by rw [SInt.toReal_zero]; exact not_le.mp hgt)))
                linarith only [hle0, hm_muS, hP.halfAbsMean_pos]
            · simp -zetaDelta only [hmu_emp, Bool.false_eq_true, ↓reduceIte]
              rw [Bool.not_eq_true] at hmu_emp
              simp -zetaDelta only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmu_emp
              have hmu_pos : 0 < muS.toReal := sint_blt_zero hmu_emp.2
              have hmu_pg : (ptFA muS).posGuard = true := (DInterval.posGuard_iff _).mpr hmu_pos
              set asl0S := (DInterval.divNat (DInterval.add oneI (ptFA blS)) 2).lo
              set asu0S := (DInterval.divNat (DInterval.add oneI (ptFA buS)) 2).hi
              set asl1S := (DInterval.divNat (DInterval.sub oneI (ptFA buS)) 2).lo
              set asu1S := (DInterval.divNat (DInterval.sub oneI (ptFA blS)) 2).hi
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
              set glHankS :=
                if SInt.ble SInt.zero asl0S then
                  (DInterval.sub
                    (DInterval.divPos (DInterval.mulNat 2 (DInterval.sq (ptFA asl0S))) (ptFA muS))
                    (ptFA ruS)).lo
                else gl0S
              set guHankS :=
                if SInt.ble SInt.zero asl1S then
                  (DInterval.sub (ptFA ruS)
                    (DInterval.divPos (DInterval.mulNat 2 (DInterval.sq (ptFA asl1S))) (ptFA muS))).hi
                else gu0S
              set glS := SInt.max gl0S glHankS
              set guS := SInt.min gu0S guHankS
              have hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal := by
                constructor
                · dsimp [glS, glHankS]; rw [SInt.toReal_max]
                  refine max_le hγ0_s.1 ?_
                  split_ifs with ha0_nn
                  · have hsq_le : asl0S.toReal ^ 2 ≤
                        muS.toReal * ((ruS.toReal + thirdSignedMoment P) / 2) := by
                      have h1 := pow_le_pow_left₀ (sint_ble_zero ha0_nn) ha0.1 2
                      have h2 := hP.posSecondMoment_sq_le
                      have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
                        linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                      have h3 : halfAbsMean P * posThirdMoment P ≤ muS.toReal * posThirdMoment P :=
                        mul_le_mul_of_nonneg_right hm_muS hP.pos_and_neg_thirdMoment_pos.1.le
                      have h4' : muS.toReal * posThirdMoment P ≤
                          muS.toReal * ((ruS.toReal + thirdSignedMoment P) / 2) := by
                        rw [hbp_eq]
                        exact mul_le_mul_of_nonneg_left (by linarith [hρ.2]) hmu_pos.le
                      linarith only [h1, h2, h3, h4']
                    have hdiv_le : 2 * asl0S.toReal ^ 2 / muS.toReal ≤ ruS.toReal + thirdSignedMoment P := by
                      rw [div_le_iff₀ hmu_pos]; linarith only [hsq_le]
                    have hdi := (DInterval.mem_sub
                      (DInterval.mem_divPos hmu_pg
                        (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptFA_mem asl0S)))
                        (ptFA_mem muS))
                      (ptFA_mem ruS)).1
                    push_cast at hdi; linarith only [hdi, hdiv_le]
                  · exact hγ0_s.1
                · dsimp [guS, guHankS]; rw [SInt.toReal_min]
                  refine le_min hγ0_s.2 ?_
                  split_ifs with ha1_nn
                  · have hsq_le : asl1S.toReal ^ 2 ≤
                        muS.toReal * ((ruS.toReal - thirdSignedMoment P) / 2) := by
                      have h1 := pow_le_pow_left₀ (sint_ble_zero ha1_nn) ha1.1 2
                      have h2 := hP.negSecondMoment_sq_le
                      have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
                        linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                      have h3 : halfAbsMean P * negThirdMoment P ≤ muS.toReal * negThirdMoment P :=
                        mul_le_mul_of_nonneg_right hm_muS hP.pos_and_neg_thirdMoment_pos.2.le
                      have h4' : muS.toReal * negThirdMoment P ≤
                          muS.toReal * ((ruS.toReal - thirdSignedMoment P) / 2) := by
                        rw [hbn_eq]
                        exact mul_le_mul_of_nonneg_left (by linarith [hρ.2]) hmu_pos.le
                      linarith only [h1, h2, h3, h4']
                    have hdiv_le : 2 * asl1S.toReal ^ 2 / muS.toReal ≤ ruS.toReal - thirdSignedMoment P := by
                      rw [div_le_iff₀ hmu_pos]; linarith only [hsq_le]
                    have hdi := (DInterval.mem_sub (ptFA_mem ruS)
                      (DInterval.mem_divPos hmu_pg
                        (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptFA_mem asl1S)))
                        (ptFA_mem muS))).2
                    push_cast at hdi; linarith only [hdi, hdiv_le]
                  · exact hγ0_s.2
              by_cases hgu_lt : SInt.blt guS glS = true
              · simp -zetaDelta only [hgu_lt, ↓reduceIte]
                linarith only [(SInt.blt_iff_toReal_lt _ _).mp hgu_lt, hγ.1, hγ.2]
              · simp -zetaDelta only [hgu_lt, Bool.false_eq_true, ↓reduceIte]
                set bsl0S := (DInterval.divNat (DInterval.add (ptFA rlS) (ptFA glS)) 2).lo
                set bsu0S := (DInterval.divNat (DInterval.add (ptFA ruS) (ptFA guS)) 2).hi
                set bsl1S := (DInterval.divNat (DInterval.sub (ptFA rlS) (ptFA guS)) 2).lo
                set bsu1S := (DInterval.divNat (DInterval.sub (ptFA ruS) (ptFA glS)) 2).hi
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
                by_cases hbsu_emp : (SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero) = true
                · simp -zetaDelta only [hbsu_emp, ↓reduceIte]
                  simp only [Bool.or_eq_true] at hbsu_emp
                  rcases hbsu_emp with (hc | hc) | hc
                  · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
                    linarith only [hle, hb0.2, hP.pos_and_neg_thirdMoment_pos.1]
                  · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
                    linarith only [hle, hb1.2, hP.pos_and_neg_thirdMoment_pos.2]
                  · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
                    linarith only [hle, hρ.2, hP.thirdAbsoluteMoment_pos]
                · simp -zetaDelta only [hbsu_emp, Bool.false_eq_true, ↓reduceIte]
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
                    ⟨gen_box_tightened_ml_sound hP hru_pos hρ.2 hbmin_sq hm0_box.1 ha0.1 ha1.1
                      hbsu0_pos hb0.2 hbsu1_pos hb1.2, hm_muS⟩
                  have hml_pos : 0 < mlS.toReal := by
                    dsimp [mlS]; rw [SInt.toReal_max, SInt.toReal_max]
                    exact lt_of_lt_of_le (sint_blt_zero hml0_pos_b)
                      ((le_max_left _ _).trans (le_max_left _ _))
                  by_cases hmu_lt : SInt.blt muS mlS = true
                  · simp -zetaDelta only [hmu_lt, ↓reduceIte]
                    linarith only [(SInt.blt_iff_toReal_lt _ _).mp hmu_lt, hm.1, hm.2]
                  · simp -zetaDelta only [hmu_lt, Bool.false_eq_true, ↓reduceIte]
                    set m2Lo := (DInterval.sq (ptFA mlS)).lo
                    set ePanel :=
                      SInt.blt (DInterval.mul (ptFA pU_hi) (ptFA asu0S)).hi m2Lo ||
                      SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA pL_lo)) (ptFA asu1S)).hi m2Lo ||
                      SInt.blt (DInterval.divNat (DInterval.sub oneI (DInterval.sq (ptFA bminS))) 4).hi m2Lo ||
                      (SInt.ble SInt.zero asl0S &&
                        SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu0S)).hi (DInterval.sq (ptFA asl0S)).lo) ||
                      (SInt.ble SInt.zero asl1S &&
                        SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu1S)).hi (DInterval.sq (ptFA asl1S)).lo) ||
                      SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptFA muS) (ptFA ruS))).hi
                        (DInterval.add oneI (DInterval.sq (ptFA bminS))).lo ||
                      (SInt.ble SInt.zero asl0S &&
                        SInt.blt (DInterval.mul (ptFA pU_hi) (DInterval.sq (ptFA bsu0S))).hi
                          (DInterval.pow (ptFA asl0S) 3).lo) ||
                      (SInt.ble SInt.zero asl1S &&
                        SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA pL_lo)) (DInterval.sq (ptFA bsu1S))).hi
                          (DInterval.pow (ptFA asl1S) 3).lo)
                    by_cases heP : ePanel = true
                    · simp -zetaDelta only [heP, ↓reduceIte]
                      have hm2_ge : m2Lo.toReal ≤ halfAbsMean P ^ 2 :=
                        (DInterval.mem_sq (ptFA_mem mlS)).1.trans (pow_le_pow_left₀ hml_pos.le hm.1 2)
                      have hq_le_panel : (P : Measure ℝ).real (Iio 0) ≤ 1 - pL_lo.toReal := by
                        have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
                          measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
                        rw [measureReal_compl measurableSet_Ioi, probReal_univ] at hmono
                        linarith only [hmono, hp_panel.1]
                      have h1mpL_nn : 0 ≤ 1 - pL_lo.toReal :=
                        measureReal_nonneg.trans hq_le_panel
                      simp only [ePanel, Bool.or_eq_true, Bool.and_eq_true] at heP
                      rcases heP with ((((((hcp | hcq) | hcb) | ⟨ha_nn, hlt_b⟩) |
                          ⟨ha_nn, hlt_b⟩) | hlt_b) | ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcp
                        have hhi := (DInterval.mem_mul (ptFA_mem pU_hi) (ptFA_mem asu0S)).2
                        have hmul := mul_le_mul hp_panel.2 ha0.2 hP.pos_and_neg_secondMoment_pos.1.le hpU_nn
                        linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_pos_prob_mul_second, hmul]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcq
                        have hhi := (DInterval.mem_mul (DInterval.mem_sub mem_one_natG (ptFA_mem pL_lo))
                          (ptFA_mem asu1S)).2
                        have hmul := mul_le_mul hq_le_panel ha1.2 hP.pos_and_neg_secondMoment_pos.2.le h1mpL_nn
                        linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_neg_prob_mul_second, hmul]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcb
                        have hhi := (DInterval.mem_divNat hdenB_mem (by decide : 1 ≤ 4)).2
                        push_cast at hhi
                        linarith only [hlt, hm2_ge, hhi, hP.four_mul_halfAbsMean_sq_le.1, hbmin_sq]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
                        have hlo := (DInterval.mem_sq (ptFA_mem asl0S)).1.trans
                          (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 2)
                        have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu0S)).2
                        have hmul := mul_le_mul hm.2 hb0.2 hP.pos_and_neg_thirdMoment_pos.1.le hmu_pos.le
                        linarith only [hlt, hlo, hhi, hP.posSecondMoment_sq_le, hmul]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
                        have hlo := (DInterval.mem_sq (ptFA_mem asl1S)).1.trans
                          (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 2)
                        have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu1S)).2
                        have hmul := mul_le_mul hm.2 hb1.2 hP.pos_and_neg_thirdMoment_pos.2.le hmu_pos.le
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
                        have hmul := mul_le_mul hm.2 hρ.2 hP.thirdAbsoluteMoment_pos.le hmu_pos.le
                        linarith only [hlt, hlo, hhi, h1b, hbmin_sq, hmul]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
                        have ha_pos := hP.pos_and_neg_secondMoment_pos.1
                        have hbp_pos := hP.pos_and_neg_thirdMoment_pos.1
                        have hm2 : halfAbsMean P ^ 2 ≤ pU_hi.toReal * posSecondMoment P :=
                          hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
                            (mul_le_mul_of_nonneg_right hp_panel.2 ha_pos.le)
                        have ha4 : posSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * posThirdMoment P ^ 2 := by
                          have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.posSecondMoment_sq_le 2
                          linarith only [hp2, show (posSecondMoment P ^ 2) ^ 2 = posSecondMoment P ^ 4 by ring,
                            show (halfAbsMean P * posThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * posThirdMoment P ^ 2 by ring]
                        have ha3 : posSecondMoment P ^ 3 ≤ pU_hi.toReal * posThirdMoment P ^ 2 :=
                          le_of_mul_le_mul_left (a := posSecondMoment P)
                            (by linarith only [ha4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (posThirdMoment P)),
                              show posSecondMoment P * posSecondMoment P ^ 3 = posSecondMoment P ^ 4 by ring,
                              show posSecondMoment P * (pU_hi.toReal * posThirdMoment P ^ 2) =
                                (pU_hi.toReal * posSecondMoment P) * posThirdMoment P ^ 2 by ring]) ha_pos
                        have hlo := (DInterval.mem_pow (ptFA_mem asl0S) 3).1.trans
                          (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 3)
                        have hhi := (DInterval.mem_mul (ptFA_mem pU_hi) (DInterval.mem_sq (ptFA_mem bsu0S))).2
                        have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbp_pos.le hb0.2 2) hpU_nn
                        linarith only [hlt, hlo, hhi, ha3, hrhs_le]
                      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
                        have han_pos := hP.pos_and_neg_secondMoment_pos.2
                        have hbn_pos := hP.pos_and_neg_thirdMoment_pos.2
                        have hm2 : halfAbsMean P ^ 2 ≤ (1 - pL_lo.toReal) * negSecondMoment P :=
                          hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
                            (mul_le_mul_of_nonneg_right hq_le_panel han_pos.le)
                        have han4 : negSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * negThirdMoment P ^ 2 := by
                          have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.negSecondMoment_sq_le 2
                          linarith only [hp2, show (negSecondMoment P ^ 2) ^ 2 = negSecondMoment P ^ 4 by ring,
                            show (halfAbsMean P * negThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * negThirdMoment P ^ 2 by ring]
                        have han3 : negSecondMoment P ^ 3 ≤ (1 - pL_lo.toReal) * negThirdMoment P ^ 2 :=
                          le_of_mul_le_mul_left (a := negSecondMoment P)
                            (by linarith only [han4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (negThirdMoment P)),
                              show negSecondMoment P * negSecondMoment P ^ 3 = negSecondMoment P ^ 4 by ring,
                              show negSecondMoment P * ((1 - pL_lo.toReal) * negThirdMoment P ^ 2) =
                                ((1 - pL_lo.toReal) * negSecondMoment P) * negThirdMoment P ^ 2 by ring]) han_pos
                        have hlo := (DInterval.mem_pow (ptFA_mem asl1S) 3).1.trans
                          (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 3)
                        have hhi := (DInterval.mem_mul (DInterval.mem_sub mem_one_natG (ptFA_mem pL_lo))
                          (DInterval.mem_sq (ptFA_mem bsu1S))).2
                        have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn_pos.le hb1.2 2) h1mpL_nn
                        linarith only [hlt, hlo, hhi, han3, hrhs_le]
                    · simp -zetaDelta only [heP, Bool.false_eq_true, ↓reduceIte]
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
                      · simp -zetaDelta only [he3, ↓reduceIte]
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
                      · simp -zetaDelta only [he3, Bool.false_eq_true, ↓reduceIte]
                        by_cases hhk_pos : (SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                            SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                            SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) = true
                        · simp -zetaDelta only [hhk_pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          simp only [Bool.and_eq_true] at hhk_pos
                          rcases hhk_pos with ⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hdm0_b⟩, hdm1_b⟩
                          set denHk0 := DInterval.mul RposI (ptFA DU0I.hi)
                          set denHk1 := DInterval.mul RnegI (ptFA DU1I.hi)
                          by_cases hdenHk_ok : (denHk0.posGuard && denHk1.posGuard) = true
                          · simp -zetaDelta only [hdenHk_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            rw [Bool.and_eq_true] at hdenHk_ok
                            set plCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu0S)).lo
                            set numHk0 := SInt.maxZero
                              (DInterval.sub (DInterval.mul RposI (ptFA mlS)) (ptFA asu0S)).lo
                            set plHk := (DInterval.add (DInterval.divPos (ptFA mlS) RposI)
                              (DInterval.divPos (DInterval.sq (ptFA numHk0)) denHk0)).lo
                            set plS := SInt.max pL_lo (SInt.max plCs plHk)
                            set qlCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu1S)).lo
                            set numHk1 := SInt.maxZero
                              (DInterval.sub (DInterval.mul RnegI (ptFA mlS)) (ptFA asu1S)).lo
                            set qlHk := (DInterval.add (DInterval.divPos (ptFA mlS) RnegI)
                              (DInterval.divPos (DInterval.sq (ptFA numHk1)) denHk1)).lo
                            set puS := SInt.min pU_hi
                              (DInterval.sub oneI (ptFA (SInt.max qlCs qlHk))).hi
                            have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
                              have hasu0_pos := sint_blt_zero hasu0_b
                              have hasu1_pos := sint_blt_zero hasu1_b
                              have hDU0_pos := sint_blt_zero hDU0_b
                              have hDU1_pos := sint_blt_zero hDU1_b
                              have hasu0_pg : (ptFA asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
                              have hasu1_pg : (ptFA asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
                              have hDU0_ge : rPosTrue * asu0S.toReal - bsl0S.toReal ≤ DU0I.hi.toReal :=
                                (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2
                              have hDU1_ge : rNegTrue * asu1S.toReal - bsl1S.toReal ≤ DU1I.hi.toReal :=
                                (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2
                              have hpl_cs : plCs.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                                have hm_div := (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                                refine hm_div.trans ((div_le_iff₀ hasu0_pos).mpr ?_)
                                have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                                have h3 := mul_le_mul_of_nonneg_left ha0.2 measureReal_nonneg (a := (P : Measure ℝ).real (Ioi 0))
                                linarith only [h1, hP.halfAbsMean_sq_le_pos_prob_mul_second, h3]
                              have hpl_hk : plHk.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                                have hp_hk := hhk0.2.2.2.2.1 DU0I.hi.toReal hDU0_pos hDU0_ge
                                have hnum_le : numHk0.toReal ≤ max 0 (rPosTrue * mlS.toReal - asu0S.toReal) := by
                                  dsimp [numHk0]; rw [SInt.toReal_maxZero]
                                  exact max_le_max le_rfl
                                    (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                                have hsq_le := pow_le_pow_left₀
                                  (by dsimp [numHk0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                                have hterm := DInterval.mem_add
                                  (DInterval.mem_divPos hRp_pg (ptFA_mem mlS) hRpos_mem)
                                  (DInterval.mem_divPos hdenHk_ok.1 (DInterval.mem_sq (ptFA_mem numHk0))
                                    (DInterval.mem_mul hRpos_mem (ptFA_mem DU0I.hi)))
                                have hdiv_le := div_le_div_of_nonneg_right hsq_le (mul_pos hhk0.1 hDU0_pos).le
                                linarith only [hterm.1, hdiv_le, hp_hk]
                              have hql_cs : qlCs.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                                have hm_div := (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                                refine hm_div.trans ((div_le_iff₀ hasu1_pos).mpr ?_)
                                have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                                have h3 := mul_le_mul_of_nonneg_left ha1.2 measureReal_nonneg (a := (P : Measure ℝ).real (Iio 0))
                                linarith only [h1, hP.halfAbsMean_sq_le_neg_prob_mul_second, h3]
                              have hql_hk : qlHk.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                                have hq_hk := hhk1.2.2.2.2.1 DU1I.hi.toReal hDU1_pos hDU1_ge
                                have hnum_le : numHk1.toReal ≤ max 0 (rNegTrue * mlS.toReal - asu1S.toReal) := by
                                  dsimp [numHk1]; rw [SInt.toReal_maxZero]
                                  exact max_le_max le_rfl
                                    (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                                have hsq_le := pow_le_pow_left₀
                                  (by dsimp [numHk1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                                have hterm := DInterval.mem_add
                                  (DInterval.mem_divPos hRn_pg (ptFA_mem mlS) hRneg_mem)
                                  (DInterval.mem_divPos hdenHk_ok.2 (DInterval.mem_sq (ptFA_mem numHk1))
                                    (DInterval.mem_mul hRneg_mem (ptFA_mem DU1I.hi)))
                                have hdiv_le := div_le_div_of_nonneg_right hsq_le (mul_pos hhk1.1 hDU1_pos).le
                                linarith only [hterm.1, hdiv_le, hq_hk]
                              have hp_add_q : (P : Measure ℝ).real (Ioi 0) + (P : Measure ℝ).real (Iio 0) ≤ 1 := by
                                have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
                                  measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
                                rw [measureReal_compl measurableSet_Ioi, probReal_univ] at hmono
                                linarith only [hmono]
                              refine ⟨?_, ?_⟩
                              · dsimp [plS]; rw [SInt.toReal_max, SInt.toReal_max]
                                exact max_le hp_panel.1 (max_le hpl_cs hpl_hk)
                              · dsimp [puS]; rw [SInt.toReal_min]
                                refine le_min hp_panel.2 ?_
                                have hql_le : (SInt.max qlCs qlHk).toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                                  rw [SInt.toReal_max]; exact max_le hql_cs hql_hk
                                have hsub := (DInterval.mem_sub mem_one_natG (ptFA_mem (SInt.max qlCs qlHk))).2
                                linarith only [hp_add_q, hql_le, hsub]
                            by_cases hpu_lt_pl : SInt.blt puS plS = true
                            · simp -zetaDelta only [hpu_lt_pl, ↓reduceIte]
                              linarith only [(SInt.blt_iff_toReal_lt _ _).mp hpu_lt_pl, hpb.1, hpb.2]
                            · simp -zetaDelta only [hpu_lt_pl, Bool.false_eq_true, ↓reduceIte]
                              by_cases hplpu_open : (SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) = true
                              · simp -zetaDelta only [hplpu_open, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                rw [Bool.and_eq_true] at hplpu_open
                                have hpl_pos := sint_blt_zero hplpu_open.1
                                have hpu_lt1 : puS.toReal < 1 :=
                                  ((SInt.blt_iff_toReal_lt _ _).mp hplpu_open.2).trans_le mem_one_natG.1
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
                                have hK4_mem := DInterval.mem_divPos hdenR_pg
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
                                obtain ⟨hc4_pos_t, hc4_pos_u⟩ := hhk0.2.2.2.2.2.1 denm0I.hi.toReal corr0S.toReal hdm0_pos
                                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem muS)) (ptFA_mem asl0S)).2 hcorr0_le
                                obtain ⟨hc4_neg_t, hc4_neg_u⟩ := hhk1.2.2.2.2.2.1 denm1I.hi.toReal corr1S.toReal hdm1_pos
                                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem muS)) (ptFA_mem asl1S)).2 hcorr1_le
                                have hc4u0 : posFourthMoment P ≤ c4u0S.toReal :=
                                  hc4_pos_u.trans (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem bsu0S)) (ptFA_mem corr0S)).2
                                have hc4u1 : negFourthMoment P ≤ c4u1S.toReal :=
                                  hc4_neg_u.trans (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem bsu1S)) (ptFA_mem corr1S)).2
                                by_cases hc4_emp : (SInt.blt c4u0S SInt.zero || SInt.blt c4u1S SInt.zero) = true
                                · simp -zetaDelta only [hc4_emp, ↓reduceIte]
                                  rw [Bool.or_eq_true] at hc4_emp
                                  rcases hc4_emp with hc | hc
                                  · linarith only [sint_blt_neg hc, hc4u0,
                                      show 0 ≤ posFourthMoment P from setIntegral_nonneg measurableSet_Ioi (fun _ _ => by positivity)]
                                  · linarith only [sint_blt_neg hc, hc4u1,
                                      show 0 ≤ negFourthMoment P from setIntegral_nonneg measurableSet_Iio (fun _ _ => by positivity)]
                                · simp -zetaDelta only [hc4_emp, Bool.false_eq_true, ↓reduceIte]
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
                                      have h1 := mul_le_mul_of_nonneg_left hρ.2
                                        (by linarith only [hrPos_pos, hrNeg_pos] : 0 ≤ rPosTrue + rNegTrue)
                                      linarith only [h1]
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
                                  set gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
                                  set pearLoS := (DInterval.add oneI (DInterval.sq (ptFA gammaLS))).lo
                                  set m4LoS := SInt.max gramLoS pearLoS
                                  have hm4_lo : m4LoS.toReal ≤ fourthMoment P := by
                                    dsimp [m4LoS]; rw [SInt.toReal_max]
                                    refine max_le ?_ ?_
                                    · have hgram := hP.fourthMoment_ge_gram_projection h4
                                      have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptFA_mem rlS))
                                        (DInterval.mem_divPos hdenB_pg (DInterval.mem_sq (ptFA_mem distS)) hdenB_mem)).1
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
                                      linarith only [hgram, hgram_lo, hquot_le, hρ2_le]
                                    · have hpear := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
                                      have hγp0 : 0 ≤ gammaLS.toReal := by
                                        dsimp [gammaLS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
                                      have hγp_le : gammaLS.toReal ≤ |thirdSignedMoment P| := by
                                        dsimp [gammaLS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
                                        exact max_le (abs_nonneg _)
                                          (max_le (hγ.1.trans (le_abs_self _)) ((neg_le_neg hγ.2).trans (neg_le_abs _)))
                                      have hsq := pow_le_pow_left₀ hγp0 hγp_le 2; rw [sq_abs] at hsq
                                      have hplo := (DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptFA_mem gammaLS))).1
                                      linarith only [hpear, hsq, hplo]
                                  by_cases hMc_emp : (SInt.blt McS oneI.lo || SInt.blt McS m4LoS) = true
                                  · simp -zetaDelta only [hMc_emp, ↓reduceIte]
                                    rw [Bool.or_eq_true] at hMc_emp
                                    rcases hMc_emp with hc | hc
                                    · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc, mem_one_natG.1,
                                        hP.one_le_fourthMoment h4, hM4_Mc]
                                    · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc, hm4_lo, hM4_Mc]
                                  · simp -zetaDelta only [hMc_emp, Bool.false_eq_true, ↓reduceIte]
                                    set corr5_0S := (DInterval.divPos
                                      (DInterval.sq (ptFA (SInt.maxZero
                                        (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo)))
                                      (ptFA DU0I.hi)).lo
                                    set corr5_1S := (DInterval.divPos
                                      (DInterval.sq (ptFA (SInt.maxZero
                                        (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo)))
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
                                          DInterval.mem_divPos hdenR_pg hnum5 hdenR_mem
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
                                    · simp -zetaDelta only [heta_emp, ↓reduceIte]
                                      linarith only [(SInt.blt_iff_toReal_lt _ _).mp heta_emp, mem_one_natG.1,
                                        hP.one_le_fifthAbsoluteMoment h5, hM5_etac]
                                    · simp -zetaDelta only [heta_emp, Bool.false_eq_true, ↓reduceIte]
                                      set ko0 := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
                                        asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
                                      obtain ⟨hk1_mem, hu_mem, hko_d0, hko_d, hko_lv, _hko_gp, hko_bj,
                                        hko_ch, hko_dl0, hko_dl⟩ :=
                                        precomputeGenBox4KOmegaUnlic_sound hP hRneg_mem hsupp h4 hrl_pos
                                          (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
                                          hρ hβ hγ hm.2 ⟨mlS.toReal, hm.1⟩ ha0 ha1 hb0 hb1 hc4u0 hc4u1 hM4_Mc
                                      by_cases hko_emp : (SInt.blt ko0.kHiS ko0.kLoS || SInt.blt ko0.uhiS ko0.uloS) = true
                                      · simp -zetaDelta only [hko_emp, ↓reduceIte]
                                        rw [Bool.or_eq_true] at hko_emp
                                        rcases hko_emp with hc | hc
                                        · linarith only [hk1_mem.1, hk1_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                                        · linarith only [hu_mem.1, hu_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                                      · simp -zetaDelta only [hko_emp, Bool.false_eq_true, ↓reduceIte]
                                        have hd_in_unw : DInUnwSound P dInOpt := by
                                          cases dInOpt with
                                          | none => trivial
                                          | some dInS =>
                                            have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
                                              mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
                                            exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
                                        set e5d : Bool := evalE5dDI dInOpt ko0.dlowerBaseS
                                        by_cases he5 : e5d = true
                                        · simp -zetaDelta only [he5, ↓reduceIte]
                                          change evalE5dDI dInOpt ko0.dlowerBaseS = true at he5
                                          cases hdO : dInOpt with
                                          | none => rw [hdO] at he5; cases he5
                                          | some dInS =>
                                            rw [hdO] at he5 hd_in_unw
                                            unfold evalE5dDI at he5
                                            unfold DInUnwSound at hd_in_unw
                                            dsimp -zetaDelta only at he5 hd_in_unw
                                            change ko0.dlowerBaseS.toReal ≤ supportGapDefect P at hko_dl
                                            linarith only [(SInt.blt_iff_toReal_lt _ _).mp he5, hd_in_unw, hko_dl]
                                        · simp -zetaDelta only [he5, Bool.false_eq_true, ↓reduceIte]
                                          set chUnlicEff : SInt :=
                                            evalChUnlicEffDI RmaxI.hi rlS ruS glS muS ko0.chargeUnlicS
                                          have hch_eff : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
                                              chUnlicEff.toReal := by
                                            dsimp only [chUnlicEff, evalChUnlicEffDI]
                                            cases hgp : evalNegGapPot16DI RmaxI.hi rlS with
                                            | none => exact hko_ch
                                            | some gamTightS =>
                                              dsimp only
                                              rw [SInt.toReal_min]
                                              refine le_min hko_ch ?_
                                              obtain ⟨_, hgam_nn, hgam_sub⟩ := evalNegGapPot16DI_sound hgp
                                              have hsupp_Rhi : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ RmaxI.hi.toReal :=
                                                hsupp_sym.mono fun _ hx => hx.trans hRmax_mem.2
                                              have hneg_c := hP.countable_negative_gap_charge (boundedSupportGaps P)
                                                hsupp_Rhi
                                                (fun i => (boundedSupportGap_endpoints_of_ae_abs_le hsupp_Rhi i).1)
                                                hrl_pos hρ.1 hgam_nn hgam_sub
                                              change 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
                                                (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P +
                                                  (3 / 2) * gamTightS.toReal *
                                                    (thirdAbsoluteMoment P - thirdSignedMoment P) at hneg_c
                                              set JhS := SInt.min
                                                (DInterval.add (ptDI002 ruS) (DInterval.mulNat 2 (ptDI002 muS))).hi
                                                (DInterval.divNat
                                                  (DInterval.sub
                                                    (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi))
                                                      (ptDI002 ruS))
                                                    (ptDI002 glS)) 3).hi
                                              have hJh_ge : supportGapJ P ≤ JhS.toReal := by
                                                dsimp [JhS]; rw [SInt.toReal_min]
                                                refine le_min ?_ ?_
                                                · have hdi := (DInterval.mem_add (ptDI_memG ruS)
                                                    (DInterval.mem_mulNat 2 (ptDI_memG muS))).2
                                                  push_cast at hdi
                                                  linarith only [hP.supportGapJ_bounds.2.1, hρ.2, hm.2, hdi]
                                                · have hD_nn : 0 ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P -
                                                      thirdSignedMoment P - 3 * supportGapJ P := hP.supportGapDefect_nonneg
                                                  have hdi := (DInterval.mem_divNat
                                                    (DInterval.mem_sub
                                                      (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptDI_memG sigma10DI.hi))
                                                        (ptDI_memG ruS))
                                                      (ptDI_memG glS)) (by decide : 1 ≤ 3)).2
                                                  push_cast at hdi
                                                  have hmul : (3 + Real.sqrt 10) * thirdAbsoluteMoment P ≤
                                                      (3 + sigma10DI.hi.toReal) * ruS.toReal :=
                                                    mul_le_mul (by linarith [mem_sigma10DI.2]) hρ.2 (hrl_pos.le.trans hρ.1)
                                                      (by linarith [Real.sqrt_nonneg 10, mem_sigma10DI.2])
                                                  linarith only [hD_nn, hdi, hmul, hγ.1]
                                              have hρ2 := pow_le_pow_left₀ (hrl_pos.le.trans hρ.1) hρ.2 2
                                              have ht1 : (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P ≤
                                                  (3 / 8) * ruS.toReal ^ 2 * JhS.toReal :=
                                                mul_le_mul (mul_le_mul_of_nonneg_left hρ2 (by norm_num)) hJh_ge
                                                  hP.supportGapJ_bounds.1 (by positivity)
                                              have ht2 : (3 / 2) * gamTightS.toReal *
                                                  (thirdAbsoluteMoment P - thirdSignedMoment P) ≤
                                                  (3 / 2) * gamTightS.toReal * (ruS.toReal - glS.toReal) :=
                                                mul_le_mul_of_nonneg_left (by linarith only [hρ.2, hγ.1]) (by positivity)
                                              have hdi := (DInterval.mem_add
                                                (DInterval.mem_divNat
                                                  (DInterval.mem_mulNat 3
                                                    (DInterval.mem_mul (ptFA_mem gamTightS)
                                                      (DInterval.mem_sub (ptDI_memG ruS) (ptDI_memG glS))))
                                                  (by decide : 1 ≤ 2))
                                                (DInterval.mem_divNat
                                                  (DInterval.mem_mulNat 3
                                                    (DInterval.mem_mul (DInterval.mem_sq (ptDI_memG ruS)) (ptDI_memG JhS)))
                                                  (by decide : 1 ≤ 8))).2
                                              push_cast at hdi
                                              linarith only [hneg_c, ht1, ht2, hdi,
                                                show (3 : ℝ) * (gamTightS.toReal * (ruS.toReal - glS.toReal)) / 2 =
                                                  (3 / 2) * gamTightS.toReal * (ruS.toReal - glS.toReal) by ring,
                                                show (3 : ℝ) * (ruS.toReal ^ 2 * JhS.toReal) / 8 =
                                                  (3 / 8) * ruS.toReal ^ 2 * JhS.toReal by ring]
                                          revert hd_in hd_in_unw
                                          set gapEpRes : Option GenGapEpResult :=
                                            evalGapEpResDI plS puS mlS muS asl0S asu0S asl1S asu1S
                                              bsl0S bsl1S rlS guS RposI RnegI dInOpt
                                          intro hd_in hd_in_unw
                                          have hgapEp_sound : GapEpResSound P gapEpRes := by
                                            dsimp only [gapEpRes, evalGapEpResDI]
                                            cases hdOpt : dInOpt with
                                            | none => trivial
                                            | some dInS =>
                                              rw [hdOpt] at hd_in_unw; dsimp only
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
                                          refine step_noEmpty_matchRichPre hgapRes_ne ?_
                                          revert hgapEp_sound hgapRes_ne
                                          set gapEpOpt : Option GenGapEndpoints := evalGapEpOptDI gapEpRes
                                          intro hgapEp_sound hgapRes_ne
                                          have hgapOpt_sound : GapEpOptSound P gapEpOpt := by
                                            dsimp only [gapEpOpt, evalGapEpOptDI]
                                            rcases hgapRes : gapEpRes with _ | (_ | ep)
                                            · trivial
                                            · exact False.elim (hgapRes_ne hgapRes)
                                            · rw [hgapRes] at hgapEp_sound; exact hgapEp_sound
                                          exact ⟨hc0_pos, hrl_pos, hml_pos,
                                            ⟨rNegTrue, rPosTrue, hRneg_mem, hRpos_mem, hRmax_mem, hsupp⟩,
                                            hpb, hρ, hβ, hγ, hm,
                                            hb0.2, hb1.2, hm4_lo, hM4_Mc, hM5_etac, hgapOpt_sound,
                                            hk1_mem, hu_mem, hko_d0, hko_d, hko_lv, hko_bj,
                                            hch_eff, hko_dl0, hko_dl⟩
                              · simp -zetaDelta only [hplpu_open, Bool.not_false, ↓reduceIte]
                          · simp -zetaDelta only [hdenHk_ok, Bool.not_false, ↓reduceIte]
                        · simp -zetaDelta only [hhk_pos, Bool.not_false, ↓reduceIte]
          · simp -zetaDelta only [hdenR_pg, Bool.not_false, ↓reduceIte]
        · simp -zetaDelta only [hdenB_pg, Bool.not_false, ↓reduceIte]
      · simp -zetaDelta only [hg2, Bool.not_false, ↓reduceIte]
    · simp -proj -zetaDelta only [hg1, Bool.not_false, ↓reduceIte]
  · simp -proj -zetaDelta only [hg0, Bool.not_false, ↓reduceIte]

private theorem centralGapP1OnIntervalsDI_mem {aI bI : DInterval} {a b : ℝ}
    (ha : aI.mem a) (hb : bI.mem b) :
    (centralGapP1OnIntervalsDI aI bI).mem (centralGapP1 a b) := by
  unfold centralGapP1OnIntervalsDI centralGapP1
  have hm := DInterval.mem_sub
    (DInterval.mem_add
      (DInterval.mem_divNat (DInterval.mem_pow hb 3) (by decide : 1 ≤ 3))
      (DInterval.mem_divNat (DInterval.mem_mul ha (DInterval.mem_sq hb)) (by decide : 1 ≤ 2)))
    (DInterval.mem_divNat (DInterval.mem_pow ha 3) (by decide : 1 ≤ 6))
  push_cast at hm; exact hm

set_option maxHeartbeats 1600000 in
/-- Soundness of `evalRichPostDI` given `RichBoxPreSound` and high-frequency bound `hhc`. -/
private theorem evalRichPostDI_sound
    {N n : Nat} {hcHi : SInt} {KI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt} {pre : RichBoxPre}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K : ℝ} (hK_mem : KI.mem K) (hK_lo_nn : 0 ≤ KI.lo.toReal)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hpre : RichBoxPreSound P c0Lo pre) :
    match evalRichPostDI N hcHi KI c0Lo capHi rawInOpt dInOpt pre with
    | .fail => True
    | .empty => False
    | .ok info =>
      info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      signedSecondMoment P ∈ Icc info.blS.toReal info.buS.toReal ∧
      info.mlS.toReal ≤ halfAbsMean P ∧
      -info.hmHiS.toReal ≤ H ∧ H ≤ info.hpHiS.toReal ∧
      (∃ qi ∈ ([info.q0, info.qs, info.q1] : List BoxQuadSInt),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ boxQuadVal qi H) ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) := by
  unfold evalRichPostDI; dsimp -iota -proj -zetaDelta only
  by_cases hg_top : (Nat.ble 5 N && SInt.ble SInt.zero hcHi) = true
  · simp -zetaDelta only [hg_top, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.and_eq_true] at hg_top
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hg_top.1
    have hn_pos : 0 < n := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
    have hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant) :=
      hK_mem.1.trans hK_exc
    have hd_in_unw : DInUnwSound P dInOpt := by
      cases dInOpt with
      | none => trivial
      | some dInS =>
        have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
          mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
        exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
    rcases hpre with ⟨hc0_pos, hrl_pos, hml_pos,
      ⟨rNegTrue, rPosTrue, hRneg_mem, hRpos_mem, hRmax_mem, hsupp⟩,
      _hpb, hρ, hβ, hγ, hm,
      hb0_hi, hb1_hi, hm4_lo, hM4_Mc, hM5_etac, hgapOpt_sound,
      hk1_mem, hu_mem, hko_d0, hko_d, hko_lv, hko_bj, hch_eff, hko_dl0, hko_dl⟩
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
      ae_abs_le_max_of_ae_mem_Icc hsupp
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    cases hpf : pairedLowWithHighCapDI N pre.RmaxI pre.McS pre.etacS pre.glS pre.guS hcHi with
    | none => trivial
    | some pfPair =>
      rcases pfPair with ⟨pfKf, pfSf⟩
      dsimp -zetaDelta only
      obtain ⟨_, hsf_nn, hf_pair⟩ := pairedLowWithHighCapDI_sound hP hNn H hRmax_mem hsupp_sym
        hM4_Mc hM5_etac hγ hhc hpf
      set oneI := DInterval.ofNat 1
      set wpI := DInterval.sub (ptDI002 sigma10DI.lo) oneI
      set wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
      set aUnlicFrom := fun (bjEffS chS : SInt) =>
        (DInterval.sub
          (DInterval.sub
            (DInterval.add (DInterval.add (ptDI002 bjEffS) (ptDI002 chS))
              (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
            (DInterval.divNat (ptDI002 pre.rlS) 2))
          pre.ko0.lossValI).hi
      have haUnlic_sound : ∀ (bjEffS chS : SInt),
          (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ bjEffS.toReal →
          3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chS.toReal →
          3 * signedSecondMoment P * supportGapJ P / 2 +
              3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
            (aUnlicFrom bjEffS chS).toReal := by
        intro bjEffS chS hbj hch
        have hcA := hP.constantTerm_le_Aconst h5 hrl_pos.le hρ hko_d0 hko_d hbj hch
        have hdi := (DInterval.mem_sub
          (DInterval.mem_sub
            (DInterval.mem_add
              (DInterval.mem_add (ptDI_memG bjEffS) (ptDI_memG chS))
              (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG pre.ruS) 3) (by decide : 1 ≤ 4)))
            (DInterval.mem_divNat (ptDI_memG pre.rlS) (by decide : 1 ≤ 2)))
          hko_lv).2
        push_cast at hdi
        exact hcA.trans hdi
      revert hd_in hd_in_unw hgapOpt_sound
      set lic6 : SInt × SInt × SInt × SInt × SInt × SInt :=
        evalRichLic6DI wpI wmI aUnlicFrom pre dInOpt
      intro hd_in hd_in_unw hgapOpt_sound
      have hlic6_sound :
          let (dlowerS, AS, Al0S, Bl0S, uloEffS, uhiEffS) := lic6
          0 ≤ dlowerS.toReal ∧ dlowerS.toReal ≤ supportGapDefect P ∧
          3 * signedSecondMoment P * supportGapJ P / 2 +
              3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
            AS.toReal ∧
          supportGapOmega P ∈ Icc uloEffS.toReal uhiEffS.toReal ∧
          (0 < Al0S.toReal ∨ 0 < Bl0S.toReal →
            ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
              Al0S.toReal ≤ -g.left ∧ Bl0S.toReal ≤ g.right) := by
        dsimp -zeta -zetaDelta only [lic6, evalRichLic6DI]
        cases hgo : pre.gapEpOpt with
        | none =>
          dsimp -zeta -zetaDelta only
          refine ⟨hko_dl0, hko_dl, haUnlic_sound _ _ hko_bj hch_eff, hu_mem, ?_⟩
          rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
        | some ep =>
          cases hdOpt : dInOpt with
          | none =>
            dsimp -zeta -zetaDelta only
            refine ⟨hko_dl0, hko_dl, haUnlic_sound _ _ hko_bj hch_eff, hu_mem, ?_⟩
            rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
          | some dInS =>
            rw [hgo] at hgapOpt_sound
            rw [hdOpt] at hd_in_unw
            dsimp -zetaDelta only
            by_cases hlic_if : (wpI.posGuard && wmI.posGuard &&
                SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
                SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlic_if)]
              dsimp -zetaDelta only
              simp only [Bool.and_eq_true] at hlic_if
              rcases hlic_if with ⟨⟨⟨⟨⟨hwp_pg, hwm_pg⟩, hAl0_nn_b⟩, _⟩, hBl0_nn_b⟩, _⟩
              obtain ⟨hdl_nn, hdl_le, hch_new, hAc_bound⟩ :=
                gen_box_licPack_sound hP hRneg_mem hRpos_mem hsupp
                  hrl_pos hρ hβ hγ hml_pos hm hb0_hi hb1_hi hko_d0 hko_d
                  hko_lv hch_eff hko_dl0 hko_dl hgapOpt_sound hwp_pg hwm_pg
              obtain ⟨gc, hgcL, hgcR, hAl_nn, hAl_le, hAu_ge, hBl_nn, hBl_le, hBu_ge,
                _hqm_le, _hmq_le, hdout_nn, hdout_ge⟩ := hgapOpt_sound
              -- 1. Signed `bjSignedS` bound using `D ≤ dInS`:
              set jLoS := SInt.maxZero (DInterval.divNat
                (DInterval.sub
                  (DInterval.sub
                    (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptFA sigma10DI.lo))
                      (ptFA pre.rlS))
                    (ptFA pre.guS))
                  (ptFA dInS)) 3).lo
              set jHiS := SInt.min
                (DInterval.add (ptFA pre.ruS) (DInterval.mulNat 2 (ptFA pre.muS))).hi
                (DInterval.divNat
                  (DInterval.sub
                    (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptFA sigma10DI.hi))
                      (ptFA pre.ruS))
                    (ptFA pre.glS)) 3).hi
              have hjLo_le : jLoS.toReal ≤ supportGapJ P := by
                dsimp [jLoS]; rw [SInt.toReal_maxZero]
                refine max_le hP.supportGapJ_bounds.1 ?_
                dsimp [DInUnwSound] at hd_in_unw
                have hdef_eq : supportGapDefect P =
                    (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
                      3 * supportGapJ P := rfl
                have hmul_s : (3 + sigma10DI.lo.toReal) * pre.rlS.toReal ≤
                    (3 + Real.sqrt 10) * thirdAbsoluteMoment P :=
                  mul_le_mul (by linarith [mem_sigma10DI.1]) hρ.1 hrl_pos.le (by positivity)
                have hdi := (DInterval.mem_divNat
                  (DInterval.mem_sub
                    (DInterval.mem_sub
                      (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptFA_mem sigma10DI.lo))
                        (ptFA_mem pre.rlS))
                      (ptFA_mem pre.guS))
                    (ptFA_mem dInS))
                  (by decide : 1 ≤ 3)).1
                push_cast at hdi
                linarith only [hdef_eq, hd_in_unw, hmul_s, hγ.2, hdi]
              have hjHi_ge : supportGapJ P ≤ jHiS.toReal := by
                dsimp [jHiS]; rw [SInt.toReal_min]
                refine le_min ?_ ?_
                · have hdi := (DInterval.mem_add (ptFA_mem pre.ruS)
                    (DInterval.mem_mulNat 2 (ptFA_mem pre.muS))).2
                  push_cast at hdi
                  linarith only [hP.supportGapJ_bounds.2.1, hρ.2, hm.2, hdi]
                · have hD_nn : 0 ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P -
                      thirdSignedMoment P - 3 * supportGapJ P := hP.supportGapDefect_nonneg
                  have hdi := (DInterval.mem_divNat
                    (DInterval.mem_sub
                      (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptFA_mem sigma10DI.hi))
                        (ptFA_mem pre.ruS))
                      (ptFA_mem pre.glS))
                    (by decide : 1 ≤ 3)).2
                  push_cast at hdi
                  have hmul := mul_le_mul
                    (by linarith [mem_sigma10DI.2] : 3 + Real.sqrt 10 ≤ 3 + sigma10DI.hi.toReal)
                    hρ.2 (hrl_pos.le.trans hρ.1)
                    (by linarith [Real.sqrt_nonneg 10, mem_sigma10DI.2] :
                      0 ≤ 3 + sigma10DI.hi.toReal)
                  linarith only [hD_nn, hdi, hmul, hγ.1]
              have hJg_mem : supportGapJ P + thirdSignedMoment P ∈
                  Icc (DInterval.add (ptFA jLoS) (ptFA pre.glS)).lo.toReal
                      (DInterval.add (ptFA jHiS) (ptFA pre.guS)).hi.toReal :=
                ⟨(DInterval.mem_add (ptFA_mem jLoS) (ptFA_mem pre.glS)).1.trans
                  (add_le_add hjLo_le hγ.1),
                 (add_le_add hjHi_ge hγ.2).trans
                  (DInterval.mem_add (ptFA_mem jHiS) (ptFA_mem pre.guS)).2⟩
              have hbj_signed : (3 / 2) * signedSecondMoment P *
                  (supportGapJ P + thirdSignedMoment P) ≤
                  (DInterval.divNat (DInterval.mulNat 3 (ptFA
                    (rectProductUpperSInt pre.blS pre.buS
                      (DInterval.add (ptFA jLoS) (ptFA pre.glS)).lo
                      (DInterval.add (ptFA jHiS) (ptFA pre.guS)).hi))) 2).hi.toReal := by
                have hprod := rectProductUpperSInt_sound hβ hJg_mem
                have hdi := (DInterval.mem_divNat
                  (DInterval.mem_mulNat 3 (ptFA_mem
                    (rectProductUpperSInt pre.blS pre.buS
                      (DInterval.add (ptFA jLoS) (ptFA pre.glS)).lo
                      (DInterval.add (ptFA jHiS) (ptFA pre.guS)).hi)))
                  (by decide : 1 ≤ 2)).2
                push_cast at hdi
                linarith only [hprod, hdi,
                  show (3 : ℝ) * (signedSecondMoment P * (supportGapJ P + thirdSignedMoment P)) / 2 =
                    (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) by ring]
              -- 2. Central-gap `supportGapOmega P` bounds (`uloCandS`, `uhiCandS`):
              set tpS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu0S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
              set tmS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu1S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
              have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                (measure_eq_zero_iff_ae_notMem.mp gc.measure_gap).mono fun x hx => by
                  simp only [mem_Ioo, not_and_or, not_lt] at hx
                  exact hx.imp (by simp only [neg_neg]; exact id) id
              have hcm := hP.central_gap_moment_bounds (neg_pos.mpr hgcL).le hgcR.le hgap_ae
              have hTp0 : 0 ≤ centralTPos P gc.right := hcm.2.2.1
              have hTn0 : 0 ≤ centralTNeg P (-gc.left) := hcm.2.2.2.1
              have hTp_le : centralTPos P gc.right ≤ tpS.toReal := by
                dsimp [tpS]; rw [SInt.toReal_min]
                refine le_min ?_ ?_
                · rw [SInt.toReal_maxZero]
                  refine le_trans ?_ (le_max_right 0 _)
                  have h1 : centralTPos P gc.right ≤ posThirdMoment P - halfAbsMean P * ep.Bl0S.toReal ^ 2 := by
                    have hsub_t : centralTPos P gc.right = posThirdMoment P - halfAbsMean P * gc.right ^ 2 := rfl
                    have hB2 := pow_le_pow_left₀ hBl_nn hBl_le 2
                    have hmB2 := mul_le_mul_of_nonneg_left hB2 hP.halfAbsMean_pos.le
                    linarith only [hsub_t, hmB2]
                  have hdi := (DInterval.mem_sub (ptDI_memG pre.bsu0S)
                    (DInterval.mem_mul (ptDI_memG pre.mlS) (DInterval.mem_sq (ptDI_memG ep.Bl0S)))).2
                  have hm_lo := mul_le_mul_of_nonneg_right hm.1 (sq_nonneg ep.Bl0S.toReal)
                  linarith only [h1, hb0_hi, hm_lo, hdi]
                · have hwp_mem : wpI.mem (sigma10DI.lo.toReal - 1) :=
                    DInterval.mem_sub (ptDI_memG sigma10DI.lo) mem_one_natG
                  have hwp_pos := ((DInterval.posGuard_iff wpI).mp hwp_pg).trans_le hwp_mem.1
                  have hdi := (DInterval.mem_divPos hwp_pg (ptDI_memG ep.doutS) hwp_mem).2
                  have h1 : (sigma10DI.lo.toReal - 1) * centralTPos P gc.right ≤ ep.doutS.toReal := by
                    have hm1 := mul_le_mul_of_nonneg_right
                      (by linarith [mem_sigma10DI.1] : sigma10DI.lo.toReal - 1 ≤ Real.sqrt 10 - 1) hTp0
                    have hm2 : 0 ≤ (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) := by positivity
                    linarith only [hm1, hm2, hdout_ge.2]
                  exact ((le_div_iff₀ hwp_pos).mpr (by linarith only [h1])).trans hdi
              have hTm_le : centralTNeg P (-gc.left) ≤ tmS.toReal := by
                dsimp [tmS]; rw [SInt.toReal_min]
                refine le_min ?_ ?_
                · rw [SInt.toReal_maxZero]
                  refine le_trans ?_ (le_max_right 0 _)
                  have h1 : centralTNeg P (-gc.left) ≤ negThirdMoment P - halfAbsMean P * ep.Al0S.toReal ^ 2 := by
                    have hsub_t : centralTNeg P (-gc.left) = negThirdMoment P - halfAbsMean P * (-gc.left) ^ 2 := rfl
                    have hA2 := pow_le_pow_left₀ hAl_nn hAl_le 2
                    have hmA2 := mul_le_mul_of_nonneg_left hA2 hP.halfAbsMean_pos.le
                    linarith only [hsub_t, hmA2]
                  have hdi := (DInterval.mem_sub (ptDI_memG pre.bsu1S)
                    (DInterval.mem_mul (ptDI_memG pre.mlS) (DInterval.mem_sq (ptDI_memG ep.Al0S)))).2
                  have hm_lo := mul_le_mul_of_nonneg_right hm.1 (sq_nonneg ep.Al0S.toReal)
                  linarith only [h1, hb1_hi, hm_lo, hdi]
                · have hwm_mem : wmI.mem (sigma10DI.lo.toReal + 1) :=
                    DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_one_natG
                  have hwm_pos := ((DInterval.posGuard_iff wmI).mp hwm_pg).trans_le hwm_mem.1
                  have hdi := (DInterval.mem_divPos hwm_pg (ptDI_memG ep.doutS) hwm_mem).2
                  have h1 : (sigma10DI.lo.toReal + 1) * centralTNeg P (-gc.left) ≤ ep.doutS.toReal := by
                    have hm1 := mul_le_mul_of_nonneg_right
                      (by linarith [mem_sigma10DI.1] : sigma10DI.lo.toReal + 1 ≤ Real.sqrt 10 + 1) hTn0
                    have hm2 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P gc.right := by
                      have : 1 ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
                      positivity
                    linarith only [hm1, hm2, hdout_ge.2]
                  exact ((le_div_iff₀ hwm_pos).mpr (by linarith only [h1])).trans hdi
              have homega_cand : supportGapOmega P ∈
                  Icc (SInt.max pre.ko0.uloS
                        (DInterval.add
                          (DInterval.sub
                            (ptFA (if SInt.ble SInt.zero
                                (SInt.min (centralGapP1OnIntervalsDI (ptFA ep.Al0S) (ptFA ep.Bl0S)).lo
                                  (centralGapP1OnIntervalsDI (ptFA ep.AuS) (ptFA ep.Bl0S)).lo) then
                              (DInterval.mul (ptFA pre.mlS)
                                (ptFA (SInt.min (centralGapP1OnIntervalsDI (ptFA ep.Al0S) (ptFA ep.Bl0S)).lo
                                  (centralGapP1OnIntervalsDI (ptFA ep.AuS) (ptFA ep.Bl0S)).lo))).lo
                            else
                              (DInterval.mul (ptFA pre.muS)
                                (ptFA (SInt.min (centralGapP1OnIntervalsDI (ptFA ep.Al0S) (ptFA ep.Bl0S)).lo
                                  (centralGapP1OnIntervalsDI (ptFA ep.AuS) (ptFA ep.Bl0S)).lo))).lo))
                            (DInterval.divNat (DInterval.mul pre.RmaxI (ptFA tmS)) 2))
                          (DInterval.divNat (DInterval.sub (ptFA pre.m4LoS) (DInterval.ofNat 3)) 6)).lo).toReal
                      (SInt.min pre.ko0.uhiS
                        (DInterval.add
                          (DInterval.add
                            (ptFA (SInt.maxZero (DInterval.mul (ptFA pre.muS)
                              (ptFA (centralGapP1OnIntervalsDI (ptFA (SInt.min (SInt.max ep.BuS ep.Al0S) ep.AuS))
                                (ptFA ep.BuS)).hi)).hi))
                            (DInterval.divNat (DInterval.mul pre.RmaxI (ptFA tpS)) 2))
                          (DInterval.divNat (DInterval.sub (ptFA pre.McS) (DInterval.ofNat 3)) 6)).hi).toReal := by
                set rMaxTrue := max rNegTrue rPosTrue
                have hrMax_nn : 0 ≤ rMaxTrue := (hP.one_le_support_radius hsupp_sym).trans' zero_le_one
                have hgap_meas : (P : Measure ℝ) (Ioo (-(-gc.left)) gc.right) = 0 := by
                  simpa only [neg_neg] using gc.measure_gap
                let G := boundedSupportGaps P
                let F := G.restrict {i | i ≠ gc}
                let s_pos : Set {i | i ≠ gc} := {i | gc.right ≤ F.u i}
                have hsplit_sum : G.J1 = G.charge1 gc + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
                  split_gap_sum G.charge1 (G.summable_charge1 hP h4) gc s_pos
                have hpos_i : ∀ i : s_pos, gc.right ≤ (F.restrict s_pos).u i ∧
                    (F.restrict s_pos).v i ≤ rMaxTrue :=
                  fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hsupp_sym i.val.val).2⟩
                have hneg_i : ∀ i : ↥(s_posᶜ), -rMaxTrue ≤ (F.restrict s_posᶜ).u i ∧
                    (F.restrict s_posᶜ).v i ≤ -(-gc.left) := by
                  intro i
                  refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hsupp_sym i.val.val).1, ?_⟩
                  rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
                  · have hh' : (F.restrict s_posᶜ).v i ≤ gc.left := hh
                    simpa only [neg_neg] using hh'
                  · exact False.elim (i.property hh)
                have hout_j1 := (hP.countable_outer_gapJ1_and_completed_square_bounds
                  (neg_pos.mpr hgcL).le hgcR.le hgap_meas hsupp_sym
                  (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i).1
                have hcent_eq : G.charge1 gc = halfAbsMean P * centralGapP1 (-gc.left) gc.right := by
                  simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
                    (central_gap_J1_J2_eq (neg_pos.mpr hgcL).le hgcR.le hgap_meas (thirdAbsoluteMoment P)).1
                have hP1_lo := centralGapP1_ge_rect_min hAl_nn hBl_nn ⟨hAl_le, hAu_ge⟩ ⟨hBl_le, hBu_ge⟩
                have hP1_hi := centralGapP1_le_clipped_max hAl_nn hBl_nn ⟨hAl_le, hAu_ge⟩ ⟨hBl_le, hBu_ge⟩
                set pclRawS := SInt.min
                  (centralGapP1OnIntervalsDI (ptFA ep.Al0S) (ptFA ep.Bl0S)).lo
                  (centralGapP1OnIntervalsDI (ptFA ep.AuS) (ptFA ep.Bl0S)).lo
                have hpclRaw_le : pclRawS.toReal ≤ centralGapP1 (-gc.left) gc.right := by
                  dsimp [pclRawS]; rw [SInt.toReal_min]
                  exact (min_le_min
                    (centralGapP1OnIntervalsDI_mem (ptFA_mem ep.Al0S) (ptFA_mem ep.Bl0S)).1
                    (centralGapP1OnIntervalsDI_mem (ptFA_mem ep.AuS) (ptFA_mem ep.Bl0S)).1).trans hP1_lo
                set pclS := if SInt.ble SInt.zero pclRawS then
                  (DInterval.mul (ptFA pre.mlS) (ptFA pclRawS)).lo
                else (DInterval.mul (ptFA pre.muS) (ptFA pclRawS)).lo
                have hpcl_le : pclS.toReal ≤ G.charge1 gc := by
                  rw [hcent_eq]; dsimp [pclS]
                  split_ifs with hp0
                  · exact (DInterval.mem_mul (ptFA_mem pre.mlS) (ptFA_mem pclRawS)).1.trans
                      (mul_le_mul hm.1 hpclRaw_le (sint_ble_zero hp0) hP.halfAbsMean_pos.le)
                  · have hp_neg : pclRawS.toReal < 0 := by
                      by_contra hge
                      exact hp0 ((SInt.ble_iff_toReal_le SInt.zero pclRawS).mpr
                        (by rw [SInt.toReal_zero]; exact not_lt.mp hge))
                    exact (DInterval.mem_mul (ptFA_mem pre.muS) (ptFA_mem pclRawS)).1.trans
                      ((mul_le_mul_of_nonpos_right hm.2 hp_neg.le).trans
                        (mul_le_mul_of_nonneg_left hpclRaw_le hP.halfAbsMean_pos.le))
                set aClipS := SInt.min (SInt.max ep.BuS ep.Al0S) ep.AuS
                have haClip_eq : aClipS.toReal = min (max ep.BuS.toReal ep.Al0S.toReal) ep.AuS.toReal := by
                  dsimp [aClipS]; rw [SInt.toReal_min, SInt.toReal_max]
                set pchRawS := (centralGapP1OnIntervalsDI (ptFA aClipS) (ptFA ep.BuS)).hi
                have hpchRaw_ge : centralGapP1 (-gc.left) gc.right ≤ pchRawS.toReal :=
                  hP1_hi.trans (by
                    have hm_c := (centralGapP1OnIntervalsDI_mem (ptFA_mem aClipS) (ptFA_mem ep.BuS)).2
                    rwa [haClip_eq] at hm_c)
                set pchHiS := SInt.maxZero (DInterval.mul (ptFA pre.muS) (ptFA pchRawS)).hi
                have hpch_ge : G.charge1 gc ≤ pchHiS.toReal := by
                  rw [hcent_eq]; dsimp [pchHiS]; rw [SInt.toReal_maxZero]
                  rcases le_total 0 (centralGapP1 (-gc.left) gc.right) with hp10 | hp10
                  · exact ((mul_le_mul hm.2 hpchRaw_ge hp10 (hP.halfAbsMean_pos.le.trans hm.2)).trans
                      (DInterval.mem_mul (ptFA_mem pre.muS) (ptFA_mem pchRawS)).2).trans
                      (le_max_right 0 _)
                  · exact (mul_nonpos_of_nonneg_of_nonpos hP.halfAbsMean_pos.le hp10).trans
                      (le_max_left 0 _)
                have hO_eq : supportGapOmega P = G.J1 + (fourthMoment P - 3) / 6 := rfl
                rw [SInt.toReal_max, SInt.toReal_min]
                refine ⟨max_le hu_mem.1 ?_, le_min hu_mem.2 ?_⟩
                · rw [hO_eq, hsplit_sum]
                  have hdi := (DInterval.mem_add
                    (DInterval.mem_sub (ptFA_mem pclS)
                      (DInterval.mem_divNat (DInterval.mem_mul hRmax_mem (ptFA_mem tmS))
                        (by decide : 1 ≤ 2)))
                    (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem pre.m4LoS) mem_three_natG)
                      (by decide : 1 ≤ 6))).1
                  push_cast at hdi
                  have hrm : rMaxTrue * centralTNeg P (-gc.left) / 2 ≤ rMaxTrue * tmS.toReal / 2 :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTm_le hrMax_nn) (by norm_num)
                  linarith only [hdi, hpcl_le, hout_j1.1, hrm, hm4_lo]
                · rw [hO_eq, hsplit_sum]
                  have hdi := (DInterval.mem_add
                    (DInterval.mem_add (ptFA_mem pchHiS)
                      (DInterval.mem_divNat (DInterval.mem_mul hRmax_mem (ptFA_mem tpS))
                        (by decide : 1 ≤ 2)))
                    (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem pre.McS) mem_three_natG)
                      (by decide : 1 ≤ 6))).2
                  push_cast at hdi
                  have hrp : rMaxTrue * centralTPos P gc.right / 2 ≤ rMaxTrue * tpS.toReal / 2 :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTp_le hrMax_nn) (by norm_num)
                  linarith only [hdi, hpch_ge, hout_j1.2, hrp, hM4_Mc]
              refine ⟨hdl_nn, hdl_le, ?_, homega_cand, fun _ => ⟨gc, hgcL, hgcR, hAl_le, hBl_le⟩⟩
              rw [SInt.toReal_min]
              refine le_min (haUnlic_sound _ _ hbj_signed hch_new) (hAc_bound.trans ?_)
              have hstep : ∀ (Ac pC : SInt),
                  Ac.toReal - pC.toReal * supportGapDefect P ≤
                    (DInterval.sub (ptDI002 Ac)
                      (DInterval.mul (ptDI002 pC)
                        (ptDI002 (if SInt.ble SInt.zero pC then
                          SInt.max pre.ko0.dlowerBaseS ep.mqLoS else dInS)))).hi.toReal := by
                intro Ac pC
                set dP := if SInt.ble SInt.zero pC then
                  SInt.max pre.ko0.dlowerBaseS ep.mqLoS else dInS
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
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hlic_if)]
              dsimp -zetaDelta only
              refine ⟨hko_dl0, hko_dl, haUnlic_sound _ _ hko_bj hch_eff, hu_mem, ?_⟩
              rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
      rcases hlic_eq : lic6 with ⟨dlowerS, AS, Al0S, Bl0S, uloEffS, uhiEffS⟩
      rw [hlic_eq] at hlic6_sound
      dsimp -zetaDelta only at hlic6_sound ⊢
      rcases hlic6_sound with ⟨hdlower_nn, hdlower_le, hAS_bound, hu_eff_mem, hgap_export⟩
      by_cases hu_emp : SInt.blt uhiEffS uloEffS = true
      · simp -zetaDelta only [hu_emp, ↓reduceIte]
        linarith only [(SInt.blt_iff_toReal_lt _ _).mp hu_emp, hu_eff_mem.1, hu_eff_mem.2]
      · simp -zetaDelta only [hu_emp, Bool.false_eq_true, ↓reduceIte]
        revert hraw_in
        set ccapRes : Option (SInt × SInt) :=
          evalRichCcapDI N oneI capHi pre.rlS dlowerS rawInOpt
        intro hraw_in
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
          dsimp only [ccapRes, evalRichCcapDI]
          cases hrOpt : rawInOpt with
          | none =>
            dsimp only; rw [SInt.toReal_zero]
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
              have hph_nn : 0 ≤ phloS.toReal := mul_ofURat_pt_lo_nonneg ⟨997, 2500⟩ hone_nn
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
                have h25_le : (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (n * 2 : ℝ)))) ≤ rIn := by
                  have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
                    nlinarith only [hce_gt, hP.thirdAbsoluteMoment_ge_one]
                  have hm_ce := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hce_rho hnR_pos.le) h1m_exp
                  rw [show (n : ℝ) * 2 = 2 * (n : ℝ) by ring]
                  linarith only [hcons, hr_le, he_nn, hd_nn, hl_nn, hm_ce,
                    show (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
                      (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
                      (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
                      (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) by ring]
                rw [show (n : ℝ) * 2 = 2 * (n : ℝ) by ring] at h25_le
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
              dsimp only; rw [SInt.toReal_min]
              refine ⟨hph_nn, ⟨hφ_lo, hφ_hi⟩, le_min hc_hi ?_⟩
              have hccap_di := (DInterval.mem_add mem_40974_uratG
                (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA pre.rlS)).mpr hrl_pos)
                  (ptFA_mem numE.hi) (ptFA_mem pre.rlS))).2
              have hdiv_le := div_le_div_of_nonneg_right hnum_ge hrl_pos.le
              linarith only [hexcl.2, hdiv_le, hccap_di]
        cases hccap : ccapRes with
        | none => trivial
        | some pcPair =>
          rcases pcPair with ⟨phloS, ccapS⟩
          rw [hccap] at hccap_sound
          rcases hccap_sound with ⟨hphlo_nn, hφ_mem, hc_le_ccap⟩
          dsimp -zetaDelta only
          by_cases hccap_emp : SInt.blt ccapS c0Lo = true
          · simp -zetaDelta only [hccap_emp, ↓reduceIte]
            linarith only [(SInt.blt_iff_toReal_lt _ _).mp hccap_emp, hc_lo, hc_le_ccap]
          · simp -zetaDelta only [hccap_emp, Bool.false_eq_true, ↓reduceIte]
            revert hraw_in hd_in hd_in_unw
            set qExtraOpt : Option SInt :=
              evalRichQExtraDI N oneI pre.rlS rawInOpt dInOpt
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
              dsimp only [qExtraOpt, evalRichQExtraDI]
              cases hrOpt : rawInOpt with
              | none =>
                dsimp only; rw [SInt.toReal_zero, zero_mul, sub_zero]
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
                  dsimp only; rw [SInt.toReal_zero, zero_mul, sub_zero]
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
            cases hqe : qExtraOpt with
            | none => trivial
            | some qExtraS =>
              rw [hqe] at hqExtra_sound
              dsimp -zetaDelta only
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
                exact (min_le_min h1 h2).trans (hmin_gl.trans (by nlinarith only [hγ.1, hφ_nn]))
              cases hevA : evalAllQuadCorners1011 N KI splitI c40974Hi c0Lo ccapS
                  phloS pre.rlS glTermS qExtraS dlowerS
                  pre.ko0.kLoS pre.ko0.kHiS uloEffS uhiEffS AS pfKf pfSf with
              | none => trivial
              | some res7 =>
                rcases res7 with ⟨peakVal, peakBud, qc0, qcs, qc1, hmMax, hpMax⟩
                dsimp -zetaDelta only
                obtain ⟨hraw_peak, α_ch, β_ch, hch_le_exc, hbud_peak, hquad_ex, hroots_fn⟩ :=
                  evalAllQuadCorners1011_sound hN5 hNn hc_ce hc0_pos hc_lo hc_le_ccap
                    hK_lo_nn hK_lo_exc hrl_pos hρ.1 hphlo_nn hφ_mem hk1_mem hu_eff_mem
                    hAS_bound hgl_term hsf_nn hf_pair hdlower_nn hevA
                set rMaxAllowLo := (DInterval.divNat (DInterval.mulNat (Nat.mul 2 N) oneI) 5).lo
                by_cases hrMax_ok : SInt.ble peakVal rMaxAllowLo = true
                · simp -zetaDelta only [hrMax_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hpv_25 : peakVal.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) := by
                    have hble := (SInt.ble_iff_toReal_le _ _).mp hrMax_ok
                    have hm_a := (DInterval.mem_divNat
                      (DInterval.mem_mulNat (Nat.mul 2 N) mem_one_natG) (by decide : 1 ≤ 5)).1
                    change rMaxAllowLo.toReal ≤ ((Nat.mul 2 N : ℕ) : ℝ) * 1 / (5 : ℕ) at hm_a
                    simp only [Nat.mul_eq] at hm_a; push_cast at hm_a
                    linarith only [hble, hm_a]
                  have hfirst : conservationRemainder P n H (optimalConstant n) <
                      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
                    have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
                    have h1 : (2 / 5 : ℝ) * (N : ℝ) ≤ (2 / 5 : ℝ) * (n : ℝ) := by linarith only [hNn_real]
                    have h2 : (2 / 5 : ℝ) * (n : ℝ) < (n : ℝ) * esseenConstant := by nlinarith only [hnR_pos, hce_gt]
                    have hcρ : esseenConstant ≤ optimalConstant n * thirdAbsoluteMoment P := by
                      have hes_nn : 0 ≤ esseenConstant := by linarith only [hce_gt]
                      nlinarith only [hc_ce, hP.thirdAbsoluteMoment_ge_one, hes_nn]
                    have h3 := mul_le_mul_of_nonneg_left hcρ hnR_pos.le
                    linarith only [hraw_peak, hpv_25, h1, h2, h3]
                  have hbud_ge := hqExtra_sound hfirst
                  have h997_net : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
                      conservationRemainder P n H (optimalConstant n) -
                        qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) := by
                    linarith only [hbud_ge, hch_le_exc]
                  by_cases hpb_neg : SInt.blt peakBud SInt.zero = true
                  · simp -zetaDelta only [hpb_neg, ↓reduceIte]
                    have hD_nn : 0 ≤ (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
                      positivity [hP.supportGapDefect_nonneg]
                    linarith only [sint_blt_neg hpb_neg, hbud_peak, h997_net, hD_nn]
                  · simp -zetaDelta only [hpb_neg, Bool.false_eq_true, ↓reduceIte]
                    have h997_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ peakBud.toReal :=
                      h997_net.trans hbud_peak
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
                      rw [hid]; linarith only [h997_le]
                    have hd_cell : (n : ℝ) * supportGapDefect P ≤
                        (N : ℝ) * ((DInterval.mul (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩)
                          (ptFA peakBud)).hi).toReal :=
                      hND_le.trans (mul_le_mul_of_nonneg_left hd_di hNR_pos.le)
                    have hdFl_net : (997 * (N : ℝ) / 15000) * dlowerS.toReal ≤
                        conservationRemainder P n H (optimalConstant n) -
                          qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) := by
                      have hm1 := mul_le_mul hNn_real hdlower_le hdlower_nn hnR_pos.le
                      linarith only [hm1, h997_net]
                    obtain ⟨hhm_bd, hhp_bd⟩ := hroots_fn hdFl_net
                    obtain ⟨qi, hqi_mem, hqi_bd⟩ := hquad_ex
                    exact ⟨hpv_25, hraw_peak, hd_cell, hρ, hβ, hm.1, hhm_bd, hhp_bd,
                      ⟨qi, hqi_mem, h997_net.trans hqi_bd⟩, hgap_export⟩
                · simp -zetaDelta only [hrMax_ok, Bool.not_false, ↓reduceIte]
  · simp only [hg_top, Bool.not_false, ↓reduceIte]

/-- Complete single-pass soundness of `evalBox4RichDI`. -/
theorem evalBox4RichDI_sound
    {m_tbl nLo nHi H0_tbl N n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred K rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4RichDI N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
        rawInOpt dInOpt box with
    | .fail => True
    | .empty => False
    | .ok info =>
      info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      signedSecondMoment P ∈ Icc info.blS.toReal info.buS.toReal ∧
      info.mlS.toReal ≤ halfAbsMean P ∧
      -info.hmHiS.toReal ≤ H ∧ H ≤ info.hpHiS.toReal ∧
      (∃ qi ∈ ([info.q0, info.qs, info.q1] : List BoxQuadSInt),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ boxQuadVal qi H) ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) := by
  unfold evalBox4RichDI
  have hpre := evalRichPreDI_sound (KI := KI) (c0Lo := c0Lo)
    hP htbl hscale hNn hnLo hnHi hA hatt hc_ray hq_ge
    hrays hρ_band hfb_mem hrFb_pos hsupp_fb hp_panel hm_panel hd_in hmem
  cases hp : evalRichPreDI N KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo dInOpt box with
  | empty => rw [hp] at hpre; exact hpre
  | fail => trivial
  | active pre =>
    rw [hp] at hpre
    have hK_nng : KI.nonnegGuard = true := by
      unfold evalRichPreDI at hp
      by_cases hg0 : (Nat.ble 5 N && box.valid && RfbI.posGuard &&
          KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RfbI.lo &&
          SInt.ble SInt.zero pL_lo && SInt.ble pL_lo pU_hi && SInt.ble pU_hi (DInterval.ofNat 1).hi) = true
      · simp only [Bool.and_eq_true] at hg0; exact hg0.1.1.1.1.1.2
      · simp only [hg0, Bool.not_false, ↓reduceIte] at hp; cases hp
    exact evalRichPostDI_sound hP hNn hatt hc_ce hK_mem (sint_ble_zero hK_nng)
      hK_exc hc_lo hc_hi hhc hraw_in hd_in hpre

/-- Soundness invariant carried across local contraction iterations of `evalBox4IterLoopDI`. -/
def RichInfoSound (N n : Nat) (P : ProbabilityMeasure ℝ) (H : ℝ)
    (info : RichBoxInfo) : Prop :=
  info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
  conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
  (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal ∧
  thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
  signedSecondMoment P ∈ Icc info.blS.toReal info.buS.toReal ∧
  info.mlS.toReal ≤ halfAbsMean P ∧
  -info.hmHiS.toReal ≤ H ∧ H ≤ info.hpHiS.toReal ∧
  (∃ qi ∈ ([info.q0, info.qs, info.q1] : List BoxQuadSInt),
    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ boxQuadVal qi H) ∧
  (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right)

private theorem evalBox4IterLoopDI_sound
    {m_tbl nLo nHi H0_tbl N n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo capHi : SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred K rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    ∀ (rem : Nat) (rOpt : Option DInterval) (dOpt : Option SInt) (lastOpt : Option RichBoxInfo),
      RawInSound N n P H rOpt →
      DInSound N n P dOpt →
      (match lastOpt with | none => True | some inf => RichInfoSound N n P H inf) →
      match evalBox4IterLoopDI rem N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
          rOpt dOpt lastOpt box with
      | .fail => True
      | .empty => False
      | .ok info => RichInfoSound N n P H info
  | 0, _, _, lastOpt, _, _, hlast => by
      unfold evalBox4IterLoopDI
      cases lastOpt with
      | none => trivial
      | some inf => exact hlast
  | rem' + 1, rOpt, dOpt, _, hraw_in, hd_in, _ => by
      unfold evalBox4IterLoopDI; dsimp -iota -proj -zetaDelta only
      split_ifs with hrg
      · trivial
      · have hev := evalBox4RichDI_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
          hp_panel hm_panel hraw_in hd_in hmem
        cases hres : evalBox4RichDI N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
            rOpt dOpt box with
        | empty => rw [hres] at hev; exact hev
        | fail => trivial
        | ok inf =>
          rw [hres] at hev; dsimp only
          set nextR := match rOpt with | none => inf.rawHi | some rI => SInt.min rI.hi inf.rawHi
          set nextD := match dOpt with | none => inf.dHi | some dS => SInt.min dS inf.dHi
          have hnextR_25 : nextR.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) := by
            dsimp [nextR]; cases rOpt with
            | none => exact hev.1
            | some rI => rw [SInt.toReal_min]; exact (min_le_right _ _).trans hev.1
          have hnextR_bd : conservationRemainder P n H (optimalConstant n) ≤ nextR.toReal := by
            dsimp [nextR]; cases hrO : rOpt with
            | none => exact hev.2.1
            | some rI =>
              rw [hrO] at hraw_in
              obtain ⟨rIn, hrIn_mem, _, hr_le⟩ := hraw_in
              rw [SInt.toReal_min]
              exact le_min (hr_le.trans hrIn_mem.2) hev.2.1
          have hnextD_bd : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * nextD.toReal := by
            dsimp [nextD]; cases hdO : dOpt with
            | none => exact hev.2.2.1
            | some dS =>
              rw [hdO] at hd_in
              rw [SInt.toReal_min, mul_min_of_nonneg _ _ (Nat.cast_nonneg N)]
              exact le_min hd_in hev.2.2.1
          have hnext_info : RichInfoSound N n P H { inf with rawHi := nextR, dHi := nextD } :=
            ⟨hnextR_25, hnextR_bd, hnextD_bd, hev.2.2.2⟩
          have hnext_raw : RawInSound N n P H (some (ptFA nextR)) :=
            ⟨nextR.toReal, ptFA_mem nextR, hnextR_25, hnextR_bd⟩
          exact evalBox4IterLoopDI_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
            hp_panel hm_panel hmem rem' (some (ptFA nextR)) (some nextD)
            (some { inf with rawHi := nextR, dHi := nextD }) hnext_raw hnextD_bd hnext_info

/-- Soundness of `evalBox4IterDI`. -/
theorem evalBox4IterDI_sound
    {m_tbl nLo nHi H0_tbl iters N n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo capHi : SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred K rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4IterDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box with
    | .fail => True
    | .empty => False
    | .ok info => RichInfoSound N n P H info := by
  unfold evalBox4IterDI
  split_ifs with hit0
  · trivial
  · exact evalBox4IterLoopDI_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
      hp_panel hm_panel hmem iters none none none trivial trivial trivial

private theorem checkBoxQuadCovered_sound {qL : BoxQuadSInt} {boxQuads : List FiniteQuadSpec}
    {H : ℝ} (hcov : checkBoxQuadCovered qL boxQuads = true) :
    ∃ qS ∈ boxQuads, boxQuadVal qL H ≤ finiteQuadVal qS H := by
  unfold checkBoxQuadCovered at hcov
  obtain ⟨qS, hmem, hchk⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hqS_v, ha_b⟩, hfp_b⟩, hfm_b⟩, hqb_b⟩
  unfold FiniteQuadSpec.valid at hqS_v
  simp only [Bool.and_eq_true] at hqS_v
  rcases hqS_v with ⟨⟨⟨ha_v, hfp_v⟩, hfm_v⟩, hqb_p⟩
  have ha_le : qL.a.toReal ≤ qS.a.toReal :=
    ((SInt.ble_iff_toReal_le _ _).mp ha_b).trans (DInterval.mem_ofSRat ha_v).1
  have hfp_le : qL.fPlus.toReal ≤ qS.fPlus.toReal :=
    ((SInt.ble_iff_toReal_le _ _).mp hfp_b).trans (DInterval.mem_ofSRat hfp_v).1
  have hfm_le : qL.fMinus.toReal ≤ qS.fMinus.toReal :=
    ((SInt.ble_iff_toReal_le _ _).mp hfm_b).trans (DInterval.mem_ofSRat hfm_v).1
  have hqb_le : qS.qBudget.toReal ≤ qL.qBudget.toReal :=
    (DInterval.mem_ofURat (URat.valid_of_pos hqb_p)).2.trans ((SInt.ble_iff_toReal_le _ _).mp hqb_b)
  refine ⟨qS, hmem, ?_⟩
  unfold boxQuadVal finiteQuadVal
  have hqH2 := mul_le_mul_of_nonneg_right hqb_le (sq_nonneg H)
  split_ifs with hH0
  · rw [abs_of_nonneg hH0]
    linarith only [ha_le, mul_le_mul_of_nonneg_right hfp_le hH0, hqH2]
  · have hH_neg : H < 0 := not_le.mp hH0
    rw [abs_of_neg hH_neg]
    linarith only [ha_le, mul_le_mul_of_nonneg_right hfm_le (neg_pos.mpr hH_neg).le, hqH2]

/-- Soundness of `checkRichEmptyTree`. -/
theorem checkRichEmptyTree_sound
    {m_tbl nLo nHi H0_tbl iters N n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo capHi : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred K rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box tr = true →
      False
  | .leafEmpty, box, hmem, htr => by
      unfold checkRichEmptyTree at htr
      have hev := evalBox4IterDI_sound (iters := iters) hP htbl hscale hNn hnLo hnHi hA hatt hc_ce
        hc_ray hq_ge hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
        hp_panel hm_panel hmem
      cases hres : evalBox4IterDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box <;>
        simp [hres] at htr hev
  | .leafOk, _, _, htr => by simp [checkRichEmptyTree] at htr
  | .split axis mid left right, box, hmem, htr => by
      unfold checkRichEmptyTree at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkRichEmptyTree_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
            hp_panel hm_panel left hmL htr.1
        · exact checkRichEmptyTree_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
            hp_panel hm_panel right hmR htr.2

/-- Real property certified by `exp : DirectPanelExports1011` at floor `N = n`. -/
structure DirectPanelExportsHold (exp : DirectPanelExports1011) (P : ProbabilityMeasure ℝ)
    (n : ℕ) (H : ℝ) : Prop where
  defect_le : supportGapDefect P ≤ exp.dBoxHi.toReal
  mean_lo : exp.mlInit.toReal ≤ halfAbsMean P
  rho_mem : thirdAbsoluteMoment P ∈ Icc exp.rlOut.toReal exp.ruOut.toReal
  beta_mem : signedSecondMoment P ∈ Icc exp.bOutLo.toReal exp.bOutHi.toReal
  h_bounds : -exp.hMinusOut.toReal ≤ H ∧ H ≤ exp.hPlusOut.toReal
  quad_dom : ∃ qS ∈ exp.boxQuads,
    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal qS H
  gap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
    exp.alInit.toReal ≤ -g.left ∧ exp.blInit.toReal ≤ g.right

/-- Soundness of `checkRichExportTree` when `N = n ≥ 5` and `exp.valid = true`. -/
theorem checkRichExportTree_sound
    {m_tbl nLo nHi H0_tbl iters n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay ruBand S e q : URat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)}
    {pL_lo pU_hi muPanelCap c0Lo capHi : SInt} {exp : DirectPanelExports1011}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hn5 : 5 ≤ n)
    (hexp_v : exp.valid = true)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred K rFb : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hrays : checkNegPosRayLists1011 tbl cRay ruBand S e q negRays posRays = true)
    (hρ_band : thirdAbsoluteMoment P ≤ ruBand.toReal)
    (hfb_mem : RfbI.mem rFb) (hrFb_pos : 0 < rFb)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb) rFb)
    (hhc : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal)
    (hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal)
    (hm_panel : halfAbsMean P ≤ muPanelCap.toReal) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkRichExportTree iters n hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp box tr = true →
      DirectPanelExportsHold exp P n H
  | .leafEmpty, box, hmem, htr => by
      unfold checkRichExportTree at htr
      have hev := evalBox4IterDI_sound (iters := iters) (N := n) hP htbl hscale le_rfl hnLo hnHi
        hA hatt hc_ce hc_ray hq_ge hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos
        hsupp_fb hhc hp_panel hm_panel hmem
      cases hres : evalBox4IterDI iters n hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkRichExportTree at htr
      have hev := evalBox4IterDI_sound (iters := iters) (N := n) hP htbl hscale le_rfl hnLo hnHi
        hA hatt hc_ce hc_ray hq_ge hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos
        hsupp_fb hhc hp_panel hm_panel hmem
      cases hres : evalBox4IterDI iters n hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box with
      | fail => simp [hres] at htr
      | empty => rw [hres] at hev; exact False.elim hev
      | ok info =>
        rw [hres] at htr hev
        simp only [Bool.and_eq_true] at htr
        rcases htr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_b, hal_b⟩, hbl_b⟩, hml_b⟩, hrl_b⟩, hru_b⟩,
          hboL_b⟩, hboH_b⟩, hhm_b⟩, hhp_b⟩, hq0_c⟩, hqs_c⟩, hq1_c⟩
        rcases hev with ⟨_, _, hND, hρ_i, hβ_i, hml_i, hhm_i, hhp_i, ⟨qi, hqi_m, hqi_v⟩, hgap_i⟩
        have hexp_u := hexp_v; unfold DirectPanelExports1011.valid at hexp_u
        simp only [Bool.and_eq_true] at hexp_u
        rcases hexp_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_v, hal_p⟩, hbl_p⟩, hml_p⟩, hrl_p⟩, hru_p⟩,
          _⟩, _⟩, hboL_v⟩, hboH_v⟩, _⟩, hhm_v⟩, hhp_v⟩, _⟩, _⟩
        have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hD_info : supportGapDefect P ≤ info.dHi.toReal := le_of_mul_le_mul_left hND hnR_pos
        have hd_le : supportGapDefect P ≤ exp.dBoxHi.toReal :=
          hD_info.trans (((SInt.ble_iff_toReal_le _ _).mp hd_b).trans (DInterval.mem_ofURat hd_v).1)
        have hal_le : exp.alInit.toReal ≤ info.Al0S.toReal :=
          (DInterval.mem_ofURat (URat.valid_of_pos hal_p)).2.trans ((SInt.ble_iff_toReal_le _ _).mp hal_b)
        have hbl_le : exp.blInit.toReal ≤ info.Bl0S.toReal :=
          (DInterval.mem_ofURat (URat.valid_of_pos hbl_p)).2.trans ((SInt.ble_iff_toReal_le _ _).mp hbl_b)
        have hml_le : exp.mlInit.toReal ≤ halfAbsMean P :=
          ((DInterval.mem_ofURat (URat.valid_of_pos hml_p)).2.trans
            ((SInt.ble_iff_toReal_le _ _).mp hml_b)).trans hml_i
        have hrl_le : exp.rlOut.toReal ≤ thirdAbsoluteMoment P :=
          ((DInterval.mem_ofURat (URat.valid_of_pos hrl_p)).2.trans
            ((SInt.ble_iff_toReal_le _ _).mp hrl_b)).trans hρ_i.1
        have hru_le : thirdAbsoluteMoment P ≤ exp.ruOut.toReal :=
          hρ_i.2.trans (((SInt.ble_iff_toReal_le _ _).mp hru_b).trans
            (DInterval.mem_ofURat (URat.valid_of_pos hru_p)).1)
        have hboL_le : exp.bOutLo.toReal ≤ signedSecondMoment P :=
          ((DInterval.mem_ofSRat hboL_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hboL_b)).trans hβ_i.1
        have hboH_le : signedSecondMoment P ≤ exp.bOutHi.toReal :=
          hβ_i.2.trans (((SInt.ble_iff_toReal_le _ _).mp hboH_b).trans (DInterval.mem_ofSRat hboH_v).1)
        have hhm_le : info.hmHiS.toReal ≤ exp.hMinusOut.toReal :=
          ((SInt.ble_iff_toReal_le _ _).mp hhm_b).trans (DInterval.mem_ofURat hhm_v).1
        have hhp_le : info.hpHiS.toReal ≤ exp.hPlusOut.toReal :=
          ((SInt.ble_iff_toReal_le _ _).mp hhp_b).trans (DInterval.mem_ofURat hhp_v).1
        have hal_pos : 0 < info.Al0S.toReal := (exp.alInit.toReal_pos_of_pos hal_p).trans_le hal_le
        obtain ⟨gc, hgcL, hgcR, hAl_gc, hBl_gc⟩ := hgap_i (Or.inl hal_pos)
        have hq_dom : ∃ qS ∈ exp.boxQuads,
            (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal qS H := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqi_m
          rcases hqi_m with rfl | rfl | rfl
          · obtain ⟨qS, hmS, hleS⟩ := checkBoxQuadCovered_sound (H := H) hq0_c
            exact ⟨qS, hmS, hqi_v.trans hleS⟩
          · obtain ⟨qS, hmS, hleS⟩ := checkBoxQuadCovered_sound (H := H) hqs_c
            exact ⟨qS, hmS, hqi_v.trans hleS⟩
          · obtain ⟨qS, hmS, hleS⟩ := checkBoxQuadCovered_sound (H := H) hq1_c
            exact ⟨qS, hmS, hqi_v.trans hleS⟩
        exact ⟨hd_le, hml_le, ⟨hrl_le, hru_le⟩, ⟨hboL_le, hboH_le⟩,
          ⟨by linarith only [hhm_i, hhm_le], hhp_i.trans hhp_le⟩,
          hq_dom, ⟨gc, hgcL, hgcR, hal_le.trans hAl_gc, hbl_le.trans hBl_gc⟩⟩
  | .split axis mid left right, box, hmem, htr => by
      unfold checkRichExportTree at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkRichExportTree_sound hP hn5 hexp_v htbl hscale hnLo hnHi hA hatt hc_ce hc_ray
            hq_ge hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
            hp_panel hm_panel left hmL htr.1
        · exact checkRichExportTree_sound hP hn5 hexp_v htbl hscale hnLo hnHi hA hatt hc_ce hc_ray
            hq_ge hK_mem hK_exc hc_lo hc_hi hrays hρ_band hfb_mem hrFb_pos hsupp_fb hhc
            hp_panel hm_panel right hmR htr.2

/-! ## 5. Scalar Geometry & Simultaneous Resource-Plane Soundness (`runDirectGeom1011_sound`) -/

/-- Real properties certified by `surv : DirectSurvivor1011` at sample size `n`. -/
structure DirectSurvivorSound (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (surv : DirectSurvivor1011) : Prop where
  std : StandardizedLaw P
  valid_fields : surv.rNegU.valid = true ∧ surv.rPosU.valid = true ∧
    surv.hMinusOut.valid = true ∧ surv.hPlusOut.valid = true ∧ surv.dBoxHi.valid = true
  prob : (P (Ioi 0) : ℝ) ∈ Icc surv.pL.toReal surv.pU.toReal
  rho : thirdAbsoluteMoment P ∈ Icc surv.rlOut.toReal surv.ruOut.toReal
  beta : signedSecondMoment P ∈ Icc surv.bLoS.toReal surv.bHiS.toReal
  theta : totalCondVariance P ≤ surv.thFinalS.toReal
  supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-surv.rNegU.toReal) surv.rPosU.toReal
  h_bounds : -surv.hMinusOut.toReal ≤ H ∧ H ≤ surv.hPlusOut.toReal
  defect_le : supportGapDefect P ≤ surv.dBoxHi.toReal
  quad_dom : ∃ qS ∈ surv.boxQuads,
    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal qS H
  gap : ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right
  gap_bounds : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    0 < surv.alS.toReal ∧ surv.alS.toReal ≤ -g.left ∧
    0 < surv.blS.toReal ∧ surv.blS.toReal ≤ g.right ∧
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -surv.out0S.toReal ≤ u) ∧
    (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ surv.out1S.toReal) ∧
    0 < surv.gChLoS.toReal ∧ 0 < surv.hChLoS.toReal ∧
    ∃ rI : ℝ, 0 ≤ rI ∧
      rI / surv.gChLoS.toReal ≤ surv.d0HiS.toReal ∧
      rI / surv.hChLoS.toReal ≤ surv.lamPlHiS.toReal ∧
      surv.gChLoS.toReal * (negNormInward P (-g.left) + posNormInward P g.right) +
        surv.hChLoS.toReal * ((n : ℝ) * Mixture.signNoiseBudget P) ≤ rI ∧
      surv.bFloorS.toReal +
        surv.gChLoS.toReal * (negNormInward P (-g.left) + posNormInward P g.right) +
        surv.hChLoS.toReal * ((n : ℝ) * Mixture.signNoiseBudget P) ≤ supportGapDefect P

set_option maxHeartbeats 1600000 in
private theorem runDirectGeomLoop1011_sound
    {m_tbl nLo nHi H0_tbl n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay S e q pL pU : URat} {exp : DirectPanelExports1011}
    {rNeg40Opt rPos40Opt : Option Nat}
    {plI puI vLoI vHiI sqVHi : DInterval} {distS dHiS bBoxLoS bBoxHiS : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgcL : gc.left < 0) (hgcR : 0 < gc.right)
    (hn5 : 5 ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    {H A_pred vLoR vHiR : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hpL_pos : 0 < pL.toReal) (hpU_lt1 : pU.toReal < 1)
    (hp_mem : (P (Ioi 0) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hplI : plI.mem pL.toReal) (hpuI : puI.mem pU.toReal)
    (hvLo_pos : 0 < vLoR) (hvLoI : vLoI.mem vLoR)
    (hvLo_le : vLoR ≤ (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)))
    (hvHi_pg : vHiI.posGuard = true)
    (hvHi_pos : 0 < vHiR) (hvHiI : vHiI.mem vHiR)
    (hvHi_ge : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) ≤ vHiR)
    (hsqVHi_pos : 0 < sqVHi.hi.toReal) (hsqVHi : sqVHi.mem (Real.sqrt vHiR))
    (hdist_sq : distS.toReal ^ 2 ≤ sqIntervalDist pstar pL.toReal pU.toReal)
    (hexp_v : exp.valid = true)
    (hruOut_v : exp.ruOut.valid = true)
    (hexp : DirectPanelExportsHold exp P n H)
    (hdHi_ge : exp.dBoxHi.toReal ≤ dHiS.toReal)
    (hbBox : signedSecondMoment P ∈ Icc bBoxLoS.toReal bBoxHiS.toReal) :
    ∀ (rem : Nat) (thS alS blS : SInt) (rNegU rPosU : URat) (lastOpt : Option DirectSurvivor1011),
      totalCondVariance P ≤ thS.toReal →
      alS.toReal ≤ -gc.left → blS.toReal ≤ gc.right →
      rNegU.valid = true → rPosU.valid = true →
      (∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rNegU.toReal) rPosU.toReal) →
      (match lastOpt with | none => True | some s => DirectSurvivorSound P n H s) →
      match runDirectGeomLoop1011 rem n tbl cRay S e q pL pU exp rNeg40Opt rPos40Opt
          plI puI vLoI vHiI sqVHi distS dHiS bBoxLoS bBoxHiS thS alS blS rNegU rPosU lastOpt with
      | .fail => True
      | .excluded => False
      | .survived surv => DirectSurvivorSound P n H surv
  | 0, _, _, _, _, _, lastOpt, _, _, _, _, _, _, hlast => by
      unfold runDirectGeomLoop1011
      cases lastOpt with
      | none => trivial
      | some s => exact hlast
  | rem' + 1, thS, alS, blS, rNegU, rPosU, _, hth_le, hal_le, hbl_le, hrNv, hrPv, hsupp_cur, _ => by
      unfold runDirectGeomLoop1011; dsimp -iota -proj -zetaDelta only
      set oneI := DInterval.ofNat 1
      set oneSubTh := DInterval.sub oneI (ptFA thS)
      by_cases hg0 : (SInt.ble SInt.zero thS && oneSubTh.posGuard &&
          SInt.blt SInt.zero alS && SInt.blt SInt.zero blS) = true
      · simp -zetaDelta only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true] at hg0
        rcases hg0 with ⟨⟨⟨_, h1mTh_pg⟩, hal_pos_b⟩, hbl_pos_b⟩
        have hal_pos : 0 < alS.toReal := sint_blt_zero hal_pos_b
        have hbl_pos : 0 < blS.toReal := sint_blt_zero hbl_pos_b
        have h1mTh_mem : oneSubTh.mem (1 - thS.toReal) :=
          DInterval.mem_sub mem_one_natG (ptFA_mem thS)
        have h1mTh_pos : 0 < 1 - thS.toReal :=
          ((DInterval.posGuard_iff oneSubTh).mp h1mTh_pg).trans_le h1mTh_mem.1
        have hTh_lt1 : thS.toReal < 1 := by linarith only [h1mTh_pos]
        cases hsq1 : DInterval.sqrtChecked oneSubTh with
        | none => trivial
        | some sq1mTh =>
          dsimp -zetaDelta only
          have hsq1_mem := DInterval.mem_sqrtChecked hsq1 h1mTh_mem
          have hsq1_nn : 0 ≤ sq1mTh.lo.toReal := (nonnegDI_sqrtChecked hsq1).lo_nonneg
          set rootLoS := (DInterval.mul oneSubTh (ptFA sq1mTh.lo)).lo
          set bFac := DInterval.divPos
            (DInterval.mul (DInterval.add (DInterval.ofNat 6) (DInterval.mulNat 2 (ptFA sigma10DI.lo)))
              (ptFA rootLoS))
            (ptFA sqVHi.hi)
          set bFloorS := (DInterval.mul bFac (DInterval.sq (ptFA distS))).lo
          have hbFloor_le : bFloorS.toReal ≤
              (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
                bernoulliDefectProfile (P (Ioi 0) : ℝ) := by
            refine le_trans ?_ (binaryCellDefect_le_bernoulli_part hP hp_mem hth_le hTh_lt1.le hvHi_ge).2
            unfold exactBinaryCellDefect
            have hcBin_m := DInterval.mem_add mem_six_natG (DInterval.mem_mulNat 2 (ptFA_mem sigma10DI.lo))
            push_cast at hcBin_m
            have hroot_le : rootLoS.toReal ≤ (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) :=
              (DInterval.mem_mul h1mTh_mem (ptFA_mem sq1mTh.lo)).1.trans
                (mul_le_mul_of_nonneg_left hsq1_mem.1 h1mTh_pos.le)
            have hsqV_pg : (ptFA sqVHi.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hsqVHi_pos
            have hbFac_m := DInterval.mem_divPos hsqV_pg
              (DInterval.mem_mul hcBin_m (ptFA_mem rootLoS)) (ptFA_mem sqVHi.hi)
            have hbin_m := (DInterval.mem_mul hbFac_m (DInterval.mem_sq (ptFA_mem distS))).1
            have hsig_lo1 := sigma10DI_lo_gt_one
            have hnum_le : (6 + 2 * sigma10DI.lo.toReal) * rootLoS.toReal ≤
                (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) := by
              have hroot_ge : (1 - thS.toReal) * sq1mTh.lo.toReal ≤ (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) :=
                mul_le_mul_of_nonneg_left hsq1_mem.1 h1mTh_pos.le
              have hrl_m := (DInterval.mem_mul h1mTh_mem (ptFA_mem sq1mTh.lo)).1
              have hroot_nn_or : rootLoS.toReal ≤ (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) := hroot_le
              rcases le_total 0 rootLoS.toReal with hr0 | hr0
              · have hm := mul_le_mul (by linarith [mem_sigma10DI.1] : 6 + 2 * sigma10DI.lo.toReal ≤
                    6 + 2 * Real.sqrt 10) hroot_le hr0 (by positivity)
                linarith only [hm, show (6 + 2 * Real.sqrt 10) * ((1 - thS.toReal) * Real.sqrt (1 - thS.toReal)) =
                  (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) by ring]
              · have hlhs_np : (6 + 2 * sigma10DI.lo.toReal) * rootLoS.toReal ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by linarith) hr0
                have hrhs_nn : 0 ≤ (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) := by
                  positivity
                linarith only [hlhs_np, hrhs_nn]
            have hquot_le : ((6 + 2 * sigma10DI.lo.toReal) * rootLoS.toReal) / sqVHi.hi.toReal ≤
                (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) / Real.sqrt vHiR := by
              have hrhs_num_nn : 0 ≤ (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) := by
                positivity
              calc ((6 + 2 * sigma10DI.lo.toReal) * rootLoS.toReal) / sqVHi.hi.toReal
                  ≤ ((6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal)) / sqVHi.hi.toReal :=
                    div_le_div_of_nonneg_right hnum_le hsqVHi_pos.le
                _ ≤ (6 + 2 * Real.sqrt 10) * (1 - thS.toReal) * Real.sqrt (1 - thS.toReal) / Real.sqrt vHiR :=
                    div_le_div_of_nonneg_left hrhs_num_nn (Real.sqrt_pos.mpr hvHi_pos) hsqVHi.2
            exact hbin_m.trans (mul_le_mul hquot_le hdist_sq (sq_nonneg _)
              (div_nonneg (by positivity) (Real.sqrt_nonneg _)))
          have hD_dHi : supportGapDefect P ≤ dHiS.toReal := hexp.defect_le.trans hdHi_ge
          obtain ⟨hres0_D, hres0_d, hd_sub_nn⟩ :=
            hP.residual_defect_budget_of_central_gap gc hal_pos hbl_pos hal_le hbl_le
              hbFloor_le hD_dHi
          by_cases hexcl : SInt.blt dHiS bFloorS = true
          · simp -zetaDelta only [hexcl, ↓reduceIte]
            linarith only [(SInt.blt_iff_toReal_lt _ _).mp hexcl, hd_sub_nn]
          · simp -zetaDelta only [hexcl, Bool.false_eq_true, ↓reduceIte]
            set rIS := SInt.maxZero (DInterval.sub (ptFA dHiS) (ptFA bFloorS)).hi
            have hrI_nn : 0 ≤ rIS.toReal := by
              dsimp [rIS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
            have hrI_ge : dHiS.toReal - bFloorS.toReal ≤ rIS.toReal := by
              dsimp [rIS]; rw [SInt.toReal_maxZero]
              exact (DInterval.mem_sub (ptFA_mem dHiS) (ptFA_mem bFloorS)).2.trans (le_max_right 0 _)
            have hres0_rI := hres0_d.trans hrI_ge
            set coeff1LoS := SInt.min
              (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) oneI)) (ptFA blS)).lo
              (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) (DInterval.ofNat 3))) (ptFA alS)).lo
            by_cases hc1_pos_b : SInt.blt SInt.zero coeff1LoS = true
            · simp -zetaDelta only [hc1_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hc1_pos := sint_blt_zero hc1_pos_b
              have hc1_le : coeff1LoS.toReal ≤
                  min (3 * (Real.sqrt 10 + 1) * blS.toReal) (3 * (Real.sqrt 10 + 3) * alS.toReal) := by
                dsimp [coeff1LoS]; rw [SInt.toReal_min]
                have hk1 := (DInterval.mem_mul
                  (DInterval.mem_mulNat 3 (DInterval.mem_add (ptFA_mem sigma10DI.lo) mem_one_natG))
                  (ptFA_mem blS)).1
                have hk2 := (DInterval.mem_mul
                  (DInterval.mem_mulNat 3 (DInterval.mem_add (ptFA_mem sigma10DI.lo) mem_three_natG))
                  (ptFA_mem alS)).1
                push_cast at hk1 hk2
                exact min_le_min (hk1.trans (by nlinarith [mem_sigma10DI.1, hbl_pos]))
                  (hk2.trans (by nlinarith [mem_sigma10DI.1, hal_pos]))
              set th1S := SInt.min thS (DInterval.divPos (ptFA rIS) (ptFA coeff1LoS)).hi
              have hgeom0 := hP.geometry_updates_of_residual_defect gc hpL_pos hpU_lt1 hp_mem
                hvLo_pos hvLo_le hTh_lt1 hth_le hal_pos hbl_pos hal_le hbl_le hres0_rI
              have hth1_le : totalCondVariance P ≤ th1S.toReal := by
                dsimp [th1S]; rw [SInt.toReal_min]
                refine hgeom0.1.trans (min_le_min le_rfl ?_)
                have hdiv := (div_le_div_of_nonneg_left hrI_nn hc1_pos hc1_le).trans
                  (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hc1_pos)
                    (ptFA_mem rIS) (ptFA_mem coeff1LoS)).2
                exact hdiv
              set oneSubTh1 := DInterval.sub oneI (ptFA th1S)
              set oneSubPl := DInterval.sub oneI plI
              set oneSubPu := DInterval.sub oneI puI
              by_cases hg1 : (oneSubTh1.posGuard && oneSubPl.posGuard && puI.posGuard) = true
              · simp -zetaDelta only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true] at hg1
                rcases hg1 with ⟨⟨h1mTh1_pg, h1pL_pg⟩, hpU_pg⟩
                have h1mTh1_mem : oneSubTh1.mem (1 - th1S.toReal) :=
                  DInterval.mem_sub mem_one_natG (ptFA_mem th1S)
                have h1mTh1_pos : 0 < 1 - th1S.toReal :=
                  ((DInterval.posGuard_iff oneSubTh1).mp h1mTh1_pg).trans_le h1mTh1_mem.1
                have hTh1_lt1 : th1S.toReal < 1 := by linarith only [h1mTh1_pos]
                have h1pL_mem : oneSubPl.mem (1 - pL.toReal) := DInterval.mem_sub mem_one_natG hplI
                have h1pU_mem : oneSubPu.mem (1 - pU.toReal) := DInterval.mem_sub mem_one_natG hpuI
                cases hsqMl : DInterval.sqrtChecked (DInterval.mul oneSubTh1 vLoI) with
                | none => dsimp -zetaDelta only
                | some sqMl =>
                cases hsqNM : DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneSubTh1 plI) oneSubPl) with
                | none => dsimp -zetaDelta only
                | some sqNegM =>
                cases hsqPM : DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneSubTh1 oneSubPu) puI) with
                | none => dsimp -zetaDelta only
                | some sqPosM =>
                  dsimp -zetaDelta only
                  set denShift := DInterval.mulNat 6
                    (DInterval.mul (ptFA sqMl.lo) (DInterval.add (ptFA alS) (ptFA blS)))
                  by_cases hdenS_pg : denShift.posGuard = true
                  · simp -zetaDelta only [hdenS_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hgeom1 := hP.geometry_updates_of_residual_defect gc hpL_pos hpU_lt1 hp_mem
                      hvLo_pos hvLo_le hTh1_lt1 hth1_le hal_pos hbl_pos hal_le hbl_le hres0_rI
                    have hsqMl_m := DInterval.mem_sqrtChecked hsqMl (DInterval.mem_mul h1mTh1_mem hvLoI)
                    have hsqNM_m := DInterval.mem_sqrtChecked hsqNM
                      (DInterval.mem_divPos h1pL_pg (DInterval.mem_mul h1mTh1_mem hplI) h1pL_mem)
                    have hsqPM_m := DInterval.mem_sqrtChecked hsqPM
                      (DInterval.mem_divPos hpU_pg (DInterval.mem_mul h1mTh1_mem h1pU_mem) hpuI)
                    have hdenS_m := DInterval.mem_mulNat 6
                      (DInterval.mem_mul (ptFA_mem sqMl.lo)
                        (DInterval.mem_add (ptFA_mem alS) (ptFA_mem blS)))
                    push_cast at hdenS_m
                    have hdenS_pos : 0 < 6 * (sqMl.lo.toReal * (alS.toReal + blS.toReal)) :=
                      ((DInterval.posGuard_iff denShift).mp hdenS_pg).trans_le hdenS_m.1
                    have hdenS_le : 6 * (sqMl.lo.toReal * (alS.toReal + blS.toReal)) ≤
                        6 * Real.sqrt ((1 - th1S.toReal) * vLoR) * (alS.toReal + blS.toReal) := by
                      have hm1 := mul_le_mul_of_nonneg_right hsqMl_m.1 (by positivity : 0 ≤ alS.toReal + blS.toReal)
                      linarith only [hm1,
                        show 6 * (Real.sqrt ((1 - th1S.toReal) * vLoR) * (alS.toReal + blS.toReal)) =
                          6 * Real.sqrt ((1 - th1S.toReal) * vLoR) * (alS.toReal + blS.toReal) by ring]
                    set shiftHiS := (DInterval.divPos (ptFA rIS) denShift).hi
                    have hshift_ge : rIS.toReal /
                        (6 * Real.sqrt ((1 - th1S.toReal) * vLoR) * (alS.toReal + blS.toReal)) ≤
                        shiftHiS.toReal :=
                      (div_le_div_of_nonneg_left hrI_nn hdenS_pos hdenS_le).trans
                        (DInterval.mem_divPos hdenS_pg (ptFA_mem rIS) hdenS_m).2
                    set alNextS := SInt.max alS (DInterval.sub (ptFA sqNegM.lo) (ptFA shiftHiS)).lo
                    set blNextS := SInt.max blS (DInterval.sub (ptFA sqPosM.lo) (ptFA shiftHiS)).lo
                    have halNext_pos : 0 < alNextS.toReal := by
                      dsimp [alNextS]; rw [SInt.toReal_max]; exact hal_pos.trans_le (le_max_left _ _)
                    have hblNext_pos : 0 < blNextS.toReal := by
                      dsimp [blNextS]; rw [SInt.toReal_max]; exact hbl_pos.trans_le (le_max_left _ _)
                    have halNext_le : alNextS.toReal ≤ -gc.left := by
                      dsimp [alNextS]; rw [SInt.toReal_max]
                      refine max_le hal_le ?_
                      have hsub := (DInterval.mem_sub (ptFA_mem sqNegM.lo) (ptFA_mem shiftHiS)).1
                      have hab_le : sqNegM.lo.toReal ≤ Real.sqrt ((1 - th1S.toReal) * pL.toReal / (1 - pL.toReal)) := by
                        simpa [mul_div_assoc] using hsqNM_m.1
                      have hg_max := (le_max_right _ _).trans hgeom1.2.1
                      linarith only [hsub, hab_le, hshift_ge, hg_max]
                    have hblNext_le : blNextS.toReal ≤ gc.right := by
                      dsimp [blNextS]; rw [SInt.toReal_max]
                      refine max_le hbl_le ?_
                      have hsub := (DInterval.mem_sub (ptFA_mem sqPosM.lo) (ptFA_mem shiftHiS)).1
                      have hab_le : sqPosM.lo.toReal ≤ Real.sqrt ((1 - th1S.toReal) * (1 - pU.toReal) / pU.toReal) := by
                        simpa [mul_div_assoc] using hsqPM_m.1
                      have hg_max := (le_max_right _ _).trans hgeom1.2.2
                      linarith only [hsub, hab_le, hshift_ge, hg_max]
                    obtain ⟨hres1_D, hres1_d, _⟩ :=
                      hP.residual_defect_budget_of_central_gap gc halNext_pos hblNext_pos
                        halNext_le hblNext_le hbFloor_le hD_dHi
                    have hres1_rI := hres1_d.trans hrI_ge
                    set coeff2LoS := SInt.min
                      (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) oneI)) (ptFA blNextS)).lo
                      (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) (DInterval.ofNat 3))) (ptFA alNextS)).lo
                    by_cases hc2_pos_b : SInt.blt SInt.zero coeff2LoS = true
                    · simp -zetaDelta only [hc2_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hc2_pos := sint_blt_zero hc2_pos_b
                      have hc2_le : coeff2LoS.toReal ≤
                          min (3 * (Real.sqrt 10 + 1) * blNextS.toReal)
                              (3 * (Real.sqrt 10 + 3) * alNextS.toReal) := by
                        dsimp [coeff2LoS]; rw [SInt.toReal_min]
                        have hk1 := (DInterval.mem_mul
                          (DInterval.mem_mulNat 3 (DInterval.mem_add (ptFA_mem sigma10DI.lo) mem_one_natG))
                          (ptFA_mem blNextS)).1
                        have hk2 := (DInterval.mem_mul
                          (DInterval.mem_mulNat 3 (DInterval.mem_add (ptFA_mem sigma10DI.lo) mem_three_natG))
                          (ptFA_mem alNextS)).1
                        push_cast at hk1 hk2
                        exact min_le_min (hk1.trans (by nlinarith [mem_sigma10DI.1, hblNext_pos]))
                          (hk2.trans (by nlinarith [mem_sigma10DI.1, halNext_pos]))
                      set th2S := SInt.min th1S (DInterval.divPos (ptFA rIS) (ptFA coeff2LoS)).hi
                      have hgeom2 := hP.geometry_updates_of_residual_defect gc hpL_pos hpU_lt1 hp_mem
                        hvLo_pos hvLo_le hTh1_lt1 hth1_le halNext_pos hblNext_pos
                        halNext_le hblNext_le hres1_rI
                      have hth2_le : totalCondVariance P ≤ th2S.toReal := by
                        dsimp [th2S]; rw [SInt.toReal_min]
                        refine hgeom2.1.trans (min_le_min le_rfl ?_)
                        exact (div_le_div_of_nonneg_left hrI_nn hc2_pos hc2_le).trans
                          (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hc2_pos)
                            (ptFA_mem rIS) (ptFA_mem coeff2LoS)).2
                      set oneSubTh2 := DInterval.sub oneI (ptFA th2S)
                      by_cases h1mTh2_pg : oneSubTh2.posGuard = true
                      · simp -zetaDelta only [h1mTh2_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        have h1mTh2_mem : oneSubTh2.mem (1 - th2S.toReal) :=
                          DInterval.mem_sub mem_one_natG (ptFA_mem th2S)
                        have h1mTh2_pos : 0 < 1 - th2S.toReal :=
                          ((DInterval.posGuard_iff oneSubTh2).mp h1mTh2_pg).trans_le h1mTh2_mem.1
                        have hth2_nn : 0 ≤ th2S.toReal := totalCondVariance_nonneg P |>.trans hth2_le
                        -- Tight `β` bounds (`signedSecondMoment_ge` / `le`):
                        set bLoThS := (DInterval.sub
                          (DInterval.sub oneI (DInterval.mulNat 2 puI))
                          (DInterval.mul (DInterval.mulNat 2 oneSubPu) (ptFA th2S))).lo
                        set bHiThS := (DInterval.add
                          (DInterval.sub oneI (DInterval.mulNat 2 plI))
                          (DInterval.mul (DInterval.mulNat 2 plI) (ptFA th2S))).hi
                        set bLoS := SInt.max bBoxLoS bLoThS
                        set bHiS := SInt.min bBoxHiS bHiThS
                        have hβ_tight : signedSecondMoment P ∈ Icc bLoS.toReal bHiS.toReal := by
                          set p := (P (Ioi 0) : ℝ)
                          have hβ_ge := hP.signedSecondMoment_ge
                          have hβ_le := hP.signedSecondMoment_le
                          constructor
                          · dsimp [bLoS]; rw [SInt.toReal_max]
                            refine max_le hbBox.1 ?_
                            have hdi := (DInterval.mem_sub
                              (DInterval.mem_sub mem_one_natG (DInterval.mem_mulNat 2 hpuI))
                              (DInterval.mem_mul (DInterval.mem_mulNat 2 h1pU_mem) (ptFA_mem th2S))).1
                            push_cast at hdi
                            -- `1 - 2 * p - 2 * (1 - p) * θ = (1 - 2*p)*(1 - θ) - θ ≥ (1 - 2*pU)*(1 - θ) - θ ≥ 1 - 2*pU - 2*(1 - pU)*th2`:
                            have h1mθ_nn : 0 ≤ 1 - totalCondVariance P := by linarith [hth2_le, h1mTh2_pos]
                            have h1pU_nn : 0 ≤ 1 - pU.toReal := by linarith [hpU_lt1]
                            have hm1 := mul_le_mul_of_nonneg_right
                              (by linarith [hp_mem.2] : 1 - 2 * pU.toReal ≤ 1 - 2 * p) h1mθ_nn
                            have hm2 := mul_le_mul_of_nonneg_left hth2_le
                              (by positivity : 0 ≤ 2 * (1 - pU.toReal))
                            linarith only [hdi, hβ_ge, hm1, hm2]
                          · dsimp [bHiS]; rw [SInt.toReal_min]
                            refine le_min hbBox.2 ?_
                            have hdi := (DInterval.mem_add
                              (DInterval.mem_sub mem_one_natG (DInterval.mem_mulNat 2 hplI))
                              (DInterval.mem_mul (DInterval.mem_mulNat 2 hplI) (ptFA_mem th2S))).2
                            push_cast at hdi
                            have h1mθ_nn : 0 ≤ 1 - totalCondVariance P := by linarith [hth2_le, h1mTh2_pos]
                            have hm1 := mul_le_mul_of_nonneg_right
                              (by linarith [hp_mem.1] : 1 - 2 * p ≤ 1 - 2 * pL.toReal) h1mθ_nn
                            have hm2 := mul_le_mul_of_nonneg_left hth2_le
                              (by positivity : 0 ≤ 2 * pL.toReal)
                            linarith only [hdi, hβ_le, hm1, hm2]
                        have hb_not : SInt.blt bHiS bLoS = false := by
                          by_contra h
                          rw [Bool.not_eq_false] at h
                          linarith only [(SInt.blt_iff_toReal_lt _ _).mp h, hβ_tight.1, hβ_tight.2]
                        simp -zetaDelta only [hb_not, Bool.false_eq_true, ↓reduceIte]
                        set rNegNextU : URat :=
                          stepDirectRayNeg1011 tbl cRay exp.ruOut S e q bLoS rNegU rNeg40Opt
                        set rPosNextU : URat :=
                          stepDirectRayPos1011 tbl cRay exp.ruOut S e q bHiS rPosU rPos40Opt
                        have hrN_next : rNegNextU.valid = true ∧
                            ∀ y ∈ (P : Measure ℝ).support, -rNegNextU.toReal ≤ y := by
                          dsimp [rNegNextU, stepDirectRayNeg1011]
                          cases rNeg40Opt with
                          | none => exact ⟨hrNv, fun y hy => (hsupp_cur y hy).1⟩
                          | some r40 =>
                            dsimp only; split_ifs with hrayN
                            · rw [Bool.and_eq_true] at hrayN
                              refine ⟨rfl, fun y hy => ?_⟩
                              have hneg_b : -signedSecondMoment P ≤ (SInt.negate bLoS).toReal := by
                                rw [SInt.toReal_negate]; linarith only [hβ_tight.1]
                              have hs := checkSignedSupportRayNegWithTable_sound hP htbl hscale hrayN.2
                                hnLo hnHi hA hatt hc_ray hq_ge (DInterval.mem_ofURat hruOut_v)
                                (ptFA_mem (SInt.negate bLoS)) hexp.rho_mem.2 hneg_b hy
                              simpa [URat.toReal] using hs.le
                            · exact ⟨hrNv, fun y hy => (hsupp_cur y hy).1⟩
                        have hrP_next : rPosNextU.valid = true ∧
                            ∀ y ∈ (P : Measure ℝ).support, y ≤ rPosNextU.toReal := by
                          dsimp [rPosNextU, stepDirectRayPos1011]
                          cases rPos40Opt with
                          | none => exact ⟨hrPv, fun y hy => (hsupp_cur y hy).2⟩
                          | some r40 =>
                            dsimp only; split_ifs with hrayP
                            · rw [Bool.and_eq_true] at hrayP
                              refine ⟨rfl, fun y hy => ?_⟩
                              have hs := checkSignedSupportRayPosWithTable_sound hP htbl hscale hrayP.2
                                hnLo hnHi hA hatt hc_ray hq_ge (DInterval.mem_ofURat hruOut_v)
                                (ptFA_mem bHiS) hexp.rho_mem.2 hβ_tight.2 hy
                              simpa [URat.toReal] using hs.le
                            · exact ⟨hrPv, fun y hy => (hsupp_cur y hy).2⟩
                        have hsupp_next_ae : ∀ᵐ x ∂(P : Measure ℝ),
                            x ∈ Icc (-rNegNextU.toReal) rPosNextU.toReal := by
                          filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
                          exact ⟨hrN_next.2 y hy, hrP_next.2 y hy⟩
                        set gChLoS := (DInterval.mulNat 6
                          (DInterval.mul oneSubTh2 (DInterval.add (ptFA alNextS) (ptFA blNextS)))).lo
                        set nVHi := DInterval.mulNat n vHiI
                        by_cases hgCh_ok : (SInt.blt SInt.zero gChLoS && nVHi.posGuard) = true
                        · simp -zetaDelta only [hgCh_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          rw [Bool.and_eq_true] at hgCh_ok
                          have hgCh_pos := sint_blt_zero hgCh_ok.1
                          set hChLoS := (DInterval.divPos (DInterval.mul (ptFA coeff2LoS) oneSubTh2) nVHi).lo
                          by_cases hhCh_pos_b : SInt.blt SInt.zero hChLoS = true
                          · simp -zetaDelta only [hhCh_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            have hhCh_pos := sint_blt_zero hhCh_pos_b
                            set d0HiS := (DInterval.divPos (ptFA rIS) (ptFA gChLoS)).hi
                            set lamPlHiS := (DInterval.divPos (ptFA rIS) (ptFA hChLoS)).hi
                            -- Simultaneous `(dAct, lam)` resource plane from `hres1_D` and `hres1_rI`:
                            set dAct := negNormInward P (-gc.left) + posNormInward P gc.right
                            set sAct := Mixture.signNoiseBudget P
                            set lam := (n : ℝ) * sAct
                            obtain ⟨_, _, ha0_nn, ha1_nn, _, _, _, _, _⟩ :=
                              hP.supportGapDefect_ge_joint_and_simultaneous gc hgcL hgcR
                            have hdAct_nn : 0 ≤ dAct := add_nonneg ha0_nn ha1_nn
                            have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
                            have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                            have hlam_nn : 0 ≤ lam := mul_nonneg hnR_pos.le hsAct_nn
                            have hm_dAct : halfAbsMean P *
                                (negCentralInward P (-gc.left) + posCentralInward P gc.right) =
                                (1 - totalCondVariance P) * dAct := by
                              have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
                                  Mixture.signGap P * (1 - (P (Ioi 0) : ℝ)) := by
                                linarith [Mixture.signCenter_eq_neg_gap_mul_prob hP]
                              have h1 := setIntegral_eq_prob_mul_partitionComponent P (Ioi 0) (fun x => x)
                              have hcomp_m : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
                                  Mixture.signCenter P + Mixture.signGap P := by unfold Mixture.signGap; ring
                              rw [hcomp_m, hc_pos_mean] at h1
                              have hm_eq : halfAbsMean P = (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) * Mixture.signGap P := by
                                unfold halfAbsMean; linarith only [h1]
                              have hℓ_pos := Mixture.signGap_pos hP
                              dsimp [dAct]; rw [← bernoulliInwardSum_eq_normInward hP]
                              unfold bernoulliInwardSum negSignMeanMag posSignMeanMag
                              have hsum_ℓ : Mixture.signGap P * (P (Ioi 0) : ℝ) +
                                  Mixture.signGap P * (1 - (P (Ioi 0) : ℝ)) = Mixture.signGap P := by ring
                              rw [hsum_ℓ, hm_eq, hP.one_sub_totalCondVariance_eq]
                              field_simp [hℓ_pos.ne']
                            have hgCh_dAct : gChLoS.toReal * dAct ≤
                                6 * halfAbsMean P * (alNextS.toReal + blNextS.toReal) *
                                  (negCentralInward P (-gc.left) + posCentralInward P gc.right) := by
                              have hm_g := (DInterval.mem_mulNat 6
                                (DInterval.mem_mul h1mTh2_mem
                                  (DInterval.mem_add (ptFA_mem alNextS) (ptFA_mem blNextS)))).1
                              push_cast at hm_g
                              have h1 : gChLoS.toReal ≤
                                  6 * (1 - totalCondVariance P) * (alNextS.toReal + blNextS.toReal) :=
                                hm_g.trans (by
                                  have hm_th := mul_le_mul_of_nonneg_right
                                    (by linarith only [hth2_le] : 1 - th2S.toReal ≤ 1 - totalCondVariance P)
                                    (by positivity : 0 ≤ alNextS.toReal + blNextS.toReal)
                                  linarith only [hm_th])
                              calc gChLoS.toReal * dAct
                                  ≤ 6 * (1 - totalCondVariance P) * (alNextS.toReal + blNextS.toReal) * dAct :=
                                    mul_le_mul_of_nonneg_right h1 hdAct_nn
                                _ = 6 * (alNextS.toReal + blNextS.toReal) * ((1 - totalCondVariance P) * dAct) := by ring
                                _ = 6 * halfAbsMean P * (alNextS.toReal + blNextS.toReal) *
                                      (negCentralInward P (-gc.left) + posCentralInward P gc.right) := by
                                    rw [← hm_dAct]; ring
                            have hhCh_lam : hChLoS.toReal * lam ≤
                                3 * (Real.sqrt 10 + 1) * blNextS.toReal * posCondVariance P +
                                  3 * (Real.sqrt 10 + 3) * alNextS.toReal * negCondVariance P := by
                              have hK_θ : coeff2LoS.toReal * totalCondVariance P ≤
                                  3 * (Real.sqrt 10 + 1) * blNextS.toReal * posCondVariance P +
                                    3 * (Real.sqrt 10 + 3) * alNextS.toReal * negCondVariance P := by
                                rw [← hP.posCondVariance_add_negCondVariance, mul_add]
                                have ht1 := mul_le_mul_of_nonneg_right (hc2_le.trans (min_le_left _ _))
                                  (posCondVariance_nonneg P)
                                have ht2 := mul_le_mul_of_nonneg_right (hc2_le.trans (min_le_right _ _))
                                  (negCondVariance_nonneg P)
                                linarith only [ht1, ht2]
                              have hnVHi_m : nVHi.mem ((n : ℝ) * vHiR) :=
                                DInterval.mem_mulNat n hvHiI
                              have hh_m := (DInterval.mem_divPos hgCh_ok.2
                                (DInterval.mem_mul (ptFA_mem coeff2LoS) h1mTh2_mem) hnVHi_m).1
                              have h1mθ_pos : 0 < 1 - totalCondVariance P :=
                                lt_of_lt_of_le h1mTh2_pos (by linarith only [hth2_le])
                              have hlam_le_θ : lam ≤ (n : ℝ) * vHiR * totalCondVariance P / (1 - th2S.toReal) := by
                                dsimp [lam, sAct]; rw [hP.signNoiseBudget_eq_pq_mul_condVariance_div]
                                have h1 : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) / (1 - totalCondVariance P) ≤
                                    vHiR / (1 - th2S.toReal) :=
                                  (div_le_div_of_nonneg_right hvHi_ge h1mθ_pos.le).trans
                                    (div_le_div_of_nonneg_left hvHi_pos.le h1mTh2_pos (by linarith only [hth2_le]))
                                have hm_θ := mul_le_mul_of_nonneg_right h1
                                  (mul_nonneg hnR_pos.le (totalCondVariance_nonneg P))
                                linarith only [hm_θ,
                                  show (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) / (1 - totalCondVariance P) *
                                    ((n : ℝ) * totalCondVariance P) =
                                    (n : ℝ) * ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) * totalCondVariance P /
                                      (1 - totalCondVariance P)) by ring,
                                  show vHiR / (1 - th2S.toReal) * ((n : ℝ) * totalCondVariance P) =
                                    (n : ℝ) * vHiR * totalCondVariance P / (1 - th2S.toReal) by ring]
                              calc hChLoS.toReal * lam
                                  ≤ hChLoS.toReal * ((n : ℝ) * vHiR * totalCondVariance P / (1 - th2S.toReal)) :=
                                    mul_le_mul_of_nonneg_left hlam_le_θ hhCh_pos.le
                                _ ≤ (coeff2LoS.toReal * (1 - th2S.toReal) / ((n : ℝ) * vHiR)) *
                                      ((n : ℝ) * vHiR * totalCondVariance P / (1 - th2S.toReal)) :=
                                    mul_le_mul_of_nonneg_right hh_m
                                      (div_nonneg (mul_nonneg (by positivity) (totalCondVariance_nonneg P))
                                        h1mTh2_pos.le)
                                _ = coeff2LoS.toReal * totalCondVariance P := by
                                    field_simp [hnR_pos.ne', hvHi_pos.ne', h1mTh2_pos.ne']
                                _ ≤ _ := hK_θ
                            have hplane_rI : gChLoS.toReal * dAct + hChLoS.toReal * lam ≤ rIS.toReal := by
                              linarith only [hres1_rI, hgCh_dAct, hhCh_lam]
                            have hplane_D : bFloorS.toReal + gChLoS.toReal * dAct + hChLoS.toReal * lam ≤
                                supportGapDefect P := by
                              linarith only [hres1_D, hgCh_dAct, hhCh_lam]
                            have hd0_ge : rIS.toReal / gChLoS.toReal ≤ d0HiS.toReal :=
                              (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA gChLoS)).mpr hgCh_pos)
                                (ptFA_mem rIS) (ptFA_mem gChLoS)).2
                            have hlamPl_ge : rIS.toReal / hChLoS.toReal ≤ lamPlHiS.toReal :=
                              (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA hChLoS)).mpr hhCh_pos)
                                (ptFA_mem rIS) (ptFA_mem hChLoS)).2
                            cases hsqGap : DInterval.sqrtChecked (DInterval.divPos oneSubTh2 vHiI) with
                            | none => trivial
                            | some sqGap =>
                              dsimp -zetaDelta only
                              by_cases hsqGap_pos_b : SInt.blt SInt.zero sqGap.lo = true
                              · simp -zetaDelta only [hsqGap_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                have hsqGap_pos := sint_blt_zero hsqGap_pos_b
                                have hsqGap_m := DInterval.mem_sqrtChecked hsqGap
                                  (DInterval.mem_divPos hvHi_pg h1mTh2_mem hvHiI)
                                have hgap_ge : sqGap.lo.toReal ≤ Mixture.signGap P := by
                                  have hℓ_pos := Mixture.signGap_pos hP
                                  have h1 := hP.one_sub_totalCondVariance_eq
                                  have hquot : (1 - th2S.toReal) / vHiR ≤ (Mixture.signGap P) ^ 2 := by
                                    rw [div_le_iff₀ hvHi_pos]
                                    have hm1 := mul_le_mul_of_nonneg_right hvHi_ge (sq_nonneg (Mixture.signGap P))
                                    linarith only [h1, hth2_le, hm1]
                                  rw [← Real.sqrt_sq hℓ_pos.le]
                                  exact hsqGap_m.1.trans (Real.sqrt_le_sqrt hquot)
                                set out0HiS := (DInterval.sub
                                  (DInterval.divPos (DInterval.ofURat rNegNextU) (ptFA sqGap.lo)) plI).hi
                                set out1HiS := (DInterval.sub
                                  (DInterval.divPos (DInterval.ofURat rPosNextU) (ptFA sqGap.lo)) oneSubPu).hi
                                by_cases hout_pos_b : (SInt.blt SInt.zero out0HiS && SInt.blt SInt.zero out1HiS) = true
                                · simp -zetaDelta only [hout_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  rw [Bool.and_eq_true] at hout_pos_b
                                  have hout0_pos := sint_blt_zero hout_pos_b.1
                                  have hout1_pos := sint_blt_zero hout_pos_b.2
                                  obtain ⟨_, _, _, hno0_raw, hno1_raw⟩ :=
                                    signNoise_support_of_ae_mem_Icc hP hsupp_next_ae gc hgcL hgcR
                                  have hrNext_nn : 0 ≤ rNegNextU.toReal ∧ 0 ≤ rPosNextU.toReal :=
                                    ⟨rNegNextU.toReal_nonneg, rPosNextU.toReal_nonneg⟩
                                  have hsqG_pg : (ptFA sqGap.lo).posGuard = true :=
                                    (DInterval.posGuard_iff _).mpr hsqGap_pos
                                  have hout0_ge : rNegNextU.toReal / Mixture.signGap P - (P (Ioi 0) : ℝ) ≤
                                      out0HiS.toReal := by
                                    have hdiv := div_le_div_of_nonneg_left hrNext_nn.1 hsqGap_pos hgap_ge
                                    have hdi := (DInterval.mem_sub
                                      (DInterval.mem_divPos hsqG_pg (DInterval.mem_ofURat hrN_next.1)
                                        (ptFA_mem sqGap.lo)) hplI).2
                                    linarith only [hdiv, hp_mem.1, hdi]
                                  have hout1_ge : rPosNextU.toReal / Mixture.signGap P - (1 - (P (Ioi 0) : ℝ)) ≤
                                      out1HiS.toReal := by
                                    have hdiv := div_le_div_of_nonneg_left hrNext_nn.2 hsqGap_pos hgap_ge
                                    have hdi := (DInterval.mem_sub
                                      (DInterval.mem_divPos hsqG_pg (DInterval.mem_ofURat hrP_next.1)
                                        (ptFA_mem sqGap.lo)) h1pU_mem).2
                                    linarith only [hdiv, hp_mem.2, hdi]
                                  have hno0_ae : ∀ᵐ u ∂Mixture.negativeSignNoise P, -out0HiS.toReal ≤ u :=
                                    hno0_raw.mono fun u hu => (neg_le_neg hout0_ge).trans hu.1
                                  have hno1_ae : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ out1HiS.toReal :=
                                    hno1_raw.mono fun u hu => hu.2.trans hout1_ge
                                  -- Harmonic coupling cap `lamHmHiS` and `thNextS`:
                                  set maxPqHi := SInt.max puI.hi oneSubPl.hi
                                  set mStripHiS := (DInterval.mul
                                    (ptFA (SInt.max out0HiS out1HiS)) (ptFA maxPqHi)).hi
                                  have hs_le_strip : sAct ≤ mStripHiS.toReal * dAct := by
                                    set p := (P (Ioi 0) : ℝ)
                                    set oMax := (SInt.max out0HiS out1HiS).toReal
                                    have hoMax_pos : 0 < oMax := by
                                      dsimp [oMax]; rw [SInt.toReal_max]
                                      exact hout0_pos.trans_le (le_max_left _ _)
                                    obtain ⟨_, _, ha0_n, ha1_n, _, hB0_in, hB1_in, _, _⟩ :=
                                      hP.supportGapDefect_ge_joint_and_simultaneous gc hgcL hgcR
                                    have ho0_le : out0HiS.toReal ≤ oMax := by
                                      dsimp [oMax]; rw [SInt.toReal_max]; exact le_max_left _ _
                                    have ho1_le : out1HiS.toReal ≤ oMax := by
                                      dsimp [oMax]; rw [SInt.toReal_max]; exact le_max_right _ _
                                    have hbdd0 : ∀ᵐ u ∂Mixture.negativeSignNoise P,
                                        -oMax ≤ u ∧ u ≤ negNormInward P (-gc.left) := by
                                      filter_upwards [hno0_ae, hB0_in] with u h1 h2
                                      exact ⟨(neg_le_neg ho0_le).trans h1, h2⟩
                                    have hbdd1 : ∀ᵐ u ∂Mixture.positiveSignNoise P,
                                        -posNormInward P gc.right ≤ u ∧ u ≤ oMax := by
                                      filter_upwards [hB1_in, hno1_ae] with u h1 h2
                                      exact ⟨h1, h2.trans ho1_le⟩
                                    have hs0 := (bounded_centered_measure_moments _
                                      (Mixture.signNoises_centered hP).1 hoMax_pos.le ha0_n hbdd0).1
                                    have hs1 := (bounded_centered_measure_moments _
                                      (Mixture.signNoises_centered hP).2 ha1_n hoMax_pos.le hbdd1).1
                                    have hw_sum : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                                      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                                    have hp_le_w : p ≤ maxPqHi.toReal := by
                                      dsimp [maxPqHi]; rw [SInt.toReal_max]
                                      exact (hp_mem.2.trans hpuI.2).trans (le_max_left _ _)
                                    have hq_le_w : 1 - p ≤ maxPqHi.toReal := by
                                      dsimp [maxPqHi]; rw [SInt.toReal_max]
                                      have h1 : 1 - p ≤ oneSubPl.hi.toReal :=
                                        (sub_le_sub_left hp_mem.1 1).trans h1pL_mem.2
                                      exact h1.trans (le_max_right _ _)
                                    have hw_nn : 0 ≤ maxPqHi.toReal :=
                                      (hpL_pos.le.trans hp_mem.1).trans hp_le_w
                                    have hs_raw : sAct ≤ oMax * maxPqHi.toReal * dAct := by
                                      dsimp [sAct]; unfold Mixture.signNoiseBudget
                                      rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
                                      have ht0 : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤
                                          maxPqHi.toReal * (oMax * negNormInward P (-gc.left)) :=
                                        mul_le_mul hq_le_w hs0 (integral_nonneg fun _ => sq_nonneg _) hw_nn
                                      have ht1 : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
                                          maxPqHi.toReal * (posNormInward P gc.right * oMax) :=
                                        mul_le_mul hp_le_w hs1 (integral_nonneg fun _ => sq_nonneg _) hw_nn
                                      dsimp [dAct]
                                      linarith only [ht0, ht1,
                                        show maxPqHi.toReal * (oMax * negNormInward P (-gc.left)) +
                                          maxPqHi.toReal * (posNormInward P gc.right * oMax) =
                                          oMax * maxPqHi.toReal *
                                            (negNormInward P (-gc.left) + posNormInward P gc.right) by ring]
                                    have hm_di := (DInterval.mem_mul (ptFA_mem (SInt.max out0HiS out1HiS))
                                      (ptFA_mem maxPqHi)).2
                                    exact hs_raw.trans (mul_le_mul_of_nonneg_right hm_di hdAct_nn)
                                  set lamHmHiS : SInt :=
                                    if SInt.blt SInt.zero lamPlHiS && SInt.blt SInt.zero d0HiS &&
                                       SInt.blt SInt.zero mStripHiS then
                                      let nMd0 := DInterval.mulNat n
                                        (DInterval.mul (ptFA mStripHiS) (ptFA d0HiS))
                                      if nMd0.posGuard then
                                        let denHm := DInterval.add
                                          (DInterval.invPos (ptFA lamPlHiS))
                                          (DInterval.invPos nMd0)
                                        if denHm.posGuard then
                                          SInt.min lamPlHiS (DInterval.invPos denHm).hi
                                        else lamPlHiS
                                      else lamPlHiS
                                    else lamPlHiS
                                  have hlamPl_ge_act : lam ≤ lamPlHiS.toReal := by
                                    have h1 : lam ≤ rIS.toReal / hChLoS.toReal := by
                                      rw [le_div_iff₀ hhCh_pos]
                                      linarith only [hplane_rI, mul_nonneg hgCh_pos.le hdAct_nn]
                                    exact h1.trans hlamPl_ge
                                  have hlamHm_ge : lam ≤ lamHmHiS.toReal := by
                                    dsimp only [lamHmHiS]
                                    split_ifs with hc_hm hnMd0_pg hdenHm_pg
                                    · rw [SInt.toReal_min]
                                      refine le_min hlamPl_ge_act ?_
                                      simp only [Bool.and_eq_true] at hc_hm
                                      rcases hc_hm with ⟨⟨hlamP_b, hd0_b⟩, hmSt_b⟩
                                      have hlamP_pos := sint_blt_zero hlamP_b
                                      have hd0_pos := sint_blt_zero hd0_b
                                      have hmSt_pos := sint_blt_zero hmSt_b
                                      set nMd0 := DInterval.mulNat n
                                        (DInterval.mul (ptFA mStripHiS) (ptFA d0HiS))
                                      set denHm := DInterval.add
                                        (DInterval.invPos (ptFA lamPlHiS))
                                        (DInterval.invPos nMd0)
                                      have hnMd0_m : nMd0.mem ((n : ℝ) * (mStripHiS.toReal * d0HiS.toReal)) :=
                                        DInterval.mem_mulNat n
                                          (DInterval.mem_mul (ptFA_mem mStripHiS) (ptFA_mem d0HiS))
                                      have hinv1 := DInterval.mem_invPos
                                        ((DInterval.posGuard_iff _).mpr hlamP_pos) (ptFA_mem lamPlHiS)
                                      have hinv2 := DInterval.mem_invPos hnMd0_pg hnMd0_m
                                      set xDen := (1 / lamPlHiS.toReal) +
                                        1 / ((n : ℝ) * (mStripHiS.toReal * d0HiS.toReal))
                                      have hden_m : denHm.mem xDen := DInterval.mem_add hinv1 hinv2
                                      have hxDen_pos : 0 < xDen := by positivity
                                      have hinv_den := (DInterval.mem_invPos hdenHm_pg hden_m).2
                                      rcases eq_or_lt_of_le hrI_nn with hrIz | hrI_pos
                                      · have hlam0 : lam = 0 := by
                                          have h1 : 0 ≤ gChLoS.toReal * dAct := mul_nonneg hgCh_pos.le hdAct_nn
                                          have h2 : 0 ≤ hChLoS.toReal * lam := mul_nonneg hhCh_pos.le hlam_nn
                                          have hz : hChLoS.toReal * lam = 0 := by
                                            linarith only [hplane_rI, hrIz, h1, h2]
                                          exact (mul_eq_zero.mp hz).resolve_left hhCh_pos.ne'
                                        rw [hlam0]
                                        exact (div_nonneg zero_le_one hxDen_pos.le).trans hinv_den
                                      · have hsum_one : dAct / d0HiS.toReal + lam / lamPlHiS.toReal ≤ 1 := by
                                          have hd0_r : 0 < rIS.toReal / gChLoS.toReal := div_pos hrI_pos hgCh_pos
                                          have hlP_r : 0 < rIS.toReal / hChLoS.toReal := div_pos hrI_pos hhCh_pos
                                          have h1 := div_le_div_of_nonneg_left hdAct_nn hd0_r hd0_ge
                                          have h2 := div_le_div_of_nonneg_left hlam_nn hlP_r hlamPl_ge
                                          have hid : dAct / (rIS.toReal / gChLoS.toReal) +
                                              lam / (rIS.toReal / hChLoS.toReal) =
                                              (gChLoS.toReal * dAct + hChLoS.toReal * lam) / rIS.toReal := by
                                            field_simp [hrI_pos.ne', hgCh_pos.ne', hhCh_pos.ne']
                                          have hle1 : (gChLoS.toReal * dAct + hChLoS.toReal * lam) / rIS.toReal ≤ 1 :=
                                            (div_le_one hrI_pos).mpr hplane_rI
                                          linarith only [h1, h2, hid, hle1]
                                        have hlam_strip : lam / ((n : ℝ) * (mStripHiS.toReal * d0HiS.toReal)) ≤
                                            dAct / d0HiS.toReal := by
                                          have hm_n : lam ≤ (n : ℝ) * mStripHiS.toReal * dAct := by
                                            dsimp [lam]
                                            have h := mul_le_mul_of_nonneg_left hs_le_strip hnR_pos.le
                                            linarith only [h]
                                          rw [div_le_div_iff₀ (by positivity) hd0_pos]
                                          have h := mul_le_mul_of_nonneg_right hm_n hd0_pos.le
                                          linarith only [h]
                                        have hx_lam : xDen * lam ≤ 1 := by
                                          dsimp [xDen]
                                          linarith only [hsum_one, hlam_strip,
                                            show (1 / lamPlHiS.toReal +
                                              1 / ((n : ℝ) * (mStripHiS.toReal * d0HiS.toReal))) * lam =
                                              lam / lamPlHiS.toReal +
                                              lam / ((n : ℝ) * (mStripHiS.toReal * d0HiS.toReal)) by ring]
                                        have hlam_inv : lam ≤ 1 / xDen := by
                                          rw [le_div_iff₀ hxDen_pos]; linarith only [hx_lam]
                                        exact hlam_inv.trans hinv_den
                                    · exact hlamPl_ge_act
                                    · exact hlamPl_ge_act
                                    · exact hlamPl_ge_act
                                  set nVLo := DInterval.mulNat n vLoI
                                  set denThHm := DInterval.add nVLo (ptFA lamHmHiS)
                                  set thNextS : SInt :=
                                    if denThHm.posGuard && SInt.ble SInt.zero lamHmHiS then
                                      SInt.min th2S (DInterval.divPos (ptFA lamHmHiS) denThHm).hi
                                    else th2S
                                  have hthNext_le : totalCondVariance P ≤ thNextS.toReal := by
                                    dsimp only [thNextS]
                                    split_ifs with hth_hm
                                    · rw [Bool.and_eq_true] at hth_hm
                                      rw [SInt.toReal_min]
                                      refine le_min hth2_le ?_
                                      have hθ_rat := conditionalVariance_eq_budget_ratio hP
                                      set vAct := (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))
                                      have hvAct_pos : 0 < vAct := hvLo_pos.trans_le hvLo_le
                                      have hθ_lam : totalCondVariance P = lam / ((n : ℝ) * vAct + lam) := by
                                        rw [hθ_rat]; dsimp [vAct, lam, sAct]
                                        have hden1 : vAct + Mixture.signNoiseBudget P ≠ 0 := by positivity
                                        have hden2 : (n : ℝ) * vAct + (n : ℝ) * Mixture.signNoiseBudget P ≠ 0 := by
                                          positivity
                                        field_simp [hden1, hden2]
                                      have hstep1 : lam / ((n : ℝ) * vAct + lam) ≤
                                          lam / ((n : ℝ) * vLoR + lam) :=
                                        div_le_div_of_nonneg_left hlam_nn (by positivity)
                                          (add_le_add_left (mul_le_mul_of_nonneg_left hvLo_le hnR_pos.le) _)
                                      have hstep2 : lam / ((n : ℝ) * vLoR + lam) ≤
                                          lamHmHiS.toReal / ((n : ℝ) * vLoR + lamHmHiS.toReal) := by
                                        have hlHm_nn := sint_ble_zero hth_hm.2
                                        rw [div_le_div_iff₀ (by positivity) (by positivity)]
                                        have hm := mul_le_mul_of_nonneg_left hlamHm_ge
                                          (mul_nonneg hnR_pos.le hvLo_pos.le)
                                        nlinarith only [hm]
                                      have hden_m : denThHm.mem ((n : ℝ) * vLoR + lamHmHiS.toReal) :=
                                        DInterval.mem_add (DInterval.mem_mulNat n hvLoI) (ptFA_mem lamHmHiS)
                                      have hdiv := (DInterval.mem_divPos hth_hm.1
                                        (ptFA_mem lamHmHiS) hden_m).2
                                      exact (hθ_lam.le.trans (hstep1.trans hstep2)).trans hdiv
                                    · exact hth2_le
                                  have huniq : ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
                                    refine ⟨gc, ⟨hgcL, hgcR⟩, fun g' ⟨hg'L, hg'R⟩ => ?_⟩
                                    by_contra hne
                                    rcases (boundedSupportGaps P).other_gap_side
                                      (fun t => t.left_lt_right) hne with h | h
                                    · change g'.right ≤ gc.left at h; linarith
                                    · change gc.right ≤ g'.left at h; linarith
                                  set surv : DirectSurvivor1011 := {
                                    pL := pL, pU := pU, dBoxHi := exp.dBoxHi,
                                    alS := alNextS, blS := blNextS,
                                    rNegU := rNegNextU, rPosU := rPosNextU,
                                    out0S := out0HiS, out1S := out1HiS,
                                    hMinusOut := exp.hMinusOut, hPlusOut := exp.hPlusOut,
                                    bFloorS := bFloorS, gChLoS := gChLoS, hChLoS := hChLoS,
                                    d0HiS := d0HiS, lamPlHiS := lamPlHiS, thFinalS := thNextS,
                                    bLoS := bLoS, bHiS := bHiS,
                                    rlOut := exp.rlOut, ruOut := exp.ruOut, boxQuads := exp.boxQuads
                                  }
                                  have hexp_vf : exp.hMinusOut.valid = true ∧
                                      exp.hPlusOut.valid = true ∧ exp.dBoxHi.valid = true := by
                                    have hv := hexp_v; unfold DirectPanelExports1011.valid at hv
                                    simp only [Bool.and_eq_true] at hv
                                    tauto
                                  have hsurv_sound : DirectSurvivorSound P n H surv := {
                                    std := hP
                                    valid_fields := ⟨hrN_next.1, hrP_next.1, hexp_vf⟩
                                    prob := hp_mem
                                    rho := hexp.rho_mem
                                    beta := hβ_tight
                                    theta := hthNext_le
                                    supp := hsupp_next_ae
                                    h_bounds := hexp.h_bounds
                                    defect_le := hexp.defect_le
                                    quad_dom := hexp.quad_dom
                                    gap := huniq
                                    gap_bounds := fun g' hg'L hg'R => by
                                      have hgeq : g' = gc := ExistsUnique.unique huniq ⟨hg'L, hg'R⟩ ⟨hgcL, hgcR⟩
                                      subst hgeq
                                      exact ⟨halNext_pos, halNext_le, hblNext_pos, hblNext_le,
                                        hno0_ae, hno1_ae, hgCh_pos, hhCh_pos,
                                        ⟨rIS.toReal, hrI_nn, hd0_ge, hlamPl_ge, hplane_rI, hplane_D⟩⟩
                                  }
                                  exact runDirectGeomLoop1011_sound
                                    (rNeg40Opt := rNeg40Opt) (rPos40Opt := rPos40Opt)
                                    hP gc hgcL hgcR hn5 hnLo hnHi
                                    htbl hscale hA hatt hc_ray hq_ge hpL_pos hpU_lt1 hp_mem hplI hpuI
                                    hvLo_pos hvLoI hvLo_le hvHi_pg hvHi_pos hvHiI hvHi_ge
                                    hsqVHi_pos hsqVHi hdist_sq hexp_v hruOut_v hexp hdHi_ge hbBox
                                    rem' thNextS alNextS blNextS rNegNextU rPosNextU (some surv)
                                    hthNext_le halNext_le hblNext_le hrN_next.1 hrP_next.1
                                    (fun y hy => ⟨hrN_next.2 y hy, hrP_next.2 y hy⟩) hsurv_sound
                                · simp -zetaDelta only [hout_pos_b, Bool.not_false, ↓reduceIte]
                              · simp -zetaDelta only [hsqGap_pos_b, Bool.not_false, ↓reduceIte]
                          · simp -zetaDelta only [hhCh_pos_b, Bool.not_false, ↓reduceIte]
                        · simp -zetaDelta only [hgCh_ok, Bool.not_false, ↓reduceIte]
                      · simp -zetaDelta only [h1mTh2_pg, Bool.not_false, ↓reduceIte]
                    · simp -zetaDelta only [hc2_pos_b, Bool.not_false, ↓reduceIte]
                  · simp -zetaDelta only [hdenS_pg, Bool.not_false, ↓reduceIte]
              · simp -zetaDelta only [hg1, Bool.not_false, ↓reduceIte]
            · simp -zetaDelta only [hc1_pos_b, Bool.not_false, ↓reduceIte]
      · simp -zetaDelta only [hg0, Bool.not_false, ↓reduceIte]

/-- Complete soundness of `runDirectGeom1011`. -/
theorem runDirectGeom1011_sound
    {m_tbl nLo nHi H0_tbl geomRounds n : Nat} {tbl : List (Nat × SInt × SInt)}
    {cRay S e q rFb pL pU : URat} {exp : DirectPanelExports1011}
    {rNeg40Opt rPos40Opt : Option Nat}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rFb.toReal) rFb.toReal)
    (hp_mem : (P (Ioi 0) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hexp : DirectPanelExportsHold exp P n H) :
    match runDirectGeom1011 geomRounds n tbl cRay S e q rFb pL pU exp rNeg40Opt rPos40Opt with
    | .fail => True
    | .excluded => False
    | .survived surv => DirectSurvivorSound P n H surv := by
  unfold runDirectGeom1011; dsimp only
  set oneI := DInterval.ofNat 1
  set qtrI := DInterval.ofURat ⟨1, 4⟩
  by_cases hg0 : (Nat.ble 1 geomRounds && Nat.ble 5 n && pL.pos && pU.pos &&
      URat.ltVal pL pU && URat.ltVal pU ⟨1, 1⟩ && exp.valid && rFb.pos) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨_, hn5_b⟩, hpL_p⟩, hpU_p⟩, hpLpU_lt⟩, hpU_lt1_b⟩, hexp_v⟩, hrFb_p⟩
    have hn5 : 5 ≤ n := Nat.le_of_ble_eq_true hn5_b
    have hpL_v := URat.valid_of_pos hpL_p
    have hpU_v := URat.valid_of_pos hpU_p
    have hrFb_v := URat.valid_of_pos hrFb_p
    have hpL_pos : 0 < pL.toReal := pL.toReal_pos_of_pos hpL_p
    have hpU_lt1 : pU.toReal < 1 := by
      simpa [URat.toReal] using URat.toReal_lt_of_ltVal hpU_v (by decide) hpU_lt1_b
    set plI := DInterval.ofURat pL
    set puI := DInterval.ofURat pU
    have hplI : plI.mem pL.toReal := DInterval.mem_ofURat hpL_v
    have hpuI : puI.mem pU.toReal := DInterval.mem_ofURat hpU_v
    set vLeft := DInterval.mul plI (DInterval.sub oneI plI)
    set vRight := DInterval.mul puI (DInterval.sub oneI puI)
    set vLoI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    set vHiI : DInterval :=
      if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtrI
      else ⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩
    by_cases hv_pg : (vLoI.posGuard && vHiI.posGuard) = true
    · simp only [hv_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.and_eq_true] at hv_pg
      cases hsqV : DInterval.sqrtCheckedPos vHiI with
      | none => trivial
      | some sqVHi =>
        dsimp -zetaDelta only
        set vLoR := min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
        have hvL_mem : vLeft.mem (pL.toReal * (1 - pL.toReal)) :=
          DInterval.mem_mul hplI (DInterval.mem_sub mem_one_natG hplI)
        have hvR_mem : vRight.mem (pU.toReal * (1 - pU.toReal)) :=
          DInterval.mem_mul hpuI (DInterval.mem_sub mem_one_natG hpuI)
        have hvLoI : vLoI.mem vLoR := mem_minDI_G hvL_mem hvR_mem
        have hvLo_pos : 0 < vLoR := lt_min
          (mul_pos hpL_pos (by linarith [hp_mem.1, hp_mem.2, hpU_lt1]))
          (mul_pos (pU.toReal_pos_of_pos hpU_p) (sub_pos.mpr hpU_lt1))
        set p := (P (Ioi 0) : ℝ)
        have hvLo_le : vLoR ≤ p * (1 - p) := by
          dsimp [vLoR]
          by_cases hsum1 : pL.toReal + pU.toReal ≤ 1
          · refine (min_le_left _ _).trans ?_
            have hid : p * (1 - p) - pL.toReal * (1 - pL.toReal) =
                (p - pL.toReal) * (1 - p - pL.toReal) := by ring
            nlinarith only [hid, hp_mem.1, hp_mem.2, hsum1]
          · refine (min_le_right _ _).trans ?_
            have hid : p * (1 - p) - pU.toReal * (1 - pU.toReal) =
                (pU.toReal - p) * (p + pU.toReal - 1) := by ring
            nlinarith only [hid, hp_mem.1, hp_mem.2, not_le.mp hsum1]
        have hqtr_mem : qtrI.mem (1 / 4 : ℝ) := by
          simpa [qtrI, URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 4⟩) (by decide)
        have hpq_qtr : p * (1 - p) ≤ 1 / 4 := by
          have : (p - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith only [this]
        have hvHi_ex : ∃ vHiR : ℝ, 0 < vHiR ∧ p * (1 - p) ≤ vHiR ∧ vHiI.mem vHiR := by
          dsimp only [vHiI]
          split_ifs with hmid
          · exact ⟨1 / 4, by norm_num, hpq_qtr, hqtr_mem⟩
          · set vHiR := min qtrI.hi.toReal
              (max (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal)))
            have hmin_mem : (⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
                SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩ : DInterval).mem vHiR :=
              mem_minDI_G (ptFA_mem qtrI.hi) (mem_maxDI_G hvL_mem hvR_mem)
            have hpq_le : p * (1 - p) ≤ vHiR := by
              refine le_min (hpq_qtr.trans hqtr_mem.2) ?_
              have hnot_mid : pU.toReal < 1 / 2 ∨ 1 / 2 < pL.toReal := by
                by_contra hboth; push Not at hboth
                have hb1 : URat.leVal pL ⟨1, 2⟩ = true := by
                  by_contra h1; unfold URat.leVal at h1
                  have hgt : 1 * pL.den < pL.num * 2 :=
                    Nat.lt_of_not_le (fun h => h1 (Nat.ble_eq_true_of_le h))
                  have hgtR : (1 : ℝ) * (pL.den : ℝ) < (pL.num : ℝ) * 2 := by exact_mod_cast hgt
                  have hdiv : (1 / 2 : ℝ) < pL.toReal := by
                    unfold URat.toReal
                    rw [div_lt_div_iff₀ (by norm_num) (pL.den_pos_of_valid hpL_v)]; linarith
                  linarith [hboth.2, hdiv]
                have hb2 : URat.leVal ⟨1, 2⟩ pU = true := by
                  by_contra h2; unfold URat.leVal at h2
                  have hgt : pU.num * 2 < 1 * pU.den :=
                    Nat.lt_of_not_le (fun h => h2 (Nat.ble_eq_true_of_le h))
                  have hgtR : (pU.num : ℝ) * 2 < 1 * (pU.den : ℝ) := by exact_mod_cast hgt
                  have hdiv : pU.toReal < 1 / 2 := by
                    unfold URat.toReal
                    rw [div_lt_div_iff₀ (pU.den_pos_of_valid hpU_v) (by norm_num)]; linarith
                  linarith [hboth.1, hdiv]
                simp [hb1, hb2] at hmid
              rcases hnot_mid with hpu_lt | hpl_gt
              · refine le_trans ?_ (le_max_right _ _)
                have hid : pU.toReal * (1 - pU.toReal) - p * (1 - p) =
                    (pU.toReal - p) * (1 - p - pU.toReal) := by ring
                nlinarith only [hid, hp_mem.2, hpu_lt]
              · refine le_trans ?_ (le_max_left _ _)
                have hid : pL.toReal * (1 - pL.toReal) - p * (1 - p) =
                    (p - pL.toReal) * (p + pL.toReal - 1) := by ring
                nlinarith only [hid, hp_mem.1, hpl_gt]
            exact ⟨vHiR, (hvLo_pos.trans_le hvLo_le).trans_le hpq_le, hpq_le, hmin_mem⟩
        obtain ⟨vHiR, hvHi_pos, hvHi_ge, hvHiI⟩ := hvHi_ex
        obtain ⟨hsqV_mem, hsqV_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqV hvHiI
        have hsqVHi_pos : 0 < sqVHi.hi.toReal :=
          ((DInterval.posGuard_iff sqVHi).mp hsqV_pg).trans_le
            (hsqV_mem.1.trans hsqV_mem.2)
        -- `distS^2 ≤ sqIntervalDist pstar pL pU`:
        set pstarLo := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) (ptFA sigma10DI.hi)) 2
        set pstarHi := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) (ptFA sigma10DI.lo)) 2
        set distS := SInt.maxZero (SInt.max
          (DInterval.sub pstarLo puI).lo
          (DInterval.sub plI pstarHi).lo)
        have hdist_sq : distS.toReal ^ 2 ≤ sqIntervalDist pstar pL.toReal pU.toReal := by
          unfold sqIntervalDist pstar
          have hm_lo : pstarLo.mem (((4 : ℕ) - sigma10DI.hi.toReal) / (2 : ℕ)) :=
            DInterval.mem_divNat
              (DInterval.mem_sub (DInterval.mem_ofNat 4) (ptFA_mem sigma10DI.hi))
              (by decide : 1 ≤ 2)
          have hm_hi : pstarHi.mem (((4 : ℕ) - sigma10DI.lo.toReal) / (2 : ℕ)) :=
            DInterval.mem_divNat
              (DInterval.mem_sub (DInterval.mem_ofNat 4) (ptFA_mem sigma10DI.lo))
              (by decide : 1 ≤ 2)
          have hd1 := (DInterval.mem_sub hm_lo hpuI).1
          have hd2 := (DInterval.mem_sub hplI hm_hi).1
          push_cast at hd1 hd2
          have hd_nn : 0 ≤ distS.toReal := by
            dsimp [distS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
          have hd_le : distS.toReal ≤
              max 0 (max (pL.toReal - (4 - Real.sqrt 10) / 2)
                ((4 - Real.sqrt 10) / 2 - pU.toReal)) := by
            dsimp [distS]
            rw [SInt.toReal_maxZero, SInt.toReal_max]
            refine max_le (le_max_left 0 _) (max_le ?_ ?_)
            · refine (hd1.trans ?_).trans ((le_max_right _ _).trans (le_max_right 0 _))
              linarith only [mem_sigma10DI.2]
            · refine (hd2.trans ?_).trans ((le_max_left _ _).trans (le_max_right 0 _))
              linarith only [mem_sigma10DI.1]
          exact pow_le_pow_left₀ hd_nn hd_le 2
        -- Initial `totalCondVariance P ≤ th0S`:
        have hexp_u := hexp_v; unfold DirectPanelExports1011.valid at hexp_u
        simp only [Bool.and_eq_true] at hexp_u
        rcases hexp_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdBox_v, halI_p⟩, hblI_p⟩, hmlI_p⟩, _⟩, hruO_p⟩,
          _⟩, _⟩, hbOL_v⟩, hbOH_v⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        set th0Raw := (DInterval.sub oneI
          (DInterval.divPos (DInterval.sq (DInterval.ofURat exp.mlInit)) vHiI)).hi
        set th0S := SInt.maxZero th0Raw
        have hth0_le : totalCondVariance P ≤ th0S.toReal := by
          dsimp [th0S]; rw [SInt.toReal_maxZero]
          refine le_trans ?_ (le_max_right 0 _)
          have hm_eq : halfAbsMean P = p * (1 - p) * Mixture.signGap P := by
            have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
                Mixture.signGap P * (1 - p) := by
              linarith [Mixture.signCenter_eq_neg_gap_mul_prob hP]
            have h1 := setIntegral_eq_prob_mul_partitionComponent P (Ioi 0) (fun x => x)
            have hcomp_m : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
                Mixture.signCenter P + Mixture.signGap P := by unfold Mixture.signGap; ring
            rw [hcomp_m, hc_pos_mean] at h1
            unfold halfAbsMean; linarith only [h1]
          have hm2_eq : halfAbsMean P ^ 2 = p * (1 - p) * (1 - totalCondVariance P) := by
            rw [hm_eq, hP.one_sub_totalCondVariance_eq]; ring
          have hm2_le : exp.mlInit.toReal ^ 2 ≤ vHiR * (1 - totalCondVariance P) := by
            have h1 := pow_le_pow_left₀ (exp.mlInit.toReal_pos_of_pos hmlI_p).le hexp.mean_lo 2
            have h2 := mul_le_mul_of_nonneg_right hvHi_ge
              (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
            linarith only [h1, hm2_eq, h2]
          have hth_true : totalCondVariance P ≤ 1 - exp.mlInit.toReal ^ 2 / vHiR := by
            have hdiv : exp.mlInit.toReal ^ 2 / vHiR ≤ 1 - totalCondVariance P :=
              (div_le_iff₀ hvHi_pos).mpr (by linarith only [hm2_le])
            linarith only [hdiv]
          have hdi := (DInterval.mem_sub mem_one_natG
            (DInterval.mem_divPos hv_pg.2
              (DInterval.mem_sq (DInterval.mem_ofURat (URat.valid_of_pos hmlI_p)))
              hvHiI)).2
          exact hth_true.trans hdi
        obtain ⟨gc, hgcL, hgcR, hal_gc, hbl_gc⟩ := hexp.gap
        exact runDirectGeomLoop1011_sound hP gc hgcL hgcR hn5 hnLo hnHi htbl hscale
          hA hatt hc_ray hq_ge hpL_pos hpU_lt1 hp_mem hplI hpuI hvLo_pos hvLoI hvLo_le
          hv_pg.2 hvHi_pos hvHiI hvHi_ge hsqVHi_pos hsqV_mem hdist_sq
          hexp_v (URat.valid_of_pos hruO_p) hexp
          (DInterval.mem_ofURat hdBox_v).2
          ⟨(DInterval.mem_ofSRat hbOL_v).1.trans hexp.beta_mem.1,
           hexp.beta_mem.2.trans (DInterval.mem_ofSRat hbOH_v).2⟩
          geomRounds th0S (DInterval.ofURat exp.alInit).lo (DInterval.ofURat exp.blInit).lo
          rFb rFb none hth0_le
          ((DInterval.mem_ofURat (URat.valid_of_pos halI_p)).1.trans hal_gc)
          ((DInterval.mem_ofURat (URat.valid_of_pos hblI_p)).1.trans hbl_gc)
          hrFb_v hrFb_v hsupp_fb trivial
    · simp only [hv_pg, Bool.not_false, ↓reduceIte]
  · simp only [hg0, Bool.not_false, ↓reduceIte]

/-! ## 6. Bridge from `DirectSurvivor1011` to `FiniteCountHyp` & Full Band Cover Soundness -/

/-- Soundness of `checkDirectSurvivorMatchesSpec1011`: implies `FiniteCountHyp sp P H` on `(p, ρ) ∈ sp`. -/
theorem checkDirectSurvivorMatchesSpec1011_sound
    {n : ℕ} {rootBl rootBu : SRat} {surv : DirectSurvivor1011} {sp : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hsurv : DirectSurvivorSound P n H surv)
    (hroot_b : signedSecondMoment P ∈ Icc rootBl.toReal rootBu.toReal)
    (hmatch : checkDirectSurvivorMatchesSpec1011 n rootBl rootBu surv sp = true)
    (hp_sp : (P (Ioi 0) : ℝ) ∈ Icc sp.pL.toReal sp.pU.toReal)
    (hρ_sp : thirdAbsoluteMoment P ∈ Icc sp.rhoLo.toReal sp.rhoHi.toReal) :
    sp.n = n ∧ FiniteCountHyp sp P H := by
  unfold checkDirectSurvivorMatchesSpec1011 at hmatch
  simp only [Bool.and_eq_true] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp_v, hn_eq_b⟩, hq_ok⟩, hth_ok⟩, hbe_ok⟩,
    hgA_p⟩, hgB_p⟩, hgA_b⟩, hgB_b⟩, hrN_le⟩, hrP_le⟩, hout0_b⟩, hout1_b⟩,
    hHm_le⟩, hHp_le⟩, hdCap_le⟩, hbCh_b⟩, hgCh_b⟩, hhCh_b⟩, hd0_b⟩, hlam_b⟩
  have hn_eq : sp.n = n := Nat.eq_of_beq_eq_true hn_eq_b
  subst hn_eq
  have hP := hsurv.std
  obtain ⟨g0, ⟨hg0L, hg0R⟩, _⟩ := hsurv.gap
  obtain ⟨_, hal_g0, _, hbl_g0, hno0, hno1, hgCh_pos, hhCh_pos,
    ⟨rI, hrI_nn, hd0_rI, hlamPl_rI, hplane_rI, hplane_D⟩⟩ := hsurv.gap_bounds g0 hg0L hg0R
  have hsp_u := hsp_v; unfold FiniteCountSpec.valid at hsp_u
  simp only [Bool.and_eq_true] at hsp_u
  have hsp_parts : Nat.ble 2 sp.n = true ∧ sp.rNeg.pos = true ∧ sp.rPos.pos = true ∧
      sp.outer0.pos = true ∧ sp.outer1.pos = true ∧ sp.hMinus.valid = true ∧
      sp.hPlus.valid = true ∧ sp.dCap.valid = true ∧ sp.lamMax.pos = true ∧
      sp.d0.pos = true ∧ sp.bCharge.valid = true ∧ sp.gCharge.pos = true ∧
      sp.hCharge.valid = true := by tauto
  rcases hsp_parts with ⟨h2_n, hrN_sp_p, hrP_sp_p, hout0_p, hout1_p, hHm_v, hHp_v,
    hdCap_v, hlam_p, hd0_p, hbCh_v, hgCh_p, hhCh_v⟩
  have hout0_v := URat.valid_of_pos hout0_p
  have hout1_v := URat.valid_of_pos hout1_p
  have hgCh_v := URat.valid_of_pos hgCh_p
  have hgapA_pos : 0 < sp.gapA.toReal := sp.gapA.toReal_pos_of_pos hgA_p
  have hgapB_pos : 0 < sp.gapB.toReal := sp.gapB.toReal_pos_of_pos hgB_p
  have hgapA_R : sp.gapA.toReal ≤ -g0.left :=
    ((DInterval.mem_ofURat (URat.valid_of_pos hgA_p)).2.trans
      ((SInt.ble_iff_toReal_le _ _).mp hgA_b)).trans hal_g0
  have hgapB_R : sp.gapB.toReal ≤ g0.right :=
    ((DInterval.mem_ofURat (URat.valid_of_pos hgB_p)).2.trans
      ((SInt.ble_iff_toReal_le _ _).mp hgB_b)).trans hbl_g0
  have hsupp_compl : (P : Measure ℝ).support ⊆ (Ioo g0.left g0.right)ᶜ :=
    Measure.support_subset_of_isClosed isOpen_Ioo.isClosed_compl
      (measure_eq_zero_iff_ae_notMem.mp g0.measure_gap)
  have hsupp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-sp.gapA.toReal) sp.gapB.toReal := by
    intro y hy hy_mem
    exact hsupp_compl hy ⟨by linarith only [hy_mem.1, hgapA_R], by linarith only [hy_mem.2, hgapB_R]⟩
  have hzero_notMem : (0 : ℝ) ∉ (P : Measure ℝ).support := fun h0 =>
    hsupp_gap 0 h0 ⟨by linarith only [hgapA_pos], hgapB_pos⟩
  have hsupp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-sp.rNeg.toReal) sp.rPos.toReal := by
    rcases hsurv.valid_fields with ⟨hrNv, hrPv, _, _, _⟩
    have hrN_R := URat.toReal_le_of_leVal hrNv (URat.valid_of_pos hrN_sp_p) hrN_le
    have hrP_R := URat.toReal_le_of_leVal hrPv (URat.valid_of_pos hrP_sp_p) hrP_le
    exact hsurv.supp.mono fun _ hx => ⟨by linarith only [hx.1, hrN_R], hx.2.trans hrP_R⟩
  have hout0_R : surv.out0S.toReal ≤ sp.outer0.toReal :=
    ((SInt.ble_iff_toReal_le _ _).mp hout0_b).trans (DInterval.mem_ofURat hout0_v).1
  have hout1_R : surv.out1S.toReal ≤ sp.outer1.toReal :=
    ((SInt.ble_iff_toReal_le _ _).mp hout1_b).trans (DInterval.mem_ofURat hout1_v).1
  rcases hsurv.valid_fields with ⟨_, _, hHm_sv, hHp_sv, hdBox_sv⟩
  have hh_bounds : -sp.hMinus.toReal ≤ H ∧ H ≤ sp.hPlus.toReal := by
    have h1 := URat.toReal_le_of_leVal hHm_sv hHm_v hHm_le
    have h2 := URat.toReal_le_of_leVal hHp_sv hHp_v hHp_le
    exact ⟨by linarith only [hsurv.h_bounds.1, h1], hsurv.h_bounds.2.trans h2⟩
  have hdCap_act : supportGapDefect P ≤ sp.dCap.toReal :=
    hsurv.defect_le.trans (URat.toReal_le_of_leVal hdBox_sv hdCap_v hdCap_le)
  have hquad_bd : sp.quads ≠ [] →
      ∃ q ∈ sp.quads, (997 / 15000 : ℝ) * (sp.n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H := by
    intro hne
    cases hsq_eq : sp.quads with
    | nil => exact False.elim (hne hsq_eq)
    | cons qs0 qsRest =>
      rw [hsq_eq] at hq_ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hq_ok
      obtain ⟨qOut, hqOut_mem, hqOut_val⟩ := hsurv.quad_dom
      have hex_qS := List.any_eq_true.mp (List.all_eq_true.mp hq_ok.2 qOut hqOut_mem)
      obtain ⟨qS, hqS_mem, hqS_dec⟩ := hex_qS
      rw [decide_eq_true_eq] at hqS_dec
      refine ⟨qS, hqS_mem, hqOut_val.trans ?_⟩
      unfold finiteQuadVal
      split_ifs with hH0
      · have hdiff := maxQuadDiffOnIccZero_sound
          (sratToRat qOut.a - sratToRat qS.a) (sratToRat qOut.fPlus - sratToRat qS.fPlus)
          (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hPlusOut)
          hH0 (by rw [uratToRat_cast]; exact hsurv.h_bounds.2)
        have hle0 : (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
            (sratToRat qOut.fPlus - sratToRat qS.fPlus)
            (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hPlusOut) : ℝ) ≤ 0 := by
          exact_mod_cast hqS_dec.1
        push_cast [sratToRat_cast, uratToRat_cast] at hdiff
        linarith only [hdiff, hle0]
      · have hH_neg : 0 ≤ -H := by linarith [not_le.mp hH0]
        have hdiff := maxQuadDiffOnIccZero_sound
          (sratToRat qOut.a - sratToRat qS.a) (sratToRat qOut.fMinus - sratToRat qS.fMinus)
          (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hMinusOut)
          hH_neg (by rw [uratToRat_cast]; linarith only [hsurv.h_bounds.1])
        have hle0 : (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
            (sratToRat qOut.fMinus - sratToRat qS.fMinus)
            (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hMinusOut) : ℝ) ≤ 0 := by
          exact_mod_cast hqS_dec.2
        push_cast [sratToRat_cast, uratToRat_cast] at hdiff
        have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
        rw [hsq_neg] at hdiff
        linarith only [hdiff, hle0]
  set sAct := Mixture.signNoiseBudget P
  set dAct := negNormInward P (-g0.left) + posNormInward P g0.right
  have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
  have hdAct_nn : 0 ≤ dAct := by
    obtain ⟨_, _, ha, hb, _⟩ := hP.supportGapDefect_ge_joint_and_simultaneous g0 hg0L hg0R
    exact add_nonneg ha hb
  have hn_pos : (0 : ℝ) < (sp.n : ℝ) := by
    have h2 := Nat.le_of_ble_eq_true h2_n
    exact_mod_cast (by omega : 0 < sp.n)
  have hd0_pos : 0 < sp.d0.toReal := sp.d0.toReal_pos_of_pos hd0_p
  have hlam_pos : 0 < sp.lamMax.toReal := sp.lamMax.toReal_pos_of_pos hlam_p
  have hd0_le_sp : rI / surv.gChLoS.toReal ≤ sp.d0.toReal :=
    hd0_rI.trans (((SInt.ble_iff_toReal_le _ _).mp hd0_b).trans
      (DInterval.mem_ofURat (URat.valid_of_pos hd0_p)).1)
  have hlam_le_sp : rI / surv.hChLoS.toReal ≤ sp.lamMax.toReal :=
    hlamPl_rI.trans (((SInt.ble_iff_toReal_le _ _).mp hlam_b).trans
      (DInterval.mem_ofURat (URat.valid_of_pos hlam_p)).1)
  have hlam_max : (sp.n : ℝ) * sAct ≤ sp.lamMax.toReal := by
    have h1 : (sp.n : ℝ) * sAct ≤ rI / surv.hChLoS.toReal := by
      rw [le_div_iff₀ hhCh_pos]
      dsimp [dAct, sAct] at hplane_rI ⊢
      linarith only [hplane_rI, mul_nonneg hgCh_pos.le hdAct_nn]
    exact h1.trans hlam_le_sp
  have hinward_aff_g0 : dAct ≤ sp.d0.toReal * (1 - ((sp.n : ℝ) * sAct) / sp.lamMax.toReal) := by
    rcases eq_or_lt_of_le hrI_nn with hrIz | hrI_pos
    · have hd_z : dAct = 0 := by
        have h1 : 0 ≤ surv.gChLoS.toReal * dAct := mul_nonneg hgCh_pos.le hdAct_nn
        have h2 : 0 ≤ surv.hChLoS.toReal * ((sp.n : ℝ) * sAct) :=
          mul_nonneg hhCh_pos.le (mul_nonneg hn_pos.le hsAct_nn)
        have hz : surv.gChLoS.toReal * dAct = 0 := by linarith only [hplane_rI, hrIz, h1, h2]
        exact (mul_eq_zero.mp hz).resolve_left hgCh_pos.ne'
      rw [hd_z]
      exact mul_nonneg hd0_pos.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam_max))
    · have hsum_one : dAct / sp.d0.toReal + ((sp.n : ℝ) * sAct) / sp.lamMax.toReal ≤ 1 := by
        have hd0_r : 0 < rI / surv.gChLoS.toReal := div_pos hrI_pos hgCh_pos
        have hl_r : 0 < rI / surv.hChLoS.toReal := div_pos hrI_pos hhCh_pos
        have h1 := div_le_div_of_nonneg_left hdAct_nn hd0_r hd0_le_sp
        have h2 := div_le_div_of_nonneg_left (mul_nonneg hn_pos.le hsAct_nn) hl_r hlam_le_sp
        have hid : dAct / (rI / surv.gChLoS.toReal) +
            ((sp.n : ℝ) * sAct) / (rI / surv.hChLoS.toReal) =
            (surv.gChLoS.toReal * dAct + surv.hChLoS.toReal * ((sp.n : ℝ) * sAct)) / rI := by
          field_simp [hrI_pos.ne', hgCh_pos.ne', hhCh_pos.ne']
        have hle1 : (surv.gChLoS.toReal * dAct + surv.hChLoS.toReal * ((sp.n : ℝ) * sAct)) / rI ≤ 1 :=
          (div_le_one hrI_pos).mpr hplane_rI
        linarith only [h1, h2, hid, hle1]
      have hm := mul_le_mul_of_nonneg_left hsum_one hd0_pos.le
      have hdiv_d : sp.d0.toReal * (dAct / sp.d0.toReal) = dAct := mul_div_cancel₀ _ hd0_pos.ne'
      linarith only [hm, hdiv_d,
        show sp.d0.toReal * (dAct / sp.d0.toReal + ((sp.n : ℝ) * sAct) / sp.lamMax.toReal) =
          sp.d0.toReal * (dAct / sp.d0.toReal) +
          sp.d0.toReal * (((sp.n : ℝ) * sAct) / sp.lamMax.toReal) by ring,
        show sp.d0.toReal * (1 - ((sp.n : ℝ) * sAct) / sp.lamMax.toReal) =
          sp.d0.toReal * 1 - sp.d0.toReal * (((sp.n : ℝ) * sAct) / sp.lamMax.toReal) by ring]
  have hinward_bud_g0 : sp.bCharge.toReal + sp.gCharge.toReal * dAct +
      sp.hCharge.toReal * ((sp.n : ℝ) * sAct) ≤ supportGapDefect P := by
    have hb_R : sp.bCharge.toReal ≤ surv.bFloorS.toReal :=
      (DInterval.mem_ofURat hbCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hbCh_b)
    have hg_R : sp.gCharge.toReal ≤ surv.gChLoS.toReal :=
      (DInterval.mem_ofURat hgCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hgCh_b)
    have hh_R : sp.hCharge.toReal ≤ surv.hChLoS.toReal :=
      (DInterval.mem_ofURat hhCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hhCh_b)
    have hm_g := mul_le_mul_of_nonneg_right hg_R hdAct_nn
    have hm_h := mul_le_mul_of_nonneg_right hh_R (mul_nonneg hn_pos.le hsAct_nn)
    linarith only [hplane_D, hb_R, hm_g, hm_h]
  refine ⟨rfl, {
    std := hP
    zero_notMem_supp := hzero_notMem
    supp_gap := hsupp_gap
    supp_mem := hsupp_mem
    outer_bounds := ⟨hno0.mono fun _ hu => (neg_le_neg hout0_R).trans hu,
      hno1.mono fun _ hu => hu.trans hout1_R⟩
    prob_mem := hp_sp
    rho_lo := hρ_sp.1
    rho_hi := hρ_sp.2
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
      cases hth : sp.thetaHiOpt with
      | none => trivial
      | some th =>
        rw [hth] at hth_ok
        have hth_v : th.valid = true := by
          unfold FiniteCountSpec.valid at hsp_v
          rw [hth] at hsp_v; simp only [Bool.and_eq_true] at hsp_v; tauto
        exact hsurv.theta.trans (((SInt.ble_iff_toReal_le _ _).mp hth_ok).trans
          (DInterval.mem_ofURat hth_v).1)
    beta_opt := by
      cases hbe : sp.betaOpt with
      | none => trivial
      | some bp =>
        rcases bp with ⟨bl, bh⟩
        rw [hbe] at hbe_ok; simp only [Bool.and_eq_true, Bool.or_eq_true] at hbe_ok
        have hbh_v : bl.valid = true ∧ bh.valid = true := by
          unfold FiniteCountSpec.valid at hsp_v
          rw [hbe] at hsp_v; simp only [Bool.and_eq_true] at hsp_v; tauto
        refine ⟨?_, ?_⟩
        · rcases hbe_ok.1 with hrl | hsl
          · rw [decide_eq_true_eq] at hrl
            have h1 : (sratToRat bl : ℝ) ≤ (sratToRat rootBl : ℝ) := by exact_mod_cast hrl
            rw [sratToRat_cast, sratToRat_cast] at h1
            exact h1.trans hroot_b.1
          · exact ((DInterval.mem_ofSRat hbh_v.1).2.trans
              ((SInt.ble_iff_toReal_le _ _).mp hsl)).trans hsurv.beta.1
        · rcases hbe_ok.2 with hrr | hsr
          · rw [decide_eq_true_eq] at hrr
            have h2 : (sratToRat rootBu : ℝ) ≤ (sratToRat bh : ℝ) := by exact_mod_cast hrr
            rw [sratToRat_cast, sratToRat_cast] at h2
            exact hroot_b.2.trans h2
          · exact hsurv.beta.2.trans (((SInt.ble_iff_toReal_le _ _).mp hsr).trans
              (DInterval.mem_ofSRat hbh_v.2).1)
  }⟩

/-- Soundness of `evalDirectPanelEntry1011` under `checkDirectBandConfig1011 tbl cfg = true`. -/
theorem evalDirectPanelEntry1011_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)}
    {cfg : DirectBandConfig1011} {en : DirectPanelEntry1011}
    (hcfg : checkDirectBandConfig1011 tbl cfg = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hnLo : nLo ≤ cfg.n) (hnHi : cfg.n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale_cfg : checkScaleBoundsBandNat nLo nHi cfg.S cfg.e = true)
    (hA : optimalConstant (cfg.n - 1) ≤ A_pred)
    (hatt : Real.sqrt (cfg.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P cfg.n H - gaussianCDF (H / Real.sqrt (cfg.n : ℝ))) = optimalConstant cfg.n)
    (hc_ce : esseenConstant ≤ optimalConstant cfg.n)
    (hc_ray : cfg.cRay.toReal ≤ optimalConstant cfg.n)
    (hq_ge : (cfg.n : ℝ) * max 0 (A_pred - optimalConstant cfg.n) ≤ cfg.q.toReal)
    (hc_lo_K : esseenConstant + cfg.K.toReal / (cfg.n : ℝ) ≤ optimalConstant cfg.n)
    (hK_exc : cfg.K.toReal ≤ (cfg.n : ℝ) * (optimalConstant cfg.n - esseenConstant))
    (hc_cap : optimalConstant cfg.n ≤ cfg.cap.toReal)
    (hroot_mem : cfg.root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-cfg.rFb.toReal) cfg.rFb.toReal)
    (hhc_cap : Real.sqrt (cfg.n : ℝ) * fourierHighIntegral P cfg.n ≤ cfg.hcap.toReal)
    (hp_en : (P (Ioi 0) : ℝ) ∈ Icc en.pL.toReal en.pU.toReal) :
    match evalDirectPanelEntry1011 tbl cfg en with
    | none => True
    | some none => False
    | some (some surv) => DirectSurvivorSound P cfg.n H surv := by
  unfold checkDirectBandConfig1011 at hcfg
  simp only [Bool.and_eq_true] at hcfg
  rcases hcfg with ⟨⟨⟨⟨⟨⟨⟨hn5_b, hK_v⟩, hrFb_p⟩, _⟩, hcap_p⟩, hhcap_p⟩, _hroot_v⟩, hrays⟩
  have hn5 : 5 ≤ cfg.n := Nat.le_of_ble_eq_true hn5_b
  unfold evalDirectPanelEntry1011; dsimp only
  by_cases hen_g : (en.pL.pos && en.pU.pos && URat.ltVal en.pL en.pU && URat.ltVal en.pU ⟨1, 1⟩) = true
  · simp only [hen_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hen_g
    rcases hen_g with ⟨⟨⟨hpL_p, hpU_p⟩, _⟩, _⟩
    have hpL_v := URat.valid_of_pos hpL_p
    have hpU_v := URat.valid_of_pos hpU_p
    cases hmu : panelMuCapSInt en.pL en.pU with
    | none => trivial
    | some muPanelCap =>
      dsimp -zetaDelta only
      have hm_panel := panelMuCapSInt_sound hP hpL_v hpU_v hp_en hmu
      set hcHi := (DInterval.ofURat cfg.hcap).hi
      set KI := DInterval.ofURat cfg.K
      set RfbI := DInterval.ofURat cfg.rFb
      set pL_lo := (DInterval.ofURat en.pL).lo
      set pU_hi := (DInterval.ofURat en.pU).hi
      set c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI cfg.n)).lo
      set capHi := (DInterval.ofURat cfg.cap).hi
      have hhc : Real.sqrt (cfg.n : ℝ) * fourierHighIntegral P cfg.n ≤ hcHi.toReal :=
        hhc_cap.trans (DInterval.mem_ofURat (URat.valid_of_pos hhcap_p)).2
      have hK_mem : KI.mem cfg.K.toReal := DInterval.mem_ofURat hK_v
      have hfb_mem : RfbI.mem cfg.rFb.toReal := DInterval.mem_ofURat (URat.valid_of_pos hrFb_p)
      have hrFb_pos : 0 < cfg.rFb.toReal := cfg.rFb.toReal_pos_of_pos hrFb_p
      have hc_lo : c0Lo.toReal ≤ optimalConstant cfg.n := by
        have h4097 : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
        have hdi := (DInterval.mem_add h4097
          (DInterval.mem_divNat hK_mem (by omega : 1 ≤ cfg.n))).1
        linarith only [hdi, certConstCE_lower, hc_lo_K]
      have hc_hi : optimalConstant cfg.n ≤ capHi.toReal :=
        hc_cap.trans (DInterval.mem_ofURat (URat.valid_of_pos hcap_p)).2
      have hp_panel : (P : Measure ℝ).real (Ioi 0) ∈ Icc pL_lo.toReal pU_hi.toReal := by
        rw [← probMeasure_coe_eq_measureReal P (Ioi 0)]
        exact ⟨(DInterval.mem_ofURat hpL_v).1.trans hp_en.1,
          hp_en.2.trans (DInterval.mem_ofURat hpU_v).2⟩
      cases hce : en.cert with
      | emptyTree boxIters tree =>
        dsimp only
        split_ifs with htr
        · exact checkRichEmptyTree_sound hP htbl hscale_cfg le_rfl hnLo hnHi hA hatt hc_ce
            hc_ray hq_ge hK_mem hK_exc hc_lo hc_hi hrays hroot_mem.1.2 hfb_mem hrFb_pos
            hsupp_fb hhc hp_panel hm_panel tree hroot_mem htr
        · trivial
      | panel boxIters geomRounds exp rNeg40Opt rPos40Opt excludeByBinary tree =>
        dsimp only
        by_cases hexp_tr : (exp.valid &&
            checkRichExportTree boxIters cfg.n hcHi KI RfbI cfg.negRays cfg.posRays
              pL_lo pU_hi muPanelCap c0Lo capHi exp cfg.root tree) = true
        · simp only [hexp_tr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [Bool.and_eq_true] at hexp_tr
          have hexp_hold := checkRichExportTree_sound hP hn5 hexp_tr.1 htbl hscale_cfg hnLo hnHi
            hA hatt hc_ce hc_ray hq_ge hK_mem hK_exc hc_lo hc_hi hrays hroot_mem.1.2
            hfb_mem hrFb_pos hsupp_fb hhc hp_panel hm_panel tree hroot_mem hexp_tr.2
          have hgeom := runDirectGeom1011_sound (geomRounds := geomRounds)
            (rNeg40Opt := rNeg40Opt) (rPos40Opt := rPos40Opt)
            hP htbl hscale_cfg hnLo hnHi hA hatt hc_ray hq_ge hsupp_fb hp_en hexp_hold
          cases hg_res : runDirectGeom1011 geomRounds cfg.n tbl cfg.cRay cfg.S cfg.e cfg.q cfg.rFb
              en.pL en.pU exp rNeg40Opt rPos40Opt with
          | fail => trivial
          | excluded => rw [hg_res] at hgeom; exact hgeom
          | survived surv =>
            rw [hg_res] at hgeom; dsimp only
            split_ifs with hexb
            · trivial
            · exact hgeom
        · simp only [hexp_tr, Bool.not_false, ↓reduceIte]
  · simp only [hen_g, Bool.not_false, ↓reduceIte]

/-- **Single-panel acquisition theorem (carrying the exact same `(P, H, cfg.n)`):**
if `checkDirectBandConfig1011 tbl cfg = true` and
`checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs en = true`, then any attaining `(P, H)`
at sample size `cfg.n` on `[en.pL, en.pU]` inside `cfg.root` satisfies `FiniteCountHyp sp P H`
for some `sp ∈ verifiedSpecs` with `sp.n = cfg.n`. -/
theorem checkDirectSinglePanel_acquires_spec
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)}
    {cfg : DirectBandConfig1011} {verifiedSpecs : List FiniteCountSpec}
    {en : DirectPanelEntry1011}
    (hcfg : checkDirectBandConfig1011 tbl cfg = true)
    (hen_dis : checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs en = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hnLo : nLo ≤ cfg.n) (hnHi : cfg.n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi cfg.S cfg.e = true)
    (hA : optimalConstant (cfg.n - 1) ≤ A_pred)
    (hatt : Real.sqrt (cfg.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P cfg.n H - gaussianCDF (H / Real.sqrt (cfg.n : ℝ))) = optimalConstant cfg.n)
    (hc_ce : esseenConstant ≤ optimalConstant cfg.n)
    (hc_ray : cfg.cRay.toReal ≤ optimalConstant cfg.n)
    (hq_ge : (cfg.n : ℝ) * max 0 (A_pred - optimalConstant cfg.n) ≤ cfg.q.toReal)
    (hc_lo_K : esseenConstant + cfg.K.toReal / (cfg.n : ℝ) ≤ optimalConstant cfg.n)
    (hK_exc : cfg.K.toReal ≤ (cfg.n : ℝ) * (optimalConstant cfg.n - esseenConstant))
    (hc_cap : optimalConstant cfg.n ≤ cfg.cap.toReal)
    (hroot_mem : cfg.root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-cfg.rFb.toReal) cfg.rFb.toReal)
    (hhc_cap : Real.sqrt (cfg.n : ℝ) * fourierHighIntegral P cfg.n ≤ cfg.hcap.toReal)
    (hp_en : (P (Ioi 0) : ℝ) ∈ Icc en.pL.toReal en.pU.toReal) :
    ∃ sp ∈ verifiedSpecs, sp.n = cfg.n ∧ FiniteCountHyp sp P H := by
  have hev := evalDirectPanelEntry1011_sound
    hcfg hP hnLo hnHi htbl hscale hA hatt hc_ce hc_ray hq_ge
    hc_lo_K hK_exc hc_cap hroot_mem hsupp_fb hhc_cap hp_en
  unfold checkDirectPanelEntry1011Discharged at hen_dis
  cases hres : evalDirectPanelEntry1011 tbl cfg en with
  | none => rw [hres] at hen_dis; cases hen_dis
  | some optSurv =>
    cases optSurv with
    | none => rw [hres] at hev; exact False.elim hev
    | some surv =>
      rw [hres] at hev hen_dis
      dsimp only at hen_dis
      have hp_q : (P (Ioi 0) : ℝ) ∈ Icc (uratToRat en.pL : ℝ) (uratToRat en.pU : ℝ) := by
        rwa [uratToRat_cast, uratToRat_cast]
      have hρ_q : thirdAbsoluteMoment P ∈
          Icc ((max (uratToRat cfg.root.rl) (uratToRat surv.rlOut) : ℚ) : ℝ)
              ((min (uratToRat cfg.root.ru) (uratToRat surv.ruOut) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_min, uratToRat_cast, uratToRat_cast, uratToRat_cast, uratToRat_cast]
        exact ⟨max_le hroot_mem.1.1 hev.rho.1, le_min hroot_mem.1.2 hev.rho.2⟩
      obtain ⟨sp, hsp_filt, hp_sp, hρ_sp⟩ :=
        specsCoverRect1011Aux_sound 6 hen_dis hp_q hρ_q
      rw [List.mem_filter, Bool.and_eq_true] at hsp_filt
      obtain ⟨hsp_mem, _, hsp_match⟩ := hsp_filt
      obtain ⟨hsp_n, hhyp⟩ := checkDirectSurvivorMatchesSpec1011_sound hev hroot_mem.2.1 hsp_match hp_sp hρ_sp
      exact ⟨sp, hsp_mem, hsp_n, hhyp⟩

private theorem directEntriesCoverAux_sound {pEnd : URat} {p : ℝ} (hpE_v : pEnd.valid = true) :
    ∀ (curPu : URat) (rest : List DirectPanelEntry1011),
      curPu.valid = true →
      (rest.all fun en => en.pL.valid && en.pU.valid) = true →
      directEntriesCoverAux curPu pEnd rest = true →
      p ≤ pEnd.toReal →
      p ≤ curPu.toReal ∨ ∃ en ∈ rest, p ∈ Icc en.pL.toReal en.pU.toReal
  | curPu, [], hcur_v, _, hcov, hle => by
      simp only [directEntriesCoverAux] at hcov
      exact Or.inl (hle.trans (URat.toReal_le_of_leVal hpE_v hcur_v hcov))
  | curPu, en :: rest, hcur_v, hall_v, hcov, hle => by
      simp only [List.all_cons, Bool.and_eq_true] at hall_v
      simp only [directEntriesCoverAux, Bool.and_eq_true] at hcov
      rcases le_or_gt p curPu.toReal with hp_le | hp_gt
      · exact Or.inl hp_le
      · have heq_pL : curPu.toReal = en.pL.toReal := le_antisymm
          (URat.toReal_le_of_leVal hcur_v hall_v.1.1 hcov.1.2)
          (URat.toReal_le_of_leVal hall_v.1.1 hcur_v hcov.1.1)
        rcases directEntriesCoverAux_sound hpE_v en.pU rest hall_v.1.2 hall_v.2 hcov.2 hle with
            hp_pu | ⟨en', hen', hp_en'⟩
        · exact Or.inr ⟨en, List.Mem.head _, ⟨by linarith only [hp_gt, heq_pL], hp_pu⟩⟩
        · exact Or.inr ⟨en', List.Mem.tail _ hen', hp_en'⟩

private theorem entry_pLpU_valid_of_discharged {tbl : List (Nat × SInt × SInt)}
    {cfg : DirectBandConfig1011} {verifiedSpecs : List FiniteCountSpec}
    {en : DirectPanelEntry1011}
    (h : checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs en = true) :
    en.pL.valid = true ∧ en.pU.valid = true := by
  unfold checkDirectPanelEntry1011Discharged evalDirectPanelEntry1011 at h
  by_cases hg : (en.pL.pos && en.pU.pos && URat.ltVal en.pL en.pU && URat.ltVal en.pU ⟨1, 1⟩) = true
  · simp only [Bool.and_eq_true] at hg
    exact ⟨URat.valid_of_pos hg.1.1.1, URat.valid_of_pos hg.1.1.2⟩
  · simp only [hg, Bool.not_false, ↓reduceIte] at h; cases h

/-- **End-to-end probability-band exclusion theorem (`checkDirectPanelCover1011Discharged_sound`):**
if `checkDirectPanelCover1011Discharged tbl cfg pStart pEnd entries verifiedSpecs = true` and
every `sp ∈ verifiedSpecs` forces the exact `(P, sp.n, H)` Berry-Esseen ratio below `esseenConstant`
under `FiniteCountHyp sp P H`, then no attaining `(P, H)` with `esseenConstant ≤ optimalConstant cfg.n`
can fall in `p(P) ∈ [pStart, pEnd]` inside `cfg.root`. -/
theorem checkDirectPanelCover1011Discharged_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)}
    {cfg : DirectBandConfig1011} {pStart pEnd : URat}
    {entries : List DirectPanelEntry1011} {verifiedSpecs : List FiniteCountSpec}
    (hdis : checkDirectPanelCover1011Discharged tbl cfg pStart pEnd entries verifiedSpecs = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hnLo : nLo ≤ cfg.n) (hnHi : cfg.n ≤ nHi) {H A_pred : ℝ}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi cfg.S cfg.e = true)
    (hA : optimalConstant (cfg.n - 1) ≤ A_pred)
    (hatt : Real.sqrt (cfg.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P cfg.n H - gaussianCDF (H / Real.sqrt (cfg.n : ℝ))) = optimalConstant cfg.n)
    (hc_ce : esseenConstant ≤ optimalConstant cfg.n)
    (hc_ray : cfg.cRay.toReal ≤ optimalConstant cfg.n)
    (hq_ge : (cfg.n : ℝ) * max 0 (A_pred - optimalConstant cfg.n) ≤ cfg.q.toReal)
    (hc_lo_K : esseenConstant + cfg.K.toReal / (cfg.n : ℝ) ≤ optimalConstant cfg.n)
    (hK_exc : cfg.K.toReal ≤ (cfg.n : ℝ) * (optimalConstant cfg.n - esseenConstant))
    (hc_cap : optimalConstant cfg.n ≤ cfg.cap.toReal)
    (hroot_mem : cfg.root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-cfg.rFb.toReal) cfg.rFb.toReal)
    (hhc_cap : Real.sqrt (cfg.n : ℝ) * fourierHighIntegral P cfg.n ≤ cfg.hcap.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc pStart.toReal pEnd.toReal)
    (hjobs : ∀ sp ∈ verifiedSpecs, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant) :
    False := by
  unfold checkDirectPanelCover1011Discharged at hdis
  simp only [Bool.and_eq_true] at hdis
  rcases hdis with ⟨⟨⟨⟨hcfg, hpS_p⟩, hpE_p⟩, _⟩, hbody⟩
  cases entries with
  | nil => cases hbody
  | cons first rest =>
    dsimp only at hbody
    simp only [Bool.and_eq_true] at hbody
    rcases hbody with ⟨⟨hf_pL, haux⟩, hall_dis⟩
    have hf_dis := List.all_eq_true.mp hall_dis first (List.Mem.head _)
    have hf_v := entry_pLpU_valid_of_discharged hf_dis
    have hrest_v : (rest.all fun en => en.pL.valid && en.pU.valid) = true := by
      rw [List.all_eq_true]; intro en hen
      rw [Bool.and_eq_true]
      exact entry_pLpU_valid_of_discharged (List.all_eq_true.mp hall_dis en (List.Mem.tail _ hen))
    have hex_en : ∃ en ∈ first :: rest, (P (Ioi 0) : ℝ) ∈ Icc en.pL.toReal en.pU.toReal := by
      rcases directEntriesCoverAux_sound (URat.valid_of_pos hpE_p) first.pU rest
          hf_v.2 hrest_v haux hp_band.2 with hp_f | ⟨en', hen', hp_en'⟩
      · exact ⟨first, List.Mem.head _,
          ⟨(URat.toReal_le_of_leVal hf_v.1 (URat.valid_of_pos hpS_p) hf_pL).trans hp_band.1, hp_f⟩⟩
      · exact ⟨en', List.Mem.tail _ hen', hp_en'⟩
    obtain ⟨en, hen_mem, hp_en⟩ := hex_en
    have hen_dis := List.all_eq_true.mp hall_dis en hen_mem
    obtain ⟨sp, hsp_mem, hsp_n, hhyp⟩ :=
      checkDirectSinglePanel_acquires_spec hcfg hen_dis hP hnLo hnHi htbl hscale
        hA hatt hc_ce hc_ray hq_ge hc_lo_K hK_exc hc_cap hroot_mem hsupp_fb hhc_cap hp_en
    have hlt := hjobs sp hsp_mem hhyp
    rw [hsp_n, hatt] at hlt
    linarith only [hc_ce, hlt]

end IrreducibleDirectPanel

end FiniteAcq
end BerryEsseen


