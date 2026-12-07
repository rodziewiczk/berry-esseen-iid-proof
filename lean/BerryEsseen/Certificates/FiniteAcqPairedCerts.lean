module

public import BerryEsseen.Certificates.FiniteAcqBaseCerts
import all BerryEsseen.Certificates.DirectSupportChecker
import all BerryEsseen.Certificates.FiveCount002InitialCerts
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-!
# Real Soundness of Paired-Cancellation Fourier Evaluators and Moment Root Boxes (`FiniteAcqPairedCerts`)

Proves complete real soundness for:

1. **Outward Mills continued fraction & paired-cancellation norm enclosure**:
   `pairedCancelBoundDI_sound`.
2. **General-floor `DInterval` paired-cancellation Fourier evaluator**:
   `pairedFourierDI_sound`.
3. **Standardized-law fifth-moment lower bound & 4D moment root-box enclosure**:
   `StandardizedLaw.one_le_fifthAbsoluteMoment` and `checkMomentRootBox_sound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

/-- Real soundness predicate for an optional `SInt` HIGH cap on `√n * fourierHighIntegral P n`. -/
def HcCapSSound (P : ProbabilityMeasure ℝ) (n : ℕ) : Option SInt → Prop
  | none => True
  | some s => Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ s.toReal

/-- Real soundness predicate for an optional `URat` HIGH cap on `√n * fourierHighIntegral P n`. -/
def HcCapSound (P : ProbabilityMeasure ℝ) (n : ℕ) : Option URat → Prop
  | none => True
  | some u => Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ u.toReal

theorem hcCapSSound_of_hcCapSound {P : ProbabilityMeasure ℝ} {n : ℕ} {hcCapOpt : Option URat}
    (hpos : (match hcCapOpt with | none => true | some u => u.pos) = true)
    (hhc : HcCapSound P n hcCapOpt) :
    HcCapSSound P n (hcCapSOptOf hcCapOpt) := by
  cases hcCapOpt with
  | none => trivial
  | some u =>
    exact hhc.trans (DInterval.mem_ofURat (URat.valid_of_pos hpos)).2

theorem capSIntOpt_high_sound {P : ProbabilityMeasure ℝ} {n : ℕ} {s : SInt} {hcCapSOpt : Option SInt}
    (hs : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ s.toReal)
    (hcap : HcCapSSound P n hcCapSOpt) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ (capSIntOpt s hcCapSOpt).toReal ∧
    0 ≤ (capSIntOpt s hcCapSOpt).toReal := by
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * fourierHighIntegral P n :=
    mul_nonneg (Real.sqrt_nonneg _) (fourierHighIntegral_nonneg P n)
  cases hcCapSOpt with
  | none => exact ⟨hs, hnn.trans hs⟩
  | some c =>
    dsimp [capSIntOpt]; rw [SInt.toReal_min]
    exact ⟨le_min hs hcap, hnn.trans (le_min hs hcap)⟩

private theorem posGuard_of_nonneg_mag_ge1 (a : DInterval)
    (hneg : a.lo.neg = false) (hmag : 1 ≤ a.lo.mag) :
    a.posGuard = true := by
  rw [DInterval.posGuard_iff, ← SInt.toReal_zero, ← SInt.blt_iff_toReal_lt, SInt.blt_iff_toInt_lt]
  rcases ha_lo : a.lo with ⟨neg_a, mag_a⟩
  rw [ha_lo] at hneg hmag
  dsimp only at hneg hmag
  subst hneg
  dsimp [SInt.toInt, SInt.zero]
  omega

private theorem millsDenomFromDI_sound_aux :
    ∀ (n j : Nat) {xI : DInterval} {x : ℝ},
      0 < x → xI.posGuard = true → xI.mem x →
      NonnegDI (millsDenomFromDI j n xI) ∧
        prawitzGridScale ≤ (millsDenomFromDI j n xI).lo.mag ∧
        (millsDenomFromDI j n xI).posGuard = true ∧
        (millsDenomFromDI j n xI).mem (millsDenomFrom j n x)
  | 0, j, xI, x, _, _, _ => by
      simp only [millsDenomFromDI, millsDenomFrom]
      refine ⟨⟨rfl, rfl⟩, ?_, posGuard_ofNat_ge1 (by decide), mem_one_natG⟩
      dsimp [DInterval.ofNat]
      exact le_of_eq (Nat.one_mul _).symm
  | n + 1, j, xI, x, hx, hx_pg, hx_mem => by
      unfold millsDenomFromDI millsDenomFrom
      obtain ⟨hsub_nn, hsub_mag, _hsub_pg, hsub_mem⟩ :=
        millsDenomFromDI_sound_aux n (Nat.add j 1) hx hx_pg hx_mem
      have hsub_eq : Nat.add j 1 = j + 1 := rfl
      rw [hsub_eq] at hsub_nn hsub_mag hsub_mem ⊢
      have hx_lo_pos : 0 < xI.lo.toReal := (DInterval.posGuard_iff xI).mp hx_pg
      have hx_hi_pos : 0 < xI.hi.toReal := hx_lo_pos.trans_le (hx_mem.1.trans hx_mem.2)
      have hx_nn : NonnegDI xI := ⟨(nonnegDI_pt_of_pos hx_lo_pos).1, (nonnegDI_pt_of_pos hx_hi_pos).1⟩
      have hx_mag_pos : 1 ≤ xI.lo.mag := by
        by_contra h0
        have hm0 : xI.lo.mag = 0 := by omega
        rcases hx_eq : xI.lo with ⟨neg0, mag0⟩
        have hneg0 : neg0 = false := by have h1 := hx_nn.1; rwa [hx_eq] at h1
        have hmag0 : mag0 = 0 := by rwa [hx_eq] at hm0
        subst hneg0 hmag0
        rw [hx_eq] at hx_lo_pos
        simp [SInt.toReal, SInt.toInt] at hx_lo_pos
      set sub := millsDenomFromDI (j + 1) n xI
      have hmul_lo_eq : (DInterval.mul xI sub).lo =
          ⟨false, scaleFloor (Nat.mul xI.lo.mag sub.lo.mag)⟩ := by
        unfold DInterval.mul
        rw [hx_nn.1, hx_nn.2, hsub_nn.1, hsub_nn.2]
      have hmul_mag_pos : 1 ≤ (DInterval.mul xI sub).lo.mag := by
        rw [hmul_lo_eq]
        dsimp [scaleFloor]
        refine (Nat.le_div_iff_mul_le (by decide : 0 < prawitzGridScale)).mpr ?_
        change 1 * prawitzGridScale ≤ xI.lo.mag * sub.lo.mag
        exact Nat.mul_le_mul hx_mag_pos hsub_mag
      have hmul_pg : (DInterval.mul xI sub).posGuard = true :=
        posGuard_of_nonneg_mag_ge1 _ (by rw [hmul_lo_eq]) hmul_mag_pos
      have hdiv_nn : NonnegDI (DInterval.divPos (DInterval.ofNat j) (DInterval.mul xI sub)) :=
        nonnegDI_divPos_any ⟨rfl, rfl⟩ _
      have hdiv_mem := DInterval.mem_divPos hmul_pg (DInterval.mem_ofNat j)
        (DInterval.mem_mul hx_mem hsub_mem)
      set out := DInterval.add (DInterval.ofNat 1)
        (DInterval.divPos (DInterval.ofNat j) (DInterval.mul xI sub))
      have hout_nn : NonnegDI out := nonnegDI_add_any ⟨rfl, rfl⟩ hdiv_nn
      have hout_mag : prawitzGridScale ≤ out.lo.mag := by
        unfold out DInterval.add SInt.add
        rw [hdiv_nn.1]
        dsimp [DInterval.ofNat]
        omega
      have hout_pg : out.posGuard = true :=
        posGuard_of_nonneg_mag_ge1 _ hout_nn.1
          ((by decide : 1 ≤ prawitzGridScale).trans hout_mag)
      have hout_mem := DInterval.mem_add mem_one_natG hdiv_mem
      exact ⟨hout_nn, hout_mag, hout_pg, hout_mem⟩

private theorem millsDenomFromDI_sound {n j : Nat} {xI : DInterval} {x : ℝ}
    (hx : 0 < x) (hx_pg : xI.posGuard = true) (hx_mem : xI.mem x) :
    (millsDenomFromDI j n xI).posGuard = true ∧
      (millsDenomFromDI j n xI).mem (millsDenomFrom j n x) :=
  let h := millsDenomFromDI_sound_aux n j hx hx_pg hx_mem
  ⟨h.2.2.1, h.2.2.2⟩

private theorem mulNat_ptFA_lo_eq_hi (k : Nat) (s : SInt) :
    (DInterval.mulNat k (ptFA s)).lo = (DInterval.mulNat k (ptFA s)).hi := rfl

section IrreduciblePaired

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

/-- Soundness of `pairedCancelBoundDI`: upper-bounds `pairedCancelNorm zS.toReal cS.toReal`. -/
theorem pairedCancelBoundDI_sound {zS cS out : SInt}
    (h : pairedCancelBoundDI zS cS = some out) :
    0 ≤ cS.toReal ∧ pairedCancelNorm zS.toReal cS.toReal ≤ out.toReal := by
  unfold pairedCancelBoundDI at h
  obtain ⟨hc_nn_b, h⟩ := guard_true_none_eq_someG h
  have hc_nn : 0 ≤ cS.toReal := by
    by_contra hlt
    have hb : SInt.blt cS SInt.zero = true :=
      (SInt.blt_iff_toReal_lt cS SInt.zero).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
    rw [hb] at hc_nn_b; cases hc_nn_b
  refine ⟨hc_nn, ?_⟩
  by_cases hlin_b : (SInt.ble zS SInt.zero || SInt.ble cS SInt.zero) = true
  · simp only [hlin_b, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hzc_np : zS.toReal * cS.toReal ≤ 0 := by
      rw [Bool.or_eq_true] at hlin_b
      rcases hlin_b with hz0 | hc0
      · have hz := (SInt.ble_iff_toReal_le _ _).mp hz0
        rw [SInt.toReal_zero] at hz
        exact mul_nonpos_of_nonpos_of_nonneg hz hc_nn
      · have hc := (SInt.ble_iff_toReal_le _ _).mp hc0
        rw [SInt.toReal_zero] at hc
        have hc_eq : cS.toReal = 0 := le_antisymm hc hc_nn
        rw [hc_eq, mul_zero]
    rw [pairedCancelNorm_of_mul_nonpos hzc_np]
    have h251 : (DInterval.ofURat ⟨251, 200⟩).mem (251 / 200 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 200⟩) (by decide)
    have hz_abs : (ptFA (SInt.absVal zS)).mem |zS.toReal| := by
      rw [← SInt.toReal_absVal]; exact ptFA_mem _
    have hc_abs : (ptFA (SInt.absVal cS)).mem |cS.toReal| := by
      rw [← SInt.toReal_absVal]; exact ptFA_mem _
    have hdi := (DInterval.mem_mul h251 (DInterval.mem_add hz_abs (DInterval.mem_mulNat 3 hc_abs))).2
    push_cast at hdi
    have h1 := mul_le_mul_of_nonneg_right certFourierConstSqrtPi2_upper.le
      (by positivity : 0 ≤ |zS.toReal| + 3 * |cS.toReal|)
    exact h1.trans hdi
  · simp only [hlin_b, Bool.false_eq_true, ↓reduceIte] at h
    have hz_pos : 0 < zS.toReal := by
      by_contra hle
      have hb : SInt.ble zS SInt.zero = true :=
        (SInt.ble_iff_toReal_le _ _).mpr (by rw [SInt.toReal_zero]; exact not_lt.mp hle)
      simp [hb] at hlin_b
    have hc_pos : 0 < cS.toReal := by
      by_contra hle
      have hb : SInt.ble cS SInt.zero = true :=
        (SInt.ble_iff_toReal_le _ _).mpr (by rw [SInt.toReal_zero]; exact not_lt.mp hle)
      simp [hb] at hlin_b
    let xI := DInterval.divPos (ptFA zS) (ptFA cS)
    let threeC := (DInterval.mulNat 3 (ptFA cS)).lo
    let depth : Nat := if SInt.ble threeC zS then 11 else 12
    let idirI := if SInt.blt zS threeC then DInterval.ofURat ⟨5, 4⟩ else DInterval.ofURat ⟨251, 200⟩
    let denI := millsDenomFromDI 1 depth xI
    let mcfI := DInterval.invPos denI
    let facI := DInterval.add (DInterval.ofNat 6)
      (DInterval.divPos
        (DInterval.mulNat 2 (DInterval.mul (DInterval.sub (DInterval.ofNat 3) xI) mcfI)) xI)
    cases hsq : DInterval.sqrtChecked (DInterval.mul (ptFA zS) (ptFA cS)) with
    | none =>
      obtain ⟨_, h⟩ := guard_none_eq_some h
      obtain ⟨_, h⟩ := guard_none_eq_some h
      obtain ⟨_, h⟩ := guard_none_eq_some h
      rw [hsq] at h; cases h
    | some sqCZ =>
    cases heHalf : expNegNonnegChecked (DInterval.divNat (ptFA xI.lo) 2) with
    | none =>
      obtain ⟨_, h⟩ := guard_none_eq_some h
      obtain ⟨_, h⟩ := guard_none_eq_some h
      obtain ⟨_, h⟩ := guard_none_eq_some h
      rw [hsq, show expNegNonnegChecked (DInterval.divNat (ptFA (DInterval.divPos (ptFA zS) (ptFA cS)).lo) 2) =
        none from heHalf] at h
      cases h
    | some eHalf =>
      obtain ⟨hx_pg, h⟩ := guard_none_eq_some h
      obtain ⟨hden_pg, h⟩ := guard_none_eq_some h
      obtain ⟨hfac_nng, h⟩ := guard_none_eq_some h
      rw [hsq, show expNegNonnegChecked (DInterval.divNat (ptFA (DInterval.divPos (ptFA zS) (ptFA cS)).lo) 2) =
        some eHalf from heHalf] at h
      have hOutEq := Option.some.inj h
      have hc_pg : (ptFA cS).posGuard = true := (DInterval.posGuard_iff _).mpr hc_pos
      let x := zS.toReal / cS.toReal
      have hx_pos : 0 < x := div_pos hz_pos hc_pos
      have hxI_mem : xI.mem x := DInterval.mem_divPos hc_pg (ptFA_mem zS) (ptFA_mem cS)
      -- Exactness of `threeC = 3 * cS.toReal`:
      have h3c_mem : (DInterval.mulNat 3 (ptFA cS)).mem (3 * cS.toReal) := by
        simpa using DInterval.mem_mulNat 3 (ptFA_mem cS)
      have h3c_eq : threeC.toReal = 3 * cS.toReal := by
        have hlo_hi := mulNat_ptFA_lo_eq_hi 3 cS
        linarith only [h3c_mem.1, h3c_mem.2, congrArg SInt.toReal hlo_hi]
      have hdepth_eq : depth = (if 3 ≤ x then 11 else 12) := by
        dsimp [depth]
        by_cases h3x : 3 ≤ x
        · have hble : SInt.ble threeC zS = true := by
            rw [SInt.ble_iff_toReal_le, h3c_eq]
            exact (le_div_iff₀ hc_pos).mp h3x
          simp [h3x, hble]
        · have hble : SInt.ble threeC zS = false := by
            cases hb : SInt.ble threeC zS
            · rfl
            · exfalso; apply h3x; rw [le_div_iff₀ hc_pos]
              have := (SInt.ble_iff_toReal_le _ _).mp hb; rwa [h3c_eq] at this
          simp [h3x, hble]
      have hidir_mem : idirI.mem (if zS.toReal - 3 * cS.toReal < 0 then 5 / 4 else 251 / 200) := by
        dsimp [idirI]
        by_cases hlt : zS.toReal - 3 * cS.toReal < 0
        · have hblt : SInt.blt zS threeC = true := by
            rw [SInt.blt_iff_toReal_lt, h3c_eq]; linarith
          simp only [hlt, hblt, ↓reduceIte]
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨5, 4⟩) (by decide)
        · have hblt : SInt.blt zS threeC = false := by
            cases hb : SInt.blt zS threeC
            · rfl
            · exfalso; apply hlt
              have := (SInt.blt_iff_toReal_lt _ _).mp hb; linarith [h3c_eq]
          simp only [hlt, hblt, Bool.false_eq_true, ↓reduceIte]
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 200⟩) (by decide)
      obtain ⟨_, hden_mem⟩ := millsDenomFromDI_sound hx_pos hx_pg hxI_mem
      have hmcf_mem : mcfI.mem (millsContinuedFraction (if 3 ≤ x then 11 else 12) x) := by
        unfold millsContinuedFraction millsDenom
        rw [← hdepth_eq, ← one_div]
        exact DInterval.mem_invPos hden_pg hden_mem
      have hfac_mem : facI.mem
          (6 + 2 * (3 - x) / x * millsContinuedFraction (if 3 ≤ x then 11 else 12) x) := by
        have hm0 := DInterval.mem_add (DInterval.mem_ofNat 6)
          (DInterval.mem_divPos hx_pg
            (DInterval.mem_mulNat 2
              (DInterval.mem_mul (DInterval.mem_sub mem_three_natG hxI_mem) hmcf_mem))
            hxI_mem)
        push_cast at hm0
        convert hm0 using 1
        ring
      have hsq_mem := DInterval.mem_sqrtChecked hsq (DInterval.mem_mul (ptFA_mem zS) (ptFA_mem cS))
      have heHalf_mem := mem_expNegNonnegChecked heHalf
        (by simpa using DInterval.mem_divNat (ptFA_mem xI.lo) (by decide : 1 ≤ 2))
      have hexp_le : Real.exp (-(x / 2)) ≤ eHalf.hi.toReal :=
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hxI_mem.1 (by norm_num)))).trans
          heHalf_mem.2
      have hv_bound := pairedCancelNorm_le_outward_V hz_pos hc_pos hsq_mem.2 hexp_le
      dsimp only at hv_bound
      have hlead_mem := DInterval.mem_mul hidir_mem
        (DInterval.mem_sub (ptFA_mem zS) (by simpa using DInterval.mem_mulNat 3 (ptFA_mem cS)))
      have hsq_hull : (⟨SInt.zero, sqCZ.hi⟩ : DInterval).mem sqCZ.hi.toReal :=
        ⟨by rw [SInt.toReal_zero]; exact (Real.sqrt_nonneg _).trans hsq_mem.2, le_rfl⟩
      have he_hull : (⟨SInt.zero, eHalf.hi⟩ : DInterval).mem eHalf.hi.toReal :=
        ⟨by rw [SInt.toReal_zero]; exact (Real.exp_pos _).le.trans hexp_le, le_rfl⟩
      have htail_mem := DInterval.mem_mul hsq_hull (DInterval.mem_mul he_hull hfac_mem)
      have htot_hi := (DInterval.mem_add hlead_mem htail_mem).2
      have hid_mul : sqCZ.hi.toReal * (eHalf.hi.toReal *
          (6 + 2 * (3 - x) / x * millsContinuedFraction (if 3 ≤ x then 11 else 12) x)) =
          sqCZ.hi.toReal * eHalf.hi.toReal *
          (6 + 2 * (3 - x) / x * millsContinuedFraction (if 3 ≤ x then 11 else 12) x) := by ring
      rw [hid_mul] at htot_hi
      exact hv_bound.trans (htot_hi.trans_eq (congrArg SInt.toReal hOutEq))

set_option maxHeartbeats 800000 in
/-- Soundness of `pairedFourierDI`: certifies `|fourierRemainderE P n H| ≤ kfHi + sfHi * |H|`
for all `n ≥ N` on any `StandardizedLaw P` with a strict central support gap `(-A_gap, B_gap)`. -/
theorem pairedFourierDIWithHCap_sound {N : Nat} {RmaxI : DInterval}
    {McS etacS glS guS alphaS dPairS kfHi sfHi : SInt} {hcCapSOpt : Option SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : N ≤ n) (H : ℝ)
    {R A_gap B_gap : ℝ}
    (hR_mem : RmaxI.mem R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hA_gap : 0 < A_gap) (hB_gap : 0 < B_gap)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A_gap ∨ B_gap ≤ x)
    (hM4 : fourthMoment P ≤ McS.toReal)
    (hE5 : fifthAbsoluteMoment P ≤ etacS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hα_le : alphaS.toReal ≤ 2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)))
    (hd_le : dPairS.toReal ≤ A_gap + B_gap)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (h : pairedFourierDIWithHCap N RmaxI McS etacS glS guS alphaS dPairS hcCapSOpt = some (kfHi, sfHi)) :
    0 ≤ kfHi.toReal ∧ 0 ≤ sfHi.toReal ∧
      |fourierRemainderE P n H| ≤ kfHi.toReal + sfHi.toReal * |H| := by
  let oneI := DInterval.ofNat 1
  let twoI := DInterval.ofNat 2
  let gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
  let gRawS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
  cases hsqMc : DInterval.sqrtChecked (DInterval.sub (ptFA McS) oneI) with
  | none =>
    unfold pairedFourierDIWithHCap at h
    obtain ⟨_, h⟩ := guard_none_eq_some h
    have h := letFun_eq_elim (letFun_eq_elim h)
    rw [show DInterval.sqrtChecked (DInterval.sub (ptFA McS) (DInterval.ofNat 1)) = none from hsqMc] at h
    cases h
  | some sqMcM1 =>
    let gS := SInt.min gRawS sqMcM1.hi
    let g2I := DInterval.sq (ptFA gS)
    let gammaL2I := DInterval.sq (ptFA gammaLS)
    let rgDiffI := DInterval.sub RmaxI (ptFA gS)
    let aStarI := DInterval.divNat (DInterval.sub twoI (ptFA gammaL2I.lo)) 24
    let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptFA McS))
    let tqI := DInterval.divPos tenSub2M (DInterval.mulNat 2 rgDiffI)
    let tStarI : DInterval := ⟨SInt.min gS tqI.lo, SInt.min gS tqI.hi⟩
    let zLinHi := (DInterval.add (ptFA etacS) (DInterval.mulNat 10 (ptFA gS))).hi
    let zQuadHi := (DInterval.sub
      (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptFA McS) oneI))
        (DInterval.mul tenSub2M tStarI))
      (DInterval.mul rgDiffI (DInterval.sq tStarI))).hi
    let ZS := (DInterval.divNat (ptFA (SInt.maxZero (SInt.min zLinHi zQuadHi))) 120).hi
    let m1mG2Hi := SInt.maxZero (DInterval.sub (DInterval.sub (ptFA McS) oneI) (ptFA gammaL2I.lo)).hi
    let zLCand := (DInterval.divNat
      (DInterval.sub
        (DInterval.sub (DInterval.mulNat 8 (ptFA gammaLS)) (DInterval.pow (ptFA gammaLS) 3))
        (DInterval.mul (DInterval.add RmaxI (DInterval.mulNat 2 (ptFA gammaLS))) (ptFA m1mG2Hi)))
      120).lo
    let zLS := SInt.max (SInt.negate ZS) zLCand
    let zUS := ZS
    let cLS := SInt.maxZero
      (DInterval.divNat (DInterval.mul (DInterval.sub (DInterval.ofNat 3) (ptFA McS)) (ptFA gammaLS)) 144).lo
    let cUS := (DInterval.divNat
      (DInterval.mul (DInterval.sub twoI (ptFA gammaL2I.lo)) (ptFA gS)) 144).hi
    let ratN := DInterval.ofURat ⟨N, Nat.sub N 1⟩
    let mEI := DInterval.divPos twoI (ptFA alphaS)
    have hstep1 : ∀ (h0 : pairedFourierDIWithHCap N RmaxI McS etacS glS guS alphaS dPairS hcCapSOpt = some (kfHi, sfHi)),
        ∃ (_ : (Nat.ble 5 N && RmaxI.posGuard && SInt.blt SInt.zero alphaS && SInt.blt SInt.zero dPairS &&
          SInt.ble oneI.lo McS && SInt.blt McS (DInterval.ofNat 3).lo &&
          SInt.ble SInt.zero etacS && SInt.ble glS guS) = true)
          (_ : (SInt.blt g2I.hi twoI.lo && SInt.blt (DInterval.mulNat 2 (ptFA gS)).hi RmaxI.lo &&
            SInt.ble (DInterval.add oneI gammaL2I).lo McS && rgDiffI.posGuard) = true)
          (_ : (SInt.ble zLS zUS && SInt.ble cLS cUS) = true)
          (j00 j01 j10 j11 : SInt) (sqRatN sqrtNI : DInterval) (hcHi : SInt),
          pairedCancelBoundDI zLS cLS = some j00 ∧
          pairedCancelBoundDI zLS cUS = some j01 ∧
          pairedCancelBoundDI zUS cLS = some j10 ∧
          pairedCancelBoundDI zUS cUS = some j11 ∧
          DInterval.sqrtChecked ratN = some sqRatN ∧
          DInterval.sqrtCheckedPos (DInterval.ofNat N) = some sqrtNI ∧
          (let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
           let b0I := DInterval.divNat
             (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptFA McS))
               (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
           let denL2A := DInterval.mulNat 2 (DInterval.sq (ptFA a0I.lo))
           let denL2B := DInterval.mulNat 2 (DInterval.pow (ptFA b0I.lo) 3)
           (a0I.posGuard && b0I.posGuard && denL2A.posGuard && denL2B.posGuard) = true) ∧
          highBestDI true N (ptFA McS) (ptFA alphaS) (ptFA dPairS) (ptFA mEI.hi) windowPoolURats = some hcHi ∧
          (let juS := SInt.max (SInt.max j00 j01) (SInt.max j10 j11)
           let fNI := DInterval.mul ratN (ptFA sqRatN.hi)
           let iUI := DInterval.ofURat ⟨251, 200⟩
           let l0Hi := (DInterval.add
             (DInterval.add (DInterval.mul fNI (ptFA juS))
               (DInterval.mul (DInterval.divNat (DInterval.mul fNI iUI) (Nat.sub N 1))
                 (DInterval.add
                   (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul aStarI (DInterval.pow (ptFA gS) 3))) 48)
                   (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul (ptFA ZS) g2I)) 24))))
             (DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptFA gS) 3))).hi
           let m6_1 := (DInterval.mul RmaxI (ptFA etacS)).hi
           let m6_2 := (DInterval.add
             (DInterval.add oneI (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.sq g2I)))
             (DInterval.mul
               (DInterval.add
                 (DInterval.add (DInterval.sq RmaxI) (DInterval.mulNat 2 (DInterval.mul RmaxI (ptFA gS))))
                 (DInterval.add (DInterval.mulNat 3 g2I) twoI))
               (ptFA m1mG2Hi))).hi
           let m6S := SInt.maxZero (SInt.min m6_1 m6_2)
           let e6I := DInterval.add
             (DInterval.add (DInterval.divNat (ptFA m6S) 720) (DInterval.divNat g2I 72))
             (DInterval.divNat (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat g2I 144)) 3) 5)
           let b6I := DInterval.add aStarI (DInterval.add (DInterval.divNat (ptFA ZS) 2) (DInterval.divNat e6I 4))
           let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
           let b0I := DInterval.divNat
             (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptFA McS))
               (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
           let l2Hi := (DInterval.add
             (DInterval.divPos e6I (DInterval.mulNat 2 (DInterval.sq (ptFA a0I.lo))))
             (DInterval.divPos (DInterval.sq b6I) (DInterval.mulNat 2 (DInterval.pow (ptFA b0I.lo) 3)))).hi
           let lhHi := (DInterval.add
             (DInterval.mul (DInterval.mul fNI iUI)
               (DInterval.add aStarI
                 (DInterval.divNat (DInterval.mulNat 5 (DInterval.mul (ptFA ZS) (ptFA gS)))
                   (Nat.mul 2 (Nat.sub N 1)))))
             (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
           (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
             (DInterval.add (ptFA (SInt.add l0Hi (capSIntOpt hcHi hcCapSOpt)))
               (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi = kfHi ∧
           (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptFA lhHi)).hi = sfHi) := by
      intro h0
      cases hj00 : pairedCancelBoundDI zLS cLS <;>
      cases hj01 : pairedCancelBoundDI zLS cUS <;>
      cases hj10 : pairedCancelBoundDI zUS cLS <;>
      cases hj11 : pairedCancelBoundDI zUS cUS
      all_goals (
        try (
          unfold pairedFourierDIWithHCap at h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          have h0 := letFun_eq_elim (letFun_eq_elim h0)
          rw [show DInterval.sqrtChecked (DInterval.sub (ptFA McS) (DInterval.ofNat 1)) = some sqMcM1 from hsqMc] at h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          rw [show pairedCancelBoundDI zLS cLS = _ from hj00,
              show pairedCancelBoundDI zLS cUS = _ from hj01,
              show pairedCancelBoundDI zUS cLS = _ from hj10,
              show pairedCancelBoundDI zUS cUS = _ from hj11] at h0
          cases h0))
      -- Surviving `(some j00, some j01, some j10, some j11)` case:
      rename_i j00 j01 j10 j11
      cases hsqRatN : DInterval.sqrtChecked ratN <;>
      cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N)
      all_goals (
        try (
          unfold pairedFourierDIWithHCap at h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          have h0 := letFun_eq_elim (letFun_eq_elim h0)
          rw [show DInterval.sqrtChecked (DInterval.sub (ptFA McS) (DInterval.ofNat 1)) = some sqMcM1 from hsqMc] at h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          obtain ⟨_, h0⟩ := guard_none_eq_some h0
          rw [show pairedCancelBoundDI zLS cLS = _ from hj00,
              show pairedCancelBoundDI zLS cUS = _ from hj01,
              show pairedCancelBoundDI zUS cLS = _ from hj10,
              show pairedCancelBoundDI zUS cUS = _ from hj11] at h0
          have h0 := letFun_eq_elim (letFun_eq_elim h0)
          rw [show DInterval.sqrtChecked ratN = _ from hsqRatN,
              show DInterval.sqrtCheckedPos (DInterval.ofNat N) = _ from hsqN] at h0
          cases h0))
      rename_i sqRatN sqrtNI
      cases hhc : highBestDI true N (ptFA McS) (ptFA alphaS) (ptFA dPairS) (ptFA mEI.hi) windowPoolURats with
      | none =>
        unfold pairedFourierDIWithHCap at h0
        obtain ⟨_, h0⟩ := guard_none_eq_some h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show DInterval.sqrtChecked (DInterval.sub (ptFA McS) (DInterval.ofNat 1)) = some sqMcM1 from hsqMc] at h0
        obtain ⟨_, h0⟩ := guard_none_eq_some h0
        obtain ⟨_, h0⟩ := guard_none_eq_some h0
        rw [show pairedCancelBoundDI zLS cLS = _ from hj00,
            show pairedCancelBoundDI zLS cUS = _ from hj01,
            show pairedCancelBoundDI zUS cLS = _ from hj10,
            show pairedCancelBoundDI zUS cUS = _ from hj11] at h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show DInterval.sqrtChecked ratN = _ from hsqRatN,
            show DInterval.sqrtCheckedPos (DInterval.ofNat N) = _ from hsqN] at h0
        obtain ⟨_, h0⟩ := guard_none_eq_some h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show highBestDI true N (ptFA McS) (ptFA alphaS) (ptFA dPairS) (ptFA mEI.hi) windowPoolURats = none from hhc] at h0
        cases h0
      | some hcHi =>
        unfold pairedFourierDIWithHCap at h0
        obtain ⟨hg0, h0⟩ := guard_none_eq_some h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show DInterval.sqrtChecked (DInterval.sub (ptFA McS) (DInterval.ofNat 1)) = some sqMcM1 from hsqMc] at h0
        obtain ⟨hg1, h0⟩ := guard_none_eq_some h0
        obtain ⟨hzc_ord, h0⟩ := guard_none_eq_some h0
        rw [show pairedCancelBoundDI zLS cLS = _ from hj00,
            show pairedCancelBoundDI zLS cUS = _ from hj01,
            show pairedCancelBoundDI zUS cLS = _ from hj10,
            show pairedCancelBoundDI zUS cUS = _ from hj11] at h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show DInterval.sqrtChecked ratN = _ from hsqRatN,
            show DInterval.sqrtCheckedPos (DInterval.ofNat N) = _ from hsqN] at h0
        obtain ⟨hab_pg, h0⟩ := guard_none_eq_some h0
        have h0 := letFun_eq_elim (letFun_eq_elim h0)
        rw [show highBestDI true N (ptFA McS) (ptFA alphaS) (ptFA dPairS) (ptFA mEI.hi) windowPoolURats = some hcHi from hhc] at h0
        have hPair := Option.some.inj h0
        exact ⟨hg0, hg1, hzc_ord, j00, j01, j10, j11, sqRatN, sqrtNI, hcHi,
          rfl, rfl, rfl, rfl, rfl, rfl, hab_pg, rfl, Prod.mk.inj hPair⟩
    obtain ⟨hg0, hg1, hzc_ord, j00, j01, j10, j11, sqRatN, sqrtNI, hcHi,
      hj00, hj01, hj10, hj11, hsqRatN, hsqN, hab_pg, hhc, hkf_eq, hsf_eq⟩ := hstep1 h
    clear hstep1 h
    simp only [Bool.and_eq_true] at hg0 hg1 hab_pg
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨hN5_b, hR_pg⟩, ha_pos_b⟩, hd_pos_b⟩, hMc1_b⟩, hMc3_b⟩, hetac_nn_b⟩, _⟩
    rcases hg1 with ⟨⟨⟨hg2_b, hR2g_b⟩, h1gam_b⟩, hrg_pg⟩
    rcases hab_pg with ⟨⟨⟨ha0_pg, hb0_pg⟩, hdenA_pg⟩, hdenB_pg⟩
    rw [Bool.and_eq_true] at hzc_ord
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
    have hN2 : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hR_pos : 0 < R := ((DInterval.posGuard_iff RmaxI).mp hR_pg).trans_le hR_mem.1
    have hα_pos : 0 < alphaS.toReal := sint_blt_zero ha_pos_b
    have hd_pos : 0 < dPairS.toReal := sint_blt_zero hd_pos_b
    have hMc3 : McS.toReal < 3 := ((SInt.blt_iff_toReal_lt _ _).mp hMc3_b).trans_le mem_three_natG.1
    have h4 := integrable_fourth_of_ae_abs_le hsupp
    have hsqMc_mem := DInterval.mem_sqrtChecked hsqMc
      (DInterval.mem_sub (ptFA_mem McS) mem_one_natG)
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
      (DInterval.mem_sq (ptFA_mem gS)).2.trans_lt
        (((SInt.blt_iff_toReal_lt _ _).mp hg2_b).trans_le mem_two_natG.1)
    have hR2g : 2 * gS.toReal < R := by
      have hm2 := (DInterval.mem_mulNat 2 (ptFA_mem gS)).2
      push_cast at hm2
      exact (hm2.trans_lt ((SInt.blt_iff_toReal_lt _ _).mp hR2g_b)).trans_le hR_mem.1
    have hg_le_37 : gS.toReal ≤ 37 / 20 := by
      nlinarith [hg2_lt2, hg_nn]
    -- Enclose `aStar, Z, z_l, z_u, c_l, c_u, M₆`:
    have hgam2_mem : gammaL2I.mem (gammaLS.toReal ^ 2) := DInterval.mem_sq (ptFA_mem gammaLS)
    have haStar_ge : pairedRectAStar gammaLS.toReal ≤ aStarI.hi.toReal := by
      unfold pairedRectAStar
      have hm := (DInterval.mem_divNat
        (DInterval.mem_sub mem_two_natG (ptFA_mem gammaL2I.lo)) (by decide : 1 ≤ 24)).2
      push_cast at hm
      linarith only [hm, hgam2_mem.1]
    have hrg_mem : rgDiffI.mem (R - gS.toReal) := DInterval.mem_sub hR_mem (ptFA_mem gS)
    have h2rg_pg := posGuard_mulNat_di (by decide : 1 ≤ 2) hrg_pg
    have h10m2M := DInterval.mem_sub mem_ten_natG (DInterval.mem_mulNat 2 (ptFA_mem McS))
    push_cast at h10m2M
    have htStar_mem := mem_minDI_G (ptFA_mem gS)
      (DInterval.mem_divPos h2rg_pg h10m2M (by simpa using DInterval.mem_mulNat 2 hrg_mem))
    have hZ_rect_le : pairedRectZ R McS.toReal etacS.toReal gS.toReal ≤ ZS.toReal := by
      unfold pairedRectZ
      have hm_lin := (DInterval.mem_add (ptFA_mem etacS)
        (by simpa using DInterval.mem_mulNat 10 (ptFA_mem gS))).2
      have hm_quad := (DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_mul hR_mem (DInterval.mem_sub (ptFA_mem McS) mem_one_natG))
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
        (ptFA_mem (SInt.maxZero (SInt.min zLinHi zQuadHi))) (by decide : 1 ≤ 120)).2
      push_cast at hdiv
      exact (div_le_div_of_nonneg_right hmin_le (by norm_num)).trans hdiv
    have hm1mG2_ge : McS.toReal - 1 - gammaLS.toReal ^ 2 ≤ m1mG2Hi.toReal := by
      rw [show m1mG2Hi.toReal = max 0 _ from SInt.toReal_maxZero _]
      refine le_trans ?_ (le_max_right (0 : ℝ) _)
      have hm := (DInterval.mem_sub (DInterval.mem_sub (ptFA_mem McS) mem_one_natG)
        (ptFA_mem gammaL2I.lo)).2
      linarith only [hm, hgam2_mem.1]
    have hzL_le : zLS.toReal ≤ pairedRectZL R McS.toReal etacS.toReal gammaLS.toReal gS.toReal := by
      unfold pairedRectZL; dsimp [zLS]; rw [SInt.toReal_max, SInt.toReal_negate]
      refine max_le_max (neg_le_neg hZ_rect_le) ?_
      have hdi := (DInterval.mem_divNat
        (DInterval.mem_sub
          (DInterval.mem_sub (DInterval.mem_mulNat 8 (ptFA_mem gammaLS))
            (DInterval.mem_pow (ptFA_mem gammaLS) 3))
          (DInterval.mem_mul
            (DInterval.mem_add hR_mem (DInterval.mem_mulNat 2 (ptFA_mem gammaLS)))
            (ptFA_mem m1mG2Hi)))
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
        (DInterval.mem_mul (DInterval.mem_sub mem_three_natG (ptFA_mem McS)) (ptFA_mem gammaLS))
        (by decide : 1 ≤ 144)).1
      push_cast at hdi; exact hdi
    have hcU_ge : pairedRectCU gammaLS.toReal gS.toReal ≤ cUS.toReal := by
      unfold pairedRectCU
      have hdi := (DInterval.mem_divNat
        (DInterval.mem_mul (DInterval.mem_sub mem_two_natG (ptFA_mem gammaL2I.lo)) (ptFA_mem gS))
        (by decide : 1 ≤ 144)).2
      push_cast at hdi
      have hmul_c : (2 - gammaLS.toReal ^ 2) * gS.toReal ≤ (2 - gammaL2I.lo.toReal) * gS.toReal :=
        mul_le_mul_of_nonneg_right (by linarith [hgam2_mem.1]) hg_nn
      exact (div_le_div_of_nonneg_right hmul_c (by norm_num)).trans hdi
    -- Bound `pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ juS.toReal`:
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
    -- Bound `M₆ ≤ m6S.toReal`:
    set m6_1 := (DInterval.mul RmaxI (ptFA etacS)).hi
    set m6_2 := (DInterval.add
      (DInterval.add (DInterval.ofNat 1) (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.sq g2I)))
      (DInterval.mul
        (DInterval.add
          (DInterval.add (DInterval.sq RmaxI) (DInterval.mulNat 2 (DInterval.mul RmaxI (ptFA gS))))
          (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
        (ptFA m1mG2Hi))).hi
    set m6S := SInt.maxZero (SInt.min m6_1 m6_2)
    have hg2_mem : g2I.mem (gS.toReal ^ 2) := DInterval.mem_sq (ptFA_mem gS)
    have hm6_rect_le : pairedRectM6 R McS.toReal etacS.toReal gammaLS.toReal gS.toReal ≤ m6S.toReal := by
      unfold pairedRectM6
      rw [show m6S.toReal = max 0 (SInt.min m6_1 m6_2).toReal from SInt.toReal_maxZero _,
        show (SInt.min m6_1 m6_2).toReal = min m6_1.toReal m6_2.toReal from SInt.toReal_min _ _]
      refine (min_le_min ?_ ?_).trans (le_max_right (0 : ℝ) _)
      · exact (DInterval.mem_mul hR_mem (ptFA_mem etacS)).2
      · have hm_q := (DInterval.mem_add
          (DInterval.mem_add mem_one_natG (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem)
            (DInterval.mem_sq hg2_mem)))
          (DInterval.mem_mul
            (DInterval.mem_add
              (DInterval.mem_add (DInterval.mem_sq hR_mem)
                (DInterval.mem_mulNat 2 (DInterval.mem_mul hR_mem (ptFA_mem gS))))
              (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem) mem_two_natG))
            (ptFA_mem m1mG2Hi))).2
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
    -- `F_N`, `a₀`, `b₀`, `√N`:
    have hratN_mem : ratN.mem ((N : ℝ) / ((N : ℝ) - 1)) := by
      have hm := DInterval.mem_ofURat (q := ⟨N, Nat.sub N 1⟩)
        (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega))
      unfold URat.toReal at hm
      simp only [Nat.sub_eq] at hm
      push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hm
      exact hm
    have hsqRatN_mem := DInterval.mem_sqrtChecked hsqRatN hratN_mem
    set fNI := DInterval.mul ratN (ptFA sqRatN.hi)
    have hfN_ge : ((N : ℝ) / ((N : ℝ) - 1)) ^ ((3 : ℝ) / 2) ≤ fNI.hi.toReal := by
      have hN_sub : 0 < (N : ℝ) - 1 := by linarith
      rw [rpow_three_halves_eq_mul_sqrt_low (div_nonneg hNR_pos.le hN_sub.le)]
      exact (mul_le_mul_of_nonneg_left hsqRatN_mem.2 (div_nonneg hNR_pos.le hN_sub.le)).trans
        (DInterval.mem_mul hratN_mem (ptFA_mem sqRatN.hi)).2
    obtain ⟨hsqN_mem, hsqN_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
    have hsqN_lo_pos : 0 < sqrtNI.lo.toReal := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
    set a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
    set b0I := DInterval.divNat
      (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptFA McS))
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
        (DInterval.mem_mul (DInterval.mem_sub (DInterval.mem_ofNat 45) (ptFA_mem McS)) hrat_mem)
        (by decide : 1 ≤ 96)).1
      push_cast at hm0; exact hm0
    -- HIGH window witness (`requireRefined = true` guarantees refined HIGH + `hg4_opt`):
    have ha_pg : (ptFA alphaS).posGuard = true := (DInterval.posGuard_iff _).mpr hα_pos
    have hmE_mem : mEI.mem (2 / alphaS.toReal) :=
      DInterval.mem_divPos ha_pg mem_two_natG (ptFA_mem alphaS)
    obtain ⟨w, _, vOut, _, hv_le_hc, _, _, _, _, _, hr0, hr_le14,
      hg1_hi, hg3_hi, hg5_hi, hg6_hi, hg1_opt, href_or⟩ :=
      highBestDI_sound (ptFA_mem McS) (ptFA_mem alphaS) (ptFA_mem dPairS) (ptFA_mem mEI.hi) hhc
    have href : (1 / 4 : ℝ) ≤ (N : ℝ) * highHalfPeriodKappa alphaS.toReal dPairS.toReal * highCutoffB ^ 2 ∧
        0 ≤ vOut.toReal ∧
        highRefinedSum McS.toReal alphaS.toReal dPairS.toReal w.toReal mEI.hi.toReal (N : ℝ) ≤ vOut.toReal := by
      rcases href_or with h1 | ⟨hf, _⟩
      · exact h1
      · cases hf
    -- Apply `abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333_of_ae_abs_le`:
    have h0_atom : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
      no_zero_atom_of_central_gap hA_gap hB_gap hgap
    obtain ⟨hmass_opp, _, hcond_opp⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0_atom
    have hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0},
        dPairS.toReal ≤ |p.1 - p.2| :=
      (ae_dist_ge_of_central_gap_strict_oppSign hA_gap.le hB_gap.le hgap).mono
        fun _ hp => hd_le.trans hp
    have hmE_le : pairCondSqDist P {p : ℝ × ℝ | p.1 * p.2 < 0} ≤ mEI.hi.toReal := by
      rw [hcond_opp]
      exact (hP.oppSign_pairCondSqDist_le_two_div hα_pos hα_le).trans hmE_mem.2
    have hz_hi : |fourierCoeffZ P| ≤ ZS.toReal := hz_act.trans hZ_rect_le
    set iUI := DInterval.ofURat ⟨251, 200⟩
    have hiU_mem : iUI.mem (251 / 200 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 200⟩) (by decide)
    let A_val : ℝ := (2 - gammaL2I.lo.toReal) / 24
    have haS_mem' : aStarI.mem A_val := by
      simpa [A_val] using DInterval.mem_divNat
        (DInterval.mem_sub mem_two_natG (ptFA_mem gammaL2I.lo)) (by decide : 1 ≤ 24)
    have ha_act_val : |fourierCoeffA P| ≤ A_val := by
      refine ha_act.trans ?_
      unfold pairedRectAStar; dsimp [A_val]
      linarith only [hgam2_mem.1]
    let F_val : ℝ := (N : ℝ) / ((N : ℝ) - 1) * sqRatN.hi.toReal
    have hfNI_mem : fNI.mem F_val := DInterval.mem_mul hratN_mem (ptFA_mem sqRatN.hi)
    have hf_val_ge : ((N : ℝ) / ((N : ℝ) - 1)) ^ ((3 : ℝ) / 2) ≤ F_val := by
      have hN_sub : 0 < (N : ℝ) - 1 := by linarith
      rw [rpow_three_halves_eq_mul_sqrt_low (div_nonneg hNR_pos.le hN_sub.le)]
      exact mul_le_mul_of_nonneg_left hsqRatN_mem.2 (div_nonneg hNR_pos.le hN_sub.le)
    have h6_int := integrable_sixth_of_ae_abs_le hsupp
    have hlow := hP.fourierLowIntegral_le_uniform_paired h6_int
      hN2 hNn_real H ha_act_val hz_hi hM4 hm6_bound hg_ge hg_le_37
      hf_val_ge hJ_u certFourierConstSqrtPi2_upper.le ha0_pos ha0_le hb0_pos hb0_le
    have hhi_ref : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ hcHi.toReal :=
      (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth h6_int)
        hM4 measurableSet_strict_oppSign hα_pos (hα_le.trans_eq hmass_opp.symm)
        hd_pos hd_ae hr0 hr_le14 hmE_le hNn_real hg1_hi hg3_hi hg5_hi hg6_hi
        hg1_opt href.1).trans (href.2.2.trans hv_le_hc)
    obtain ⟨hhcEff_bound, hhcEff_nn⟩ := capSIntOpt_high_sound hhi_ref hhc_cap
    have hl0_di := (DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul hfNI_mem (ptFA_mem juS))
        (DInterval.mem_mul
          (DInterval.mem_divNat (d := N - 1) (DInterval.mem_mul hfNI_mem hiU_mem) (by omega))
          (DInterval.mem_add
            (DInterval.mem_divNat
              (DInterval.mem_mulNat 35 (DInterval.mem_mul haS_mem' (DInterval.mem_pow (ptFA_mem gS) 3)))
              (by decide : 1 ≤ 48))
            (DInterval.mem_divNat
              (DInterval.mem_mulNat 35 (DInterval.mem_mul (ptFA_mem ZS) hg2_mem))
              (by decide : 1 ≤ 24)))))
      (DInterval.mem_mul
        (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 17280⟩) (by decide))
        (DInterval.mem_pow (ptFA_mem gS) 3))).2
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hl0_di
    set l0Hi := (DInterval.add
      (DInterval.add (DInterval.mul fNI (ptFA juS))
        (DInterval.mul (DInterval.divNat (DInterval.mul fNI iUI) (Nat.sub N 1))
          (DInterval.add
            (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul aStarI (DInterval.pow (ptFA gS) 3))) 48)
            (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul (ptFA ZS) g2I)) 24))))
      (DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptFA gS) 3))).hi
    have hl0_bound : pairedLowL0 F_val juS.toReal (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤
        l0Hi.toReal := by
      refine le_trans ?_ hl0_di
      unfold pairedLowL0
      exact le_of_eq (by ring)
    set e6I := DInterval.add
      (DInterval.add (DInterval.divNat (ptFA m6S) 720) (DInterval.divNat g2I 72))
      (DInterval.divNat (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩)
        (DInterval.divNat g2I 144)) 3) 5)
    have he6_mem : e6I.mem (pairedLowE m6S.toReal gS.toReal) := by
      unfold pairedLowE
      have hmE := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_divNat (ptFA_mem m6S) (by decide : 1 ≤ 720))
          (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 72)))
        (DInterval.mem_divNat
          (DInterval.mem_pow (DInterval.mem_add mem_half_uratG
            (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 144))) 3)
          (by decide : 1 ≤ 5))
      push_cast at hmE; exact hmE
    set b6I := DInterval.add aStarI (DInterval.add (DInterval.divNat (ptFA ZS) 2) (DInterval.divNat e6I 4))
    have hb6_mem : b6I.mem (pairedLowB A_val ZS.toReal m6S.toReal gS.toReal) := by
      unfold pairedLowB
      have hmB := DInterval.mem_add haS_mem'
        (DInterval.mem_add (DInterval.mem_divNat (ptFA_mem ZS) (by decide : 1 ≤ 2))
          (DInterval.mem_divNat he6_mem (by decide : 1 ≤ 4)))
      push_cast at hmB; rwa [← add_assoc] at hmB
    set l2Hi := (DInterval.add
      (DInterval.divPos e6I (DInterval.mulNat 2 (DInterval.sq (ptFA a0I.lo))))
      (DInterval.divPos (DInterval.sq b6I) (DInterval.mulNat 2 (DInterval.pow (ptFA b0I.lo) 3)))).hi
    have hl2_di := (DInterval.mem_add
      (DInterval.mem_divPos hdenA_pg he6_mem (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptFA_mem a0I.lo))))
      (DInterval.mem_divPos hdenB_pg (DInterval.mem_sq hb6_mem)
        (DInterval.mem_mulNat 2 (DInterval.mem_pow (ptFA_mem b0I.lo) 3)))).2
    push_cast at hl2_di
    have hl2_bound : pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal ≤
        l2Hi.toReal := hl2_di
    have h212_mem : (DInterval.ofURat ⟨212, 333⟩).mem (212 / 333 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨212, 333⟩) (by decide)
    have hsqN_lo_pg : (ptFA sqrtNI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hsqN_lo_pos
    have hkf_di := (DInterval.mem_mul h212_mem
      (DInterval.mem_add (ptFA_mem (SInt.add l0Hi (capSIntOpt hcHi hcCapSOpt)))
        (DInterval.mem_divPos hsqN_lo_pg (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
    rw [SInt.toReal_add] at hkf_di
    have hlh_di := (DInterval.mem_add
      (DInterval.mem_mul (DInterval.mem_mul hfNI_mem hiU_mem)
        (DInterval.mem_add haS_mem'
          (DInterval.mem_divNat (d := 2 * (N - 1))
            (DInterval.mem_mulNat 5 (DInterval.mem_mul (ptFA_mem ZS) (ptFA_mem gS)))
            (by omega))))
      (DInterval.mem_mul
        (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 4800⟩) (by decide))
        hg2_mem)).2
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hlh_di
    set lhHi := (DInterval.add
      (DInterval.mul (DInterval.mul fNI iUI)
        (DInterval.add aStarI
          (DInterval.divNat (DInterval.mulNat 5 (DInterval.mul (ptFA ZS) (ptFA gS)))
            (Nat.mul 2 (Nat.sub N 1)))))
      (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
    have hlh_bound : pairedLowLH F_val (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤ lhHi.toReal := by
      refine le_trans ?_ hlh_di
      unfold pairedLowLH
      exact le_of_eq (by ring)
    have hsf_di := (DInterval.mem_mul h212_mem (ptFA_mem lhHi)).2
    have hL2_nn := pairedLowL2_nonneg_of_M6 A_val ZS.toReal hm6_nn gS.toReal ha0_pos hb0_pos
    have hl2_div : pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal /
        Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
      (div_le_div_of_nonneg_left hL2_nn hsqN_lo_pos hsqN_mem.1).trans
        (div_le_div_of_nonneg_right hl2_bound hsqN_lo_pos.le)
    have hkf_bound : (212 / 333 : ℝ) *
        (pairedLowL0 F_val juS.toReal (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) +
          (capSIntOpt hcHi hcCapSOpt).toReal +
          pairedLowL2 A_val ZS.toReal m6S.toReal gS.toReal a0I.lo.toReal b0I.lo.toReal /
            Real.sqrt (N : ℝ)) ≤ kfHi.toReal :=
      ((mul_le_mul_of_nonneg_left (by linarith only [hl0_bound, hl2_div])
        (by norm_num)).trans hkf_di).trans_eq (congrArg SInt.toReal hkf_eq)
    have hsf_bound : (212 / 333 : ℝ) *
        pairedLowLH F_val (251 / 200) A_val ZS.toReal gS.toReal (N : ℝ) ≤ sfHi.toReal :=
      ((mul_le_mul_of_nonneg_left hlh_bound (by norm_num)).trans hsf_di).trans_eq
        (congrArg SInt.toReal hsf_eq)
    have hA_nn : 0 ≤ A_val := (abs_nonneg _).trans ha_act_val
    have hZ_nn : 0 ≤ ZS.toReal := (abs_nonneg _).trans hz_hi
    have hL0_nn := pairedLowL0_nonneg_of_bounds (by linarith) hf_val_ge hJ_u
      certFourierConstSqrtPi2_upper.le hA_nn hZ_nn hg_nn
    have hLH_nn := pairedLowLH_nonneg_of_bounds (by linarith) hf_val_ge
      certFourierConstSqrtPi2_upper.le hA_nn hZ_nn hg_nn
    have hrem'' := hP.abs_fourierRemainderE_le_floor_212_333 hNR_pos hNn_real H
      hL0_nn hhcEff_nn hL2_nn hLH_nn hlow hhcEff_bound
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_nonneg (by norm_num) (by positivity)).trans hkf_bound
    · exact (mul_nonneg (by norm_num) hLH_nn).trans hsf_bound
    · have hmulH := mul_le_mul_of_nonneg_right hsf_bound (abs_nonneg H)
      linarith only [hrem'', hkf_bound, hmulH]

theorem pairedFourierDI_sound {N : Nat} {RmaxI : DInterval}
    {McS etacS glS guS alphaS dPairS kfHi sfHi : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : N ≤ n) (H : ℝ)
    {R A_gap B_gap : ℝ}
    (hR_mem : RmaxI.mem R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hA_gap : 0 < A_gap) (hB_gap : 0 < B_gap)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A_gap ∨ B_gap ≤ x)
    (hM4 : fourthMoment P ≤ McS.toReal)
    (hE5 : fifthAbsoluteMoment P ≤ etacS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hα_le : alphaS.toReal ≤ 2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)))
    (hd_le : dPairS.toReal ≤ A_gap + B_gap)
    (h : pairedFourierDI N RmaxI McS etacS glS guS alphaS dPairS = some (kfHi, sfHi)) :
    0 ≤ kfHi.toReal ∧ 0 ≤ sfHi.toReal ∧
      |fourierRemainderE P n H| ≤ kfHi.toReal + sfHi.toReal * |H| :=
  pairedFourierDIWithHCap_sound (hcCapSOpt := none) hP hNn H hR_mem hsupp hA_gap hB_gap hgap
    hM4 hE5 hγ hα_le hd_le trivial h

/-! ## 3. 4D `Box4` Conservation-Initializer & 100-Panel Export Soundness -/

/-- For every `StandardizedLaw P` with integrable `|x|^5`, `1 ≤ fifthAbsoluteMoment P`. -/
theorem StandardizedLaw.one_le_fifthAbsoluteMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    1 ≤ fifthAbsoluteMoment P := by
  have hpt : ∀ x : ℝ, (5 / 2 : ℝ) * x ^ 2 - 3 / 2 ≤ |x| ^ 5 := by
    intro x
    set u := |x|
    have hu : 0 ≤ u := abs_nonneg x
    have hx2 : x ^ 2 = u ^ 2 := (sq_abs x).symm
    rw [hx2]
    have hfac : 2 * u ^ 5 + 3 - 5 * u ^ 2 =
        (u - 1) ^ 2 * (2 * u ^ 3 + 4 * u ^ 2 + 6 * u + 3) := by ring
    have hnn : 0 ≤ (u - 1) ^ 2 * (2 * u ^ 3 + 4 * u ^ 2 + 6 * u + 3) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith only [hfac, hnn]
  have hint_lhs : Integrable (fun x : ℝ => (5 / 2 : ℝ) * x ^ 2 - 3 / 2) (P : Measure ℝ) :=
    (hP.integrable_sq.const_mul _).sub (integrable_const _)
  have hmono := integral_mono hint_lhs h5 hpt
  rw [integral_sub (hP.integrable_sq.const_mul _) (integrable_const _),
    integral_const_mul, hP.second_moment_one, integral_const, probReal_univ, smul_eq_mul] at hmono
  unfold fifthAbsoluteMoment
  linarith only [hmono]

/-- Soundness of `checkMomentRootBox`: any `StandardizedLaw P` with
`thirdAbsoluteMoment P ∈ [b.rl, b.ru]` satisfies `b.mem (ρ, β, γ, m)`. -/
theorem checkMomentRootBox_sound {b : Box4} (hb : checkMomentRootBox b = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Icc b.rl.toReal b.ru.toReal) :
    b.valid = true ∧
      b.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) := by
  unfold checkMomentRootBox at hb
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨hbv, _hrl1⟩, hml_pos⟩, hbl⟩, hbu⟩, hgl⟩, hgu⟩, hml_nat⟩, hmu_le⟩
  unfold Box4.valid at hbv
  have hbv_save := hbv
  simp only [Bool.and_eq_true] at hbv
  rcases hbv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
    _⟩, _⟩, _⟩, _⟩
  refine ⟨hbv_save, hρ, ?_, ?_, ?_⟩
  · have hβ_abs := hP.abs_signedSecondMoment_lt_one.le
    obtain ⟨hβ1, hβ2⟩ := abs_le.mp hβ_abs
    have hl := SRat.toReal_le_of_leVal hbl_v (by decide) hbl
    have hu := SRat.toReal_le_of_leVal (by decide) hbu_v hbu
    unfold SRat.toReal at hl hu; norm_num at hl hu
    exact ⟨hl.trans hβ1, hβ2.trans hu⟩
  · have hγ_abs := (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hρ.2
    obtain ⟨hγ1, hγ2⟩ := abs_le.mp hγ_abs
    have hru_sr_neg : (⟨true, b.ru.num, b.ru.den⟩ : SRat).valid = true := hru_v
    have hru_sr_pos : (⟨false, b.ru.num, b.ru.den⟩ : SRat).valid = true := hru_v
    have hl := SRat.toReal_le_of_leVal hgl_v hru_sr_neg hgl
    have hu := SRat.toReal_le_of_leVal hru_sr_pos hgu_v hgu
    have heq_neg : (⟨true, b.ru.num, b.ru.den⟩ : SRat).toReal = -b.ru.toReal := by
      unfold SRat.toReal URat.toReal; simp
    have heq_pos : (⟨false, b.ru.num, b.ru.den⟩ : SRat).toReal = b.ru.toReal := by
      unfold SRat.toReal URat.toReal; simp
    rw [heq_neg] at hl; rw [heq_pos] at hu
    exact ⟨hl.trans hγ1, hγ2.trans hu⟩
  · refine ⟨?_, ?_⟩
    · have hnat := Nat.le_of_ble_eq_true hml_nat
      have hreal : 2 * ((b.ml.num : ℝ) * (b.ru.num : ℝ)) ≤ (b.ml.den : ℝ) * (b.ru.den : ℝ) := by
        have h0 : ((Nat.mul 2 (Nat.mul b.ml.num b.ru.num) : ℕ) : ℝ) ≤
            ((Nat.mul b.ml.den b.ru.den : ℕ) : ℝ) := by exact_mod_cast hnat
        simp only [Nat.mul_eq] at h0; push_cast at h0; exact h0
      have hml_den : (0 : ℝ) < (b.ml.den : ℝ) := b.ml.den_pos_of_valid hml_v
      have hru_den : (0 : ℝ) < (b.ru.den : ℝ) := b.ru.den_pos_of_valid hru_v
      have hru_pos : 0 < b.ru.toReal := hP.thirdAbsoluteMoment_pos.trans_le hρ.2
      have hprod_le : 2 * b.ml.toReal * b.ru.toReal ≤ 1 := by
        unfold URat.toReal
        rw [show 2 * ((b.ml.num : ℝ) / (b.ml.den : ℝ)) * ((b.ru.num : ℝ) / (b.ru.den : ℝ)) =
          2 * ((b.ml.num : ℝ) * (b.ru.num : ℝ)) / ((b.ml.den : ℝ) * (b.ru.den : ℝ)) by ring]
        exact (div_le_one (mul_pos hml_den hru_den)).mpr hreal
      have hm_ge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
      have h1 : 1 ≤ 2 * thirdAbsoluteMoment P * halfAbsMean P := by
        have h0 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hm_ge
        linarith [sq_nonneg (signedSecondMoment P)]
      have h2 : 2 * thirdAbsoluteMoment P * halfAbsMean P ≤ 2 * b.ru.toReal * halfAbsMean P :=
        mul_le_mul_of_nonneg_right (by linarith [hρ.2]) hP.halfAbsMean_pos.le
      nlinarith only [hprod_le, h1, h2, hru_pos]
    · have hm_hi : halfAbsMean P ≤ 1 / 2 := by linarith [hP.two_mul_halfAbsMean_le_one]
      have hu := URat.toReal_le_of_leVal (by decide) hmu_v hmu_le
      unfold URat.toReal at hu; norm_num at hu
      exact hm_hi.trans hu


end IrreduciblePaired

end FiniteAcq
end BerryEsseen
