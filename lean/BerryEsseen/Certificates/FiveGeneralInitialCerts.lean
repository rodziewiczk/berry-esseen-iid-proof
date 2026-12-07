module

public import BerryEsseen.Certificates.FiveGeneralInitialDefs
public import BerryEsseen.Certificates.FiveCount002InitialCerts
public import BerryEsseen.Certificates.FiveGeneralCountCerts
public import BerryEsseen.Probability.FiveB0BandSupport
import Mathlib.Algebra.Order.Round

/-!
# Real Soundness of the General Five-Summand Conservation Initializer & Resource Exporter

Proves end-to-end real soundness for `BerryEsseen.Certificates.FiveGeneralInitialDefs`:
- `esseenConstant_gt_40973218_div_100000000`: sharp lower bound `0.40973218 < esseenConstant`
  discharging all `n = 5` archived count-forest score caps (`≤ 0.4097319`);
- `buildGenInitGlobalDI_sound`, `quadGapLowerSInt_sound`, `computeGenGapEndpointsDI_sound`;
- `checkGenEmptyBox4_sound`, `precomputeGenBox4_sound`, `checkGenPhasePasses_sound`,
  `checkGenEmptyDBox4_sound`, `checkGenActiveBox4_sound`, `checkGenInitStageSpec_sound`,
  `checkGenInitChainAux_sound`;
- `algResourceStepDI_sound`, `runAlgebraicResourceDI_sound`,
  `checkAlgebraicResourceExclude_sound`, `checkAlgebraicResourceToCount_sound`,
  `checkGeneral5RootEntry_sound`;
- `checkGenPanelBundle_sound` and `checkGenPanelChain_sound`: unified panel & contiguous-chain
  soundness theorems reducing an entire probability slice `[pStart, pEnd]` to a single kernel
  `Bool` check, plus corrupted-certificate negative controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Sharp `esseenConstant` Lower Bound, Equivalence Bridges, and `NonnegDI` Helpers -/

/-- Sharp rational lower bound `40973218 / 100000000 < esseenConstant` (`C_E ≈ 0.4097321853...`),
certifying `scoreCap < esseenConstant` for every archived `n = 5` count forest (`≤ 0.4097319`). -/
theorem esseenConstant_gt_40973218_div_100000000 :
    (40973218 / 100000000 : ℝ) < esseenConstant := by
  rw [esseenConstant_eq_phi0]
  have hφ : (39894228 / 100000000 : ℝ) < gaussianPDFReal 0 1 0 :=
    lt_trans (by norm_num [phi0RatLo]) phi0RatLo_lt
  have hnum : (3 + (3162277660 / 1000000000 : ℝ)) * (39894228 / 100000000) <
      (3 + Real.sqrt 10) * gaussianPDFReal 0 1 0 :=
    calc (3 + (3162277660 / 1000000000 : ℝ)) * (39894228 / 100000000)
        < (3 + Real.sqrt 10) * (39894228 / 100000000) :=
          mul_lt_mul_of_pos_right (by linarith only [certConstSqrt10_lower]) (by norm_num)
      _ ≤ (3 + Real.sqrt 10) * gaussianPDFReal 0 1 0 :=
          mul_le_mul_of_nonneg_left hφ.le (by positivity)
  linarith only [hnum]

theorem selectGenCellRnegDI_eq (rays : List (SRat × Nat)) (blS : SInt) (fb : DInterval) :
    selectGenCellRnegDI rays blS fb = selectCellRnegDI rays blS fb := by
  induction rays with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨bLo, R40⟩
    simp only [selectGenCellRnegDI, selectCellRnegDI, ih]

theorem selectGenCellRposDI_eq (rays : List (SRat × Nat)) (buS : SInt) (fb : DInterval) :
    selectGenCellRposDI rays buS fb = selectCellRposDI rays buS fb := by
  induction rays with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨bHi, R40⟩
    simp only [selectGenCellRposDI, selectCellRposDI, ih]

theorem selectGenRayURatNeg_eq (rays : List (SRat × Nat)) (blOut : SRat) (fb : URat) :
    selectGenRayURatNeg rays blOut fb = selectRayURatNeg rays blOut fb := by
  induction rays with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨bLo, R40⟩
    simp only [selectGenRayURatNeg, selectRayURatNeg, ih]

theorem selectGenRayURatPos_eq (rays : List (SRat × Nat)) (buOut : SRat) (fb : URat) :
    selectGenRayURatPos rays buOut fb = selectRayURatPos rays buOut fb := by
  induction rays with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨bHi, R40⟩
    simp only [selectGenRayURatPos, selectRayURatPos, ih]

theorem checkGenMomentRootBox_eq :
    @checkGenMomentRootBox = @checkMomentRootBox := rfl

private theorem nonnegDI_sq_any (a : DInterval) : NonnegDI (DInterval.sq a) := by
  unfold DInterval.sq
  cases a.lo.neg <;> cases a.hi.neg <;> exact ⟨rfl, rfl⟩

private theorem nonnegDI_pt_maxZero (s : SInt) : NonnegDI (ptDI002 (SInt.maxZero s)) := by
  rcases s with ⟨neg, mag⟩
  unfold SInt.maxZero ptDI002
  cases neg <;> exact ⟨rfl, rfl⟩

private theorem nonnegDI_pt_of_pos {s : SInt} (hs : 0 < s.toReal) : NonnegDI (ptDI002 s) := by
  rcases s with ⟨neg, mag⟩
  cases neg
  · exact ⟨rfl, rfl⟩
  · exfalso
    unfold SInt.toReal SInt.toInt at hs
    simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hs
    have hnn : 0 ≤ (mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
    linarith

private theorem nonnegDI_divPos_any {a : DInterval} (ha : NonnegDI a) (b : DInterval) :
    NonnegDI (DInterval.divPos a b) := by
  unfold DInterval.divPos DInterval.invPos
  exact nonnegDI_mul ha ⟨rfl, rfl⟩

private theorem nonnegDI_mulNat_any (k : Nat) {a : DInterval} (ha : NonnegDI a) :
    NonnegDI (DInterval.mulNat k a) := ⟨ha.1, ha.2⟩

private theorem nonnegDI_add_any {a b : DInterval} (ha : NonnegDI a) (hb : NonnegDI b) :
    NonnegDI (DInterval.add a b) := by
  unfold DInterval.add SInt.add
  rw [ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

private theorem nonnegDI_pt_max {a b : SInt} (ha : NonnegDI (ptDI002 a)) (hb : NonnegDI (ptDI002 b)) :
    NonnegDI (ptDI002 (SInt.max a b)) := by
  unfold SInt.max ptDI002
  split_ifs <;> assumption

private theorem posGuard_mulNat_pt {k : Nat} (hk : 1 ≤ k) {s : SInt} (hs : 0 < s.toReal) :
    (DInterval.mulNat k (ptDI002 s)).posGuard = true := by
  rw [DInterval.posGuard_iff]
  have hn : s.neg = false := (nonnegDI_pt_of_pos hs).1
  change 0 < (⟨s.neg, Nat.mul k s.mag⟩ : SInt).toReal
  unfold SInt.toReal SInt.toInt at hs ⊢
  dsimp only
  rw [hn] at hs ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast] at hs ⊢
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have heq : ((Nat.mul k s.mag : Nat) : ℝ) / (prawitzGridScale : ℝ) =
      (k : ℝ) * ((s.mag : ℝ) / (prawitzGridScale : ℝ)) := by
    change ((k * s.mag : Nat) : ℝ) / _ = _; push_cast; ring
  rw [heq]
  exact mul_pos hk_pos hs

private theorem posGuard_mulNat_di {k : Nat} (hk : 1 ≤ k) {a : DInterval} (ha : a.posGuard = true) :
    (DInterval.mulNat k a).posGuard = true :=
  posGuard_mulNat_pt hk ((DInterval.posGuard_iff a).mp ha)

private theorem guard_pos_eq_someG0 {α : Type} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then rest else none) = some v) : c = true ∧ rest = some v := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem nonnegDI_sqrtChecked {a b : DInterval} (h : DInterval.sqrtChecked a = some b) :
    NonnegDI b := by
  unfold DInterval.sqrtChecked at h
  obtain ⟨_, h1⟩ := guard_pos_eq_someG0 h
  dsimp only at h1
  obtain ⟨_, h2⟩ := guard_pos_eq_someG0 h1
  injection h2 with hb
  subst hb
  exact ⟨rfl, rfl⟩

/-! ## 2. Stage Hypotheses, Export Predicates, and `buildGenInitGlobalDI_sound` -/

/-- Actual-law property certified by `exp : GenInitExports`. -/
structure GenInitExportsHold (exp : GenInitExports) (P : ProbabilityMeasure ℝ) : Prop where
  valid : exp.valid = true
  rho_lo : exp.rlOut.toReal ≤ thirdAbsoluteMoment P
  beta_lo : exp.blOut.toReal ≤ signedSecondMoment P
  beta_hi : signedSecondMoment P ≤ exp.buOut.toReal
  mean_lo : exp.mlOut.toReal ≤ halfAbsMean P
  mean_hi : halfAbsMean P ≤ exp.muOut.toReal
  gamma_hi : thirdSignedMoment P ≤ exp.guOut.toReal
  condVar_hi : totalCondVariance P ≤ exp.thOut.toReal

/-- Stage-level actual-law hypotheses for `spec : GenInitStageSpec` on an attaining `n = 5`
maximizer `(P, H)` with band upper cap `rhoHi` and ray-table horizon `H0_ray`. -/
structure GenInitStageHyp (spec : GenInitStageSpec) (rhoHi : URat) (H0_ray : Nat)
    (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  std : StandardizedLaw P
  attains : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
    (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5
  c_gt_ce : esseenConstant < optimalConstant 5
  c0_le_ce : spec.c0.toReal ≤ esseenConstant
  c_le_cap : optimalConstant 5 ≤ spec.cap.toReal
  prob_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal
  rho_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal
  neg_rays_ok : checkNegRayTable 5 rhoHi H0_ray spec.negRays = true
  pos_rays_ok : checkPosRayTable 5 rhoHi H0_ray spec.posRays = true
  supp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-spec.R_neg.toReal) spec.R_pos.toReal
  high_le : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ spec.I_high_sq5.toReal
  raw_in_ok : match spec.raw_in with
    | none => True
    | some rIn => conservationRemainder P 5 H (optimalConstant 5) ≤ rIn.toReal
  d_in_ok : match spec.d_in with
    | none => True
    | some dIn => supportGapDefect P ≤ dIn.toReal

/-- Stage-level conclusions certified by `checkGenInitStageSpec spec = true`. -/
structure GenInitStageOut (spec : GenInitStageSpec) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  not_forbid : spec.forbid_ok = false
  raw_out : match spec.raw_target with
    | none => True
    | some rTgt => rTgt.valid = true ∧ conservationRemainder P 5 H (optimalConstant 5) ≤ rTgt.toReal
  d_out : match spec.d_target with
    | none => True
    | some dTgt => dTgt.valid = true ∧ supportGapDefect P ≤ dTgt.toReal
  h_out : match spec.H_target with
    | none => True
    | some hTgt => hTgt.valid = true ∧ |H| ≤ hTgt.toReal
  gap_out : match spec.gap_target with
    | none => True
    | some (aTgt, bTgt) =>
      aTgt.valid = true ∧ bTgt.valid = true ∧
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        aTgt.toReal ≤ -g.left ∧ bTgt.toReal ≤ g.right
  exports_out : match spec.final_exports with
    | none => True
    | some exp => GenInitExportsHold exp P

/-- Real soundness invariant of `g : GenInitGlobalDI` wrt `spec : GenInitStageSpec`. -/
structure GenInitGlobalSound (spec : GenInitStageSpec) (g : GenInitGlobalDI) : Prop where
  pL_gt0 : 0 < spec.pL.toReal
  pL_le_pU : spec.pL.toReal ≤ spec.pU.toReal
  pU_lt1 : spec.pU.toReal < 1
  Rneg_val : spec.R_neg.valid = true
  Rpos_val : spec.R_pos.valid = true
  Rneg_gt0 : 0 < spec.R_neg.toReal
  Rpos_gt0 : 0 < spec.R_pos.toReal
  c0_gt0 : 0 < spec.c0.toReal
  pL_lo_le : g.pL_lo.toReal ≤ spec.pL.toReal
  pU_hi_ge : spec.pU.toReal ≤ g.pU_hi.toReal
  RposFb_mem : g.RposFbI.mem spec.R_pos.toReal
  RnegFb_mem : g.RnegFbI.mem spec.R_neg.toReal
  negRays_eq : g.negRays = spec.negRays
  posRays_eq : g.posRays = spec.posRays
  c0_lo_nn : 0 ≤ g.c0_lo.toReal
  c0_lo_le : g.c0_lo.toReal ≤ spec.c0.toReal
  cap_hi_ge : spec.cap.toReal ≤ g.cap_hi.toReal
  ihigh_mem : g.ihighI.mem spec.I_high_sq5.toReal
  cpi_ge : 2 / Real.pi ≤ g.cpiS.toReal
  lg2_mem : g.lg2_nm1I.mem (fiveToNineLGMCaps 5).lg2_nm1.toReal
  lg4_1_mem : g.lg4_nm1I.mem (fiveToNineLGMCaps 5).lg4_nm1.toReal
  lg6_mem : g.lg6_nI.mem (fiveToNineLGMCaps 5).lg6_n.toReal
  lg4_mem : g.lg4_nI.mem (fiveToNineLGMCaps 5).lg4_n.toReal
  lg3_mem : g.lg3_nm1I.mem (fiveToNineLGMCaps 5).lg3_nm1.toReal
  lg5_mem : g.lg5_minI.mem (fiveToNineLGMCaps 5).lg5_min.toReal
  rawIn_rel : match spec.raw_in, g.rawInI with
    | none, none => True
    | some rIn, some rInI => rIn.toReal ≤ 2 ∧ rInI.mem rIn.toReal
    | _, _ => False
  dIn_rel : match spec.d_in, g.dInS with
    | none, none => True
    | some dIn, some dInS => dIn.valid = true ∧ dIn.toReal ≤ dInS.toReal
    | _, _ => False
  rawTgt_rel : match spec.raw_target, g.rawTargetS with
    | none, none => True
    | some rTgt, some rTgtS => rTgt.valid = true ∧ rTgtS.toReal ≤ rTgt.toReal
    | _, _ => False
  dTgt_rel : match spec.d_target, g.dTarget with
    | none, none => True
    | some dTgt, some dTgt' => dTgt'.valid = true ∧ dTgt' = dTgt
    | _, _ => False
  hTgt_rel : match spec.H_target, g.hTargetS with
    | none, none => True
    | some hTgt, some hTgtS => hTgt.valid = true ∧ hTgtS.toReal ≤ hTgt.toReal
    | _, _ => False
  gapTgt_rel : match spec.gap_target, g.gapTargetS with
    | none, none => True
    | some (aT, bT), some (alHiS, blHiS) =>
      aT.valid = true ∧ bT.valid = true ∧ aT.toReal ≤ alHiS.toReal ∧ bT.toReal ≤ blHiS.toReal
    | _, _ => False
  exp_rel : match spec.final_exports, g.finalExports with
    | none, none => True
    | some e, some e' => e'.valid = true ∧ e' = e
    | _, _ => False
  forbid_eq : g.forbidOk = spec.forbid_ok
  mesh_len : g.phiMesh.length = 50
  mesh_inv : PhiMeshInv 0 g.phiMesh

private theorem ptDI_memG (s : SInt) : (ptDI002 s).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem sint_ble_zeroG {s : SInt} (h : SInt.ble SInt.zero s = true) :
    0 ≤ s.toReal := by
  have hb := (SInt.ble_iff_toReal_le SInt.zero s).mp h
  rwa [SInt.toReal_zero] at hb

private theorem sint_blt_zeroG {s : SInt} (h : SInt.blt SInt.zero s = true) :
    0 < s.toReal := by
  have hb := (SInt.blt_iff_toReal_lt SInt.zero s).mp h
  rwa [SInt.toReal_zero] at hb

private theorem sint_blt_negG {s : SInt} (h : SInt.blt s SInt.zero = true) :
    s.toReal < 0 := by
  have hb := (SInt.blt_iff_toReal_lt s SInt.zero).mp h
  rwa [SInt.toReal_zero] at hb

private theorem guard_false_eq_trueG {c rest : Bool}
    (h : (if !c then false else rest) = true) : c = true ∧ rest = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_pos_eq_trueG {c rest : Bool}
    (h : (if c then rest else false) = true) : c = true ∧ rest = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_true_orG {c rest : Bool}
    (h : (if c then true else rest) = true) : c = true ∨ rest = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl rfl

private theorem guard_none_eq_someG {α : Type*} {c : Bool} {rest : Option α} {v : α}
    (h : (if !c then none else rest) = some v) : c = true ∧ rest = some v := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_pos_eq_someG {α : Type*} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then rest else none) = some v) : c = true ∧ rest = some v := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_true_none_eq_someG {α : Type*} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then none else rest) = some v) : c = false ∧ rest = some v := by
  cases c
  · exact ⟨rfl, h⟩
  · simp at h

private theorem parseGenRawInDI_sound {raw_in : Option URat} {rawInI : Option DInterval} :
    parseGenRawInDI raw_in = some rawInI →
    match raw_in, rawInI with
    | none, none => True
    | some rIn, some rI => rIn.toReal ≤ 2 ∧ rI.mem rIn.toReal
    | _, _ => False := by
  intro h1; cases raw_in with
  | none => unfold parseGenRawInDI at h1; injection h1 with h1; subst h1; trivial
  | some rIn =>
    unfold parseGenRawInDI at h1; obtain ⟨hc, h1⟩ := guard_pos_eq_someG h1
    injection h1 with h1; subst h1
    rw [Bool.and_eq_true] at hc
    have h2' := URat.toReal_le_of_leVal hc.1 (by decide) hc.2
    unfold URat.toReal at h2'; norm_num at h2'
    exact ⟨h2', DInterval.mem_ofURat hc.1⟩

private theorem parseGenDInDI_sound {d_in : Option URat} {dInS : Option SInt} :
    parseGenDInDI d_in = some dInS →
    match d_in, dInS with
    | none, none => True
    | some dIn, some dS => dIn.valid = true ∧ dIn.toReal ≤ dS.toReal
    | _, _ => False := by
  intro h2; cases d_in with
  | none => unfold parseGenDInDI at h2; injection h2 with h2; subst h2; trivial
  | some dIn =>
    unfold parseGenDInDI at h2; obtain ⟨hc, h2⟩ := guard_pos_eq_someG h2
    injection h2 with h2; subst h2
    exact ⟨hc, (DInterval.mem_ofURat hc).2⟩

private theorem parseGenRawTgtDI_sound {raw_target : Option URat} {rawTgtS : Option SInt} :
    parseGenRawTgtDI raw_target = some rawTgtS →
    match raw_target, rawTgtS with
    | none, none => True
    | some rT, some rS => rT.valid = true ∧ rS.toReal ≤ rT.toReal
    | _, _ => False := by
  intro h3; cases raw_target with
  | none => unfold parseGenRawTgtDI at h3; injection h3 with h3; subst h3; trivial
  | some rT =>
    unfold parseGenRawTgtDI at h3; obtain ⟨hc, h3⟩ := guard_pos_eq_someG h3
    injection h3 with h3; subst h3
    exact ⟨hc, (DInterval.mem_ofURat hc).1⟩

private theorem parseGenDTgtDI_sound {d_target dTgt : Option URat} :
    parseGenDTgtDI d_target = some dTgt →
    match d_target, dTgt with
    | none, none => True
    | some dT, some dT' => dT'.valid = true ∧ dT' = dT
    | _, _ => False := by
  intro h4; cases d_target with
  | none => unfold parseGenDTgtDI at h4; injection h4 with h4; subst h4; trivial
  | some dT =>
    unfold parseGenDTgtDI at h4; obtain ⟨hc, h4⟩ := guard_pos_eq_someG h4
    injection h4 with h4; subst h4; exact ⟨hc, rfl⟩

private theorem parseGenHTgtDI_sound {H_target : Option URat} {hTgtS : Option SInt} :
    parseGenHTgtDI H_target = some hTgtS →
    match H_target, hTgtS with
    | none, none => True
    | some hT, some hS => hT.valid = true ∧ hS.toReal ≤ hT.toReal
    | _, _ => False := by
  intro h5; cases H_target with
  | none => unfold parseGenHTgtDI at h5; injection h5 with h5; subst h5; trivial
  | some hT =>
    unfold parseGenHTgtDI at h5; obtain ⟨hc, h5⟩ := guard_pos_eq_someG h5
    injection h5 with h5; subst h5; exact ⟨hc, (DInterval.mem_ofURat hc).1⟩

private theorem parseGenGapTgtDI_sound {gap_target : Option (URat × URat)} {gapTgtS : Option (SInt × SInt)} :
    parseGenGapTgtDI gap_target = some gapTgtS →
    match gap_target, gapTgtS with
    | none, none => True
    | some (aT, bT), some (alHiS, blHiS) =>
      aT.valid = true ∧ bT.valid = true ∧ aT.toReal ≤ alHiS.toReal ∧ bT.toReal ≤ blHiS.toReal
    | _, _ => False := by
  intro h6; cases gap_target with
  | none => unfold parseGenGapTgtDI at h6; injection h6 with h6; subst h6; trivial
  | some ab =>
    rcases ab with ⟨aT, bT⟩; unfold parseGenGapTgtDI at h6
    obtain ⟨hc, h6⟩ := guard_pos_eq_someG h6
    injection h6 with h6; subst h6
    rw [Bool.and_eq_true] at hc
    exact ⟨hc.1, hc.2, (DInterval.mem_ofURat hc.1).2, (DInterval.mem_ofURat hc.2).2⟩

private theorem parseGenExpDI_sound {final_exports finExp : Option GenInitExports} :
    parseGenExpDI final_exports = some finExp →
    match final_exports, finExp with
    | none, none => True
    | some e, some e' => e'.valid = true ∧ e' = e
    | _, _ => False := by
  intro h7; cases final_exports with
  | none => unfold parseGenExpDI at h7; injection h7 with h7; subst h7; trivial
  | some e =>
    unfold parseGenExpDI at h7; obtain ⟨hc, h7⟩ := guard_pos_eq_someG h7
    injection h7 with h7; subst h7; exact ⟨hc, rfl⟩

/-- Soundness of `buildGenInitGlobalDI`. -/
theorem buildGenInitGlobalDI_sound {spec : GenInitStageSpec} {g : GenInitGlobalDI}
    (hb : buildGenInitGlobalDI spec = some g) :
    GenInitGlobalSound spec g := by
  unfold buildGenInitGlobalDI at hb
  obtain ⟨hhdr, hb1⟩ := guard_none_eq_someG hb
  clear hb
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpL_val, hpU_val⟩, hRpos_val⟩, hRneg_val⟩, hc0_val⟩,
    hcap_val⟩, hih_val⟩, _hroot_val⟩, hpL_pos⟩, hpL_le_pU⟩, hpU_lt1⟩, hRneg_pos⟩, hRpos_pos⟩,
    _hrl_ge1⟩, _hml_pos⟩, hc0_pos⟩, _hc0_le_cap⟩
  generalize hmesh : buildPhiMesh16Aux 0 50 = o8 at hb1
  cases h1 : parseGenRawInDI spec.raw_in with
  | none => rw [h1] at hb1; cases hb1
  | some rawInI =>
  rw [h1] at hb1; dsimp -zetaDelta only at hb1
  cases h2 : parseGenDInDI spec.d_in with
  | none => rw [h2] at hb1; cases hb1
  | some dInS =>
  rw [h2] at hb1; dsimp -zetaDelta only at hb1
  cases h3 : parseGenRawTgtDI spec.raw_target with
  | none => rw [h3] at hb1; cases hb1
  | some rawTgtS =>
  rw [h3] at hb1; dsimp -zetaDelta only at hb1
  cases h4 : parseGenDTgtDI spec.d_target with
  | none => rw [h4] at hb1; cases hb1
  | some dTgt =>
  rw [h4] at hb1; dsimp -zetaDelta only at hb1
  cases h5 : parseGenHTgtDI spec.H_target with
  | none => rw [h5] at hb1; cases hb1
  | some hTgtS =>
  rw [h5] at hb1; dsimp -zetaDelta only at hb1
  cases h6 : parseGenGapTgtDI spec.gap_target with
  | none => rw [h6] at hb1; cases hb1
  | some gapTgtS =>
  rw [h6] at hb1; dsimp -zetaDelta only at hb1
  cases h7 : parseGenExpDI spec.final_exports with
  | none => rw [h7] at hb1; cases hb1
  | some finExp =>
  rw [h7] at hb1; dsimp -zetaDelta only at hb1
  cases o8 with
  | none => cases hb1
  | some phiMesh =>
  dsimp -zetaDelta only at hb1
  injection hb1 with hg_eq
  subst hg_eq
  have hc0_lo_nn : 0 ≤ (DInterval.ofURat spec.c0).lo.toReal :=
    (nonnegDI_ofURat spec.c0).lo_nonneg
  obtain ⟨hmesh_len, hmesh_inv⟩ := buildPhiMesh16Aux_sound 50 0 phiMesh hmesh
  have hcpi : 2 / Real.pi ≤ (DInterval.mulNat 2 DInterval.invPiVal).hi.toReal := by
    have hm := (DInterval.mem_mulNat 2 DInterval.mem_invPiVal).2
    push_cast at hm
    rwa [← div_eq_mul_one_div] at hm
  have hlgm := fiveToNineLGMCaps_sound (n := 5) (by decide) (by decide)
  dsimp only at hlgm
  refine {
    pL_gt0 := by simpa [URat.toReal] using URat.toReal_lt_of_ltVal (by decide) hpL_val hpL_pos
    pL_le_pU := URat.toReal_le_of_leVal hpL_val hpU_val hpL_le_pU
    pU_lt1 := by simpa [URat.toReal] using URat.toReal_lt_of_ltVal hpU_val (by decide) hpU_lt1
    Rneg_val := hRneg_val
    Rpos_val := hRpos_val
    Rneg_gt0 := by simpa [URat.toReal] using URat.toReal_lt_of_ltVal (by decide) hRneg_val hRneg_pos
    Rpos_gt0 := by simpa [URat.toReal] using URat.toReal_lt_of_ltVal (by decide) hRpos_val hRpos_pos
    c0_gt0 := by simpa [URat.toReal] using URat.toReal_lt_of_ltVal (by decide) hc0_val hc0_pos
    pL_lo_le := (DInterval.mem_ofURat hpL_val).1
    pU_hi_ge := (DInterval.mem_ofURat hpU_val).2
    RposFb_mem := DInterval.mem_ofURat hRpos_val
    RnegFb_mem := DInterval.mem_ofURat hRneg_val
    negRays_eq := rfl
    posRays_eq := rfl
    c0_lo_nn := hc0_lo_nn
    c0_lo_le := (DInterval.mem_ofURat hc0_val).1
    cap_hi_ge := (DInterval.mem_ofURat hcap_val).2
    ihigh_mem := DInterval.mem_ofURat hih_val
    cpi_ge := hcpi
    lg2_mem := DInterval.mem_ofURat hlgm.1
    lg4_1_mem := DInterval.mem_ofURat hlgm.2.1
    lg6_mem := DInterval.mem_ofURat hlgm.2.2.1
    lg4_mem := DInterval.mem_ofURat hlgm.2.2.2.1
    lg3_mem := DInterval.mem_ofURat hlgm.2.2.2.2.1
    lg5_mem := DInterval.mem_ofURat hlgm.2.2.2.2.2.1
    rawIn_rel := parseGenRawInDI_sound h1
    dIn_rel := parseGenDInDI_sound h2
    rawTgt_rel := parseGenRawTgtDI_sound h3
    dTgt_rel := parseGenDTgtDI_sound h4
    hTgt_rel := parseGenHTgtDI_sound h5
    gapTgt_rel := parseGenGapTgtDI_sound h6
    exp_rel := parseGenExpDI_sound h7
    forbid_eq := rfl
    mesh_len := hmesh_len
    mesh_inv := hmesh_inv
  }

/-! ## 3. Irreducible `DInterval` Section: Central-Gap Barriers, Cell Checkers, and Stage Trees -/

private theorem urat_leVal_iff_toReal_le {a b : URat} (ha : a.valid = true) (hb : b.valid = true) :
    URat.leVal a b = true ↔ a.toReal ≤ b.toReal := by
  constructor
  · exact URat.toReal_le_of_leVal ha hb
  · intro hle
    have ha_d : (0 : ℝ) < (a.den : ℝ) := a.den_pos_of_valid ha
    have hb_d : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hb
    have hmul_r : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
      (div_le_div_iff₀ ha_d hb_d).mp hle
    have hmul_n : Nat.mul a.num b.den ≤ Nat.mul b.num a.den := by
      change a.num * b.den ≤ b.num * a.den
      exact_mod_cast hmul_r
    exact Nat.ble_eq_true_of_le hmul_n

section IrreducibleGenInit

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

private theorem mem_one_natG : (DInterval.ofNat 1).mem (1 : ℝ) := by
  simpa using DInterval.mem_ofNat 1

private theorem mem_two_natG : (DInterval.ofNat 2).mem (2 : ℝ) := by
  simpa using DInterval.mem_ofNat 2

private theorem mem_three_natG : (DInterval.ofNat 3).mem (3 : ℝ) := by
  simpa using DInterval.mem_ofNat 3

private theorem mem_four_natG : (DInterval.ofNat 4).mem (4 : ℝ) := by
  simpa using DInterval.mem_ofNat 4

private theorem mem_five_natG : (DInterval.ofNat 5).mem (5 : ℝ) := by
  simpa using DInterval.mem_ofNat 5

private theorem mem_six_natG : (DInterval.ofNat 6).mem (6 : ℝ) := by
  simpa using DInterval.mem_ofNat 6

private theorem mem_ten_natG : (DInterval.ofNat 10).mem (10 : ℝ) := by
  simpa using DInterval.mem_ofNat 10

private theorem mem_half_uratG : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_qtr_uratG : (DInterval.ofURat ⟨1, 4⟩).mem (1 / 4 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨1, 4⟩) (by decide)
  have heq : (⟨1, 4⟩ : URat).toReal = (1 / 4 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_3_2_uratG : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
  have heq : (⟨3, 2⟩ : URat).toReal = (3 / 2 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_2_5_uratG : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
  have heq : (⟨2, 5⟩ : URat).toReal = (2 / 5 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_997_2500_uratG : (DInterval.ofURat ⟨997, 2500⟩).mem (3988 / 10000 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
  have heq : (⟨997, 2500⟩ : URat).toReal = (3988 / 10000 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_40974_uratG : (DInterval.ofURat ⟨40974, 100000⟩).mem (40974 / 100000 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨40974, 100000⟩) (by decide)
  have heq : (⟨40974, 100000⟩ : URat).toReal = (40974 / 100000 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_4095_uratG : (DInterval.ofURat ⟨4095, 10000⟩).mem (4095 / 10000 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨4095, 10000⟩) (by decide)
  have heq : (⟨4095, 10000⟩ : URat).toReal = (4095 / 10000 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_37_20_uratG : (DInterval.ofURat ⟨37, 20⟩).mem (37 / 20 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨37, 20⟩) (by decide)
  have heq : (⟨37, 20⟩ : URat).toReal = (37 / 20 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_neg_half_sratG : (DInterval.ofSRat ⟨true, 1, 2⟩).mem (-1 / 2 : ℝ) := by
  have hm := DInterval.mem_ofSRat (q := ⟨true, 1, 2⟩) (by decide)
  have heq : (⟨true, 1, 2⟩ : SRat).toReal = (-1 / 2 : ℝ) := by unfold SRat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_11_2_uratG : (DInterval.ofURat ⟨11, 2⟩).mem (11 / 2 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨11, 2⟩) (by decide)
  have heq : (⟨11, 2⟩ : URat).toReal = (11 / 2 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem mem_maxDI_G {a b : DInterval} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (⟨SInt.max a.lo b.lo, SInt.max a.hi b.hi⟩ : DInterval).mem (max x y) := by
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_max]; exact max_le_max ha.1 hb.1
  · rw [SInt.toReal_max]; exact max_le_max ha.2 hb.2

private theorem mem_minDI_G {a b : DInterval} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (⟨SInt.min a.lo b.lo, SInt.min a.hi b.hi⟩ : DInterval).mem (min x y) := by
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_min]; exact min_le_min ha.1 hb.1
  · rw [SInt.toReal_min]; exact min_le_min ha.2 hb.2

/-- Soundness of `quadGapLowerSInt`: any `X > 0` satisfying the quadratic central-gap barrier
`w * b + 6 * v * X - (w + 6) * m * X^2 ≤ D` satisfies `0 ≤ qS ≤ X`. -/
theorem quadGapLowerSInt_sound {vS bS muS dEffHiS : SInt} {wlI wuI : DInterval}
    {X v b w w_lo w_hi m D : ℝ}
    (hX_pos : 0 < X)
    (hv_pos : 0 < v) (hv_lo : vS.toReal ≤ v)
    (hb_lo : bS.toReal ≤ b)
    (hwl_nn : 0 ≤ w_lo) (hwl : wlI.mem w_lo) (hwu : wuI.mem w_hi)
    (hw_mem : w ∈ Icc w_lo w_hi)
    (hm_pos : 0 < m) (hm_hi : m ≤ muS.toReal)
    (hD_hi : D ≤ dEffHiS.toReal)
    (hbar : w * b + 6 * v * X - (w + 6) * m * X ^ 2 ≤ D) :
    let qS := quadGapLowerSInt vS bS wlI wuI muS dEffHiS
    0 ≤ qS.toReal ∧ qS.toReal ≤ X := by
  dsimp only
  unfold quadGapLowerSInt
  by_cases hb_pos_b : SInt.blt SInt.zero bS = true
  · simp only [hb_pos_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hbS_pos : 0 < bS.toReal := sint_blt_zeroG hb_pos_b
    set vPosS := SInt.maxZero vS
    set deltaI := DInterval.sub (DInterval.mul wlI (ptDI002 bS)) (ptDI002 dEffHiS)
    by_cases hdel_b : SInt.blt SInt.zero deltaI.lo = true
    · simp only [hdel_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hdel_pos : 0 < deltaI.lo.toReal := sint_blt_zeroG hdel_b
      set zHiS := (DInterval.mul (DInterval.add wuI (DInterval.ofNat 6)) (ptDI002 muS)).hi
      set twoZ := DInterval.mulNat 2 (ptDI002 zHiS)
      by_cases h2z_pg : twoZ.posGuard = true
      · simp only [h2z_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set sixV := DInterval.mulNat 6 (ptDI002 vPosS)
        set radI := DInterval.add (DInterval.sq sixV)
          (DInterval.mul (DInterval.mulNat 4 (ptDI002 zHiS)) (ptDI002 deltaI.lo))
        cases hsq : DInterval.sqrtChecked radI with
        | none =>
          rw [SInt.toReal_zero]; exact ⟨le_rfl, hX_pos.le⟩
        | some sqI =>
          dsimp only
          rw [SInt.toReal_maxZero]
          refine ⟨le_max_left 0 _, max_le hX_pos.le ?_⟩
          have hvPos_nn : 0 ≤ vPosS.toReal := by
            dsimp [vPosS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
          have hvPos_le : vPosS.toReal ≤ v := by
            dsimp [vPosS]; rw [SInt.toReal_maxZero]; exact max_le hv_pos.le hv_lo
          have hdel_le : deltaI.lo.toReal ≤ w * b - D := by
            have hm := (DInterval.mem_sub (DInterval.mem_mul hwl (ptDI_memG bS)) (ptDI_memG dEffHiS)).1
            have hwb : w_lo * bS.toReal ≤ w * b :=
              mul_le_mul hw_mem.1 hb_lo hbS_pos.le (hwl_nn.trans hw_mem.1)
            linarith only [hm, hwb, hD_hi]
          have hzHi_ge : (w + 6) * m ≤ zHiS.toReal := by
            have hm := (DInterval.mem_mul (DInterval.mem_add hwu mem_six_natG) (ptDI_memG muS)).2
            have hwm : (w + 6) * m ≤ (w_hi + 6) * muS.toReal :=
              mul_le_mul (by linarith only [hw_mem.2]) hm_hi hm_pos.le
                (by linarith only [hwl_nn, hw_mem.1, hw_mem.2])
            linarith only [hm, hwm]
          have hzHi_pos : 0 < zHiS.toReal :=
            lt_of_lt_of_le (mul_pos (by linarith only [hwl_nn, hw_mem.1]) hm_pos) hzHi_ge
          have h2z_mem : twoZ.mem (2 * zHiS.toReal) := by
            simpa [twoZ] using DInterval.mem_mulNat 2 (ptDI_memG zHiS)
          have hquad_ge : deltaI.lo.toReal ≤ zHiS.toReal * X ^ 2 - 6 * vPosS.toReal * X := by
            have h1 : (w + 6) * m * X ^ 2 ≤ zHiS.toReal * X ^ 2 :=
              mul_le_mul_of_nonneg_right hzHi_ge (sq_nonneg X)
            have h2 : 6 * vPosS.toReal * X ≤ 6 * v * X :=
              mul_le_mul_of_nonneg_right (by linarith only [hvPos_le]) hX_pos.le
            linarith only [hdel_le, hbar, h1, h2]
          have hlin_pos : 0 < 2 * zHiS.toReal * X - 6 * vPosS.toReal := by
            have h1 : 0 < X * (zHiS.toReal * X - 6 * vPosS.toReal) := by
              have hid : X * (zHiS.toReal * X - 6 * vPosS.toReal) =
                  zHiS.toReal * X ^ 2 - 6 * vPosS.toReal * X := by ring
              rw [hid]; linarith only [hdel_pos, hquad_ge]
            have h2 : 0 < zHiS.toReal * X - 6 * vPosS.toReal :=
              pos_of_mul_pos_right h1 hX_pos.le
            nlinarith only [h2, hzHi_pos, hX_pos]
          have hsixV_mem : sixV.mem (6 * vPosS.toReal) := by
            simpa [sixV] using DInterval.mem_mulNat 6 (ptDI_memG vPosS)
          have hrad_mem : radI.mem ((6 * vPosS.toReal) ^ 2 + 4 * zHiS.toReal * deltaI.lo.toReal) := by
            have hm := DInterval.mem_add (DInterval.mem_sq hsixV_mem)
              (DInterval.mem_mul (DInterval.mem_mulNat 4 (ptDI_memG zHiS)) (ptDI_memG deltaI.lo))
            push_cast at hm; exact hm
          have hsq_mem := DInterval.mem_sqrtChecked hsq hrad_mem
          have hsq_le : sqI.lo.toReal ≤ 2 * zHiS.toReal * X - 6 * vPosS.toReal := by
            have h1 : (6 * vPosS.toReal) ^ 2 + 4 * zHiS.toReal * deltaI.lo.toReal ≤
                (2 * zHiS.toReal * X - 6 * vPosS.toReal) ^ 2 := by
              have hid : (2 * zHiS.toReal * X - 6 * vPosS.toReal) ^ 2 =
                  (6 * vPosS.toReal) ^ 2 + 4 * zHiS.toReal * (zHiS.toReal * X ^ 2 - 6 * vPosS.toReal * X) := by
                ring
              rw [hid]
              have hm4 := mul_le_mul_of_nonneg_left hquad_ge (by positivity : 0 ≤ 4 * zHiS.toReal)
              linarith only [hm4]
            calc sqI.lo.toReal
                ≤ Real.sqrt ((6 * vPosS.toReal) ^ 2 + 4 * zHiS.toReal * deltaI.lo.toReal) := hsq_mem.1
              _ ≤ Real.sqrt ((2 * zHiS.toReal * X - 6 * vPosS.toReal) ^ 2) := Real.sqrt_le_sqrt h1
              _ = 2 * zHiS.toReal * X - 6 * vPosS.toReal := Real.sqrt_sq hlin_pos.le
          have hdiv_mem := DInterval.mem_divPos h2z_pg
            (DInterval.mem_add hsixV_mem (ptDI_memG sqI.lo)) h2z_mem
          have hquot_le : (6 * vPosS.toReal + sqI.lo.toReal) / (2 * zHiS.toReal) ≤ X := by
            rw [div_le_iff₀ (by positivity)]
            linarith only [hsq_le]
          exact hdiv_mem.1.trans hquot_le
      · simp only [h2z_pg, Bool.not_false, ↓reduceIte, SInt.toReal_zero]
        exact ⟨le_rfl, hX_pos.le⟩
    · simp only [hdel_b, Bool.not_false, ↓reduceIte, SInt.toReal_zero]
      exact ⟨le_rfl, hX_pos.le⟩
  · simp only [hb_pos_b, Bool.not_false, ↓reduceIte, SInt.toReal_zero]
    exact ⟨le_rfl, hX_pos.le⟩

/-- Soundness of `computeGenGapEndpointsDI` for both `.empty` (contradiction) and `.ok ep`. -/
theorem computeGenGapEndpointsDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rNegTrue rPosTrue : ℝ} {RposI RnegI : DInterval}
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    {plS puS mlS muS asl0S asu0S asl1S asu1S bsl0S bsl1S rlS ruS guS dEffHiS : SInt}
    (hpl_pos : 0 < plS.toReal) (hpu_lt1 : puS.toReal < 1)
    (hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0_lo : bsl0S.toReal ≤ posThirdMoment P)
    (hb1_lo : bsl1S.toReal ≤ negThirdMoment P)
    (hrl_nn : 0 ≤ rlS.toReal) (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hγ_hi : thirdSignedMoment P ≤ guS.toReal)
    (hD_le : supportGapDefect P ≤ dEffHiS.toReal)
    {res : GenGapEpResult}
    (hcomp : computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsl1S rlS guS RposI RnegI dEffHiS = some res) :
    match res with
    | .empty => False
    | .ok ep =>
      ∃ g : BoundedSupportGap P,
        g.left < 0 ∧ 0 < g.right ∧
        0 ≤ ep.Al0S.toReal ∧ ep.Al0S.toReal ≤ -g.left ∧ -g.left ≤ ep.AuS.toReal ∧
        0 ≤ ep.Bl0S.toReal ∧ ep.Bl0S.toReal ≤ g.right ∧ g.right ≤ ep.BuS.toReal ∧
        0 ≤ ep.mqLoS.toReal ∧
        ep.mqLoS.toReal ≤ halfAbsMean P *
          (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
            Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 ∧
        ep.mqLoS.toReal ≤ supportGapDefect P ∧
        0 ≤ ep.doutS.toReal ∧
        (Real.sqrt 10 - 1) * centralTPos P g.right +
          (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ ep.doutS.toReal := by
  unfold computeGenGapEndpointsDI at hcomp
  dsimp only at hcomp
  obtain ⟨hsp_b, hcomp⟩ := guard_none_eq_someG hcomp
  obtain ⟨hguards, hcomp⟩ := guard_none_eq_someG hcomp
  simp only [Bool.and_eq_true] at hguards
  rcases hguards with ⟨⟨⟨⟨hdenA_pg, hdenB_pg⟩, _hsigM1_pg⟩, _hsigP1_pg⟩, hml_pos_b⟩
  have hml_pos := sint_blt_zeroG hml_pos_b
  set oneI := DInterval.ofNat 1
  set denSigM1 := DInterval.sub (ptDI002 sigma10DI.lo) oneI
  set denSigP1 := DInterval.add (ptDI002 sigma10DI.lo) oneI
  set spMaxS := SInt.max (DInterval.mul denSigM1 (ptDI002 rlS)).lo
    (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS)).lo
  set sp_S := (DInterval.sub (ptDI002 spMaxS) (ptDI002 dEffHiS)).lo
  have hsp_pos : 0 < sp_S.toReal := sint_blt_zeroG hsp_b
  have hsig_lo1 : 1 < sigma10DI.lo.toReal := sigma10DI_lo_gt_one
  have hsig_mem := mem_sigma10DI
  have hγ_lt_ρ : thirdSignedMoment P < thirdAbsoluteMoment P := by
    have hsum := posThirdMoment_add_negThirdMoment hP
    have hsub := posThirdMoment_sub_negThirdMoment hP
    have hbn_pos := hP.pos_and_neg_thirdMoment_pos.2
    linarith only [hsum, hsub, hbn_pos]
  have hspMax_le : spMaxS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P := by
    dsimp [spMaxS]; rw [SInt.toReal_max]
    refine max_le ?_ ?_
    · have hm := (DInterval.mem_mul (DInterval.mem_sub (ptDI_memG sigma10DI.lo) mem_one_natG)
        (ptDI_memG rlS)).1
      have h1 : (sigma10DI.lo.toReal - 1) * rlS.toReal ≤ (Real.sqrt 10 - 1) * thirdAbsoluteMoment P :=
        mul_le_mul (by linarith only [hsig_mem.1]) hρ.1 hrl_nn (by linarith only [hsig_lo1, hsig_mem.1])
      linarith only [hm, h1, hγ_lt_ρ]
    · have hm := (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG sigma10DI.lo) (ptDI_memG rlS))
        (ptDI_memG guS)).1
      have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
        mul_le_mul hsig_mem.1 hρ.1 hrl_nn (Real.sqrt_nonneg 10)
      linarith only [hm, h1, hγ_hi]
  have hsp_le : sp_S.toReal ≤
      Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - dEffHiS.toReal := by
    have hm := (DInterval.mem_sub (ptDI_memG spMaxS) (ptDI_memG dEffHiS)).1
    linarith only [hm, hspMax_le]
  obtain ⟨g, hgL, hgR, hA_lo0, hA_hi, hB_lo0, hB_hi, _, _⟩ :=
    hP.central_gap_licensed_bounds hsupp hpl_pos hpu_lt1 hpb hml_pos hm
      ha0.2 ha1.2 (le_rfl : posThirdMoment P ≤ posThirdMoment P)
      (le_rfl : negThirdMoment P ≤ negThirdMoment P)
      hrl_nn hρ hsig_lo1 hsig_mem.1 hD_le hsp_pos hsp_le
  obtain ⟨hTp_nn, hTn_nn, hbarB, hbarA, houter_le, _⟩ :=
    hP.central_gap_raw_outer_and_barriers g hgL hgR hsupp hm.2 hrl_nn hρ
  have hml_pg : (ptDI002 mlS).posGuard = true := (DInterval.posGuard_iff _).mpr hml_pos
  set AuS := SInt.min RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi
  set BuS := SInt.min RposI.hi (DInterval.divPos (ptDI002 asu0S) (ptDI002 mlS)).hi
  have hAu_ge : -g.left ≤ AuS.toReal := by
    dsimp [AuS]; rw [SInt.toReal_min]
    exact hA_hi.trans (min_le_min hRneg_mem.2
      (DInterval.mem_divPos hml_pg (ptDI_memG asu1S) (ptDI_memG mlS)).2)
  have hBu_ge : g.right ≤ BuS.toReal := by
    dsimp [BuS]; rw [SInt.toReal_min]
    exact hB_hi.trans (min_le_min hRpos_mem.2
      (DInterval.mem_divPos hml_pg (ptDI_memG asu0S) (ptDI_memG mlS)).2)
  set denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
  set denB := DInterval.mulNat 6 (ptDI002 puS)
  have hm6A : denA.mem (6 * (1 - plS.toReal)) := by
    simpa [denA, oneI] using DInterval.mem_mulNat 6 (DInterval.mem_sub mem_one_natG (ptDI_memG plS))
  have hm6B : denB.mem (6 * puS.toReal) := by
    simpa [denB] using DInterval.mem_mulNat 6 (ptDI_memG puS)
  set wuPosI := DInterval.sub (ptDI002 sigma10DI.hi) oneI
  set wuNegI := DInterval.add (ptDI002 sigma10DI.hi) oneI
  have hwlP_m : denSigM1.mem (sigma10DI.lo.toReal - 1) :=
    DInterval.mem_sub (ptDI_memG sigma10DI.lo) mem_one_natG
  have hwuP_m : wuPosI.mem (sigma10DI.hi.toReal - 1) :=
    DInterval.mem_sub (ptDI_memG sigma10DI.hi) mem_one_natG
  have hwlN_m : denSigP1.mem (sigma10DI.lo.toReal + 1) :=
    DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_one_natG
  have hwuN_m : wuNegI.mem (sigma10DI.hi.toReal + 1) :=
    DInterval.mem_add (ptDI_memG sigma10DI.hi) mem_one_natG
  obtain ⟨ha_pos_real, han_pos_real⟩ := hP.pos_and_neg_secondMoment_pos
  have hbarB' : (Real.sqrt 10 - 1) * posThirdMoment P + 6 * posSecondMoment P * g.right -
      ((Real.sqrt 10 - 1) + 6) * halfAbsMean P * g.right ^ 2 ≤ supportGapDefect P := by
    convert hbarB using 1; ring
  have hbarA' : (Real.sqrt 10 + 1) * negThirdMoment P + 6 * negSecondMoment P * (-g.left) -
      ((Real.sqrt 10 + 1) + 6) * halfAbsMean P * (-g.left) ^ 2 ≤ supportGapDefect P := by
    convert hbarA using 1; ring
  obtain ⟨hqA_nn, hqA_le⟩ := quadGapLowerSInt_sound (neg_pos.mpr hgL) han_pos_real ha1.1 hb1_lo
    (by linarith only [hsig_lo1]) hwlN_m hwuN_m
    ⟨by linarith only [hsig_mem.1], by linarith only [hsig_mem.2]⟩
    hP.halfAbsMean_pos hm.2 hD_le hbarA'
  obtain ⟨hqB_nn, hqB_le⟩ := quadGapLowerSInt_sound hgR ha_pos_real ha0.1 hb0_lo
    (by linarith only [hsig_lo1]) hwlP_m hwuP_m
    ⟨by linarith only [hsig_mem.1], by linarith only [hsig_mem.2]⟩
    hP.halfAbsMean_pos hm.2 hD_le hbarB'
  set qAlS := quadGapLowerSInt asl1S bsl1S denSigP1 wuNegI muS dEffHiS
  set qBlS := quadGapLowerSInt asl0S bsl0S denSigM1 wuPosI muS dEffHiS
  set Al0S := SInt.max (DInterval.divPos (ptDI002 sp_S) denA).lo qAlS
  set Bl0S := SInt.max (DInterval.divPos (ptDI002 sp_S) denB).lo qBlS
  have hAl0_nn : 0 ≤ Al0S.toReal := by
    dsimp [Al0S]; rw [SInt.toReal_max]; exact hqA_nn.trans (le_max_right _ _)
  have hBl0_nn : 0 ≤ Bl0S.toReal := by
    dsimp [Bl0S]; rw [SInt.toReal_max]; exact hqB_nn.trans (le_max_right _ _)
  have hAl0_le : Al0S.toReal ≤ -g.left := by
    dsimp [Al0S]; rw [SInt.toReal_max]
    exact max_le ((DInterval.mem_divPos hdenA_pg (ptDI_memG sp_S) hm6A).1.trans hA_lo0) hqA_le
  have hBl0_le : Bl0S.toReal ≤ g.right := by
    dsimp [Bl0S]; rw [SInt.toReal_max]
    exact max_le ((DInterval.mem_divPos hdenB_pg (ptDI_memG sp_S) hm6B).1.trans hB_lo0) hqB_le
  by_cases hinv : (SInt.blt AuS Al0S || SInt.blt BuS Bl0S) = true
  · simp only [hinv, ↓reduceIte, Option.some.injEq] at hcomp
    subst hcomp
    simp only [Bool.or_eq_true] at hinv
    rcases hinv with hltA | hltB
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hltA
      linarith only [hlt, hAl0_le, hAu_ge]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hltB
      linarith only [hlt, hBl0_le, hBu_ge]
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hcomp
    cases hs1 : DInterval.sqrtChecked denSigP1 with
    | none => rw [hs1] at hcomp; simp at hcomp
    | some sq_p1 =>
      rw [hs1] at hcomp
      cases hs2 : DInterval.sqrtChecked denSigM1 with
      | none => rw [hs2] at hcomp; simp at hcomp
      | some sq_m1 =>
        rw [hs2] at hcomp
        cases hs3 : DInterval.sqrtChecked wuNegI with
        | none => rw [hs3] at hcomp; simp at hcomp
        | some su_p1 =>
          rw [hs3] at hcomp
          cases hs4 : DInterval.sqrtChecked wuPosI with
          | none => rw [hs4] at hcomp; simp at hcomp
          | some su_m1 =>
            rw [hs4] at hcomp; dsimp only at hcomp
            have hsq_p1 := DInterval.mem_sqrtChecked hs1 hwlN_m
            have hsq_m1 := DInterval.mem_sqrtChecked hs2 hwlP_m
            have hsu_p1 := DInterval.mem_sqrtChecked hs3 hwuN_m
            have hsu_m1 := DInterval.mem_sqrtChecked hs4 hwuP_m
            set q1 := (DInterval.sub (DInterval.mul (ptDI002 sq_p1.lo) (ptDI002 Al0S))
              (DInterval.mul (ptDI002 su_m1.hi) (ptDI002 BuS))).lo
            set q2 := (DInterval.sub (DInterval.mul (ptDI002 sq_m1.lo) (ptDI002 Bl0S))
              (DInterval.mul (ptDI002 su_p1.hi) (ptDI002 AuS))).lo
            set qMax := SInt.maxZero (SInt.max q1 q2)
            set qmS := (DInterval.sq (ptDI002 qMax)).lo
            set mqLoS := (DInterval.mul (ptDI002 mlS) (ptDI002 qmS)).lo
            set doutS := (DInterval.sub (ptDI002 dEffHiS) (ptDI002 mqLoS)).hi
            have hq1_le : q1.toReal ≤
                Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
                  Real.sqrt (Real.sqrt 10 - 1) * g.right := by
              have hm_q := (DInterval.mem_sub
                (DInterval.mem_mul (ptDI_memG sq_p1.lo) (ptDI_memG Al0S))
                (DInterval.mem_mul (ptDI_memG su_m1.hi) (ptDI_memG BuS))).1
              have ht1 : sq_p1.lo.toReal * Al0S.toReal ≤ Real.sqrt (Real.sqrt 10 + 1) * (-g.left) := by
                have hsp_le_s : sq_p1.lo.toReal ≤ Real.sqrt (Real.sqrt 10 + 1) :=
                  hsq_p1.1.trans (Real.sqrt_le_sqrt (by linarith only [hsig_mem.1]))
                rcases le_or_gt 0 sq_p1.lo.toReal with h0 | hneg
                · exact mul_le_mul hsp_le_s hAl0_le hAl0_nn (Real.sqrt_nonneg _)
                · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hAl0_nn).trans
                    (mul_nonneg (Real.sqrt_nonneg _) (neg_pos.mpr hgL).le)
              have ht2 : Real.sqrt (Real.sqrt 10 - 1) * g.right ≤ su_m1.hi.toReal * BuS.toReal :=
                mul_le_mul ((Real.sqrt_le_sqrt (by linarith only [hsig_mem.2])).trans hsu_m1.2)
                  hBu_ge hgR.le ((Real.sqrt_nonneg _).trans hsu_m1.2)
              linarith only [hm_q, ht1, ht2]
            have hq2_le : q2.toReal ≤
                -(Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
                  Real.sqrt (Real.sqrt 10 - 1) * g.right) := by
              have hm_q := (DInterval.mem_sub
                (DInterval.mem_mul (ptDI_memG sq_m1.lo) (ptDI_memG Bl0S))
                (DInterval.mem_mul (ptDI_memG su_p1.hi) (ptDI_memG AuS))).1
              have ht1 : sq_m1.lo.toReal * Bl0S.toReal ≤ Real.sqrt (Real.sqrt 10 - 1) * g.right := by
                have hsm_le_s : sq_m1.lo.toReal ≤ Real.sqrt (Real.sqrt 10 - 1) :=
                  hsq_m1.1.trans (Real.sqrt_le_sqrt (by linarith only [hsig_mem.1]))
                rcases le_or_gt 0 sq_m1.lo.toReal with h0 | hneg
                · exact mul_le_mul hsm_le_s hBl0_le hBl0_nn (Real.sqrt_nonneg _)
                · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hBl0_nn).trans
                    (mul_nonneg (Real.sqrt_nonneg _) hgR.le)
              have ht2 : Real.sqrt (Real.sqrt 10 + 1) * (-g.left) ≤ su_p1.hi.toReal * AuS.toReal :=
                mul_le_mul ((Real.sqrt_le_sqrt (by linarith only [hsig_mem.2])).trans hsu_p1.2)
                  hAu_ge (neg_pos.mpr hgL).le ((Real.sqrt_nonneg _).trans hsu_p1.2)
              linarith only [hm_q, ht1, ht2]
            have hqMax_nn : 0 ≤ qMax.toReal := by
              dsimp [qMax]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
            have hqMax_le : qMax.toReal ≤
                |Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
                  Real.sqrt (Real.sqrt 10 - 1) * g.right| := by
              dsimp [qMax]; rw [SInt.toReal_maxZero, SInt.toReal_max]
              exact max_le (abs_nonneg _)
                (max_le (hq1_le.trans (le_abs_self _)) (hq2_le.trans (neg_le_abs _)))
            have hqm_nn_di : NonnegDI (ptDI002 qmS) := by
              have hsq_nn := nonnegDI_sq_any (ptDI002 qMax)
              exact ⟨hsq_nn.1, hsq_nn.1⟩
            have hqm_nn : 0 ≤ qmS.toReal := hqm_nn_di.lo_nonneg
            have hqm_le : qmS.toReal ≤
                (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
                  Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 := by
              have h1 := pow_le_pow_left₀ hqMax_nn hqMax_le 2
              rw [sq_abs] at h1
              exact (DInterval.mem_sq (ptDI_memG qMax)).1.trans h1
            have hmq_nn : 0 ≤ mqLoS.toReal :=
              (nonnegDI_mul (nonnegDI_pt_of_pos hml_pos) hqm_nn_di).lo_nonneg
            have hmq_le : mqLoS.toReal ≤ halfAbsMean P *
                (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
                  Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 :=
              (DInterval.mem_mul (ptDI_memG mlS) (ptDI_memG qmS)).1.trans
                (mul_le_mul hm.1 hqm_le hqm_nn hP.halfAbsMean_pos.le)
            have hout_nn : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P g.right +
                (Real.sqrt 10 + 1) * centralTNeg P (-g.left) :=
              add_nonneg (mul_nonneg (by linarith only [hsig_lo1, hsig_mem.1]) hTp_nn)
                (mul_nonneg (by linarith only [hsig_lo1, hsig_mem.1]) hTn_nn)
            have hmq_le_D : mqLoS.toReal ≤ supportGapDefect P := by
              linarith only [hout_nn, houter_le, hmq_le]
            have hdout_ge : (Real.sqrt 10 - 1) * centralTPos P g.right +
                (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ doutS.toReal := by
              have hm_d := (DInterval.mem_sub (ptDI_memG dEffHiS) (ptDI_memG mqLoS)).2
              linarith only [houter_le, hD_le, hmq_le, hm_d]
            have hdout_nn : 0 ≤ doutS.toReal := hout_nn.trans hdout_ge
            by_cases hdout_neg : SInt.blt doutS SInt.zero = true
            · simp only [hdout_neg, ↓reduceIte, Option.some.injEq] at hcomp
              subst hcomp
              linarith only [sint_blt_negG hdout_neg, hdout_nn]
            · simp only [hdout_neg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcomp
              subst hcomp
              exact ⟨g, hgL, hgR, hAl0_nn, hAl0_le, hAu_ge, hBl0_nn, hBl0_le, hBu_ge,
                hmq_nn, hmq_le, hmq_le_D, hdout_nn, hdout_ge⟩

/-! ### 3.1. Shared Cell Moment, Support-Ray, and Hankel Enclosures -/

private theorem gen_box_scalars_and_rays
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} (hbv : box.valid = true)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    let oneI := DInterval.ofNat 1
    let rlS := (DInterval.ofURat box.rl).lo
    let ruS := (DInterval.ofURat box.ru).hi
    let blS := (DInterval.ofSRat box.bl).lo
    let buS := (DInterval.ofSRat box.bu).hi
    let glS := (DInterval.ofSRat box.gl).lo
    let guS := (DInterval.ofSRat box.gu).hi
    let ml0S := (DInterval.ofURat box.ml).lo
    let muS := (DInterval.ofURat box.mu).hi
    let RnegI := selectGenCellRnegDI g.negRays blS g.RnegFbI
    let RposI := selectGenCellRposDI g.posRays buS g.RposFbI
    let asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
    let asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
    let asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
    let asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
    let bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
    let bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
    let bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
    let bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
    let bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
    thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal ∧
    signedSecondMoment P ∈ Icc blS.toReal buS.toReal ∧
    thirdSignedMoment P ∈ Icc glS.toReal guS.toReal ∧
    halfAbsMean P ∈ Icc ml0S.toReal muS.toReal ∧
    posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal ∧
    negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal ∧
    posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal ∧
    negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal ∧
    0 ≤ bminS.toReal ∧ bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 ∧
    (∃ rNegTrue rPosTrue : ℝ,
      RnegI.mem rNegTrue ∧ RposI.mem rPosTrue ∧
      0 < rNegTrue ∧ 0 < rPosTrue ∧
      (∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-rNegTrue) rPosTrue) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)) := by
  dsimp only
  have hP := hhyp.std
  unfold Box4.valid at hbv
  simp only [Bool.and_eq_true] at hbv
  rcases hbv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
    _⟩, _⟩, _⟩, _⟩
  rcases hmem with ⟨hρ, hβ, hγ, hm⟩
  have hρ' : thirdAbsoluteMoment P ∈ Icc (DInterval.ofURat box.rl).lo.toReal
      (DInterval.ofURat box.ru).hi.toReal :=
    ⟨(DInterval.mem_ofURat hrl_v).1.trans hρ.1, hρ.2.trans (DInterval.mem_ofURat hru_v).2⟩
  have hβ' : signedSecondMoment P ∈ Icc (DInterval.ofSRat box.bl).lo.toReal
      (DInterval.ofSRat box.bu).hi.toReal :=
    ⟨(DInterval.mem_ofSRat hbl_v).1.trans hβ.1, hβ.2.trans (DInterval.mem_ofSRat hbu_v).2⟩
  have hγ' : thirdSignedMoment P ∈ Icc (DInterval.ofSRat box.gl).lo.toReal
      (DInterval.ofSRat box.gu).hi.toReal :=
    ⟨(DInterval.mem_ofSRat hgl_v).1.trans hγ.1, hγ.2.trans (DInterval.mem_ofSRat hgu_v).2⟩
  have hm' : halfAbsMean P ∈ Icc (DInterval.ofURat box.ml).lo.toReal
      (DInterval.ofURat box.mu).hi.toReal :=
    ⟨(DInterval.mem_ofURat hml_v).1.trans hm.1, hm.2.trans (DInterval.mem_ofURat hmu_v).2⟩
  set blS := (DInterval.ofSRat box.bl).lo
  set buS := (DInterval.ofSRat box.bu).hi
  set rlS := (DInterval.ofURat box.rl).lo
  set ruS := (DInterval.ofURat box.ru).hi
  set glS := (DInterval.ofSRat box.gl).lo
  set guS := (DInterval.ofSRat box.gu).hi
  have hap_eq := posSecondMoment_eq hP
  have han_eq := negSecondMoment_eq hP
  have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
    linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
  have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
    linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
  have hasl0 := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptDI_memG blS)) (by decide : 1 ≤ 2)).1
  have hasu0 := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptDI_memG buS)) (by decide : 1 ≤ 2)).2
  have hasl1 := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptDI_memG buS)) (by decide : 1 ≤ 2)).1
  have hasu1 := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptDI_memG blS)) (by decide : 1 ≤ 2)).2
  have hbsl0 := (DInterval.mem_divNat (DInterval.mem_add (ptDI_memG rlS) (ptDI_memG glS)) (by decide : 1 ≤ 2)).1
  have hbsu0 := (DInterval.mem_divNat (DInterval.mem_add (ptDI_memG ruS) (ptDI_memG guS)) (by decide : 1 ≤ 2)).2
  have hbsl1 := (DInterval.mem_divNat (DInterval.mem_sub (ptDI_memG rlS) (ptDI_memG guS)) (by decide : 1 ≤ 2)).1
  have hbsu1 := (DInterval.mem_divNat (DInterval.mem_sub (ptDI_memG ruS) (ptDI_memG glS)) (by decide : 1 ≤ 2)).2
  set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
  have hbmin_nn : 0 ≤ bminS.toReal := by
    dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 := by
    have hle_abs : bminS.toReal ≤ |signedSecondMoment P| := by
      dsimp [bminS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
      exact max_le (abs_nonneg _) (max_le (hβ'.1.trans (le_abs_self _))
        ((neg_le_neg hβ'.2).trans (neg_le_abs _)))
    have h1 := pow_le_pow_left₀ hbmin_nn hle_abs 2
    rwa [sq_abs] at h1
  rw [selectGenCellRnegDI_eq, selectGenCellRposDI_eq, hg.negRays_eq, hg.posRays_eq]
  obtain ⟨rNegTrue, hRneg_m, hrNeg_pos, hrNeg_s⟩ :=
    selectCellRnegDI_sound hP hhyp.neg_rays_ok optimalConstant_four_lt_esseenConstant.le
      hhyp.c_gt_ce hhyp.attains hhyp.rho_hi hβ'.1 hg.RnegFb_mem hg.Rneg_gt0
      (fun y hy => (hhyp.supp_fb y hy).1)
  obtain ⟨rPosTrue, hRpos_m, hrPos_pos, hrPos_s⟩ :=
    selectCellRposDI_sound hP hhyp.pos_rays_ok optimalConstant_four_lt_esseenConstant.le
      hhyp.c_gt_ce hhyp.attains hhyp.rho_hi hβ'.2 hg.RposFb_mem hg.Rpos_gt0
      (fun y hy => (hhyp.supp_fb y hy).2)
  have hsupp_ae : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact ⟨hrNeg_s y hy, hrPos_s y hy⟩
  refine ⟨hρ', hβ', hγ', hm', ?_, ?_, ?_, ?_, hbmin_nn, hbmin_sq,
    ⟨rNegTrue, rPosTrue, hRneg_m, hRpos_m, hrNeg_pos, hrPos_pos,
      fun y hy => ⟨hrNeg_s y hy, hrPos_s y hy⟩, hsupp_ae⟩⟩
  · rw [hap_eq]; push_cast at hasl0 hasu0; exact ⟨by linarith [hasl0, hβ'.1], by linarith [hasu0, hβ'.2]⟩
  · rw [han_eq]; push_cast at hasl1 hasu1; exact ⟨by linarith [hasl1, hβ'.2], by linarith [hasu1, hβ'.1]⟩
  · rw [hbp_eq]; push_cast at hbsl0 hbsu0; exact ⟨by linarith [hbsl0, hρ'.1, hγ'.1], by linarith [hbsu0, hρ'.2, hγ'.2]⟩
  · rw [hbn_eq]; push_cast at hbsl1 hbsu1; exact ⟨by linarith [hbsl1, hρ'.1, hγ'.2], by linarith [hbsu1, hρ'.2, hγ'.1]⟩

private theorem gen_box_tightened_ml_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ruS bminS ml0S asl0S asl1S bsu0S bsu1S : SInt}
    (hru_pos : 0 < ruS.toReal) (hρ_hi : thirdAbsoluteMoment P ≤ ruS.toReal)
    (hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2)
    (hml0 : ml0S.toReal ≤ halfAbsMean P)
    (ha0_lo : asl0S.toReal ≤ posSecondMoment P) (ha1_lo : asl1S.toReal ≤ negSecondMoment P)
    (hbsu0_pos : 0 < bsu0S.toReal) (hb0_hi : posThirdMoment P ≤ bsu0S.toReal)
    (hbsu1_pos : 0 < bsu1S.toReal) (hb1_hi : negThirdMoment P ≤ bsu1S.toReal) :
    let ml_rho := (DInterval.divPos (DInterval.add (DInterval.ofNat 1) (DInterval.sq (ptDI002 bminS)))
      (DInterval.mulNat 2 (ptDI002 ruS))).lo
    let ml_a0 := if SInt.ble SInt.zero asl0S then
      (DInterval.divPos (DInterval.sq (ptDI002 asl0S)) (ptDI002 bsu0S)).lo else SInt.zero
    let ml_a1 := if SInt.ble SInt.zero asl1S then
      (DInterval.divPos (DInterval.sq (ptDI002 asl1S)) (ptDI002 bsu1S)).lo else SInt.zero
    (SInt.max (SInt.max ml0S ml_rho) (SInt.max ml_a0 ml_a1)).toReal ≤ halfAbsMean P := by
  dsimp only
  have hm_pos := hP.halfAbsMean_pos
  rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_max]
  refine max_le (max_le hml0 ?_) (max_le ?_ ?_)
  · have h2pg := posGuard_mulNat_pt (by decide : 1 ≤ 2) hru_pos
    have h2m : (DInterval.mulNat 2 (ptDI002 ruS)).mem (2 * ruS.toReal) := by
      simpa using DInterval.mem_mulNat 2 (ptDI_memG ruS)
    have hnum_m := DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptDI_memG bminS))
    have hdiv := (DInterval.mem_divPos h2pg hnum_m h2m).1
    have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
    have h1b : 1 + bminS.toReal ^ 2 ≤ (2 * ruS.toReal) * halfAbsMean P := by
      have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hge
      have h2 : thirdAbsoluteMoment P * halfAbsMean P ≤ ruS.toReal * halfAbsMean P :=
        mul_le_mul_of_nonneg_right hρ_hi hm_pos.le
      linarith only [hbmin_sq, h1, h2]
    exact hdiv.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [h1b]))
  · split_ifs with ha0_nn
    · have hpg : (ptDI002 bsu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hbsu0_pos
      have hdiv := (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_memG asl0S)) (ptDI_memG bsu0S)).1
      have hsq : asl0S.toReal ^ 2 ≤ halfAbsMean P * bsu0S.toReal :=
        (pow_le_pow_left₀ (sint_ble_zeroG ha0_nn) ha0_lo 2).trans
          (hP.posSecondMoment_sq_le.trans (mul_le_mul_of_nonneg_left hb0_hi hm_pos.le))
      exact hdiv.trans ((div_le_iff₀ hbsu0_pos).mpr hsq)
    · rw [SInt.toReal_zero]; exact hm_pos.le
  · split_ifs with ha1_nn
    · have hpg : (ptDI002 bsu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hbsu1_pos
      have hdiv := (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_memG asl1S)) (ptDI_memG bsu1S)).1
      have hsq : asl1S.toReal ^ 2 ≤ halfAbsMean P * bsu1S.toReal :=
        (pow_le_pow_left₀ (sint_ble_zeroG ha1_nn) ha1_lo 2).trans
          (hP.negSecondMoment_sq_le.trans (mul_le_mul_of_nonneg_left hb1_hi hm_pos.le))
      exact hdiv.trans ((div_le_iff₀ hbsu1_pos).mpr hsq)
    · rw [SInt.toReal_zero]; exact hm_pos.le

private theorem gen_box_dist_le {ρ β γ : ℝ} {rlS ruS blS buS glS guS : SInt}
    (hrl0 : 0 ≤ rlS.toReal) (hρ : ρ ∈ Icc rlS.toReal ruS.toReal)
    (hβ : β ∈ Icc blS.toReal buS.toReal) (hγ : γ ∈ Icc glS.toReal guS.toReal) :
    let rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
      (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
    let rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
      (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
    let distS := SInt.maxZero (SInt.max
      (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
      (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
    0 ≤ distS.toReal ∧ distS.toReal ≤ |γ - ρ * β| := by
  dsimp only
  have hρ_nn : 0 ≤ ρ := hrl0.trans hρ.1
  have hrb_lo : (SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
      (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo).toReal ≤ ρ * β := by
    rw [SInt.toReal_min]
    have h1 := (DInterval.mem_mul (ptDI_memG rlS) (ptDI_memG blS)).1
    have h2 := (DInterval.mem_mul (ptDI_memG ruS) (ptDI_memG blS)).1
    have hm1 : ρ * blS.toReal ≤ ρ * β := mul_le_mul_of_nonneg_left hβ.1 hρ_nn
    by_cases hbl0 : 0 ≤ blS.toReal
    · exact (min_le_left _ _).trans (h1.trans ((mul_le_mul_of_nonneg_right hρ.1 hbl0).trans hm1))
    · exact (min_le_right _ _).trans (h2.trans
        ((mul_le_mul_of_nonpos_right hρ.2 (not_le.mp hbl0).le).trans hm1))
  have hrb_hi : ρ * β ≤ (SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
      (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi).toReal := by
    rw [SInt.toReal_max]
    have h1 := (DInterval.mem_mul (ptDI_memG rlS) (ptDI_memG buS)).2
    have h2 := (DInterval.mem_mul (ptDI_memG ruS) (ptDI_memG buS)).2
    have hm1 : ρ * β ≤ ρ * buS.toReal := mul_le_mul_of_nonneg_left hβ.2 hρ_nn
    by_cases hbu0 : 0 ≤ buS.toReal
    · exact hm1.trans ((mul_le_mul_of_nonneg_right hρ.2 hbu0).trans (h2.trans (le_max_right _ _)))
    · exact hm1.trans ((mul_le_mul_of_nonpos_right hρ.1 (not_le.mp hbu0).le).trans
        (h1.trans (le_max_left _ _)))
  set rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
    (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
  set rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
    (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
  rw [SInt.toReal_maxZero, SInt.toReal_max]
  refine ⟨le_max_left 0 _, max_le (abs_nonneg _) (max_le ?_ ?_)⟩
  · have hsub := (DInterval.mem_sub (ptDI_memG glS) (ptDI_memG rb_hiS)).1
    exact (hsub.trans (by linarith only [hγ.1, hrb_hi])).trans (le_abs_self _)
  · have hsub := (DInterval.mem_sub (ptDI_memG rb_loS) (ptDI_memG guS)).1
    exact (hsub.trans (by linarith only [hγ.2, hrb_lo])).trans (neg_le_abs _)

private theorem gen_box_prob_bounds_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hp_spec : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal)
    {rNegTrue rPosTrue : ℝ} {RposI RnegI : DInterval}
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    {mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S : SInt}
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hml0 : 0 ≤ mlS.toReal)
    (hasu0_pos : 0 < asu0S.toReal) (hasu1_pos : 0 < asu1S.toReal)
    (hDU0_pos : 0 < (DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)).hi.toReal)
    (hDU1_pos : 0 < (DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)).hi.toReal)
    (hRpos_pg : RposI.posGuard = true) (hRneg_pg : RnegI.posGuard = true) :
    let oneI := DInterval.ofNat 1
    let DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
    let DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
    let pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
    let num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
    let den_hk0 := DInterval.mul RposI (ptDI002 DU0I.hi)
    let pl_hk :=
      if den_hk0.posGuard then
        (DInterval.add (DInterval.divPos (ptDI002 mlS) RposI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
      else SInt.zero
    let plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
    let ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
    let num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
    let den_hk1 := DInterval.mul RnegI (ptDI002 DU1I.hi)
    let ql_hk :=
      if den_hk1.posGuard then
        (DInterval.add (DInterval.divPos (ptDI002 mlS) RnegI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero
    let qlS := SInt.max ql_cs ql_hk
    let puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
    (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
  dsimp only
  have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc spec.pL.toReal spec.pU.toReal := by
    rwa [← probMeasure_coe_eq_measureReal P (Ioi 0)]
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
    filter_upwards [hsupp] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
    filter_upwards [hsupp] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  set DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  have hDU0_ge : rPosTrue * asu0S.toReal - bsl0S.toReal ≤ DU0I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG asu0S)) (ptDI_memG bsl0S)).2
  have hDU1_ge : rNegTrue * asu1S.toReal - bsl1S.toReal ≤ DU1I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG asu1S)) (ptDI_memG bsl1S)).2
  have hasu0_pg : (ptDI002 asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
  have hasu1_pg : (ptDI002 asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
  have hpl_cs : (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo.toReal ≤
      (P : Measure ℝ).real (Ioi 0) := by
    have hm_div := (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptDI_memG mlS)) (ptDI_memG asu0S)).1
    have hcs : mlS.toReal ^ 2 / asu0S.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
      rw [div_le_iff₀ hasu0_pos]
      have h1 : mlS.toReal ^ 2 ≤ halfAbsMean P ^ 2 := pow_le_pow_left₀ hml0 hm.1 2
      have h2 := hP.halfAbsMean_sq_le_pos_prob_mul_second
      have h3 : (P : Measure ℝ).real (Ioi 0) * posSecondMoment P ≤
          (P : Measure ℝ).real (Ioi 0) * asu0S.toReal :=
        mul_le_mul_of_nonneg_left ha0.2 measureReal_nonneg
      linarith only [h1, h2, h3]
    exact hm_div.trans hcs
  set num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set den_hk0 := DInterval.mul RposI (ptDI002 DU0I.hi)
  have hpl_hk : (if den_hk0.posGuard then
      (DInterval.add (DInterval.divPos (ptDI002 mlS) RposI)
        (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
      else SInt.zero).toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
    split_ifs with hpg
    · have hp_hk := hhk0.2.2.2.2.1 DU0I.hi.toReal hDU0_pos hDU0_ge
      have hnum_le : num_hk0.toReal ≤ max 0 (rPosTrue * mlS.toReal - asu0S.toReal) := by
        dsimp [num_hk0]; rw [SInt.toReal_maxZero]
        exact max_le_max le_rfl
          (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG mlS)) (ptDI_memG asu0S)).1
      have hsq_le : num_hk0.toReal ^ 2 ≤ (max 0 (rPosTrue * mlS.toReal - asu0S.toReal)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [num_hk0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
      have hden_mem : den_hk0.mem (rPosTrue * DU0I.hi.toReal) :=
        DInterval.mem_mul hRpos_mem (ptDI_memG DU0I.hi)
      have hterm := DInterval.mem_add
        (DInterval.mem_divPos hRpos_pg (ptDI_memG mlS) hRpos_mem)
        (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_memG num_hk0)) hden_mem)
      have hdiv_le : num_hk0.toReal ^ 2 / (rPosTrue * DU0I.hi.toReal) ≤
          (max 0 (rPosTrue * mlS.toReal - asu0S.toReal)) ^ 2 / (rPosTrue * DU0I.hi.toReal) :=
        div_le_div_of_nonneg_right hsq_le (mul_pos hhk0.1 hDU0_pos).le
      linarith only [hterm.1, hdiv_le, hp_hk]
    · rw [SInt.toReal_zero]; exact measureReal_nonneg
  have hql_cs : (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo.toReal ≤
      (P : Measure ℝ).real (Iio 0) := by
    have hm_div := (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptDI_memG mlS)) (ptDI_memG asu1S)).1
    have hcs : mlS.toReal ^ 2 / asu1S.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
      rw [div_le_iff₀ hasu1_pos]
      have h1 : mlS.toReal ^ 2 ≤ halfAbsMean P ^ 2 := pow_le_pow_left₀ hml0 hm.1 2
      have h2 := hP.halfAbsMean_sq_le_neg_prob_mul_second
      have h3 : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤
          (P : Measure ℝ).real (Iio 0) * asu1S.toReal :=
        mul_le_mul_of_nonneg_left ha1.2 measureReal_nonneg
      linarith only [h1, h2, h3]
    exact hm_div.trans hcs
  set num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set den_hk1 := DInterval.mul RnegI (ptDI002 DU1I.hi)
  have hql_hk : (if den_hk1.posGuard then
      (DInterval.add (DInterval.divPos (ptDI002 mlS) RnegI)
        (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero).toReal ≤ (P : Measure ℝ).real (Iio 0) := by
    split_ifs with hpg
    · have hq_hk := hhk1.2.2.2.2.1 DU1I.hi.toReal hDU1_pos hDU1_ge
      have hnum_le : num_hk1.toReal ≤ max 0 (rNegTrue * mlS.toReal - asu1S.toReal) := by
        dsimp [num_hk1]; rw [SInt.toReal_maxZero]
        exact max_le_max le_rfl
          (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG mlS)) (ptDI_memG asu1S)).1
      have hsq_le : num_hk1.toReal ^ 2 ≤ (max 0 (rNegTrue * mlS.toReal - asu1S.toReal)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [num_hk1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
      have hden_mem : den_hk1.mem (rNegTrue * DU1I.hi.toReal) :=
        DInterval.mem_mul hRneg_mem (ptDI_memG DU1I.hi)
      have hterm := DInterval.mem_add
        (DInterval.mem_divPos hRneg_pg (ptDI_memG mlS) hRneg_mem)
        (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_memG num_hk1)) hden_mem)
      have hdiv_le : num_hk1.toReal ^ 2 / (rNegTrue * DU1I.hi.toReal) ≤
          (max 0 (rNegTrue * mlS.toReal - asu1S.toReal)) ^ 2 / (rNegTrue * DU1I.hi.toReal) :=
        div_le_div_of_nonneg_right hsq_le (mul_pos hhk1.1 hDU1_pos).le
      linarith only [hterm.1, hdiv_le, hq_hk]
    · rw [SInt.toReal_zero]; exact measureReal_nonneg
  have hp_add_q : (P : Measure ℝ).real (Ioi 0) + (P : Measure ℝ).real (Iio 0) ≤ 1 := by
    have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith only [hmono, hcompl]
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_max, SInt.toReal_max]
    exact max_le (hg.pL_lo_le.trans hp_real.1) (max_le hpl_cs hpl_hk)
  · rw [SInt.toReal_min]
    refine le_min (hp_real.2.trans hg.pU_hi_ge) ?_
    set qlS := SInt.max (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
      (if den_hk1.posGuard then
        (DInterval.add (DInterval.divPos (ptDI002 mlS) RnegI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero)
    have hql_le : qlS.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
      dsimp [qlS]; rw [SInt.toReal_max]; exact max_le hql_cs hql_hk
    have hsub := (DInterval.mem_sub mem_one_natG (ptDI_memG qlS)).2
    linarith only [hp_add_q, hql_le, hsub]

private theorem gen_box_fourthMoment_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rNegTrue rPosTrue : ℝ} {RposI RnegI : DInterval}
    (hrNeg_pos : 0 < rNegTrue) (hrPos_pos : 0 < rPosTrue)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hdenR_pg : (DInterval.add ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
      (DInterval.ofURat ⟨1, 2⟩)).posGuard = true)
    {rlS ruS glS guS mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S : SInt}
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hdenm0_pos : 0 < (DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)).hi.toReal)
    (hdenm1_pos : 0 < (DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)).hi.toReal) :
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
    let RmaxI : DInterval := ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
    let K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) (DInterval.add RmaxI halfI)
    let denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
    let denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
    let DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
    let DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
    let corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
    let corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
    let c4u0S := (DInterval.sub (DInterval.mul RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi
    let c4u1S := (DInterval.sub (DInterval.mul RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi
    let MradS := SInt.min (DInterval.mul RmaxI (ptDI002 ruS)).hi
      (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
    let diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
    let Mc_hankS := (DInterval.sub
      (DInterval.divNat
        (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptDI002 ruS)) diffTermI) 2)
      (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
    let McS := SInt.min MradS Mc_hankS
    posFourthMoment P ≤ c4u0S.toReal ∧
      negFourthMoment P ≤ c4u1S.toReal ∧
      compensatedRadialM4 (max rPosTrue rNegTrue) ruS.toReal ≤ MradS.toReal ∧
      fourthMoment P ≤ McS.toReal := by
  dsimp only
  set rMaxTrue := max rPosTrue rNegTrue
  have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rMaxTrue := by
    dsimp [rMaxTrue]; rw [max_comm]
    exact ae_abs_le_max_of_ae_mem_Icc hsupp
  have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
    filter_upwards [hsupp] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
    filter_upwards [hsupp] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  set RmaxI : DInterval := ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
  have hRmax_mem : RmaxI.mem rMaxTrue := mem_maxDI_G hRpos_mem hRneg_mem
  have hdenR_mem := DInterval.mem_add hRmax_mem mem_half_uratG
  have hK4_mem : (DInterval.divPos (DInterval.sq (DInterval.add RmaxI (DInterval.ofNat 1)))
      (DInterval.add RmaxI (DInterval.ofURat ⟨1, 2⟩))).mem ((rMaxTrue + 1) ^ 2 / (rMaxTrue + 1 / 2)) :=
    DInterval.mem_divPos hdenR_pg (DInterval.mem_sq (DInterval.mem_add hRmax_mem mem_one_natG)) hdenR_mem
  set denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
  set DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
  set DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
  set corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
  set corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
  have hdenm0_pg : (ptDI002 denm0I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hdenm0_pos
  have hdenm1_pg : (ptDI002 denm1I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hdenm1_pos
  have hdenm0_ge : rPosTrue * muS.toReal - asl0S.toReal ≤ denm0I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG muS)) (ptDI_memG asl0S)).2
  have hdenm1_ge : rNegTrue * muS.toReal - asl1S.toReal ≤ denm1I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG muS)) (ptDI_memG asl1S)).2
  have hcorr0_le : corr0S.toReal ≤
      (max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal)) ^ 2 / denm0I.hi.toReal := by
    have hdl : DL0_lo.toReal ≤ max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal) := by
      dsimp [DL0_lo]; rw [SInt.toReal_maxZero]
      exact max_le_max le_rfl
        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG asl0S)) (ptDI_memG bsu0S)).1
    have hsq : DL0_lo.toReal ^ 2 ≤ (max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [DL0_lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
    exact (DInterval.mem_divPos hdenm0_pg (DInterval.mem_sq (ptDI_memG DL0_lo))
      (ptDI_memG denm0I.hi)).1.trans (div_le_div_of_nonneg_right hsq hdenm0_pos.le)
  have hcorr1_le : corr1S.toReal ≤
      (max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal)) ^ 2 / denm1I.hi.toReal := by
    have hdl : DL1_lo.toReal ≤ max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal) := by
      dsimp [DL1_lo]; rw [SInt.toReal_maxZero]
      exact max_le_max le_rfl
        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG asl1S)) (ptDI_memG bsu1S)).1
    have hsq : DL1_lo.toReal ^ 2 ≤ (max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [DL1_lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
    exact (DInterval.mem_divPos hdenm1_pg (DInterval.mem_sq (ptDI_memG DL1_lo))
      (ptDI_memG denm1I.hi)).1.trans (div_le_div_of_nonneg_right hsq hdenm1_pos.le)
  obtain ⟨hc4_pos_t, hc4_pos_u⟩ := hhk0.2.2.2.2.2.1 denm0I.hi.toReal corr0S.toReal hdenm0_pos hdenm0_ge hcorr0_le
  obtain ⟨hc4_neg_t, hc4_neg_u⟩ := hhk1.2.2.2.2.2.1 denm1I.hi.toReal corr1S.toReal hdenm1_pos hdenm1_ge hcorr1_le
  have hc4u0 : posFourthMoment P ≤
      (DInterval.sub (DInterval.mul RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi.toReal :=
    hc4_pos_u.trans (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG bsu0S)) (ptDI_memG corr0S)).2
  have hc4u1 : negFourthMoment P ≤
      (DInterval.sub (DInterval.mul RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi.toReal :=
    hc4_neg_u.trans (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG bsu1S)) (ptDI_memG corr1S)).2
  have hMrad_le : compensatedRadialM4 rMaxTrue ruS.toReal ≤
      (SInt.min (DInterval.mul RmaxI (ptDI002 ruS)).hi
        (DInterval.add (DInterval.ofNat 1)
          (DInterval.mul (DInterval.divPos (DInterval.sq (DInterval.add RmaxI (DInterval.ofNat 1)))
            (DInterval.add RmaxI (DInterval.ofURat ⟨1, 2⟩)))
            (DInterval.sub (ptDI002 ruS) (DInterval.ofNat 1)))).hi).toReal := by
    unfold compensatedRadialM4; rw [SInt.toReal_min]
    exact min_le_min (DInterval.mem_mul hRmax_mem (ptDI_memG ruS)).2
      (DInterval.mem_add mem_one_natG (DInterval.mem_mul hK4_mem
        (DInterval.mem_sub (ptDI_memG ruS) mem_one_natG))).2
  have hM4_rad : fourthMoment P ≤ compensatedRadialM4 rMaxTrue ruS.toReal :=
    hP.fourthMoment_le_compensatedRadialM4 hsupp_sym hρ.2
  have hM4_hank : fourthMoment P ≤
      (DInterval.sub
        (DInterval.divNat
          (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptDI002 ruS))
            (DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩)) 2)
        (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi.toReal := by
    have hsum4 := (posFourthMoment_add_negFourthMoment h4).symm
    have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    have hlin_sum : rPosTrue * posThirdMoment P + rNegTrue * negThirdMoment P ≤
        ((rPosTrue + rNegTrue) * ruS.toReal + (rPosTrue - rNegTrue) * thirdSignedMoment P) / 2 := by
      rw [hbp_eq, hbn_eq]
      have h1 : (rPosTrue + rNegTrue) * thirdAbsoluteMoment P ≤ (rPosTrue + rNegTrue) * ruS.toReal :=
        mul_le_mul_of_nonneg_left hρ.2 (by linarith only [hrPos_pos, hrNeg_pos])
      linarith only [h1]
    have hdi := (DInterval.mem_sub
      (DInterval.mem_divNat
        (DInterval.mem_add
          (DInterval.mem_mul (DInterval.mem_add hRpos_mem hRneg_mem) (ptDI_memG ruS))
          (DInterval.mem_mul (DInterval.mem_sub hRpos_mem hRneg_mem)
            (show (⟨glS, guS⟩ : DInterval).mem (thirdSignedMoment P) from hγ)))
        (by decide : 1 ≤ 2))
      (DInterval.mem_add (ptDI_memG corr0S) (ptDI_memG corr1S))).2
    push_cast at hdi
    linarith only [hsum4, hc4_pos_t, hc4_neg_t, hlin_sum, hdi]
  refine ⟨hc4u0, hc4u1, hMrad_le, ?_⟩
  rw [SInt.toReal_min]
  exact le_min (hM4_rad.trans hMrad_le) hM4_hank

/-! ### 3.2. Cell Emptiness Soundness (`checkGenEmptyBox4_sound`) -/

set_option maxHeartbeats 1200000 in
/-- Soundness of `checkGenEmptyBox4`: no attaining maximizer `(P, H)` satisfying
`GenInitStageHyp spec rhoHi H0_ray P H` can lie in a cell with `checkGenEmptyBox4 g box = true`. -/
theorem checkGenEmptyBox4_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4}
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hemp : checkGenEmptyBox4 g box = true) : False := by
  have hP := hhyp.std
  unfold checkGenEmptyBox4 at hemp
  obtain ⟨hbv, hemp⟩ := guard_false_eq_trueG hemp
  obtain ⟨hρ, hβ, hγ, hm0, ha0, ha1, hb0, hb1, hbmin_nn, hbmin_sq,
    ⟨rNegTrue, rPosTrue, hRneg_mem, hRpos_mem, hrNeg_pos, hrPos_pos, _, hsupp⟩⟩ :=
    gen_box_scalars_and_rays hg hhyp hbv hmem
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
  set RnegI := selectGenCellRnegDI g.negRays blS g.RnegFbI
  set RposI := selectGenCellRposDI g.posRays buS g.RposFbI
  set asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
  set asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
  set asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
  set asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
  set bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
  set bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
  set bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
  set bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
  set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
  -- Positivity of `b_+, b_-, ρ`:
  rcases guard_true_orG hemp with hpos_chk | hemp
  · simp only [Bool.or_eq_true] at hpos_chk
    rcases hpos_chk with (hbs0 | hbs1) | hru0
    · have hle := (SInt.ble_iff_toReal_le _ _).mp hbs0; rw [SInt.toReal_zero] at hle
      linarith only [hle, hb0.2, hP.pos_and_neg_thirdMoment_pos.1]
    · have hle := (SInt.ble_iff_toReal_le _ _).mp hbs1; rw [SInt.toReal_zero] at hle
      linarith only [hle, hb1.2, hP.pos_and_neg_thirdMoment_pos.2]
    · have hle := (SInt.ble_iff_toReal_le _ _).mp hru0; rw [SInt.toReal_zero] at hle
      linarith only [hle, hρ.2, hP.thirdAbsoluteMoment_pos]
  have hbsu0_pos : 0 < bsu0S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.1 hb0.2
  have hbsu1_pos : 0 < bsu1S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.2 hb1.2
  have hru_pos : 0 < ruS.toReal := lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hρ.2
  -- Tightened `mlS`:
  set ml_rho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptDI002 bminS)))
    (DInterval.mulNat 2 (ptDI002 ruS))).lo
  set ml_a0 := if SInt.ble SInt.zero asl0S then
    (DInterval.divPos (DInterval.sq (ptDI002 asl0S)) (ptDI002 bsu0S)).lo else SInt.zero
  set ml_a1 := if SInt.ble SInt.zero asl1S then
    (DInterval.divPos (DInterval.sq (ptDI002 asl1S)) (ptDI002 bsu1S)).lo else SInt.zero
  set mlS := SInt.max (SInt.max ml0S ml_rho) (SInt.max ml_a0 ml_a1)
  have hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal :=
    ⟨gen_box_tightened_ml_sound hP hru_pos hρ.2 hbmin_sq hm0.1 ha0.1 ha1.1
      hbsu0_pos hb0.2 hbsu1_pos hb1.2, hm0.2⟩
  rcases guard_true_orG hemp with hmu_lt_ml | hemp
  · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hmu_lt_ml, hm.1, hm.2]
  have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc spec.pL.toReal spec.pU.toReal := by
    simpa only [← probMeasure_coe_eq_measureReal P (Ioi 0)] using hhyp.prob_mem
  have hq_le_global : (P : Measure ℝ).real (Iio 0) ≤ 1 - g.pL_lo.toReal := by
    have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith only [hmono, hcompl, hg.pL_lo_le, hp_real.1]
  -- E1:
  rcases guard_true_orG hemp with he1 | hemp
  · obtain ⟨hml0_b, he1⟩ := guard_pos_eq_trueG he1
    have hml0 := sint_ble_zeroG hml0_b
    have hm2_ge : (DInterval.sq (ptDI002 mlS)).lo.toReal ≤ halfAbsMean P ^ 2 :=
      (DInterval.mem_sq (ptDI_memG mlS)).1.trans (pow_le_pow_left₀ hml0 hm.1 2)
    simp only [Bool.or_eq_true] at he1
    rcases he1 with (hcp | hcq) | hcb
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcp
      have hhi := (DInterval.mem_mul (ptDI_memG g.pU_hi) (ptDI_memG asu0S)).2
      have hmul : (P : Measure ℝ).real (Ioi 0) * posSecondMoment P ≤ g.pU_hi.toReal * asu0S.toReal :=
        mul_le_mul (hp_real.2.trans hg.pU_hi_ge) ha0.2 hP.pos_and_neg_secondMoment_pos.1.le
          (hg.pL_gt0.le.trans (hg.pL_le_pU.trans hg.pU_hi_ge))
      linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_pos_prob_mul_second, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcq
      have hhi := (DInterval.mem_mul (DInterval.mem_sub mem_one_natG (ptDI_memG g.pL_lo))
        (ptDI_memG asu1S)).2
      have hmul : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤
          (1 - g.pL_lo.toReal) * asu1S.toReal :=
        mul_le_mul hq_le_global ha1.2 hP.pos_and_neg_secondMoment_pos.2.le
          (by linarith only [hg.pL_lo_le, hg.pL_le_pU, hg.pU_lt1])
      linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_neg_prob_mul_second, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcb
      have hhi := (DInterval.mem_divNat
        (DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptDI_memG bminS))) (by decide : 1 ≤ 4)).2
      push_cast at hhi
      linarith only [hlt, hm2_ge, hhi, hP.four_mul_halfAbsMean_sq_le.1, hbmin_sq]
  -- E2:
  rcases guard_true_orG hemp with he2 | hemp
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at he2
    rcases he2 with (((⟨⟨ha_nn, _⟩, hlt_b⟩ | ⟨⟨ha_nn, _⟩, hlt_b⟩) | ⟨_, hlt_b⟩) |
        ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_sq (ptDI_memG asl0S)).1.trans
        (pow_le_pow_left₀ (sint_ble_zeroG ha_nn) ha0.1 2)
      have hhi := (DInterval.mem_mul (ptDI_memG muS) (ptDI_memG bsu0S)).2
      have hmul : halfAbsMean P * posThirdMoment P ≤ muS.toReal * bsu0S.toReal :=
        mul_le_mul hm.2 hb0.2 hP.pos_and_neg_thirdMoment_pos.1.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, hP.posSecondMoment_sq_le, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_sq (ptDI_memG asl1S)).1.trans
        (pow_le_pow_left₀ (sint_ble_zeroG ha_nn) ha1.1 2)
      have hhi := (DInterval.mem_mul (ptDI_memG muS) (ptDI_memG bsu1S)).2
      have hmul : halfAbsMean P * negThirdMoment P ≤ muS.toReal * bsu1S.toReal :=
        mul_le_mul hm.2 hb1.2 hP.pos_and_neg_thirdMoment_pos.2.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, hP.negSecondMoment_sq_le, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptDI_memG bminS))).1
      have hhi := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptDI_memG muS) (ptDI_memG ruS))).2
      push_cast at hhi
      have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
      have h1b : 1 + signedSecondMoment P ^ 2 ≤ 2 * (halfAbsMean P * thirdAbsoluteMoment P) := by
        have h1b' := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hge
        linarith only [h1b']
      have hmul : halfAbsMean P * thirdAbsoluteMoment P ≤ muS.toReal * ruS.toReal :=
        mul_le_mul hm.2 hρ.2 hP.thirdAbsoluteMoment_pos.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, h1b, hbmin_sq, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have ha_pos := hP.pos_and_neg_secondMoment_pos.1
      have hbp_pos := hP.pos_and_neg_thirdMoment_pos.1
      have hm2 : halfAbsMean P ^ 2 ≤ g.pU_hi.toReal * posSecondMoment P :=
        hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
          (mul_le_mul_of_nonneg_right (hp_real.2.trans hg.pU_hi_ge) ha_pos.le)
      have ha4 : posSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * posThirdMoment P ^ 2 := by
        have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.posSecondMoment_sq_le 2
        linarith only [hp2, show (posSecondMoment P ^ 2) ^ 2 = posSecondMoment P ^ 4 by ring,
          show (halfAbsMean P * posThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * posThirdMoment P ^ 2 by ring]
      have ha3 : posSecondMoment P ^ 3 ≤ g.pU_hi.toReal * posThirdMoment P ^ 2 := by
        have hm_mul := mul_le_mul_of_nonneg_right hm2 (sq_nonneg (posThirdMoment P))
        exact le_of_mul_le_mul_left (a := posSecondMoment P)
          (by linarith only [ha4, hm_mul,
            show posSecondMoment P * posSecondMoment P ^ 3 = posSecondMoment P ^ 4 by ring,
            show posSecondMoment P * (g.pU_hi.toReal * posThirdMoment P ^ 2) =
              (g.pU_hi.toReal * posSecondMoment P) * posThirdMoment P ^ 2 by ring]) ha_pos
      have hlo := (DInterval.mem_pow (ptDI_memG asl0S) 3).1.trans
        (pow_le_pow_left₀ (sint_ble_zeroG ha_nn) ha0.1 3)
      have hhi := (DInterval.mem_mul (ptDI_memG g.pU_hi) (DInterval.mem_sq (ptDI_memG bsu0S))).2
      have hrhs_le : g.pU_hi.toReal * posThirdMoment P ^ 2 ≤ g.pU_hi.toReal * bsu0S.toReal ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbp_pos.le hb0.2 2)
          (hg.pL_gt0.le.trans (hg.pL_le_pU.trans hg.pU_hi_ge))
      linarith only [hlt, hlo, hhi, ha3, hrhs_le]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have han_pos := hP.pos_and_neg_secondMoment_pos.2
      have hbn_pos := hP.pos_and_neg_thirdMoment_pos.2
      have hm2 : halfAbsMean P ^ 2 ≤ (1 - g.pL_lo.toReal) * negSecondMoment P :=
        hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
          (mul_le_mul_of_nonneg_right hq_le_global han_pos.le)
      have han4 : negSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * negThirdMoment P ^ 2 := by
        have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.negSecondMoment_sq_le 2
        linarith only [hp2, show (negSecondMoment P ^ 2) ^ 2 = negSecondMoment P ^ 4 by ring,
          show (halfAbsMean P * negThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * negThirdMoment P ^ 2 by ring]
      have han3 : negSecondMoment P ^ 3 ≤ (1 - g.pL_lo.toReal) * negThirdMoment P ^ 2 := by
        have hm_mul := mul_le_mul_of_nonneg_right hm2 (sq_nonneg (negThirdMoment P))
        exact le_of_mul_le_mul_left (a := negSecondMoment P)
          (by linarith only [han4, hm_mul,
            show negSecondMoment P * negSecondMoment P ^ 3 = negSecondMoment P ^ 4 by ring,
            show negSecondMoment P * ((1 - g.pL_lo.toReal) * negThirdMoment P ^ 2) =
              ((1 - g.pL_lo.toReal) * negSecondMoment P) * negThirdMoment P ^ 2 by ring]) han_pos
      have hlo := (DInterval.mem_pow (ptDI_memG asl1S) 3).1.trans
        (pow_le_pow_left₀ (sint_ble_zeroG ha_nn) ha1.1 3)
      have hhi := (DInterval.mem_mul (DInterval.mem_sub mem_one_natG (ptDI_memG g.pL_lo))
        (DInterval.mem_sq (ptDI_memG bsu1S))).2
      have hrhs_le : (1 - g.pL_lo.toReal) * negThirdMoment P ^ 2 ≤
          (1 - g.pL_lo.toReal) * bsu1S.toReal ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn_pos.le hb1.2 2)
          (by linarith only [hg.pL_lo_le, hg.pL_le_pU, hg.pU_lt1])
      linarith only [hlt, hlo, hhi, han3, hrhs_le]
  -- E3:
  set DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  set denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
    filter_upwards [hsupp] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
    filter_upwards [hsupp] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  rcases guard_true_orG hemp with he3 | hemp
  · simp only [Bool.or_eq_true] at he3
    rcases he3 with ((hc | hc) | hc) | hc
    · linarith only [sint_blt_negG hc,
        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG asu0S)) (ptDI_memG bsl0S)).2, hhk0.2.1]
    · linarith only [sint_blt_negG hc,
        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG asu1S)) (ptDI_memG bsl1S)).2, hhk1.2.1]
    · linarith only [sint_blt_negG hc,
        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG muS)) (ptDI_memG asl0S)).2, hhk0.2.2.1]
    · linarith only [sint_blt_negG hc,
        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG muS)) (ptDI_memG asl1S)).2, hhk1.2.2.1]
  -- E4:
  rcases guard_true_orG hemp with he4 | hemp
  · split at he4; swap; · cases he4
    rename_i plS puS hpb_eq
    obtain ⟨hpb_cond, hpb_eq⟩ := guard_pos_eq_someG hpb_eq
    injection hpb_eq with hpair
    obtain ⟨hpl_eq, hpu_eq⟩ := Prod.mk.inj hpair
    simp only [Bool.and_eq_true] at hpb_cond
    rcases hpb_cond with ⟨⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hRp_pg⟩, hRn_pg⟩, hml_b⟩
    have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
      have hpb0 := gen_box_prob_bounds_sound hg hP hhyp.prob_mem hRneg_mem hRpos_mem hsupp
        hm ha0 ha1 hb0 hb1 (sint_ble_zeroG hml_b) (sint_blt_zeroG hasu0_b) (sint_blt_zeroG hasu1_b)
        (sint_blt_zeroG hDU0_b) (sint_blt_zeroG hDU1_b) hRp_pg hRn_pg
      subst hpl_eq hpu_eq; exact hpb0
    linarith only [hpb.1, hpb.2, (SInt.blt_iff_toReal_lt _ _).mp he4]
  -- E5a (`dlower > d_in`):
  set dlowerS := SInt.maxZero
    (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (DInterval.mulNat 6 (ptDI002 muS))).lo
  have hdlower_nn : 0 ≤ dlowerS.toReal := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hdlower_le_D : dlowerS.toReal ≤ supportGapDefect P := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]
    refine max_le hP.supportGapDefect_nonneg ?_
    have hlo := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG sigma10DI.lo) (ptDI_memG rlS))
        (ptDI_memG guS))
      (DInterval.mem_mulNat 6 (ptDI_memG muS))).1
    push_cast at hlo
    have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P := by
      by_cases hrl0 : 0 ≤ rlS.toReal
      · exact mul_le_mul mem_sigma10DI.1 hρ.1 hrl0 (Real.sqrt_nonneg 10)
      · calc sigma10DI.lo.toReal * rlS.toReal ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [sigma10DI_lo_gt_one]) (not_le.mp hrl0).le
          _ ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
            mul_nonneg (Real.sqrt_nonneg 10) hP.thirdAbsoluteMoment_pos.le
    linarith only [hlo, h1, hγ.2, hm.2, hP.supportGapDefect_ge_compulsory]
  rcases guard_true_orG hemp with he5d | hemp
  · split at he5d; swap; · cases he5d
    rename_i dInS hdIn_opt
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5d
    have hrel := hg.dIn_rel; have hh_in := hhyp.d_in_ok
    cases hspec_d : spec.d_in with
    | none => rw [hspec_d, hdIn_opt] at hrel; exact hrel
    | some dIn =>
      rw [hspec_d, hdIn_opt] at hrel; rw [hspec_d] at hh_in
      linarith only [hlt, hdlower_le_D, hh_in, hrel.2]
  -- E5b (`e5_c`):
  rcases guard_true_orG hemp with he5c | hemp
  · split at he5c; swap; · cases he5c
    rename_i rInI hrIn_opt
    obtain ⟨hrl_pos_b, he5c⟩ := guard_pos_eq_trueG he5c
    have hrl_pos := sint_blt_zeroG hrl_pos_b
    have hrel := hg.rawIn_rel; have hh_r := hhyp.raw_in_ok
    cases hspec_r : spec.raw_in with
    | none => rw [hspec_r, hrIn_opt] at hrel; exact hrel
    | some rIn =>
      rw [hspec_r, hrIn_opt] at hrel; rw [hspec_r] at hh_r
      obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
      have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains hP 5 (by decide) H
        hhyp.attains hhyp.c_gt_ce.le (N := 5) (by norm_num) (by norm_num)
        hh_r (by linarith only [hrIn_le2]) hdlower_nn hdlower_le_D hrl_pos hρ.1
      have hnum_mem : (DInterval.sub (DInterval.divNat rInI 5)
          (DInterval.divNat
            (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                (DInterval.sub oneI (DInterval.divNat rInI 2)))
              (ptDI002 dlowerS)) 6)).mem
          (rIn.toReal / 5 - (3988 / 10000 : ℝ) * (1 - 5 * rIn.toReal / (2 * 5)) *
            dlowerS.toReal / 6) := by
        have hm_sub := DInterval.mem_sub
          (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 5))
          (DInterval.mem_divNat
            (DInterval.mem_mul
              (DInterval.mem_mul mem_997_2500_uratG
                (DInterval.mem_sub mem_one_natG (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2))))
              (ptDI_memG dlowerS))
            (by decide : 1 ≤ 6))
        push_cast at hm_sub
        simpa [show 5 * rIn.toReal / (2 * 5) = rIn.toReal / 2 by ring, mul_assoc] using hm_sub
      set num_eI := DInterval.sub (DInterval.divNat rInI 5)
        (DInterval.divNat
          (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
              (DInterval.sub oneI (DInterval.divNat rInI 2)))
            (ptDI002 dlowerS)) 6)
      rcases guard_true_orG he5c with hnum_neg | he5c
      · linarith only [sint_blt_negG hnum_neg, hnum_mem.2, hexcl.1]
      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5c
        have hrl_pg : (ptDI002 rlS).posGuard = true := (DInterval.posGuard_iff _).mpr hrl_pos
        have hccap_e := (DInterval.mem_add mem_40974_uratG
          (DInterval.mem_divPos hrl_pg (ptDI_memG num_eI.hi) (ptDI_memG rlS))).2
        have hdiv_le : (rIn.toReal / 5 - (3988 / 10000 : ℝ) *
            (1 - 5 * rIn.toReal / (2 * 5)) * dlowerS.toReal / 6) / rlS.toReal ≤
            num_eI.hi.toReal / rlS.toReal :=
          div_le_div_of_nonneg_right hnum_mem.2 hrl_pos.le
        have hc_lt_e : optimalConstant 5 <
            (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
              (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi.toReal := by
          linarith only [hexcl.2, hdiv_le, hccap_e]
        rw [SInt.toReal_min] at hlt
        have hc_le_min : optimalConstant 5 ≤ min g.cap_hi.toReal
            (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
              (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi.toReal :=
          le_min (hhyp.c_le_cap.trans hg.cap_hi_ge) hc_lt_e.le
        linarith only [hlt, hc_le_min, hg.c0_lo_le, hhyp.c0_le_ce, hhyp.c_gt_ce]
  -- E5c (`e5_gram`):
  rcases guard_true_orG hemp with he5g | hemp
  · obtain ⟨hg_cond1, he5g⟩ := guard_pos_eq_trueG he5g
    obtain ⟨hdenb_pg, he5g⟩ := guard_pos_eq_trueG he5g
    simp only [Bool.and_eq_true] at hg_cond1
    rcases hg_cond1 with ⟨⟨⟨⟨⟨hdm0_b, hdm1_b⟩, hrl0_b⟩, _⟩, hdenR_pg⟩, _⟩
    have hsupp_sym := ae_abs_le_max_of_ae_mem_Icc hsupp
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have hgram := hP.fourthMoment_ge_gram_projection h4
    obtain ⟨_, _, _, hM4_Mc⟩ := gen_box_fourthMoment_sound hP hrNeg_pos hrPos_pos
      hRneg_mem hRpos_mem hsupp hdenR_pg hρ hγ hm ha0 ha1 hb0 hb1
      (sint_blt_zeroG hdm0_b) (sint_blt_zeroG hdm1_b)
    obtain ⟨hdist0, hdist_le⟩ := gen_box_dist_le (sint_ble_zeroG hrl0_b) hρ hβ hγ
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5g
    set distS := SInt.maxZero (SInt.max
      (DInterval.sub (ptDI002 glS)
        (ptDI002 (SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
          (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi))).lo
      (DInterval.sub
        (ptDI002 (SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
          (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo)) (ptDI002 guS)).lo)
    set den_b := DInterval.sub oneI (DInterval.sq (ptDI002 bminS))
    have hdenb_mem := DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptDI_memG bminS))
    have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptDI_memG rlS))
      (DInterval.mem_divPos hdenb_pg (DInterval.mem_sq (ptDI_memG distS)) hdenb_mem)).1
    have h1mb_pos : 0 < 1 - signedSecondMoment P ^ 2 := by
      have habs := hP.abs_signedSecondMoment_lt_one
      nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
    have h1mb_le : 1 - signedSecondMoment P ^ 2 ≤ 1 - bminS.toReal ^ 2 := by
      linarith only [hbmin_sq]
    have hdsq : distS.toReal ^ 2 ≤
        (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 := by
      have h1 := pow_le_pow_left₀ hdist0 hdist_le 2
      rwa [sq_abs] at h1
    have hquot_le : distS.toReal ^ 2 / (1 - bminS.toReal ^ 2) ≤
        (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 /
          (1 - signedSecondMoment P ^ 2) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) h1mb_pos h1mb_le).trans
        (div_le_div_of_nonneg_right hdsq h1mb_pos.le)
    have hρ2_le : rlS.toReal ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
      pow_le_pow_left₀ (sint_ble_zeroG hrl0_b) hρ.1 2
    linarith only [hlt, hM4_Mc, hgram, hgram_lo, hquot_le, hρ2_le]
  -- E5d (`computeGenGapEndpointsDI = some .empty`):
  split at hemp; swap; · cases hemp
  rename_i dInS plS puS hdIn_opt hpb_eq
  obtain ⟨hpb_cond, hpb_eq⟩ := guard_pos_eq_someG hpb_eq
  injection hpb_eq with hpair
  obtain ⟨hpl_eq, hpu_eq⟩ := Prod.mk.inj hpair
  simp only [Bool.and_eq_true] at hpb_cond
  rcases hpb_cond with ⟨⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hRp_pg⟩, hRn_pg⟩, hml_b⟩
  have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
    have hpb0 := gen_box_prob_bounds_sound hg hP hhyp.prob_mem hRneg_mem hRpos_mem hsupp
      hm ha0 ha1 hb0 hb1 (sint_ble_zeroG hml_b) (sint_blt_zeroG hasu0_b) (sint_blt_zeroG hasu1_b)
      (sint_blt_zeroG hDU0_b) (sint_blt_zeroG hDU1_b) hRp_pg hRn_pg
    subst hpl_eq hpu_eq; exact hpb0
  obtain ⟨hlic_cond, hemp⟩ := guard_pos_eq_trueG hemp
  simp only [Bool.and_eq_true] at hlic_cond
  rcases hlic_cond with ⟨⟨⟨⟨⟨hpl_pos_b, hpu_lt1_b⟩, _⟩, hrl0_b⟩, _⟩, _⟩
  have hrel_d := hg.dIn_rel; have hh_d := hhyp.d_in_ok
  cases hspec_d : spec.d_in with
  | none => rw [hspec_d, hdIn_opt] at hrel_d; exact hrel_d
  | some dIn =>
    rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
    have hD_le : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d.2
    have hpu_lt1 : puS.toReal < 1 := by
      have h := (SInt.blt_iff_toReal_lt _ _).mp hpu_lt1_b
      linarith only [h, mem_one_natG.1]
    split at hemp; swap; · cases hemp
    rename_i hcomp
    exact computeGenGapEndpointsDI_sound hP hRneg_mem hRpos_mem hsupp
      (sint_blt_zeroG hpl_pos_b) hpu_lt1 hpb hm ha0 ha1 hb0.1 hb1.1
      (sint_ble_zeroG hrl0_b) hρ hγ.2 hD_le hcomp

/-! ### 3.3. Modular `precomputeGenBox4_sound` and `.leafEmptyD` / `.leafOk` Soundness -/

private theorem gen_box_fourier_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rMaxTrue : ℝ} {RmaxI : DInterval}
    (hRmax_mem : RmaxI.mem rMaxTrue)
    (hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rMaxTrue)
    {McS etacS glS guS : SInt}
    (hM4_Mc : fourthMoment P ≤ McS.toReal) (hMc3 : McS.toReal < 3)
    (hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ spec.I_high_sq5.toReal)
    (hsq5_pg : sqrt5DI.posGuard = true)
    (hg2_b : SInt.blt (DInterval.sq (ptDI002 (SInt.max (SInt.absVal glS) (SInt.absVal guS)))).hi
      (DInterval.ofNat 2).lo = true)
    (hR2g_b : SInt.blt (DInterval.mulNat 2 (ptDI002 (SInt.max (SInt.absVal glS) (SInt.absVal guS)))).hi
      RmaxI.lo = true)
    (hg37_b : SInt.ble (SInt.max (SInt.absVal glS) (SInt.absVal guS))
      (DInterval.ofURat ⟨37, 20⟩).lo = true)
    (hRg_pg : (DInterval.sub RmaxI (ptDI002 (SInt.max (SInt.absVal glS) (SInt.absVal guS)))).posGuard = true)
    (H : ℝ) :
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
    let g_abs_loS := SInt.maxZero (SInt.max glS (SInt.negate guS))
    let g_abs_hiS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
    let RgDiffI := DInterval.sub RmaxI (ptDI002 g_abs_hiS)
    let A_lowI := DInterval.divNat (DInterval.sub (DInterval.ofNat 2) (DInterval.sq (ptDI002 g_abs_loS))) 24
    let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptDI002 McS))
    let tStarQuotI := DInterval.divPos tenSub2M (DInterval.mulNat 2 RgDiffI)
    let tStarI : DInterval := ⟨SInt.min g_abs_hiS tStarQuotI.lo, SInt.min g_abs_hiS tStarQuotI.hi⟩
    let Z_linI := DInterval.add (ptDI002 etacS) (DInterval.mulNat 10 (ptDI002 g_abs_hiS))
    let Z_quadI := DInterval.sub
      (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptDI002 McS) oneI))
        (DInterval.mul tenSub2M tStarI))
      (DInterval.mul RgDiffI (DInterval.sq tStarI))
    let Z_lowI := DInterval.divNat ⟨SInt.min Z_linI.lo Z_quadI.lo, SInt.min Z_linI.hi Z_quadI.hi⟩ 120
    let g2I := DInterval.sq (ptDI002 g_abs_hiS)
    let M6_linI := DInterval.mul RmaxI (ptDI002 etacS)
    let M6_quadI := DInterval.add
      (DInterval.add (DInterval.add oneI (DInterval.mulNat 3 g2I)) (DInterval.sq g2I))
      (DInterval.mul
        (DInterval.add
          (DInterval.add (DInterval.sq RmaxI)
            (DInterval.mulNat 2 (DInterval.mul RmaxI (ptDI002 g_abs_hiS))))
          (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
        (DInterval.sub (DInterval.sub (ptDI002 McS) oneI) (DInterval.sq (ptDI002 g_abs_loS))))
    let M6I : DInterval := ⟨SInt.min M6_linI.lo M6_quadI.lo, SInt.min M6_linI.hi M6_quadI.hi⟩
    let E_lowI := DInterval.add
      (DInterval.add (DInterval.divNat M6I 720) (DInterval.divNat g2I 72))
      (DInterval.divNat
        (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
    let B_lowI := DInterval.add A_lowI
      (DInterval.add (DInterval.divNat Z_lowI 2) (DInterval.divNat E_lowI 4))
    let L0I := DInterval.mul (ptDI002 sqrt5DI.hi)
      (DInterval.add
        (DInterval.add
          (DInterval.mulNat 5 (DInterval.mul Z_lowI g.lg2_nm1I))
          (DInterval.divNat
            (DInterval.mulNat 10 (DInterval.mul (DInterval.mul A_lowI (ptDI002 g_abs_hiS)) g.lg4_nm1I)) 3))
        (DInterval.divNat
          (DInterval.mulNat 125 (DInterval.mul (DInterval.pow (ptDI002 g_abs_hiS) 3) g.lg6_nI)) 1296))
    let LHI := DInterval.mul (ptDI002 sqrt5DI.hi)
      (DInterval.add
        (DInterval.mulNat 5 (DInterval.mul A_lowI g.lg2_nm1I))
        (DInterval.divNat (DInterval.mulNat 25 (DInterval.mul g2I g.lg4_nI)) 72))
    let L2I := DInterval.mulNat 5
      (DInterval.add
        (DInterval.mulNat 5 (DInterval.mul E_lowI g.lg3_nm1I))
        (DInterval.mulNat 10 (DInterval.mul (DInterval.sq B_lowI) g.lg5_minI)))
    let KF_S := (DInterval.mul (ptDI002 g.cpiS)
      (DInterval.add (DInterval.add L0I g.ihighI)
        (DInterval.divPos L2I (ptDI002 sqrt5DI.lo)))).hi
    let sF_S := (DInterval.mul (ptDI002 g.cpiS) LHI).hi
    |fourierRemainderE P 5 H| ≤ KF_S.toReal + sF_S.toReal * |H| := by
  dsimp only
  set g_abs_loS := SInt.maxZero (SInt.max glS (SInt.negate guS))
  set g_abs_hiS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
  set RgDiffI := DInterval.sub RmaxI (ptDI002 g_abs_hiS)
  have hg_lo_nn : 0 ≤ g_abs_loS.toReal := by
    dsimp [g_abs_loS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hg_lo_le : g_abs_loS.toReal ≤ |thirdSignedMoment P| := by
    dsimp [g_abs_loS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
    exact max_le (abs_nonneg _) (max_le (hγ.1.trans (le_abs_self _))
      ((neg_le_neg hγ.2).trans (neg_le_abs _)))
  have hg_hi_ge : |thirdSignedMoment P| ≤ g_abs_hiS.toReal := by
    dsimp [g_abs_hiS]; rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_le_abs glS.toReal; linarith [hγ.1, le_max_left |glS.toReal| |guS.toReal|]
    · have h2 := le_abs_self guS.toReal; linarith [hγ.2, le_max_right |glS.toReal| |guS.toReal|]
  have hg2_lt2 : g_abs_hiS.toReal ^ 2 < 2 := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hg2_b
    exact (DInterval.mem_sq (ptDI_memG g_abs_hiS)).2.trans_lt (hlt.trans_le mem_two_natG.1)
  have hR2g_lt : 2 * g_abs_hiS.toReal < rMaxTrue := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hR2g_b
    have hm2 := (DInterval.mem_mulNat 2 (ptDI_memG g_abs_hiS)).2
    push_cast at hm2
    exact (hm2.trans_lt hlt).trans_le hRmax_mem.1
  have hg_37 : g_abs_hiS.toReal ≤ 37 / 20 :=
    ((SInt.ble_iff_toReal_le _ _).mp hg37_b).trans mem_37_20_uratG.1
  have hRg_mem : RgDiffI.mem (rMaxTrue - g_abs_hiS.toReal) :=
    DInterval.mem_sub hRmax_mem (ptDI_memG g_abs_hiS)
  have hlgm := fiveToNineLGMCaps_sound (n := 5) (by decide) (by decide)
  dsimp only at hlgm
  have hsq5_pos : 0 < sqrt5DI.lo.toReal := (DInterval.posGuard_iff sqrt5DI).mp hsq5_pg
  have hf := hP.abs_fourierRemainderE_five_le_paired_of_moments
    hsupp_sym hM4_Mc hMc3 hM5_etac hg_lo_nn hg_lo_le hg_hi_ge hg2_lt2 hR2g_lt hg_37
    hhigh hg.cpi_ge hsq5_pos mem_sqrt5DI.1 mem_sqrt5DI.2
    hlgm.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.1
    hlgm.2.2.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.2.2.2 H
  dsimp only at hf
  clear_value g_abs_loS g_abs_hiS
  set oneI := DInterval.ofNat 1
  set halfI := DInterval.ofURat ⟨1, 2⟩
  set A_lowI := DInterval.divNat (DInterval.sub (DInterval.ofNat 2) (DInterval.sq (ptDI002 g_abs_loS))) 24
  set tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptDI002 McS))
  set tStarQuotI := DInterval.divPos tenSub2M (DInterval.mulNat 2 RgDiffI)
  set tStarI : DInterval := ⟨SInt.min g_abs_hiS tStarQuotI.lo, SInt.min g_abs_hiS tStarQuotI.hi⟩
  have hA_mem : A_lowI.mem ((2 - g_abs_loS.toReal ^ 2) / 24) := by
    have hm_a := DInterval.mem_divNat
      (DInterval.mem_sub mem_two_natG (DInterval.mem_sq (ptDI_memG g_abs_loS))) (by decide : 1 ≤ 24)
    push_cast at hm_a; exact hm_a
  have h10m2M_mem : tenSub2M.mem (10 - 2 * McS.toReal) := by
    have hm_t := DInterval.mem_sub mem_ten_natG (DInterval.mem_mulNat 2 (ptDI_memG McS))
    push_cast at hm_t; exact hm_t
  have h2Rg_pg := posGuard_mulNat_di (by decide : 1 ≤ 2) hRg_pg
  have htStar_mem : tStarI.mem
      (min g_abs_hiS.toReal ((10 - 2 * McS.toReal) / (2 * (rMaxTrue - g_abs_hiS.toReal)))) := by
    have h2Rg_mem := DInterval.mem_mulNat 2 hRg_mem
    push_cast at h2Rg_mem
    exact mem_minDI_G (ptDI_memG g_abs_hiS) (DInterval.mem_divPos h2Rg_pg h10m2M_mem h2Rg_mem)
  clear_value tStarQuotI tStarI
  set Z_linI := DInterval.add (ptDI002 etacS) (DInterval.mulNat 10 (ptDI002 g_abs_hiS))
  set Z_quadI := DInterval.sub
    (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptDI002 McS) oneI))
      (DInterval.mul tenSub2M tStarI))
    (DInterval.mul RgDiffI (DInterval.sq tStarI))
  set Z_lowI := DInterval.divNat ⟨SInt.min Z_linI.lo Z_quadI.lo, SInt.min Z_linI.hi Z_quadI.hi⟩ 120
  have hZ_mem : Z_lowI.mem (pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal) := by
    unfold pairedRectZ
    have hm10 := DInterval.mem_mulNat 10 (ptDI_memG g_abs_hiS)
    push_cast at hm10
    have hmZ := DInterval.mem_divNat
      (mem_minDI_G (DInterval.mem_add (ptDI_memG etacS) hm10)
        (DInterval.mem_sub
          (DInterval.mem_add (DInterval.mem_mul hRmax_mem (DInterval.mem_sub (ptDI_memG McS) mem_one_natG))
            (DInterval.mem_mul h10m2M_mem htStar_mem))
          (DInterval.mem_mul hRg_mem (DInterval.mem_sq htStar_mem))))
      (by decide : 1 ≤ 120)
    push_cast at hmZ; exact hmZ
  clear_value tenSub2M Z_linI Z_quadI Z_lowI
  set g2I := DInterval.sq (ptDI002 g_abs_hiS)
  set M6_linI := DInterval.mul RmaxI (ptDI002 etacS)
  set M6_quadI := DInterval.add
    (DInterval.add (DInterval.add oneI (DInterval.mulNat 3 g2I)) (DInterval.sq g2I))
    (DInterval.mul
      (DInterval.add
        (DInterval.add (DInterval.sq RmaxI)
          (DInterval.mulNat 2 (DInterval.mul RmaxI (ptDI002 g_abs_hiS))))
        (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
      (DInterval.sub (DInterval.sub (ptDI002 McS) oneI) (DInterval.sq (ptDI002 g_abs_loS))))
  set M6I : DInterval := ⟨SInt.min M6_linI.lo M6_quadI.lo, SInt.min M6_linI.hi M6_quadI.hi⟩
  have hg2_mem : g2I.mem (g_abs_hiS.toReal ^ 2) := DInterval.mem_sq (ptDI_memG g_abs_hiS)
  have hM6_mem : M6I.mem
      (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal) := by
    unfold pairedRectM6
    have hq4 : (g_abs_hiS.toReal ^ 2) ^ 2 = g_abs_hiS.toReal ^ 4 := by ring
    have hquad := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_add mem_one_natG (DInterval.mem_mulNat 3 hg2_mem))
        (DInterval.mem_sq hg2_mem))
      (DInterval.mem_mul
        (DInterval.mem_add
          (DInterval.mem_add (DInterval.mem_sq hRmax_mem)
            (DInterval.mem_mulNat 2 (DInterval.mem_mul hRmax_mem (ptDI_memG g_abs_hiS))))
          (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem) mem_two_natG))
        (DInterval.mem_sub (DInterval.mem_sub (ptDI_memG McS) mem_one_natG)
          (DInterval.mem_sq (ptDI_memG g_abs_loS))))
    push_cast at hquad; rw [hq4] at hquad
    have hid_r : (rMaxTrue ^ 2 + 2 * (rMaxTrue * g_abs_hiS.toReal)) +
        (3 * g_abs_hiS.toReal ^ 2 + 2) =
        rMaxTrue ^ 2 + 2 * rMaxTrue * g_abs_hiS.toReal +
          3 * g_abs_hiS.toReal ^ 2 + 2 := by ring
    rw [hid_r] at hquad
    exact mem_minDI_G (DInterval.mem_mul hRmax_mem (ptDI_memG etacS)) hquad
  clear_value g2I M6_linI M6_quadI M6I
  set E_lowI := DInterval.add
    (DInterval.add (DInterval.divNat M6I 720) (DInterval.divNat g2I 72))
    (DInterval.divNat
      (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
  set B_lowI := DInterval.add A_lowI
    (DInterval.add (DInterval.divNat Z_lowI 2) (DInterval.divNat E_lowI 4))
  have hE_mem : E_lowI.mem
      (pairedLowE (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
        g_abs_hiS.toReal) := by
    unfold pairedLowE
    have hmE := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_divNat hM6_mem (by decide : 1 ≤ 720))
        (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 72)))
      (DInterval.mem_divNat
        (DInterval.mem_pow (DInterval.mem_add mem_half_uratG
          (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 144))) 3)
        (by decide : 1 ≤ 5))
    push_cast at hmE; exact hmE
  clear_value E_lowI
  have hB_mem : B_lowI.mem
      (pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
        (pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal)
        (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
        g_abs_hiS.toReal) := by
    unfold pairedLowB
    have hmB := DInterval.mem_add hA_mem
      (DInterval.mem_add (DInterval.mem_divNat hZ_mem (by decide : 1 ≤ 2))
        (DInterval.mem_divNat hE_mem (by decide : 1 ≤ 4)))
    push_cast at hmB; rwa [← add_assoc] at hmB
  clear_value A_lowI B_lowI
  have hL0_mem := DInterval.mem_mul (ptDI_memG sqrt5DI.hi)
    (DInterval.mem_add
      (DInterval.mem_add
        (DInterval.mem_mulNat 5 (DInterval.mem_mul hZ_mem hg.lg2_mem))
        (DInterval.mem_divNat
          (DInterval.mem_mulNat 10
            (DInterval.mem_mul (DInterval.mem_mul hA_mem (ptDI_memG g_abs_hiS)) hg.lg4_1_mem))
          (by decide : 1 ≤ 3)))
      (DInterval.mem_divNat
        (DInterval.mem_mulNat 125
          (DInterval.mem_mul (DInterval.mem_pow (ptDI_memG g_abs_hiS) 3) hg.lg6_mem))
        (by decide : 1 ≤ 1296)))
  have hLH_mem := DInterval.mem_mul (ptDI_memG sqrt5DI.hi)
    (DInterval.mem_add
      (DInterval.mem_mulNat 5 (DInterval.mem_mul hA_mem hg.lg2_mem))
      (DInterval.mem_divNat (DInterval.mem_mulNat 25 (DInterval.mem_mul hg2_mem hg.lg4_mem))
        (by decide : 1 ≤ 72)))
  have hL2_mem := DInterval.mem_mulNat 5
    (DInterval.mem_add
      (DInterval.mem_mulNat 5 (DInterval.mem_mul hE_mem hg.lg3_mem))
      (DInterval.mem_mulNat 10 (DInterval.mem_mul (DInterval.mem_sq hB_mem) hg.lg5_mem)))
  have hsq5_lo_pg : (ptDI002 sqrt5DI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hsq5_pos
  have hKF_hi := (DInterval.mem_mul (ptDI_memG g.cpiS)
    (DInterval.mem_add (DInterval.mem_add hL0_mem hg.ihigh_mem)
      (DInterval.mem_divPos hsq5_lo_pg hL2_mem (ptDI_memG sqrt5DI.lo)))).2
  have hsF_hi := (DInterval.mem_mul (ptDI_memG g.cpiS) hLH_mem).2
  push_cast at hKF_hi hsF_hi
  have hid_L0 : sqrt5DI.hi.toReal *
      (5 * (pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal *
          (fiveToNineLGMCaps 5).lg2_nm1.toReal) +
        10 * (((2 - g_abs_loS.toReal ^ 2) / 24 * g_abs_hiS.toReal) *
          (fiveToNineLGMCaps 5).lg4_nm1.toReal) / 3 +
        125 * (g_abs_hiS.toReal ^ 3 * (fiveToNineLGMCaps 5).lg6_n.toReal) / 1296) =
      sqrt5DI.hi.toReal *
      (5 * pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal *
          (fiveToNineLGMCaps 5).lg2_nm1.toReal +
        (10 / 3) * ((2 - g_abs_loS.toReal ^ 2) / 24) * g_abs_hiS.toReal *
          (fiveToNineLGMCaps 5).lg4_nm1.toReal +
        (125 / 1296) * g_abs_hiS.toReal ^ 3 * (fiveToNineLGMCaps 5).lg6_n.toReal) := by ring
  have hid_LH : sqrt5DI.hi.toReal *
      (5 * (((2 - g_abs_loS.toReal ^ 2) / 24) * (fiveToNineLGMCaps 5).lg2_nm1.toReal) +
        25 * (g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg4_n.toReal) / 72) =
      sqrt5DI.hi.toReal *
      (5 * ((2 - g_abs_loS.toReal ^ 2) / 24) * (fiveToNineLGMCaps 5).lg2_nm1.toReal +
        (25 / 72) * g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg4_n.toReal) := by ring
  have hid_L2 : (5 : ℝ) *
      (5 * (pairedLowE
          (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
          g_abs_hiS.toReal * (fiveToNineLGMCaps 5).lg3_nm1.toReal) +
        10 * (pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
            (pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal)
            (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
            g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg5_min.toReal)) =
      5 * (5 * pairedLowE
          (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
          g_abs_hiS.toReal * (fiveToNineLGMCaps 5).lg3_nm1.toReal +
        10 * pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
            (pairedRectZ rMaxTrue McS.toReal etacS.toReal g_abs_hiS.toReal)
            (pairedRectM6 rMaxTrue McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
            g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg5_min.toReal) := by ring
  rw [hid_L0, hid_L2] at hKF_hi
  rw [hid_LH] at hsF_hi
  have hsF_mul := mul_le_mul_of_nonneg_right hsF_hi (abs_nonneg H)
  linarith only [hf, hKF_hi, hsF_mul]

/-- Soundness of the licensed central-gap refinement (`chargeNewS`, `dlowerNew`, `AcentralS`,
`priceCentralS`) inside `precomputeGenBox4`. -/
private theorem gen_box_licPack_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rNegTrue rPosTrue : ℝ} {RposI RnegI lossValI : DInterval}
    (hRneg_mem : RnegI.mem rNegTrue) (_hRpos_mem : RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    {rlS ruS blS buS glS guS mlS muS bsu0S bsu1S chargeUnlicS dlowerBaseS : SInt}
    {dist : ℝ}
    (hrl_pos : 0 < rlS.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (_hml_pos : 0 < mlS.toReal)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (hb0_hi : posThirdMoment P ≤ bsu0S.toReal)
    (hb1_hi : negThirdMoment P ≤ bsu1S.toReal)
    (hdist0 : 0 ≤ dist)
    (hdist : dist ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hlv_mem : lossValI.mem (dist ^ 2 / 4))
    (hcharge_unlic : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeUnlicS.toReal)
    (hdlower_base_nn : 0 ≤ dlowerBaseS.toReal)
    (hdlower_base_le : dlowerBaseS.toReal ≤ supportGapDefect P)
    {ep : GenGapEndpoints}
    (hep : ∃ g : BoundedSupportGap P,
      g.left < 0 ∧ 0 < g.right ∧
      0 ≤ ep.Al0S.toReal ∧ ep.Al0S.toReal ≤ -g.left ∧ -g.left ≤ ep.AuS.toReal ∧
      0 ≤ ep.Bl0S.toReal ∧ ep.Bl0S.toReal ≤ g.right ∧ g.right ≤ ep.BuS.toReal ∧
      0 ≤ ep.mqLoS.toReal ∧
      ep.mqLoS.toReal ≤ halfAbsMean P *
        (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
          Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 ∧
      ep.mqLoS.toReal ≤ supportGapDefect P ∧
      0 ≤ ep.doutS.toReal ∧
      (Real.sqrt 10 - 1) * centralTPos P g.right +
        (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ ep.doutS.toReal)
    (hwp_pg : (DInterval.sub (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)).posGuard = true)
    (hwm_pg : (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)).posGuard = true) :
    let oneI := DInterval.ofNat 1
    let wpI := DInterval.sub (ptDI002 sigma10DI.lo) oneI
    let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
    let dlowerNew := SInt.max dlowerBaseS ep.mqLoS
    let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS rlS).hi (centralGapGAtRDI ep.AuS ruS).hi
    let centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 muS) (ptDI002 gMaxHi))
    let kpI := DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (ptDI002 ruS) (ptDI002 ep.Bl0S)).hi))
    let kmI := DInterval.sq (DInterval.sub RnegI (ptDI002 rlS))
    let tpS := SInt.min
      (SInt.maxZero (DInterval.sub (ptDI002 bsu0S)
        (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
      (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
    let tmS := SInt.min
      (SInt.maxZero (DInterval.sub (ptDI002 bsu1S)
        (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
      (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
    let coeffCS := (DInterval.divNat
      (DInterval.mulNat 3 (ptDI002 (SInt.max (DInterval.divPos kpI wpI).hi
        (DInterval.divPos kmI wmI).hi))) 8).hi
    let outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
    let outer2S := (DInterval.divNat
      (DInterval.mulNat 3
        (DInterval.add (DInterval.mul kpI (ptDI002 tpS)) (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
    let chargeNewS := SInt.min chargeUnlicS
      (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi
    let wLoS := (DInterval.add
      (DInterval.divNat
        (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo)) (ptDI002 rlS)) 2)
      (ptDI002 glS)).lo
    let wHiS := (DInterval.add
      (DInterval.divNat
        (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS)) 2)
      (ptDI002 guS)).hi
    let leadHiS := (DInterval.mul ⟨blS, buS⟩ ⟨wLoS, wHiS⟩).hi
    let AcentralS := (DInterval.sub
      (DInterval.sub
        (DInterval.add
          (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
            (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
          (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
        (DInterval.divNat (ptDI002 rlS) 2))
      lossValI).hi
    let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 blS) 2) (ptDI002 coeffCS)).lo
    0 ≤ dlowerNew.toReal ∧
      dlowerNew.toReal ≤ supportGapDefect P ∧
      3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeNewS.toReal ∧
      3 * signedSecondMoment P * supportGapJ P / 2 +
          3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
        AcentralS.toReal - priceCentralS.toReal * supportGapDefect P := by
  dsimp only
  obtain ⟨gc, hgL, hgR, hAl0_nn, hAl0_le, hAu_ge, hBl0_nn, hBl0_le, _,
    hmq_nn, hmq_le, hmq_le_D, hdout_nn, hdout_ge⟩ := hep
  obtain ⟨hTp_nn, hTn_nn, _, _, houter_D, hraw_charge⟩ :=
    hP.central_gap_raw_outer_and_barriers gc hgL hgR hsupp hm.2 hrl_pos.le hρ
  obtain ⟨hTp_sub, hTn_sub, hch_raw⟩ :=
    hraw_charge ep.Al0S.toReal ep.Bl0S.toReal ep.AuS.toReal hAl0_nn hAl0_le hBl0_nn hBl0_le hAu_ge
  have hsig_mem := mem_sigma10DI
  have hsig_lo1 := sigma10DI_lo_gt_one
  set wpI := DInterval.sub (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)
  set wmI := DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)
  have hwp_mem : wpI.mem (sigma10DI.lo.toReal - 1) :=
    DInterval.mem_sub (ptDI_memG sigma10DI.lo) mem_one_natG
  have hwm_mem : wmI.mem (sigma10DI.lo.toReal + 1) :=
    DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_one_natG
  have hdlower_nn : 0 ≤ (SInt.max dlowerBaseS ep.mqLoS).toReal := by
    rw [SInt.toReal_max]; exact hdlower_base_nn.trans (le_max_left _ _)
  have hdlower_le : (SInt.max dlowerBaseS ep.mqLoS).toReal ≤ supportGapDefect P := by
    rw [SInt.toReal_max]; exact max_le hdlower_base_le hmq_le_D
  set gMaxHi := SInt.max (centralGapGAtRDI ep.AuS rlS).hi (centralGapGAtRDI ep.AuS ruS).hi
  set centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 muS) (ptDI002 gMaxHi))
  have hcent_ge : 3 * muS.toReal *
      max (centralGapG ep.AuS.toReal rlS.toReal rlS.toReal)
        (centralGapG ep.AuS.toReal ruS.toReal ruS.toReal) ≤ centralI.hi.toReal := by
    have hgMax_ge : max (centralGapG ep.AuS.toReal rlS.toReal rlS.toReal)
        (centralGapG ep.AuS.toReal ruS.toReal ruS.toReal) ≤ gMaxHi.toReal := by
      dsimp [gMaxHi]; rw [SInt.toReal_max]
      exact max_le_max (centralGapGAtRDI_mem ep.AuS rlS).2 (centralGapGAtRDI_mem ep.AuS ruS).2
    have hm3 := (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_memG muS) (ptDI_memG gMaxHi))).2
    push_cast at hm3
    have hmul := mul_le_mul_of_nonneg_left hgMax_ge
      (by linarith [hP.halfAbsMean_pos, hm.2] : 0 ≤ 3 * muS.toReal)
    linarith only [hm3, hmul, show 3 * (muS.toReal * gMaxHi.toReal) = 3 * muS.toReal * gMaxHi.toReal by ring]
  set subRuBl := SInt.maxZero (DInterval.sub (ptDI002 ruS) (ptDI002 ep.Bl0S)).hi
  set kpI := DInterval.sq (ptDI002 subRuBl)
  set kmI := DInterval.sq (DInterval.sub RnegI (ptDI002 rlS))
  have hsubRuBl_ge : max (ruS.toReal - ep.Bl0S.toReal) 0 ≤ subRuBl.toReal := by
    dsimp [subRuBl]; rw [SInt.toReal_maxZero, max_comm]
    exact max_le_max le_rfl (DInterval.mem_sub (ptDI_memG ruS) (ptDI_memG ep.Bl0S)).2
  have hkp_mem : kpI.mem (subRuBl.toReal ^ 2) := DInterval.mem_sq (ptDI_memG subRuBl)
  have hkm_mem : kmI.mem ((rNegTrue - rlS.toReal) ^ 2) :=
    DInterval.mem_sq (DInterval.mem_sub hRneg_mem (ptDI_memG rlS))
  have hkp_sq_le : (max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 ≤ subRuBl.toReal ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hsubRuBl_ge 2
  set ratioMax := SInt.max (DInterval.divPos kpI wpI).hi (DInterval.divPos kmI wmI).hi
  set coeffCS := (DInterval.divNat (DInterval.mulNat 3 (ptDI002 ratioMax)) 8).hi
  have hcoeff_nn : 0 ≤ coeffCS.toReal := by
    have h1 := nonnegDI_divPos_any (nonnegDI_sq_any (ptDI002 subRuBl)) wpI
    have h2 := nonnegDI_divPos_any (nonnegDI_sq_any (DInterval.sub RnegI (ptDI002 rlS))) wmI
    exact (nonnegDI_divNat (nonnegDI_mulNat_any 3 (nonnegDI_pt_max ⟨h1.2, h1.2⟩ ⟨h2.2, h2.2⟩)) 8).hi_nonneg
  have houter_coeff :
      (3 / 8) * ((max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right +
        (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left)) ≤
        coeffCS.toReal *
          ((Real.sqrt 10 - 1) * centralTPos P gc.right +
            (Real.sqrt 10 + 1) * centralTNeg P (-gc.left)) := by
    have hrat_p : (max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 / (Real.sqrt 10 - 1) ≤ ratioMax.toReal := by
      dsimp [ratioMax]; rw [SInt.toReal_max]
      refine le_trans ?_ (le_max_left _ _)
      have h1 : (max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 / (Real.sqrt 10 - 1) ≤
          subRuBl.toReal ^ 2 / (sigma10DI.lo.toReal - 1) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hsig_mem.1])).trans
          (div_le_div_of_nonneg_right hkp_sq_le (by linarith))
      exact h1.trans (DInterval.mem_divPos hwp_pg hkp_mem hwp_mem).2
    have hrat_m : (rNegTrue - rlS.toReal) ^ 2 / (Real.sqrt 10 + 1) ≤ ratioMax.toReal := by
      dsimp [ratioMax]; rw [SInt.toReal_max]
      refine le_trans ?_ (le_max_right _ _)
      have h1 : (rNegTrue - rlS.toReal) ^ 2 / (Real.sqrt 10 + 1) ≤
          (rNegTrue - rlS.toReal) ^ 2 / (sigma10DI.lo.toReal + 1) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hsig_mem.1])
      exact h1.trans (DInterval.mem_divPos hwm_pg hkm_mem hwm_mem).2
    have hm_c := (DInterval.mem_divNat (DInterval.mem_mulNat 3 (ptDI_memG ratioMax)) (by decide : 1 ≤ 8)).2
    push_cast at hm_c
    have hp_t : (max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right ≤
        ratioMax.toReal * ((Real.sqrt 10 - 1) * centralTPos P gc.right) := by
      have h0 := (div_le_iff₀ (by linarith [hsig_lo1, hsig_mem.1] : 0 < Real.sqrt 10 - 1)).mp hrat_p
      have hm0 := mul_le_mul_of_nonneg_right h0 hTp_nn
      linarith only [hm0, show ratioMax.toReal * (Real.sqrt 10 - 1) * centralTPos P gc.right =
        ratioMax.toReal * ((Real.sqrt 10 - 1) * centralTPos P gc.right) by ring]
    have hm_t : (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left) ≤
        ratioMax.toReal * ((Real.sqrt 10 + 1) * centralTNeg P (-gc.left)) := by
      have h0 := (div_le_iff₀ (by linarith [hsig_lo1, hsig_mem.1] : 0 < Real.sqrt 10 + 1)).mp hrat_m
      have hm0 := mul_le_mul_of_nonneg_right h0 hTn_nn
      linarith only [hm0, show ratioMax.toReal * (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) =
        ratioMax.toReal * ((Real.sqrt 10 + 1) * centralTNeg P (-gc.left)) by ring]
    have hsum_nn : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P gc.right +
        (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) :=
      add_nonneg (mul_nonneg (by linarith [hsig_lo1, hsig_mem.1]) hTp_nn)
        (mul_nonneg (by linarith [hsig_lo1, hsig_mem.1]) hTn_nn)
    have hmul_c := mul_le_mul_of_nonneg_right
      (by linarith only [hm_c] : (3 / 8) * ratioMax.toReal ≤ coeffCS.toReal) hsum_nn
    linarith only [hp_t, hm_t, hmul_c]
  set tpS := SInt.min
    (SInt.maxZero (DInterval.sub (ptDI002 bsu0S)
      (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
    (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
  set tmS := SInt.min
    (SInt.maxZero (DInterval.sub (ptDI002 bsu1S)
      (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
    (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
  set outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
  set outer2S := (DInterval.divNat
    (DInterval.mulNat 3
      (DInterval.add (DInterval.mul kpI (ptDI002 tpS)) (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
  have houter1_ge :
      (3 / 8) * ((max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right +
        (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left)) ≤ outer1S.toReal :=
    houter_coeff.trans ((mul_le_mul_of_nonneg_left hdout_ge hcoeff_nn).trans
      (DInterval.mem_mul (ptDI_memG coeffCS) (ptDI_memG ep.doutS)).2)
  have houter2_ge :
      (3 / 8) * ((max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right +
        (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left)) ≤ outer2S.toReal := by
    have htp_ge : centralTPos P gc.right ≤ tpS.toReal := by
      dsimp [tpS]; rw [SInt.toReal_min]
      refine le_min ?_ ?_
      · rw [SInt.toReal_maxZero]; refine le_trans ?_ (le_max_right 0 _)
        have hm_sub := (DInterval.mem_sub (ptDI_memG bsu0S)
          (DInterval.mem_mul (ptDI_memG mlS) (DInterval.mem_sq (ptDI_memG ep.Bl0S)))).2
        have hml_b : mlS.toReal * ep.Bl0S.toReal ^ 2 ≤ halfAbsMean P * ep.Bl0S.toReal ^ 2 :=
          mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)
        linarith only [hTp_sub, hb0_hi, hml_b, hm_sub]
      · have hd := (DInterval.mem_divPos hwp_pg (ptDI_memG ep.doutS) hwp_mem).2
        have h1 : centralTPos P gc.right ≤ ep.doutS.toReal / (sigma10DI.lo.toReal - 1) := by
          rw [le_div_iff₀ (by linarith)]
          have h2 : (sigma10DI.lo.toReal - 1) * centralTPos P gc.right ≤
              (Real.sqrt 10 - 1) * centralTPos P gc.right :=
            mul_le_mul_of_nonneg_right (by linarith [hsig_mem.1]) hTp_nn
          have h3 : 0 ≤ (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) := by positivity
          linarith only [hdout_ge, h2, h3]
        exact h1.trans hd
    have htm_ge : centralTNeg P (-gc.left) ≤ tmS.toReal := by
      dsimp [tmS]; rw [SInt.toReal_min]
      refine le_min ?_ ?_
      · rw [SInt.toReal_maxZero]; refine le_trans ?_ (le_max_right 0 _)
        have hm_sub := (DInterval.mem_sub (ptDI_memG bsu1S)
          (DInterval.mem_mul (ptDI_memG mlS) (DInterval.mem_sq (ptDI_memG ep.Al0S)))).2
        have hml_a : mlS.toReal * ep.Al0S.toReal ^ 2 ≤ halfAbsMean P * ep.Al0S.toReal ^ 2 :=
          mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)
        linarith only [hTn_sub, hb1_hi, hml_a, hm_sub]
      · have hd := (DInterval.mem_divPos hwm_pg (ptDI_memG ep.doutS) hwm_mem).2
        have h1 : centralTNeg P (-gc.left) ≤ ep.doutS.toReal / (sigma10DI.lo.toReal + 1) := by
          rw [le_div_iff₀ (by linarith)]
          have h2 : (sigma10DI.lo.toReal + 1) * centralTNeg P (-gc.left) ≤
              (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) :=
            mul_le_mul_of_nonneg_right (by linarith [hsig_mem.1]) hTn_nn
          have h3 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P gc.right :=
            mul_nonneg (by linarith [hsig_lo1, hsig_mem.1]) hTp_nn
          linarith only [hdout_ge, h2, h3]
        exact h1.trans hd
    have hm_o2 := (DInterval.mem_divNat
      (DInterval.mem_mulNat 3
        (DInterval.mem_add (DInterval.mem_mul hkp_mem (ptDI_memG tpS))
          (DInterval.mem_mul hkm_mem (ptDI_memG tmS)))) (by decide : 1 ≤ 8)).2
    push_cast at hm_o2
    have hp_m : (max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right ≤
        subRuBl.toReal ^ 2 * tpS.toReal :=
      mul_le_mul hkp_sq_le htp_ge hTp_nn (sq_nonneg _)
    have hm_m : (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left) ≤
        (rNegTrue - rlS.toReal) ^ 2 * tmS.toReal :=
      mul_le_mul_of_nonneg_left htm_ge (sq_nonneg _)
    linarith only [hm_o2, hp_m, hm_m]
  have hcent_mem : centralI.mem (3 * (muS.toReal * gMaxHi.toReal)) := by
    have hm3 := DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_memG muS) (ptDI_memG gMaxHi))
    push_cast at hm3; exact hm3
  have hcent_val_ge : 3 * muS.toReal *
      max (centralGapG ep.AuS.toReal rlS.toReal rlS.toReal)
        (centralGapG ep.AuS.toReal ruS.toReal ruS.toReal) ≤ 3 * (muS.toReal * gMaxHi.toReal) := by
    have hgMax_ge : max (centralGapG ep.AuS.toReal rlS.toReal rlS.toReal)
        (centralGapG ep.AuS.toReal ruS.toReal ruS.toReal) ≤ gMaxHi.toReal := by
      dsimp [gMaxHi]; rw [SInt.toReal_max]
      exact max_le_max (centralGapGAtRDI_mem ep.AuS rlS).2 (centralGapGAtRDI_mem ep.AuS ruS).2
    have hmul := mul_le_mul_of_nonneg_left hgMax_ge
      (by linarith [hP.halfAbsMean_pos, hm.2] : 0 ≤ 3 * muS.toReal)
    linarith only [hmul, show 3 * (muS.toReal * gMaxHi.toReal) = 3 * muS.toReal * gMaxHi.toReal by ring]
  have hcharge_new :
      3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
        (SInt.min chargeUnlicS (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi).toReal := by
    rw [SInt.toReal_min]
    refine le_min hcharge_unlic ?_
    have hm_add := (DInterval.mem_add hcent_mem (ptDI_memG (SInt.min outer1S outer2S))).2
    have hmin_out : (3 / 8) * ((max (ruS.toReal - ep.Bl0S.toReal) 0) ^ 2 * centralTPos P gc.right +
        (rNegTrue - rlS.toReal) ^ 2 * centralTNeg P (-gc.left)) ≤
        (SInt.min outer1S outer2S).toReal := by
      rw [SInt.toReal_min]; exact le_min houter1_ge houter2_ge
    linarith only [hch_raw, hcent_val_ge, hmin_out, hm_add]
  -- Bound `AcentralS - priceCentralS * D`:
  set wLoS := (DInterval.add
    (DInterval.divNat
      (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo)) (ptDI002 rlS)) 2)
    (ptDI002 glS)).lo
  set wHiS := (DInterval.add
    (DInterval.divNat
      (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS)) 2)
    (ptDI002 guS)).hi
  set leadHiS := (DInterval.mul ⟨blS, buS⟩ ⟨wLoS, wHiS⟩).hi
  set AcentralS := (DInterval.sub
    (DInterval.sub
      (DInterval.add
        (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
          (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
        (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
      (DInterval.divNat (ptDI002 rlS) 2))
    lossValI).hi
  set priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 blS) 2) (ptDI002 coeffCS)).lo
  have hAcentral_bound :
      3 * signedSecondMoment P * supportGapJ P / 2 +
          3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
        AcentralS.toReal - priceCentralS.toReal * supportGapDefect P := by
    set ρ := thirdAbsoluteMoment P
    set β := signedSecondMoment P
    set γ := thirdSignedMoment P
    set σ := Real.sqrt 10
    set D := supportGapDefect P
    have hw_mem : (⟨wLoS, wHiS⟩ : DInterval).mem ((3 + σ) * ρ / 2 + γ) := by
      have hmL := (DInterval.mem_add
        (DInterval.mem_divNat
          (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptDI_memG sigma10DI.lo)) (ptDI_memG rlS))
          (by decide : 1 ≤ 2))
        (ptDI_memG glS)).1
      have hmH := (DInterval.mem_add
        (DInterval.mem_divNat
          (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptDI_memG sigma10DI.hi)) (ptDI_memG ruS))
          (by decide : 1 ≤ 2))
        (ptDI_memG guS)).2
      push_cast at hmL hmH
      have hmulL : (3 + sigma10DI.lo.toReal) * rlS.toReal ≤ (3 + σ) * ρ :=
        mul_le_mul (by linarith [hsig_mem.1]) hρ.1 hrl_pos.le (by positivity)
      have hmulH : (3 + σ) * ρ ≤ (3 + sigma10DI.hi.toReal) * ruS.toReal :=
        mul_le_mul (by linarith [hsig_mem.2]) hρ.2 (hrl_pos.le.trans hρ.1)
          (by linarith [hsig_lo1, hsig_mem.1, hsig_mem.2])
      exact ⟨by linarith only [hmL, hmulL, hγ.1], by linarith only [hmH, hmulH, hγ.2]⟩
    have hlead_ge : β * ((3 + σ) * ρ / 2 + γ) ≤ leadHiS.toReal :=
      (DInterval.mem_mul (show (⟨blS, buS⟩ : DInterval).mem β from hβ) hw_mem).2
    have h5 := integrable_abs_pow_of_ae_abs_le (ae_abs_le_max_of_ae_mem_Icc hsupp) 5
    have hloss3 := hP.cubic_moment_gap_le_loss3 h5
    unfold cubicLoss3 at hloss3
    have hloss_ge : dist ^ 2 / 4 ≤ (γ - ρ * β) ^ 2 / (8 * halfAbsMean P) := by
      have hsq : dist ^ 2 ≤ (γ - ρ * β) ^ 2 := by
        have h1 := pow_le_pow_left₀ hdist0 hdist 2
        rwa [sq_abs] at h1
      have hm_half := hP.two_mul_halfAbsMean_le_one
      exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hP.halfAbsMean_pos]) (by linarith))
    have hJ_id : supportGapJ P = ((3 + σ) * ρ - γ - D) / 3 := by
      dsimp [D, σ, ρ, γ]; unfold supportGapDefect GapFamily.defect
      change supportGapJ P = ((3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
        ((3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P)) / 3
      ring
    have hch_D : 3 * (ρ * supportGapJ1 P - supportGapJ2 P) ≤
        3 * (muS.toReal * gMaxHi.toReal) + coeffCS.toReal * (D - ep.mqLoS.toReal) := by
      have h1 : (Real.sqrt 10 - 1) * centralTPos P gc.right +
          (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) ≤ D - ep.mqLoS.toReal := by
        linarith only [houter_D, hmq_le]
      have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
      linarith only [hch_raw, hcent_val_ge, houter_coeff, h2]
    have hρ3 : ρ ^ 3 ≤ ruS.toReal ^ 3 := pow_le_pow_left₀ (hrl_pos.le.trans hρ.1) hρ.2 3
    have hm_Ac := (DInterval.mem_sub
      (DInterval.mem_sub
        (DInterval.mem_add
          (DInterval.mem_sub (DInterval.mem_add (ptDI_memG leadHiS) hcent_mem)
            (DInterval.mem_mul (ptDI_memG coeffCS) (ptDI_memG ep.mqLoS)))
          (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG ruS) 3) (by decide : 1 ≤ 4)))
        (DInterval.mem_divNat (ptDI_memG rlS) (by decide : 1 ≤ 2)))
      hlv_mem).2
    push_cast at hm_Ac
    have hm_pc := (DInterval.mem_sub
      (DInterval.mem_divNat (ptDI_memG blS) (by decide : 1 ≤ 2)) (ptDI_memG coeffCS)).1
    push_cast at hm_pc
    have hprice_D : priceCentralS.toReal * D ≤ (β / 2 - coeffCS.toReal) * D :=
      mul_le_mul_of_nonneg_right (by linarith only [hm_pc, hβ.1]) hP.supportGapDefect_nonneg
    have hkq_eq : kqMoment P = fifthAbsoluteMoment P / 4 - ρ * fourthMoment P / 2 -
        3 * β * γ / 2 + ρ / 2 := rfl
    change ρ / 2 * fourthMoment P - 1 / 4 * fifthAbsoluteMoment P ≤
      ρ ^ 3 / 4 - (γ - ρ * β) ^ 2 / (8 * halfAbsMean P) at hloss3
    rw [hkq_eq, hJ_id]
    have hid_alg : 3 * β * (((3 + σ) * ρ - γ - D) / 3) / 2 +
        3 * ρ * supportGapJ1 P - 3 * supportGapJ2 P -
        (fifthAbsoluteMoment P / 4 - ρ * fourthMoment P / 2 - 3 * β * γ / 2 + ρ / 2) =
        β * ((3 + σ) * ρ / 2 + γ) + 3 * (ρ * supportGapJ1 P - supportGapJ2 P) +
        (ρ / 2 * fourthMoment P - 1 / 4 * fifthAbsoluteMoment P) - ρ / 2 - (β / 2) * D := by ring
    rw [hid_alg]
    linarith only [hlead_ge, hch_D, hloss3, hloss_ge, hρ3, hρ.1, hm_Ac, hprice_D]
  exact ⟨hdlower_nn, hdlower_le, hcharge_new, hAcentral_bound⟩

/-- Real soundness bundle certified by `precomputeGenBox4 g box = some pre`. -/
structure GenBoxPrecompSound
    (spec : GenInitStageSpec) (g : GenInitGlobalDI) (box : Box4) (pre : GenBoxPrecomp)
    (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  box_valid : box.valid = true
  rl_pos : 0 < pre.rlS.toReal
  ml_pos : 0 < pre.mlS.toReal
  pl_pos : 0 < pre.plS.toReal
  pu_lt1 : pre.puS.toReal < 1
  rho_mem : thirdAbsoluteMoment P ∈ Icc pre.rlS.toReal pre.ruS.toReal
  beta_mem : signedSecondMoment P ∈ Icc pre.blS.toReal pre.buS.toReal
  gamma_mem : thirdSignedMoment P ∈ Icc pre.glS.toReal pre.guS.toReal
  mean_mem : halfAbsMean P ∈ Icc pre.mlS.toReal pre.muS.toReal
  prob_mem : (P : Measure ℝ).real (Ioi 0) ∈ Icc pre.plS.toReal pre.puS.toReal
  a0_mem : posSecondMoment P ∈ Icc pre.asl0S.toReal pre.asu0S.toReal
  a1_mem : negSecondMoment P ∈ Icc pre.asl1S.toReal pre.asu1S.toReal
  b0_lo : pre.bsl0S.toReal ≤ posThirdMoment P
  b1_lo : pre.bsl1S.toReal ≤ negThirdMoment P
  rays_supp : ∃ rNegTrue rPosTrue : ℝ,
    pre.RnegI.mem rNegTrue ∧ pre.RposI.mem rPosTrue ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
  c_mem : optimalConstant 5 ∈ Icc g.c0_lo.toReal pre.ccapS.toReal
  f_rem : |fourierRemainderE P 5 H| ≤ pre.KF_S.toReal + pre.sF_S.toReal * |H|
  k1_mem : k1Moment P ∈ Icc pre.kLoS.toReal pre.kHiS.toReal
  omega_mem : supportGapOmega P ∈ Icc pre.uloS.toReal pre.uhiS.toReal
  astar_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
    pre.AstarS.toReal - pre.priceS.toReal * supportGapDefect P
  central_bound : match pre.centralPair with
    | none => True
    | some (Ac, pc) =>
      3 * signedSecondMoment P * supportGapJ P / 2 +
          3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
        Ac.toReal - pc.toReal * supportGapDefect P
  min_cp_le : pre.minCPriceLo.toReal ≤
    min (g.c0_lo.toReal * pre.priceS.toReal) (pre.ccapS.toReal * pre.priceS.toReal)
  two_corner_raw : ∀ raw_cap : ℝ,
    0 < g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal →
    0 < pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal →
    pre.KF_S.toReal + g.c0_lo.toReal * pre.AconstS.toReal +
      pre.lin0S.toReal ^ 2 / (4 * (g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal)) ≤ raw_cap →
    pre.KF_S.toReal + pre.ccapS.toReal * pre.AconstS.toReal +
      pre.lin1S.toReal ^ 2 / (4 * (pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal)) ≤ raw_cap →
    conservationRemainder P 5 H (optimalConstant 5) ≤ raw_cap
  two_corner_H : ∀ H_cap : ℝ, 0 ≤ H_cap →
    0 < g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal →
    0 < pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal →
    pre.lin0S.toReal ≤ 2 * (g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal) * H_cap →
    pre.lin1S.toReal ≤ 2 * (pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal) * H_cap →
    (pre.KF_S.toReal + g.c0_lo.toReal * pre.AconstS.toReal) + pre.lin0S.toReal * H_cap -
      (g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal) * H_cap ^ 2 < 0 →
    (pre.KF_S.toReal + pre.ccapS.toReal * pre.AconstS.toReal) + pre.lin1S.toReal * H_cap -
      (pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal + pre.qExtraS.toReal) * H_cap ^ 2 < 0 →
    |H| ≤ H_cap

private structure GenBoxStage1Sound (box : Box4) (st1 : GenBoxStage1) (P : ProbabilityMeasure ℝ) : Prop where
  box_valid : box.valid = true
  rl_pos : 0 < st1.rlS.toReal
  ml_pos : 0 < st1.mlS.toReal
  pl_pos : 0 < st1.plS.toReal
  pu_lt1 : st1.puS.toReal < 1
  asu0_pos : 0 < st1.asu0S.toReal
  asu1_pos : 0 < st1.asu1S.toReal
  sq5_pg : sqrt5DI.posGuard = true
  rho_mem : thirdAbsoluteMoment P ∈ Icc st1.rlS.toReal st1.ruS.toReal
  beta_mem : signedSecondMoment P ∈ Icc st1.blS.toReal st1.buS.toReal
  gamma_mem : thirdSignedMoment P ∈ Icc st1.glS.toReal st1.guS.toReal
  mean_mem : halfAbsMean P ∈ Icc st1.mlS.toReal st1.muS.toReal
  prob_mem : (P : Measure ℝ).real (Ioi 0) ∈ Icc st1.plS.toReal st1.puS.toReal
  a0_mem : posSecondMoment P ∈ Icc st1.asl0S.toReal st1.asu0S.toReal
  a1_mem : negSecondMoment P ∈ Icc st1.asl1S.toReal st1.asu1S.toReal
  b0_mem : posThirdMoment P ∈ Icc st1.bsl0S.toReal st1.bsu0S.toReal
  b1_mem : negThirdMoment P ∈ Icc st1.bsl1S.toReal st1.bsu1S.toReal
  c4u0_ge : posFourthMoment P ≤ st1.c4u0S.toReal
  c4u1_ge : negFourthMoment P ≤ st1.c4u1S.toReal
  m4_le : fourthMoment P ≤ st1.McS.toReal
  mc_lt3 : st1.McS.toReal < 3
  m5_le : fifthAbsoluteMoment P ≤ st1.etacS.toReal
  rays : ∃ rNegTrue rPosTrue : ℝ,
    0 < rNegTrue ∧ 0 < rPosTrue ∧
    st1.RnegI.mem rNegTrue ∧ st1.RposI.mem rPosTrue ∧
    st1.RmaxI.mem (max rNegTrue rPosTrue) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue) ∧
    (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue)

private theorem precomputeGenBox4Stage1_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} {st1 : GenBoxStage1}
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hst1 : precomputeGenBox4Stage1 g box = some st1) :
    GenBoxStage1Sound box st1 P := by
  have hP := hhyp.std
  unfold precomputeGenBox4Stage1 at hst1
  obtain ⟨hbv, hst1⟩ := guard_none_eq_someG hst1
  obtain ⟨hρ, hβ, hγ, hm0, ha0, ha1, hb0, hb1, _hbmin_nn, hbmin_sq,
    ⟨rNegTrue, rPosTrue, hRneg_mem, hRpos_mem, hrNeg_pos, hrPos_pos, _, hsupp⟩⟩ :=
    gen_box_scalars_and_rays hg hhyp hbv hmem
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
  set RnegI := selectGenCellRnegDI g.negRays blS g.RnegFbI
  set RposI := selectGenCellRposDI g.posRays buS g.RposFbI
  obtain ⟨hg1, hst1⟩ := guard_none_eq_someG hst1
  simp only [Bool.and_eq_true] at hg1
  rcases hg1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_pos_b, _⟩, _⟩, _⟩, hml0_pos_b⟩, _⟩, hRp_pg⟩, hRn_pg⟩, _⟩, hsq5_pg⟩
  have hrl_pos := sint_blt_zeroG hrl_pos_b
  set RmaxI : DInterval := ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
  set denR := DInterval.add RmaxI halfI
  obtain ⟨hg2, hst1⟩ := guard_none_eq_someG hst1
  rw [Bool.and_eq_true] at hg2
  obtain ⟨hdenR_pg, _hRmax_ge1⟩ := hg2
  set rMaxTrue := max rNegTrue rPosTrue
  have hRmax_mem : RmaxI.mem rMaxTrue := by
    rw [show rMaxTrue = max rPosTrue rNegTrue from max_comm _ _]
    exact mem_maxDI_G hRpos_mem hRneg_mem
  have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rMaxTrue :=
    ae_abs_le_max_of_ae_mem_Icc hsupp
  have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
  have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
  set K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
  set num5 := DInterval.add
    (DInterval.add (DInterval.pow RmaxI 3) (DInterval.mulNat 2 (DInterval.sq RmaxI)))
    (DInterval.add (DInterval.mulNat 3 RmaxI) (DInterval.ofURat ⟨3, 2⟩))
  set K5I := DInterval.divPos num5 denR
  set asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
  set asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
  set asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
  set asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
  set bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
  set bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
  set bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
  set bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
  obtain ⟨hbsu_ok, hst1⟩ := guard_none_eq_someG hst1
  rw [Bool.and_eq_true] at hbsu_ok
  set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
  set ml_rho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptDI002 bminS)))
    (DInterval.mulNat 2 (ptDI002 ruS))).lo
  set ml_a0 := if SInt.ble SInt.zero asl0S then
    (DInterval.divPos (DInterval.sq (ptDI002 asl0S)) (ptDI002 bsu0S)).lo else SInt.zero
  set ml_a1 := if SInt.ble SInt.zero asl1S then
    (DInterval.divPos (DInterval.sq (ptDI002 asl1S)) (ptDI002 bsu1S)).lo else SInt.zero
  set mlS := SInt.max (SInt.max ml0S ml_rho) (SInt.max ml_a0 ml_a1)
  have hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal :=
    ⟨gen_box_tightened_ml_sound hP (lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hρ.2) hρ.2 hbmin_sq
      hm0.1 ha0.1 ha1.1 (sint_blt_zeroG hbsu_ok.1) hb0.2 (sint_blt_zeroG hbsu_ok.2) hb1.2, hm0.2⟩
  have hml_pos : 0 < mlS.toReal := by
    dsimp [mlS]; rw [SInt.toReal_max, SInt.toReal_max]
    exact lt_of_lt_of_le (sint_blt_zeroG hml0_pos_b) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨_hmu_lt, hst1⟩ := guard_true_none_eq_someG hst1
  set DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  set denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
  obtain ⟨hhk_ok, hst1⟩ := guard_none_eq_someG hst1
  simp only [Bool.and_eq_true] at hhk_ok
  rcases hhk_ok with ⟨⟨⟨⟨⟨hasu0_b, hasu1_b⟩, hDU0_b⟩, hDU1_b⟩, hdm0_b⟩, hdm1_b⟩
  set pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set den_hk0 := DInterval.mul RposI (ptDI002 DU0I.hi)
  set ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set den_hk1 := DInterval.mul RnegI (ptDI002 DU1I.hi)
  obtain ⟨hdenhk_ok, hst1⟩ := guard_none_eq_someG hst1
  rw [Bool.and_eq_true] at hdenhk_ok
  set pl_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) RposI)
    (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
  set plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
  set ql_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) RnegI)
    (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
  set qlS := SInt.max ql_cs ql_hk
  set puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
  have hpb_raw : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
    have hpb0 := gen_box_prob_bounds_sound hg hP hhyp.prob_mem hRneg_mem hRpos_mem hsupp
      hm ha0 ha1 hb0 hb1 hml_pos.le (sint_blt_zeroG hasu0_b) (sint_blt_zeroG hasu1_b)
      (sint_blt_zeroG hDU0_b) (sint_blt_zeroG hDU1_b) hRp_pg hRn_pg
    dsimp only at hpb0
    have hd0 : den_hk0.posGuard = true := hdenhk_ok.1
    have hd1 : den_hk1.posGuard = true := hdenhk_ok.2
    dsimp only [plS, pl_cs, pl_hk, num_hk0, den_hk0, DU0I,
      puS, oneI, qlS, ql_cs, ql_hk, num_hk1, den_hk1, DU1I] at hd0 hd1 ⊢
    simpa only [hd0, hd1, ↓reduceIte] using hpb0
  obtain ⟨hplpu_ok, hst1⟩ := guard_none_eq_someG hst1
  simp only [Bool.and_eq_true] at hplpu_ok
  have hpl_pos := sint_blt_zeroG hplpu_ok.1.1
  have hpu_lt1 : puS.toReal < 1 :=
    ((SInt.blt_iff_toReal_lt _ _).mp hplpu_ok.1.2).trans_le mem_one_natG.1
  obtain ⟨hc4u0, hc4u1, hMrad_le, hM4_Mc⟩ := gen_box_fourthMoment_sound hP hrNeg_pos hrPos_pos
    hRneg_mem hRpos_mem hsupp hdenR_pg hρ hγ hm ha0 ha1 hb0 hb1
    (sint_blt_zeroG hdm0_b) (sint_blt_zeroG hdm1_b)
  set DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
  set DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
  set corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
  set corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
  set c4u0S := (DInterval.sub (DInterval.mul RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi
  set c4u1S := (DInterval.sub (DInterval.mul RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi
  set MradS := SInt.min (DInterval.mul RmaxI (ptDI002 ruS)).hi
    (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
  set diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
  set Mc_hankS := (DInterval.sub
    (DInterval.divNat
      (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptDI002 ruS)) diffTermI) 2)
    (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
  set McS := SInt.min MradS Mc_hankS
  obtain ⟨hMc3_b, hst1⟩ := guard_none_eq_someG hst1
  have hMc3 : McS.toReal < 3 := ((SInt.blt_iff_toReal_lt _ _).mp hMc3_b).trans_le mem_three_natG.1
  set corr5_0S := (DInterval.divPos
    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo)))
    (ptDI002 DU0I.hi)).lo
  set corr5_1S := (DInterval.divPos
    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo)))
    (ptDI002 DU1I.hi)).lo
  set eta_radS := SInt.min (DInterval.mul RmaxI (ptDI002 MradS)).hi
    (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptDI002 ruS) oneI))).hi
  set eta_hankS := (DInterval.sub
    (DInterval.add (DInterval.mul RposI (ptDI002 c4u0S)) (DInterval.mul RnegI (ptDI002 c4u1S)))
    (DInterval.add (ptDI002 corr5_0S) (ptDI002 corr5_1S))).hi
  set etacS := SInt.min eta_radS (SInt.min (DInterval.mul RmaxI (ptDI002 McS)).hi eta_hankS)
  injection hst1 with hst1_eq
  subst hst1_eq
  have hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal := by
    have hrMax_nn : 0 ≤ rMaxTrue := hrPos_pos.le.trans (le_max_right _ _)
    have hK5_mem : K5I.mem
        ((rMaxTrue ^ 3 + 2 * rMaxTrue ^ 2 + 3 * rMaxTrue + 3 / 2) / (rMaxTrue + 1 / 2)) := by
      have hnum5 := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_pow hRmax_mem 3) (DInterval.mem_mulNat 2 (DInterval.mem_sq hRmax_mem)))
        (DInterval.mem_add (DInterval.mem_mulNat 3 hRmax_mem) mem_3_2_uratG)
      push_cast at hnum5
      simpa [K5I, num5, denR, add_assoc] using
        DInterval.mem_divPos hdenR_pg hnum5 (DInterval.mem_add hRmax_mem mem_half_uratG)
    have hM5_rad : fifthAbsoluteMoment P ≤ eta_radS.toReal := by
      have hm5 := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp_sym hρ.2
      unfold compensatedRadialM5 at hm5
      dsimp [eta_radS, oneI]; rw [SInt.toReal_min]
      refine hm5.trans (min_le_min ?_ ?_)
      · have hMrad_le' : compensatedRadialM4 rMaxTrue ruS.toReal ≤ MradS.toReal := by
          dsimp [rMaxTrue]; rw [max_comm]; exact hMrad_le
        exact (mul_le_mul_of_nonneg_left hMrad_le' hrMax_nn).trans
          (DInterval.mem_mul hRmax_mem (ptDI_memG MradS)).2
      · exact (DInterval.mem_add mem_one_natG
          (DInterval.mem_mul hK5_mem (DInterval.mem_sub (ptDI_memG ruS) mem_one_natG))).2
    have hM5_RMc : fifthAbsoluteMoment P ≤ (DInterval.mul RmaxI (ptDI002 McS)).hi.toReal := by
      have hm5_le_rm4 : fifthAbsoluteMoment P ≤ rMaxTrue * fourthMoment P := by
        unfold fifthAbsoluteMoment fourthMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h5 (h4.const_mul rMaxTrue) ?_
        filter_upwards [hsupp_sym] with x hx
        have hpow : |x| ^ 5 = |x| * x ^ 4 := by
          have h4abs : |x| ^ 4 = x ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
          rw [pow_succ', h4abs]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      exact (hm5_le_rm4.trans (mul_le_mul_of_nonneg_left hM4_Mc hrMax_nn)).trans
        (DInterval.mem_mul hRmax_mem (ptDI_memG McS)).2
    have hM5_hk : fifthAbsoluteMoment P ≤ eta_hankS.toReal := by
      have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
        filter_upwards [hsupp] with x hx _; exact hx.2
      have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
        filter_upwards [hsupp] with x hx _; linarith only [hx.1]
      have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
      have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
      have hDU0_pg : (ptDI002 DU0I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zeroG hDU0_b)
      have hDU1_pg : (ptDI002 DU1I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zeroG hDU1_b)
      have hDU0_ge := (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG asu0S)) (ptDI_memG bsl0S)).2
      have hDU1_ge := (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG asu1S)) (ptDI_memG bsl1S)).2
      have hcorr5_0 : corr5_0S.toReal ≤
          (max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal)) ^ 2 / DU0I.hi.toReal := by
        set d5_0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo
        have hdl : d5_0.toReal ≤ max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal) := by
          dsimp [d5_0]; rw [SInt.toReal_maxZero]
          exact max_le_max le_rfl
            (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptDI_memG bsl0S)) (ptDI_memG c4u0S)).1
        have hsq := pow_le_pow_left₀ (by dsimp [d5_0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
        exact (DInterval.mem_divPos hDU0_pg (DInterval.mem_sq (ptDI_memG d5_0))
          (ptDI_memG DU0I.hi)).1.trans (div_le_div_of_nonneg_right hsq (sint_blt_zeroG hDU0_b).le)
      have hcorr5_1 : corr5_1S.toReal ≤
          (max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal)) ^ 2 / DU1I.hi.toReal := by
        set d5_1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo
        have hdl : d5_1.toReal ≤ max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal) := by
          dsimp [d5_1]; rw [SInt.toReal_maxZero]
          exact max_le_max le_rfl
            (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptDI_memG bsl1S)) (ptDI_memG c4u1S)).1
        have hsq := pow_le_pow_left₀ (by dsimp [d5_1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
        exact (DInterval.mem_divPos hDU1_pg (DInterval.mem_sq (ptDI_memG d5_1))
          (ptDI_memG DU1I.hi)).1.trans (div_le_div_of_nonneg_right hsq (sint_blt_zeroG hDU1_b).le)
      have hc5_0 := hhk0.2.2.2.2.2.2 DU0I.hi.toReal c4u0S.toReal corr5_0S.toReal
        (sint_blt_zeroG hDU0_b) hDU0_ge hc4u0 hcorr5_0
      have hc5_1 := hhk1.2.2.2.2.2.2 DU1I.hi.toReal c4u1S.toReal corr5_1S.toReal
        (sint_blt_zeroG hDU1_b) hDU1_ge hc4u1 hcorr5_1
      have hsum5 := (posFifthMoment_add_negFifthMoment h5).symm
      have hdi := (DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_mul hRpos_mem (ptDI_memG c4u0S))
          (DInterval.mem_mul hRneg_mem (ptDI_memG c4u1S)))
        (DInterval.mem_add (ptDI_memG corr5_0S) (ptDI_memG corr5_1S))).2
      linarith only [hsum5, hc5_0, hc5_1, hdi]
    change fifthAbsoluteMoment P ≤
      (SInt.min eta_radS (SInt.min (DInterval.mul RmaxI (ptDI002 McS)).hi eta_hankS)).toReal
    rw [SInt.toReal_min eta_radS, SInt.toReal_min (DInterval.mul RmaxI (ptDI002 McS)).hi eta_hankS]
    exact le_min hM5_rad (le_min hM5_RMc hM5_hk)
  exact {
    box_valid := hbv, rl_pos := hrl_pos, ml_pos := hml_pos, pl_pos := hpl_pos, pu_lt1 := hpu_lt1,
    asu0_pos := sint_blt_zeroG hasu0_b, asu1_pos := sint_blt_zeroG hasu1_b, sq5_pg := hsq5_pg,
    rho_mem := hρ, beta_mem := hβ, gamma_mem := hγ, mean_mem := hm, prob_mem := hpb_raw,
    a0_mem := ha0, a1_mem := ha1, b0_mem := hb0, b1_mem := hb1,
    c4u0_ge := hc4u0, c4u1_ge := hc4u1, m4_le := hM4_Mc, mc_lt3 := hMc3, m5_le := hM5_etac,
    rays := ⟨rNegTrue, rPosTrue, hrNeg_pos, hrPos_pos, hRneg_mem, hRpos_mem, hRmax_mem, hsupp, hsupp_sym⟩
  }

private theorem precomputeGenBox4Fourier_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rMaxTrue : ℝ} {RmaxI : DInterval} {glS guS McS etacS KF_S sF_S : SInt}
    (hRmax_mem : RmaxI.mem rMaxTrue)
    (hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rMaxTrue)
    (hM4_Mc : fourthMoment P ≤ McS.toReal) (hMc3 : McS.toReal < 3)
    (hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ spec.I_high_sq5.toReal)
    (hsq5_pg : sqrt5DI.posGuard = true)
    (H : ℝ)
    (hf : precomputeGenBox4Fourier g RmaxI glS guS McS etacS = some (KF_S, sF_S)) :
    0 ≤ sF_S.toReal ∧ |fourierRemainderE P 5 H| ≤ KF_S.toReal + sF_S.toReal * |H| := by
  unfold precomputeGenBox4Fourier at hf
  obtain ⟨hrg_ok, hf⟩ := guard_none_eq_someG hf
  simp only [Bool.and_eq_true] at hrg_ok
  rcases hrg_ok with ⟨⟨⟨hg2_b, hR2g_b⟩, hg37_b⟩, hRg_pg⟩
  have hF_rem := gen_box_fourier_sound hg hP hRmax_mem hsupp_sym hM4_Mc hMc3 hM5_etac
    hγ hhigh hsq5_pg hg2_b hR2g_b hg37_b hRg_pg H
  dsimp -zetaDelta only at hf hF_rem
  obtain ⟨hsF_b, hf⟩ := guard_none_eq_someG hf
  injection hf with hpair
  obtain ⟨hKF, hsF⟩ := Prod.mk.inj hpair
  subst hKF hsF
  exact ⟨sint_ble_zeroG hsF_b, hF_rem⟩

private theorem precomputeGenBox4KOmegaUnlic_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rNegTrue rPosTrue : ℝ} {RnegI : DInterval}
    {rlS ruS blS buS glS guS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S c4u0S c4u1S McS : SInt}
    (hRneg_mem : RnegI.mem rNegTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (hrl_pos : 0 < rlS.toReal)
    (hasu0_pos : 0 < asu0S.toReal) (hasu1_pos : 0 < asu1S.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hm : halfAbsMean P ≤ muS.toReal) (hm_lo : ∃ ml : ℝ, ml ≤ halfAbsMean P)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hc4u0 : posFourthMoment P ≤ c4u0S.toReal)
    (hc4u1 : negFourthMoment P ≤ c4u1S.toReal)
    (hM4_Mc : fourthMoment P ≤ McS.toReal) :
    let ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
      asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
    k1Moment P ∈ Icc ko.kLoS.toReal ko.kHiS.toReal ∧
    supportGapOmega P ∈ Icc ko.uloS.toReal ko.uhiS.toReal ∧
    0 ≤ ko.distS.toReal ∧
    ko.distS.toReal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P| ∧
    ko.lossValI.mem (ko.distS.toReal ^ 2 / 4) ∧
    ko.gamPotI.mem ((rNegTrue - rlS.toReal) ^ 2 / 8) ∧
    (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ ko.bjS.toReal ∧
    3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ ko.chargeUnlicS.toReal ∧
    0 ≤ ko.dlowerBaseS.toReal ∧
    ko.dlowerBaseS.toReal ≤ supportGapDefect P := by
  dsimp only [precomputeGenBox4KOmegaUnlic]
  obtain ⟨ml_w, hm1⟩ := hm_lo
  set halfI := DInterval.ofURat ⟨1, 2⟩
  set c4lo0S := if SInt.ble SInt.zero bsl0S then
    (DInterval.divPos (DInterval.sq (ptDI002 bsl0S)) (ptDI002 asu0S)).lo else SInt.zero
  set c4lo1S := if SInt.ble SInt.zero bsl1S then
    (DInterval.divPos (DInterval.sq (ptDI002 bsl1S)) (ptDI002 asu1S)).lo else SInt.zero
  set rg_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 glS)).lo
    (DInterval.mul (ptDI002 ruS) (ptDI002 glS)).lo
  set rg_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 guS)).hi
    (DInterval.mul (ptDI002 ruS) (ptDI002 guS)).hi
  set kLoS := (DInterval.sub
    (DInterval.sub (DInterval.sub (ptDI002 c4lo0S) (ptDI002 c4u1S)) (DInterval.mulNat 3 (ptDI002 buS)))
    (DInterval.divNat (DInterval.mulNat 3 (ptDI002 rg_hiS)) 2)).lo
  set kHiS := (DInterval.sub
    (DInterval.sub (DInterval.sub (ptDI002 c4u0S) (ptDI002 c4lo1S)) (DInterval.mulNat 3 (ptDI002 blS)))
    (DInterval.divNat (DInterval.mulNat 3 (ptDI002 rg_loS)) 2)).hi
  set uloS := (DInterval.ofSRat ⟨true, 1, 2⟩).lo
  set uhiS := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI002 McS)) 3) halfI).hi
  have hk1_mem : k1Moment P ∈ Icc kLoS.toReal kHiS.toReal := by
    have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
      filter_upwards [hsupp] with x hx _; exact hx.2
    have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
      filter_upwards [hsupp] with x hx _; linarith only [hx.1]
    have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm1 hm ha0.1 ha0.2 hb0.1 hb0.2
    have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm1 hm ha1.1 ha1.2 hb1.1 hb1.2
    have hasu0_pg : (ptDI002 asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
    have hasu1_pg : (ptDI002 asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
    have hc4lo0_le : c4lo0S.toReal ≤ posFourthMoment P := by
      dsimp [c4lo0S]; cases hbsl0 : SInt.ble SInt.zero bsl0S
      · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
        exact integral_nonneg fun _ => by positivity
      · simp only [↓reduceIte]
        exact (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptDI_memG bsl0S))
          (ptDI_memG asu0S)).1.trans (hhk0.2.2.2.1 (sint_ble_zeroG hbsl0) hasu0_pos)
    have hc4lo1_le : c4lo1S.toReal ≤ negFourthMoment P := by
      dsimp [c4lo1S]; cases hbsl1 : SInt.ble SInt.zero bsl1S
      · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
        exact integral_nonneg fun _ => by positivity
      · simp only [↓reduceIte]
        exact (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptDI_memG bsl1S))
          (ptDI_memG asu1S)).1.trans (hhk1.2.2.2.1 (sint_ble_zeroG hbsl1) hasu1_pos)
    have hsf_eq := (posFourthMoment_sub_negFourthMoment h4).symm
    have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hrl_pos.le.trans hρ.1
    have hrg_lo : rg_loS.toReal ≤ thirdAbsoluteMoment P * thirdSignedMoment P := by
      dsimp [rg_loS]; rw [SInt.toReal_min]
      have h1 := (DInterval.mem_mul (ptDI_memG rlS) (ptDI_memG glS)).1
      have h2 := (DInterval.mem_mul (ptDI_memG ruS) (ptDI_memG glS)).1
      have hm1' : thirdAbsoluteMoment P * glS.toReal ≤ thirdAbsoluteMoment P * thirdSignedMoment P :=
        mul_le_mul_of_nonneg_left hγ.1 hρ_nn
      by_cases hgl0 : 0 ≤ glS.toReal
      · exact (min_le_left _ _).trans (h1.trans ((mul_le_mul_of_nonneg_right hρ.1 hgl0).trans hm1'))
      · exact (min_le_right _ _).trans (h2.trans
          ((mul_le_mul_of_nonpos_right hρ.2 (not_le.mp hgl0).le).trans hm1'))
    have hrg_hi : thirdAbsoluteMoment P * thirdSignedMoment P ≤ rg_hiS.toReal := by
      dsimp [rg_hiS]; rw [SInt.toReal_max]
      have h1 := (DInterval.mem_mul (ptDI_memG rlS) (ptDI_memG guS)).2
      have h2 := (DInterval.mem_mul (ptDI_memG ruS) (ptDI_memG guS)).2
      have hm1' : thirdAbsoluteMoment P * thirdSignedMoment P ≤ thirdAbsoluteMoment P * guS.toReal :=
        mul_le_mul_of_nonneg_left hγ.2 hρ_nn
      by_cases hgu0 : 0 ≤ guS.toReal
      · exact hm1'.trans ((mul_le_mul_of_nonneg_right hρ.2 hgu0).trans (h2.trans (le_max_right _ _)))
      · exact hm1'.trans ((mul_le_mul_of_nonpos_right hρ.1 (not_le.mp hgu0).le).trans
          (h1.trans (le_max_left _ _)))
    have hkLo_le := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_sub (ptDI_memG c4lo0S) (ptDI_memG c4u1S))
        (DInterval.mem_mulNat 3 (ptDI_memG buS)))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3 (ptDI_memG rg_hiS)) (by decide : 1 ≤ 2))).1
    have hkHi_ge := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_sub (ptDI_memG c4u0S) (ptDI_memG c4lo1S))
        (DInterval.mem_mulNat 3 (ptDI_memG blS)))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3 (ptDI_memG rg_loS)) (by decide : 1 ≤ 2))).2
    push_cast at hkLo_le hkHi_ge
    unfold k1Moment k1FromMoments
    exact ⟨by linarith only [hkLo_le, hsf_eq, hc4lo0_le, hc4u1, hβ.2, hrg_hi],
      by linarith only [hkHi_ge, hsf_eq, hc4u0, hc4lo1_le, hβ.1, hrg_lo]⟩
  have hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal := by
    obtain ⟨hol, hou⟩ := hP.supportGapOmega_bounds h4 hM4_Mc
    have hulo : uloS.toReal ≤ -(1 / 2 : ℝ) := by linarith only [mem_neg_half_sratG.1]
    have huhi := (DInterval.mem_sub
      (DInterval.mem_divNat (DInterval.mem_mulNat 2 (ptDI_memG McS)) (by decide : 1 ≤ 3))
      mem_half_uratG).2
    push_cast at huhi
    exact ⟨hulo.trans hol, hou.trans huhi⟩
  obtain ⟨hdist0, hdist_le⟩ := gen_box_dist_le hrl_pos.le hρ hβ hγ
  set rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
    (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
  set rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
    (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
  set distS := SInt.maxZero (SInt.max
    (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
    (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
  set lossValI := DInterval.divNat (DInterval.sq (ptDI002 distS)) 4
  set gamPotI := DInterval.divNat (DInterval.sq (DInterval.sub RnegI (ptDI002 rlS))) 8
  set JhS := SInt.min (DInterval.add (ptDI002 ruS) (DInterval.mulNat 2 (ptDI002 muS))).hi
    (DInterval.divNat
      (DInterval.sub (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS))
        (ptDI002 glS)) 3).hi
  set JgHiS := (DInterval.add (ptDI002 JhS) (ptDI002 guS)).hi
  set bjS := SInt.max
    (SInt.max (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 blS) (ptDI002 glS))) 2).hi
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 blS) (ptDI002 JgHiS))) 2).hi)
    (SInt.max (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 buS) (ptDI002 glS))) 2).hi
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 buS) (ptDI002 JgHiS))) 2).hi)
  set chargeUnlicS := (DInterval.add
    (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul gamPotI (DInterval.sub (ptDI002 ruS) (ptDI002 glS)))) 2)
    (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (DInterval.sq (ptDI002 ruS)) (ptDI002 JhS))) 8)).hi
  set dlowerBaseS := SInt.maxZero
    (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (DInterval.mulNat 6 (ptDI002 muS))).lo
  have hJh_ge : supportGapJ P ≤ JhS.toReal := by
    dsimp [JhS]; rw [SInt.toReal_min]
    refine le_min ?_ ?_
    · have h1 := hP.supportGapJ_bounds.2.1
      have hdi := (DInterval.mem_add (ptDI_memG ruS) (DInterval.mem_mulNat 2 (ptDI_memG muS))).2
      push_cast at hdi; linarith only [h1, hρ.2, hm, hdi]
    · have hD_nn := hP.supportGapDefect_nonneg
      unfold supportGapDefect GapFamily.defect at hD_nn
      change 0 ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P at hD_nn
      have hdi := (DInterval.mem_divNat
        (DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_add mem_three_natG (ptDI_memG sigma10DI.hi)) (ptDI_memG ruS))
          (ptDI_memG glS)) (by decide : 1 ≤ 3)).2
      push_cast at hdi
      have hmul : (3 + Real.sqrt 10) * thirdAbsoluteMoment P ≤
          (3 + sigma10DI.hi.toReal) * ruS.toReal :=
        mul_le_mul (by linarith [mem_sigma10DI.2]) hρ.2 (hrl_pos.le.trans hρ.1)
          (by linarith [Real.sqrt_nonneg 10, mem_sigma10DI.2])
      linarith only [hD_nn, hdi, hmul, hγ.1]
  have hbj_le : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ bjS.toReal := by
    have hJg_lo : glS.toReal ≤ supportGapJ P + thirdSignedMoment P := by
      linarith only [hP.supportGapJ_bounds.1, hγ.1]
    have hJg_hi : supportGapJ P + thirdSignedMoment P ≤ JgHiS.toReal := by
      have hdi := (DInterval.mem_add (ptDI_memG JhS) (ptDI_memG guS)).2
      linarith only [hJh_ge, hγ.2, hdi]
    have hc_mem : ∀ b_s jg_s : SInt,
        (3 / 2) * b_s.toReal * jg_s.toReal ≤
          (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 b_s) (ptDI002 jg_s))) 2).hi.toReal := by
      intro b_s jg_s
      have hm_c := (DInterval.mem_divNat
        (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_memG b_s) (ptDI_memG jg_s)))
        (by decide : 1 ≤ 2)).2
      push_cast at hm_c
      linarith only [hm_c,
        show (3 : ℝ) * (b_s.toReal * jg_s.toReal) / 2 = (3 / 2) * b_s.toReal * jg_s.toReal by ring]
    dsimp [bjS]; simp only [SInt.toReal_max]
    have hstep_jg : ∀ b_s : SInt,
        (3 / 2) * b_s.toReal * (supportGapJ P + thirdSignedMoment P) ≤
          max ((3 / 2) * b_s.toReal * glS.toReal) ((3 / 2) * b_s.toReal * JgHiS.toReal) := by
      intro b_s
      by_cases hb0_s : 0 ≤ b_s.toReal
      · exact (mul_le_mul_of_nonneg_left hJg_hi (by positivity)).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hJg_lo (by linarith)).trans (le_max_left _ _)
    have hstep_b : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤
        max ((3 / 2) * blS.toReal * (supportGapJ P + thirdSignedMoment P))
          ((3 / 2) * buS.toReal * (supportGapJ P + thirdSignedMoment P)) := by
      by_cases hjg0 : 0 ≤ supportGapJ P + thirdSignedMoment P
      · exact (mul_le_mul_of_nonneg_right
          (by linarith only [hβ.2] : (3 / 2) * signedSecondMoment P ≤ (3 / 2) * buS.toReal) hjg0).trans
          (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right
          (by linarith only [hβ.1] : (3 / 2) * blS.toReal ≤ (3 / 2) * signedSecondMoment P)
          (not_le.mp hjg0).le).trans (le_max_left _ _)
    exact hstep_b.trans (max_le
      ((hstep_jg blS).trans ((max_le_max (hc_mem blS glS) (hc_mem blS JgHiS)).trans (le_max_left _ _)))
      ((hstep_jg buS).trans ((max_le_max (hc_mem buS glS) (hc_mem buS JgHiS)).trans (le_max_right _ _))))
  have hgp_mem : gamPotI.mem ((rNegTrue - rlS.toReal) ^ 2 / 8) := by
    have hm_gp := DInterval.mem_divNat (DInterval.mem_sq (DInterval.mem_sub hRneg_mem (ptDI_memG rlS)))
      (by decide : 1 ≤ 8)
    push_cast at hm_gp; exact hm_gp
  have hlv_mem : lossValI.mem (distS.toReal ^ 2 / 4) := by
    have hm_lv := DInterval.mem_divNat (DInterval.mem_sq (ptDI_memG distS)) (by decide : 1 ≤ 4)
    push_cast at hm_lv; exact hm_lv
  have hcharge_unlic : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
      chargeUnlicS.toReal := by
    have hneg_c := hP.countable_negative_gap_charge_asymmetric hsupp hρ.1
    have hρ2 : thirdAbsoluteMoment P ^ 2 ≤ ruS.toReal ^ 2 :=
      pow_le_pow_left₀ (hrl_pos.le.trans hρ.1) hρ.2 2
    have h1 : (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P ≤
        (3 / 8) * ruS.toReal ^ 2 * JhS.toReal :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ2 (by norm_num)) hJh_ge
        hP.supportGapJ_bounds.1 (by positivity)
    have h2 : (3 / 2) * ((rNegTrue - rlS.toReal) ^ 2 / 8) *
        (thirdAbsoluteMoment P - thirdSignedMoment P) ≤
        (3 / 2) * ((rNegTrue - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ.2, hγ.1]) (by positivity)
    have hdi := (DInterval.mem_add
      (DInterval.mem_divNat (DInterval.mem_mulNat 3
        (DInterval.mem_mul hgp_mem (DInterval.mem_sub (ptDI_memG ruS) (ptDI_memG glS))))
        (by decide : 1 ≤ 2))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3
        (DInterval.mem_mul (DInterval.mem_sq (ptDI_memG ruS)) (ptDI_memG JhS)))
        (by decide : 1 ≤ 8))).2
    push_cast at hdi
    linarith only [hneg_c, h1, h2, hdi,
      show (3 : ℝ) * (((rNegTrue - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal)) / 2 =
        (3 / 2) * ((rNegTrue - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal) by ring,
      show (3 : ℝ) * (ruS.toReal ^ 2 * JhS.toReal) / 8 =
        (3 / 8) * ruS.toReal ^ 2 * JhS.toReal by ring]
  have hdlower_base_nn : 0 ≤ dlowerBaseS.toReal := by
    dsimp [dlowerBaseS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hdlower_base_le : dlowerBaseS.toReal ≤ supportGapDefect P := by
    dsimp [dlowerBaseS]; rw [SInt.toReal_maxZero]
    refine max_le hP.supportGapDefect_nonneg ?_
    have hlo := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG sigma10DI.lo) (ptDI_memG rlS)) (ptDI_memG guS))
      (DInterval.mem_mulNat 6 (ptDI_memG muS))).1
    push_cast at hlo
    have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
      mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
    linarith only [hlo, h1, hγ.2, hm, hP.supportGapDefect_ge_compulsory]
  exact ⟨hk1_mem, hu_mem, hdist0, hdist_le, hlv_mem, hgp_mem,
    hbj_le, hcharge_unlic, hdlower_base_nn, hdlower_base_le⟩

private def CentralPairBound (P : ProbabilityMeasure ℝ)
    (centralPair : Option (SInt × SInt)) : Prop :=
  match centralPair with
  | none => True
  | some (Ac, pc) =>
    3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      Ac.toReal - pc.toReal * supportGapDefect P

private theorem precomputeGenBox4LicPack_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {rNegTrue rPosTrue distVal : ℝ} {RposI RnegI lossValI : DInterval}
    {rlS ruS blS buS glS guS plS puS mlS muS asl0S asu0S asl1S asu1S
     bsl0S bsu0S bsl1S bsu1S chargeUnlicS dlowerBaseS chargeS dlowerS : SInt}
    {centralPair : Option (SInt × SInt)}
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hrl_pos : 0 < rlS.toReal) (hml_pos : 0 < mlS.toReal)
    (hpl_pos : 0 < plS.toReal) (hpu_lt1 : puS.toReal < 1)
    (hpb_raw : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hdist0 : 0 ≤ distVal)
    (hdist_le : distVal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hlv_mem : lossValI.mem (distVal ^ 2 / 4))
    (hcharge_unlic : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeUnlicS.toReal)
    (hdlower_base_nn : 0 ≤ dlowerBaseS.toReal)
    (hdlower_base_le : dlowerBaseS.toReal ≤ supportGapDefect P)
    (hlic : precomputeGenBox4LicPack g.dInS RposI RnegI lossValI
      rlS ruS blS buS glS guS plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsu0S bsl1S bsu1S chargeUnlicS dlowerBaseS = some (chargeS, dlowerS, centralPair)) :
    0 ≤ dlowerS.toReal ∧ dlowerS.toReal ≤ supportGapDefect P ∧
    3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeS.toReal ∧
    CentralPairBound P centralPair := by
  have hP := hhyp.std
  unfold precomputeGenBox4LicPack at hlic
  cases hdIn_opt : g.dInS with
  | none =>
    rw [hdIn_opt] at hlic
    injection hlic with htup
    rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
    rcases Prod.mk.inj htup2 with ⟨rfl, rfl⟩
    exact ⟨hdlower_base_nn, hdlower_base_le, hcharge_unlic, trivial⟩
  | some dInS =>
    rw [hdIn_opt] at hlic
    dsimp -zetaDelta only at hlic
    have hrel_d := hg.dIn_rel; have hh_d := hhyp.d_in_ok
    cases hspec_d : spec.d_in with
    | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
    | some dIn =>
      rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
      have hD_in : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d.2
      cases hcomp : computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
          bsl0S bsl1S rlS guS RposI RnegI dInS with
      | none =>
        rw [hcomp] at hlic
        injection hlic with htup
        rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
        rcases Prod.mk.inj htup2 with ⟨rfl, rfl⟩
        exact ⟨hdlower_base_nn, hdlower_base_le, hcharge_unlic, trivial⟩
      | some epRes =>
        rw [hcomp] at hlic
        have hep_snd := computeGenGapEndpointsDI_sound hP hRneg_mem hRpos_mem hsupp
          hpl_pos hpu_lt1 hpb_raw hm ha0 ha1 hb0.1 hb1.1 hrl_pos.le hρ hγ.2 hD_in hcomp
        cases epRes with
        | empty => exact False.elim hep_snd
        | ok ep =>
          dsimp -zetaDelta only at hlic
          dsimp only at hep_snd
          by_cases hw_chk : ((DInterval.sub (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)).posGuard &&
              (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 1)).posGuard &&
              SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
              SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) = true
          · simp (config := { zetaDelta := false }) only [hw_chk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlic
            injection hlic with htup
            rcases Prod.mk.inj htup with ⟨hch_eq, htup2⟩
            rcases Prod.mk.inj htup2 with ⟨hdln_eq, hcp_eq⟩
            subst hch_eq hdln_eq hcp_eq
            simp only [Bool.and_eq_true] at hw_chk
            rcases hw_chk with ⟨⟨⟨⟨⟨hwp_pg, hwm_pg⟩, _⟩, _⟩, _⟩, _⟩
            obtain ⟨hdln_nn, hdln_le, hch_new, hAc_new⟩ :=
              gen_box_licPack_sound hP hRneg_mem hRpos_mem hsupp hrl_pos hρ hβ hγ
                hml_pos hm hb0.2 hb1.2 hdist0 hdist_le hlv_mem hcharge_unlic
                hdlower_base_nn hdlower_base_le hep_snd hwp_pg hwm_pg
            exact ⟨hdln_nn, hdln_le, hch_new, hAc_new⟩
          · simp (config := { zetaDelta := false }) only [hw_chk, Bool.not_false, ↓reduceIte] at hlic
            injection hlic with htup
            rcases Prod.mk.inj htup with ⟨rfl, htup2⟩
            rcases Prod.mk.inj htup2 with ⟨rfl, rfl⟩
            exact ⟨hdlower_base_nn, hdlower_base_le, hcharge_unlic, trivial⟩

private theorem computeGenCcapDI_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {dlowerS rlS ccapS : SInt}
    (hrl_pos : 0 < rlS.toReal)
    (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hdlower_nn : 0 ≤ dlowerS.toReal)
    (hdlower_le_D : dlowerS.toReal ≤ supportGapDefect P)
    (hccap : computeGenCcapDI g.rawInI g.cap_hi g.c0_lo dlowerS rlS = some ccapS) :
    optimalConstant 5 ∈ Icc g.c0_lo.toReal ccapS.toReal := by
  have hP := hhyp.std
  have hc_ge_c0 : g.c0_lo.toReal ≤ optimalConstant 5 :=
    hg.c0_lo_le.trans (hhyp.c0_le_ce.trans hhyp.c_gt_ce.le)
  unfold computeGenCcapDI at hccap
  cases hrIn_opt : g.rawInI with
  | none =>
    rw [hrIn_opt] at hccap; injection hccap with hccap_eq; subst hccap_eq
    exact ⟨hc_ge_c0, hhyp.c_le_cap.trans hg.cap_hi_ge⟩
  | some rInI =>
    rw [hrIn_opt] at hccap
    set oneI := DInterval.ofNat 1
    set num_eI := DInterval.sub (DInterval.divNat rInI 5)
      (DInterval.divNat
        (DInterval.mul
          (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
            (DInterval.sub oneI (DInterval.divNat rInI 2)))
          (ptDI002 dlowerS)) 6)
    obtain ⟨hnum_b, hccap⟩ := guard_pos_eq_someG hccap
    set ccap_e := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
      (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi
    obtain ⟨_hc0_b, hccap⟩ := guard_pos_eq_someG hccap
    injection hccap with hccap_eq; subst hccap_eq
    refine ⟨hc_ge_c0, ?_⟩
    rw [SInt.toReal_min]
    refine le_min (hhyp.c_le_cap.trans hg.cap_hi_ge) ?_
    have hrel := hg.rawIn_rel; have hh_r := hhyp.raw_in_ok
    cases hspec_r : spec.raw_in with
    | none => rw [hspec_r, hrIn_opt] at hrel; exact False.elim hrel
    | some rIn =>
      rw [hspec_r, hrIn_opt] at hrel; rw [hspec_r] at hh_r
      obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
      have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains hP 5 (by decide) H
        hhyp.attains hhyp.c_gt_ce.le (N := 5) (by norm_num) (by norm_num)
        hh_r (by linarith only [hrIn_le2]) hdlower_nn hdlower_le_D hrl_pos hρ_lo
      have hnum_mem : num_eI.mem
          (rIn.toReal / 5 - (3988 / 10000 : ℝ) * (1 - 5 * rIn.toReal / (2 * 5)) *
            dlowerS.toReal / 6) := by
        have hm_sub := DInterval.mem_sub
          (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 5))
          (DInterval.mem_divNat
            (DInterval.mem_mul
              (DInterval.mem_mul mem_997_2500_uratG
                (DInterval.mem_sub mem_one_natG (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2))))
              (ptDI_memG dlowerS))
            (by decide : 1 ≤ 6))
        push_cast at hm_sub
        simpa [num_eI, show 5 * rIn.toReal / (2 * 5) = rIn.toReal / 2 by ring, mul_assoc] using hm_sub
      have hrl_pg : (ptDI002 rlS).posGuard = true := (DInterval.posGuard_iff _).mpr hrl_pos
      have hccap_hi := (DInterval.mem_add mem_40974_uratG
        (DInterval.mem_divPos hrl_pg (ptDI_memG num_eI.hi) (ptDI_memG rlS))).2
      have hdiv_le := div_le_div_of_nonneg_right hnum_mem.2 hrl_pos.le
      linarith only [hexcl.2, hdiv_le, hccap_hi]

private theorem precomputeGenBox4Finish_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} {st1 : GenBoxStage1} (hs1 : GenBoxStage1Sound box st1 P)
    {rNegTrue rPosTrue : ℝ}
    (hRneg_mem : st1.RnegI.mem rNegTrue) (hRpos_mem : st1.RposI.mem rPosTrue)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {KF_S sF_S : SInt}
    (hsF_nn : 0 ≤ sF_S.toReal)
    (hF_rem : |fourierRemainderE P 5 H| ≤ KF_S.toReal + sF_S.toReal * |H|)
    {ko : GenBoxKOmegaUnlic}
    (hk1_mem : k1Moment P ∈ Icc ko.kLoS.toReal ko.kHiS.toReal)
    (hu_mem : supportGapOmega P ∈ Icc ko.uloS.toReal ko.uhiS.toReal)
    (hdist0 : 0 ≤ ko.distS.toReal)
    (hdist_le : ko.distS.toReal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hlv_mem : ko.lossValI.mem (ko.distS.toReal ^ 2 / 4))
    (hgp_mem : ko.gamPotI.mem ((rNegTrue - st1.rlS.toReal) ^ 2 / 8))
    (hbj_le : (3 / 2) * signedSecondMoment P * (supportGapJ P + thirdSignedMoment P) ≤ ko.bjS.toReal)
    {chargeS dlowerS : SInt} {centralPair : Option (SInt × SInt)}
    (hdlower_nn : 0 ≤ dlowerS.toReal)
    (hdlower_le_D : dlowerS.toReal ≤ supportGapDefect P)
    (hcharge_le : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeS.toReal)
    (hcentral_bound : CentralPairBound P centralPair)
    {pre : GenBoxPrecomp}
    (hfin : precomputeGenBox4Finish g st1 KF_S sF_S ko chargeS dlowerS centralPair = some pre) :
    GenBoxPrecompSound spec g box pre P H := by
  have hP := hhyp.std
  have hrl_pos := hs1.rl_pos
  have hρ := hs1.rho_mem
  have hβ := hs1.beta_mem
  have hγ := hs1.gamma_mem
  unfold precomputeGenBox4Finish at hfin
  set oneI := DInterval.ofNat 1
  set AconstS := (DInterval.sub
    (DInterval.sub
      (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chargeS))
        (DInterval.divNat (DInterval.pow (ptDI002 st1.ruS) 3) 4))
      (DInterval.divNat (ptDI002 st1.rlS) 2))
    ko.lossValI).hi
  have hAconst_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      AconstS.toReal := by
    have h1 := hP.constantTerm_le_Aconst h5 hrl_pos.le hρ hdist0 hdist_le hbj_le hcharge_le
    have hdi := (DInterval.mem_sub
      (DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_add (ptDI_memG ko.bjS) (ptDI_memG chargeS))
          (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG st1.ruS) 3) (by decide : 1 ≤ 4)))
        (DInterval.mem_divNat (ptDI_memG st1.rlS) (by decide : 1 ≤ 2)))
      hlv_mem).2
    push_cast at hdi
    linarith only [h1, hdi]
  obtain ⟨hconv_b, hfin⟩ := guard_none_eq_someG hfin
  set AstarS := sharedGapAstarHiSInt ko.gamPotI ko.lossValI
    st1.rlS st1.ruS st1.blS st1.buS st1.glS st1.guS sigma10DI.lo sigma10DI.hi
  set priceS := (DInterval.add (DInterval.divNat (ptDI002 st1.blS) 2)
    (DInterval.divNat (DInterval.sq (ptDI002 st1.rlS)) 8)).lo
  have hAstar_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      AstarS.toReal - priceS.toReal * supportGapDefect P := by
    have hconv : st1.guS.toReal ≤ 3 * (sigma10DI.lo.toReal + 5) * st1.rlS.toReal := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hconv_b
      have hlo := (DInterval.mem_mulNat 3
        (DInterval.mem_mul (DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_five_natG)
          (ptDI_memG st1.rlS))).1
      push_cast at hlo
      linarith only [hle, hlo,
        show (3 : ℝ) * ((sigma10DI.lo.toReal + 5) * st1.rlS.toReal) =
          3 * (sigma10DI.lo.toReal + 5) * st1.rlS.toReal by ring]
    have h1 := hP.constantTerm_le_Astar_sub_price hsupp hrl_pos.le hρ hβ hγ
      (by linarith [sigma10DI_lo_gt_one]) mem_sigma10DI hconv hdist0 hdist_le
      (sharedGapAstarHiSInt_sound hgp_mem hlv_mem st1.rlS st1.ruS st1.blS st1.buS
        st1.glS st1.guS sigma10DI.lo sigma10DI.hi)
    have hp_lo := (DInterval.mem_add
      (DInterval.mem_divNat (ptDI_memG st1.blS) (by decide : 1 ≤ 2))
      (DInterval.mem_divNat (DInterval.mem_sq (ptDI_memG st1.rlS)) (by decide : 1 ≤ 8))).1
    push_cast at hp_lo
    have hp_D := mul_le_mul_of_nonneg_right hp_lo hP.supportGapDefect_nonneg
    linarith only [h1, hp_D]
  set phloS : SInt :=
    match g.rawInI with
    | none => SInt.zero
    | some rInI =>
      SInt.maxZero
        (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
          (DInterval.sub oneI (DInterval.divNat rInI 2))).lo
  have hphlo_nn : 0 ≤ phloS.toReal := by
    dsimp [phloS]; cases g.rawInI
    · simp
    · dsimp only; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ∈ Icc phloS.toReal (2 / 5) := by
    have hφ_hi : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ≤ 2 / 5 := by
      rw [gaussianPDFReal_std_eq]
      have hexp1 : Real.exp (-((H / Real.sqrt (5 : ℝ)) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hexp1' : Real.exp (-(H / Real.sqrt (5 : ℝ)) ^ 2 / 2) ≤ 1 := by
        rwa [neg_div]
      have hphi0_lt : gaussianPDFReal 0 1 0 < 2 / 5 :=
        lt_phi0RatHi.trans_le (by norm_num [phi0RatHi])
      nlinarith [gaussianPDFReal_nonneg 0 1 0, hexp1', hphi0_lt]
    refine ⟨?_, hφ_hi⟩
    dsimp [phloS]
    cases hrIn_opt : g.rawInI with
    | none => rw [SInt.toReal_zero]; exact gaussianPDFReal_nonneg 0 1 _
    | some rInI =>
      dsimp only; rw [SInt.toReal_maxZero]
      refine max_le (gaussianPDFReal_nonneg 0 1 _) ?_
      have hrel := hg.rawIn_rel; have hh_r := hhyp.raw_in_ok
      cases hspec_r : spec.raw_in with
      | none => rw [hspec_r, hrIn_opt] at hrel; exact False.elim hrel
      | some rIn =>
        rw [hspec_r, hrIn_opt] at hrel; rw [hspec_r] at hh_r
        obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
        have hcons := conservation_positive_identity_of_attains hP 5 (by decide) H hhyp.attains
        have hw_nn : 0 ≤ H ^ 2 / (2 * (5 : ℝ)) := by positivity
        have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
        have he_nn : 0 ≤ (5 : ℝ) * (optimalConstant 5 - esseenConstant) * thirdAbsoluteMoment P :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhyp.c_gt_ce.le)) (hrl_pos.le.trans hρ.1)
        have hd_nn : 0 ≤ (5 : ℝ) * gaussianPDFReal 0 1 0 *
            Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) * supportGapDefect P / 6 := by
          positivity [gaussianPDFReal_nonneg 0 1 0, hP.supportGapDefect_nonneg]
        have hl_nn : 0 ≤ (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H := by
          positivity [hP.contactGapL_nonneg 5 H]
        have hmid_le : (5 : ℝ) * esseenConstant * thirdAbsoluteMoment P *
            (1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ))))) ≤ rIn.toReal := by
          linarith only [hcons, hh_r, he_nn, hd_nn, hl_nn]
        have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith [certConstCE_lower]
        have h2_le : 2 * (1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ))))) ≤ rIn.toReal := by
          have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
            nlinarith [hce_gt, hP.thirdAbsoluteMoment_ge_one]
          have hm_ce := mul_le_mul_of_nonneg_right
            (by linarith only [hce_rho] : (2 : ℝ) ≤ 5 * (esseenConstant * thirdAbsoluteMoment P)) h1m_exp
          linarith only [hm_ce, hmid_le,
            show (5 : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
              (1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ))))) =
              5 * esseenConstant * thirdAbsoluteMoment P *
              (1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ))))) by ring]
        have hexp_ge : 1 - rIn.toReal / 2 ≤ Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) := by linarith only [h2_le]
        have hphi_3988 : (3988 / 10000 : ℝ) < gaussianPDFReal 0 1 0 := by
          rw [show (3988 / 10000 : ℝ) = 997 / 2500 by norm_num]; exact phi0_gt_997_div_2500
        have hprod : (3988 / 10000 : ℝ) * (1 - rIn.toReal / 2) ≤
            gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) := by
          rw [gaussianPDFReal_std_eq]
          have hsq5 : -(H / Real.sqrt (5 : ℝ)) ^ 2 / 2 = -(H ^ 2 / (2 * (5 : ℝ))) := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
          rw [hsq5]
          exact mul_le_mul hphi_3988.le hexp_ge (by linarith only [hrIn_le2]) (gaussianPDFReal_nonneg 0 1 0)
        have hdi := (DInterval.mem_mul mem_997_2500_uratG
          (DInterval.mem_sub mem_one_natG (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2)))).1
        push_cast at hdi
        exact hdi.trans hprod
  cases hccap : computeGenCcapDI g.rawInI g.cap_hi g.c0_lo dlowerS st1.rlS with
  | none => rw [hccap] at hfin; cases hfin
  | some ccapS =>
  rw [hccap] at hfin
  have hC_mem := computeGenCcapDI_sound hg hhyp hrl_pos hρ.1 hdlower_nn hdlower_le_D hccap
  injection hfin with hpre_eq
  subst hpre_eq
  set glTermS := SInt.min
    (DInterval.divNat (DInterval.mul (ptDI002 phloS) (ptDI002 st1.glS)) 2).lo
    (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI002 st1.glS)) 2).lo
  have hgl_term : glTermS.toReal ≤
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) / 2 := by
    dsimp [glTermS]; rw [SInt.toReal_min]
    have h1 := (DInterval.mem_divNat (DInterval.mem_mul (ptDI_memG phloS) (ptDI_memG st1.glS))
      (by decide : 1 ≤ 2)).1
    have h2 := (DInterval.mem_divNat (DInterval.mem_mul mem_2_5_uratG (ptDI_memG st1.glS))
      (by decide : 1 ≤ 2)).1
    push_cast at h1 h2
    have hγ_step : st1.glS.toReal * gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ≤
        thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) :=
      mul_le_mul_of_nonneg_right hγ.1 (gaussianPDFReal_nonneg 0 1 _)
    by_cases hgl0 : 0 ≤ st1.glS.toReal
    · have hph_s : phloS.toReal * st1.glS.toReal ≤
          gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) * st1.glS.toReal :=
        mul_le_mul_of_nonneg_right hφ_mem.1 hgl0
      exact (min_le_left _ _).trans (h1.trans (by linarith only [hph_s, hγ_step]))
    · have hph_s : (2 / 5 : ℝ) * st1.glS.toReal ≤
          gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) * st1.glS.toReal :=
        mul_le_mul_of_nonpos_right hφ_mem.2 (not_le.mp hgl0).le
      exact (min_le_right _ _).trans (h2.trans (by linarith only [hph_s, hγ_step]))
  set qExtraS : SInt :=
    match g.rawInI, g.dInS with
    | some rInI, some dInS =>
      let qExLo := (DInterval.divNat
        (DInterval.mul
          (DInterval.sub oneI (DInterval.divNat rInI 2))
          (DInterval.sub
            (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptDI002 st1.rlS))
            (DInterval.divNat (ptDI002 dInS) 15))) 2).lo
      if SInt.blt SInt.zero qExLo then qExLo else SInt.zero
    | _, _ => SInt.zero
  have hrem_extra : 0 ≤ conservationRemainder P 5 H (optimalConstant 5) - qExtraS.toReal * H ^ 2 := by
    have hrem_nn := conservationRemainder_nonneg_of_attains hP 5 (by decide) H hhyp.attains hhyp.c_gt_ce.le
    dsimp [qExtraS]
    cases hrIn_opt : g.rawInI with
    | none => rw [SInt.toReal_zero, zero_mul, sub_zero]; exact hrem_nn
    | some rInI =>
      cases hdIn_opt : g.dInS with
      | none => rw [SInt.toReal_zero, zero_mul, sub_zero]; exact hrem_nn
      | some dInS =>
        dsimp only
        set qExLo := (DInterval.divNat
          (DInterval.mul
            (DInterval.sub oneI (DInterval.divNat rInI 2))
            (DInterval.sub
              (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptDI002 st1.rlS))
              (DInterval.divNat (ptDI002 dInS) 15))) 2).lo
        cases hqex_pos_b : SInt.blt SInt.zero qExLo with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero, zero_mul, sub_zero]
          exact hrem_nn
        | true =>
          simp only [↓reduceIte]
          have hrel_r := hg.rawIn_rel; have hh_r := hhyp.raw_in_ok
          have hrel_d := hg.dIn_rel; have hh_d := hhyp.d_in_ok
          cases hspec_r : spec.raw_in with
          | none => rw [hspec_r, hrIn_opt] at hrel_r; exact False.elim hrel_r
          | some rIn =>
            cases hspec_d : spec.d_in with
            | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
            | some dIn =>
              rw [hspec_r, hrIn_opt] at hrel_r; rw [hspec_r] at hh_r
              rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
              obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel_r
              have hD_le : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d.2
              have hqEx_le : qExLo.toReal ≤
                  extraPhaseCurvature rIn.toReal 5 dInS.toReal (thirdAbsoluteMoment P) := by
                unfold extraPhaseCurvature
                have hlo_q := (DInterval.mem_divNat
                  (DInterval.mem_mul
                    (DInterval.mem_sub mem_one_natG (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2)))
                    (DInterval.mem_sub
                      (DInterval.mem_mul mem_4095_uratG (ptDI_memG st1.rlS))
                      (DInterval.mem_divNat (ptDI_memG dInS) (by decide : 1 ≤ 15))))
                  (by decide : 1 ≤ 2)).1
                push_cast at hlo_q
                have hfac_nn : 0 ≤ 1 - rIn.toReal / 2 := by linarith only [hrIn_le2]
                have hrho_m : (4095 / 10000 : ℝ) * st1.rlS.toReal - dInS.toReal / 15 ≤
                    (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15 := by
                  linarith only [hρ.1]
                have hprod_m := mul_le_mul_of_nonneg_left hrho_m hfac_nn
                linarith only [hlo_q, hprod_m,
                  show (1 / 2 : ℝ) * (1 - 5 * rIn.toReal / (2 * 5)) *
                    ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15) =
                    ((1 - rIn.toReal / 2) *
                      ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15)) / 2 by ring]
              have hq_pos : 0 < extraPhaseCurvature rIn.toReal 5 dInS.toReal (thirdAbsoluteMoment P) :=
                lt_of_lt_of_le (sint_blt_zeroG hqex_pos_b) hqEx_le
              have href := conservation_refined_budget_with_extra_curvature_of_attains hP 5 (by decide) H
                hhyp.attains hhyp.c_gt_ce.le (N := 5) (by norm_num) (by norm_num)
                hh_r (by linarith only [hrIn_le2])
                (mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 5)) hq_pos
              have he_nn : 0 ≤ (5 : ℝ) * (optimalConstant 5 - esseenConstant) * thirdAbsoluteMoment P :=
                mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhyp.c_gt_ce.le))
                  (hrl_pos.le.trans hρ.1)
              have hd_nn : 0 ≤ (997 / 15000 : ℝ) * (5 : ℝ) * supportGapDefect P :=
                mul_nonneg (by norm_num) hP.supportGapDefect_nonneg
              have hl_nn : 0 ≤ (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H := by
                positivity [hP.contactGapL_nonneg 5 H]
              have hqH2 := mul_le_mul_of_nonneg_right hqEx_le (sq_nonneg H)
              linarith only [href, he_nn, hd_nn, hl_nn, hqH2]
  have h2c := conservationRemainder_and_abs_H_two_corner_bounds
    (P := P) (n := 5) (H := H) (c := optimalConstant 5)
    (q_extra := qExtraS.toReal)
    hg.c0_lo_nn hC_mem hphlo_nn hφ_mem hk1_mem hu_mem hsF_nn hF_rem hAconst_bound
    hρ.1 hgl_term
    (lin8MaxHiSInt_sound g.c0_lo sF_S ko.kLoS ko.kHiS phloS ko.uloS ko.uhiS)
    (lin8MaxHiSInt_sound ccapS sF_S ko.kLoS ko.kHiS phloS ko.uloS ko.uhiS)
  have hmin_cp : (SInt.min (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 priceS)).lo
      (DInterval.mul (ptDI002 ccapS) (ptDI002 priceS)).lo).toReal ≤
      min (g.c0_lo.toReal * priceS.toReal) (ccapS.toReal * priceS.toReal) := by
    rw [SInt.toReal_min]
    exact min_le_min (DInterval.mem_mul (ptDI_memG g.c0_lo) (ptDI_memG priceS)).1
      (DInterval.mem_mul (ptDI_memG ccapS) (ptDI_memG priceS)).1
  exact {
    box_valid := hs1.box_valid
    rl_pos := hs1.rl_pos
    ml_pos := hs1.ml_pos
    pl_pos := hs1.pl_pos
    pu_lt1 := hs1.pu_lt1
    rho_mem := hs1.rho_mem
    beta_mem := hs1.beta_mem
    gamma_mem := hs1.gamma_mem
    mean_mem := hs1.mean_mem
    prob_mem := hs1.prob_mem
    a0_mem := hs1.a0_mem
    a1_mem := hs1.a1_mem
    b0_lo := hs1.b0_mem.1
    b1_lo := hs1.b1_mem.1
    rays_supp := ⟨rNegTrue, rPosTrue, hRneg_mem, hRpos_mem, hsupp⟩
    c_mem := hC_mem
    f_rem := hF_rem
    k1_mem := hk1_mem
    omega_mem := hu_mem
    astar_bound := hAstar_bound
    central_bound := by simpa [CentralPairBound] using hcentral_bound
    min_cp_le := hmin_cp
    two_corner_raw := h2c.1
    two_corner_H := fun H_cap hH0 => h2c.2 H_cap hH0 hrem_extra
  }

/-- Soundness of `precomputeGenBox4`. -/
theorem precomputeGenBox4_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} {pre : GenBoxPrecomp}
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hpre : precomputeGenBox4 g box = some pre) :
    GenBoxPrecompSound spec g box pre P H := by
  unfold precomputeGenBox4 at hpre
  cases hst1 : precomputeGenBox4Stage1 g box with
  | none => rw [hst1] at hpre; simp at hpre
  | some st1 =>
    rw [hst1] at hpre; dsimp only at hpre
    have hs1 := precomputeGenBox4Stage1_sound hg hhyp hmem hst1
    obtain ⟨rNegTrue, rPosTrue, _, _, hRneg_mem, hRpos_mem, hRmax_mem, hsupp, hsupp_sym⟩ := hs1.rays
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    cases hf : precomputeGenBox4Fourier g st1.RmaxI st1.glS st1.guS st1.McS st1.etacS with
    | none => rw [hf] at hpre; simp at hpre
    | some fs =>
      rcases fs with ⟨KF_S, sF_S⟩
      rw [hf] at hpre; dsimp only at hpre
      obtain ⟨hsF_nn, hF_rem⟩ := precomputeGenBox4Fourier_sound hg hhyp.std hRmax_mem hsupp_sym
        hs1.m4_le hs1.mc_lt3 hs1.m5_le hs1.gamma_mem hhyp.high_le hs1.sq5_pg H hf
      set ko := precomputeGenBox4KOmegaUnlic st1.RnegI st1.rlS st1.ruS st1.blS st1.buS
        st1.glS st1.guS st1.muS st1.asu0S st1.asu1S st1.bsl0S st1.bsl1S st1.c4u0S st1.c4u1S st1.McS
      obtain ⟨hk1_mem, hu_mem, hdist0, hdist_le, hlv_mem, hgp_mem,
        hbj_le, hcharge_unlic, hdlower_base_nn, hdlower_base_le⟩ :=
        precomputeGenBox4KOmegaUnlic_sound hhyp.std hRneg_mem hsupp h4 hs1.rl_pos
          hs1.asu0_pos hs1.asu1_pos hs1.rho_mem hs1.beta_mem hs1.gamma_mem
          hs1.mean_mem.2 ⟨st1.mlS.toReal, hs1.mean_mem.1⟩
          hs1.a0_mem hs1.a1_mem hs1.b0_mem hs1.b1_mem hs1.c4u0_ge hs1.c4u1_ge hs1.m4_le
      cases hlic : precomputeGenBox4LicPack g.dInS st1.RposI st1.RnegI ko.lossValI
          st1.rlS st1.ruS st1.blS st1.buS st1.glS st1.guS st1.plS st1.puS st1.mlS st1.muS
          st1.asl0S st1.asu0S st1.asl1S st1.asu1S st1.bsl0S st1.bsu0S st1.bsl1S st1.bsu1S
          ko.chargeUnlicS ko.dlowerBaseS with
      | none => rw [hlic] at hpre; simp at hpre
      | some lp =>
        rcases lp with ⟨chargeS, dlowerS, centralPair⟩
        rw [hlic] at hpre; dsimp -zetaDelta only at hpre
        obtain ⟨hdlower_nn, hdlower_le_D, hcharge_le, hcentral_bound⟩ :=
          precomputeGenBox4LicPack_sound hg hhyp hRneg_mem hRpos_mem hsupp
            hs1.rl_pos hs1.ml_pos hs1.pl_pos hs1.pu_lt1 hs1.prob_mem
            hs1.rho_mem hs1.beta_mem hs1.gamma_mem hs1.mean_mem
            hs1.a0_mem hs1.a1_mem hs1.b0_mem hs1.b1_mem
            hdist0 hdist_le hlv_mem hcharge_unlic hdlower_base_nn hdlower_base_le hlic
        exact precomputeGenBox4Finish_sound hg hhyp hs1 hRneg_mem hRpos_mem hsupp h5
          hsF_nn hF_rem hk1_mem hu_mem hdist0 hdist_le hlv_mem hgp_mem hbj_le
          hdlower_nn hdlower_le_D hcharge_le hcentral_bound hpre

/-- Soundness of `checkGenPhasePasses`: certifies `supportGapDefect P ≤ dCellS.toReal` via either
`(AstarS, priceS)` or `centralPair = some (Ac, pc)`. -/
theorem checkGenPhasePasses_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {box : Box4} {pre : GenBoxPrecomp}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hP : StandardizedLaw P)
    (hatt : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hpre : GenBoxPrecompSound spec g box pre P H)
    {cells_h : Nat} {dCellS : SInt}
    (hcells_pos : 1 ≤ cells_h) (hcells_le : cells_h ≤ 49)
    (hH_mesh : |H| ≤ (cells_h : ℝ) / 16)
    (hpass : checkGenPhasePasses g pre cells_h dCellS = true) :
    supportGapDefect P ≤ dCellS.toReal := by
  unfold checkGenPhasePasses at hpass
  rcases guard_true_orG hpass with hsh | hcent
  · refine supportGapDefect_le_of_phase_mesh16 hP hatt hg.c0_lo_nn hpre.c_mem
      hpre.rl_pos.le hpre.rho_mem hpre.gamma_mem.1 mem_sigma10DI.2 hpre.f_rem hpre.astar_bound
      hpre.k1_mem hpre.omega_mem hcells_pos hH_mesh ?_
    intro j hj
    exact checkPhaseMeshLoops_sound hpre.min_cp_le H cells_h 0 g.phiMesh
      (by rw [hg.mesh_len]; omega) hg.mesh_inv hsh j (Nat.zero_le j) (by omega)
  · cases hcp : pre.centralPair with
    | none => rw [hcp] at hcent; simp at hcent
    | some pair =>
      rcases pair with ⟨Ac, pc⟩
      rw [hcp] at hcent; dsimp only at hcent
      have hc_bound := hpre.central_bound
      rw [hcp] at hc_bound
      have hmin_cp : (SInt.min (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 pc)).lo
          (DInterval.mul (ptDI002 pre.ccapS) (ptDI002 pc)).lo).toReal ≤
          min (g.c0_lo.toReal * pc.toReal) (pre.ccapS.toReal * pc.toReal) := by
        rw [SInt.toReal_min]
        exact min_le_min (DInterval.mem_mul (ptDI_memG g.c0_lo) (ptDI_memG pc)).1
          (DInterval.mem_mul (ptDI_memG pre.ccapS) (ptDI_memG pc)).1
      refine supportGapDefect_le_of_phase_mesh16 hP hatt hg.c0_lo_nn hpre.c_mem
        hpre.rl_pos.le hpre.rho_mem hpre.gamma_mem.1 mem_sigma10DI.2 hpre.f_rem hc_bound
        hpre.k1_mem hpre.omega_mem hcells_pos hH_mesh ?_
      intro j hj
      exact checkPhaseMeshLoops_sound hmin_cp H cells_h 0 g.phiMesh
        (by rw [hg.mesh_len]; omega) hg.mesh_inv hcent j (Nat.zero_le j) (by omega)

/-- Soundness of `checkGenEmptyDBox4` (`.leafEmptyD` exclusion). -/
theorem checkGenEmptyDBox4_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} {cells_h : Nat} {d_cell : URat}
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hempD : checkGenEmptyDBox4 g box cells_h d_cell = true) : False := by
  have hP := hhyp.std
  unfold checkGenEmptyDBox4 at hempD
  obtain ⟨hhdr, hempD⟩ := guard_false_eq_trueG hempD
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨hdcell_v, hch1_b⟩, hch49_b⟩
  have hcells_pos := Nat.le_of_ble_eq_true hch1_b
  have hcells_le := Nat.le_of_ble_eq_true hch49_b
  cases hpre_opt : precomputeGenBox4 g box with
  | none => rw [hpre_opt] at hempD; simp at hempD
  | some pre =>
    rw [hpre_opt] at hempD; dsimp only at hempD
    obtain ⟨hh_ok, hempD⟩ := guard_false_eq_trueG hempD
    obtain ⟨hph_ok, hempD⟩ := guard_false_eq_trueG hempD
    have hpre := precomputeGenBox4_sound hg hhyp hmem hpre_opt
    obtain ⟨hh0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩ := checkTwoCornerHCap_sound hh_ok
    have hH_mesh : |H| ≤ (cells_h : ℝ) / 16 := by
      have hle := hpre.two_corner_H _ hh0 hqb0 hqb1 hsl0 hsl1 hv0 hv1
      have hm_ch := (DInterval.mem_ofURat (q := ⟨cells_h, 16⟩) rfl).1
      unfold URat.toReal at hm_ch
      exact hle.trans (by simpa using hm_ch)
    have hD_lo := checkGenPhasePasses_sound hg hP hhyp.attains hpre hcells_pos hcells_le hH_mesh hph_ok
    have hD_cell : supportGapDefect P ≤ d_cell.toReal :=
      hD_lo.trans (DInterval.mem_ofURat hdcell_v).1
    have hD_eff : supportGapDefect P ≤
        (match g.dInS with
         | none => (DInterval.ofURat d_cell).hi
         | some dInS => SInt.min dInS (DInterval.ofURat d_cell).hi).toReal := by
      have hd_hi := hD_cell.trans (DInterval.mem_ofURat hdcell_v).2
      cases hdIn_opt : g.dInS with
      | none => exact hd_hi
      | some dInS =>
        rw [SInt.toReal_min]
        refine le_min ?_ hd_hi
        have hrel_d := hg.dIn_rel; have hh_d := hhyp.d_in_ok
        cases hspec_d : spec.d_in with
        | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
        | some dIn =>
          rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
          exact hh_d.trans hrel_d.2
    obtain ⟨rNegTrue, rPosTrue, hRneg_m, hRpos_m, hsupp⟩ := hpre.rays_supp
    split at hempD; swap; · cases hempD
    rename_i hcomp
    exact computeGenGapEndpointsDI_sound hP hRneg_m hRpos_m hsupp
      hpre.pl_pos hpre.pu_lt1 hpre.prob_mem hpre.mean_mem hpre.a0_mem hpre.a1_mem
      hpre.b0_lo hpre.b1_lo hpre.rl_pos.le hpre.rho_mem hpre.gamma_mem.2 hD_eff hcomp

/-- Soundness of `checkGenActiveBox4` (`.leafOk` target certification). -/
theorem checkGenActiveBox4_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    {box : Box4} {cells_h : Nat} {d_cell : URat}
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hact : checkGenActiveBox4 g box cells_h d_cell = true) :
    GenInitStageOut spec P H := by
  have hP := hhyp.std
  unfold checkGenActiveBox4 at hact
  cases hforb : g.forbidOk with
  | true => rw [hforb] at hact; simp at hact
  | false =>
    rw [hforb] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
    have hnot_forbid : spec.forbid_ok = false := hg.forbid_eq ▸ hforb
    obtain ⟨hhdr, hact⟩ := guard_false_eq_trueG hact
    simp only [Bool.and_eq_true] at hhdr
    rcases hhdr with ⟨⟨hdcell_v, hch1_b⟩, hch49_b⟩
    have hcells_pos := Nat.le_of_ble_eq_true hch1_b
    have hcells_le := Nat.le_of_ble_eq_true hch49_b
    obtain ⟨hdTgt_ok, hact⟩ := guard_false_eq_trueG hact
    cases hpre_opt : precomputeGenBox4 g box with
    | none => rw [hpre_opt] at hact; simp at hact
    | some pre =>
      rw [hpre_opt] at hact; dsimp only at hact
      have hpre := precomputeGenBox4_sound hg hhyp hmem hpre_opt
      obtain ⟨hraw_ok, hact⟩ := guard_false_eq_trueG hact
      obtain ⟨hh_both, hact⟩ := guard_false_eq_trueG hact
      rw [Bool.and_eq_true] at hh_both
      obtain ⟨hh_mesh_ok, hh_tgt_ok⟩ := hh_both
      obtain ⟨hph_ok, hact⟩ := guard_false_eq_trueG hact
      obtain ⟨hgap_ok, hexp_ok⟩ := guard_false_eq_trueG hact
      -- 1. `raw_out`:
      have hraw_out : match spec.raw_target with
          | none => True
          | some rTgt => rTgt.valid = true ∧ conservationRemainder P 5 H (optimalConstant 5) ≤ rTgt.toReal := by
        have hrel := hg.rawTgt_rel
        cases hs_rt : spec.raw_target with
        | none => trivial
        | some rTgt =>
          cases hg_rt : g.rawTargetS with
          | none => rw [hs_rt, hg_rt] at hrel; exact False.elim hrel
          | some rawTgtS =>
            rw [hs_rt, hg_rt] at hrel; rw [hg_rt] at hraw_ok; dsimp only at hraw_ok
            obtain ⟨hq_pg, hvals_le⟩ := guard_pos_eq_trueG hraw_ok
            rw [Bool.and_eq_true] at hq_pg hvals_le
            set q0I := DInterval.add (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 pre.rlS)) (ptDI002 pre.glTermS)
            set q1I := DInterval.add (DInterval.mul (ptDI002 pre.ccapS) (ptDI002 pre.rlS)) (ptDI002 pre.glTermS)
            have hq0_m : q0I.mem (g.c0_lo.toReal * pre.rlS.toReal + pre.glTermS.toReal) :=
              DInterval.mem_add (DInterval.mem_mul (ptDI_memG g.c0_lo) (ptDI_memG pre.rlS)) (ptDI_memG pre.glTermS)
            have hq1_m : q1I.mem (pre.ccapS.toReal * pre.rlS.toReal + pre.glTermS.toReal) :=
              DInterval.mem_add (DInterval.mem_mul (ptDI_memG pre.ccapS) (ptDI_memG pre.rlS)) (ptDI_memG pre.glTermS)
            have hq0_pos := lt_of_lt_of_le ((DInterval.posGuard_iff q0I).mp hq_pg.1) hq0_m.1
            have hq1_pos := lt_of_lt_of_le ((DInterval.posGuard_iff q1I).mp hq_pg.2) hq1_m.1
            have h4q0_pg := posGuard_mulNat_di (by decide : 1 ≤ 4) hq_pg.1
            have h4q1_pg := posGuard_mulNat_di (by decide : 1 ≤ 4) hq_pg.2
            have h4q0_m := DInterval.mem_mulNat 4 hq0_m; push_cast at h4q0_m
            have h4q1_m := DInterval.mem_mulNat 4 hq1_m; push_cast at h4q1_m
            have hv0_m := (DInterval.mem_add
              (DInterval.mem_add (ptDI_memG pre.KF_S)
                (DInterval.mem_mul (ptDI_memG g.c0_lo) (ptDI_memG pre.AconstS)))
              (DInterval.mem_divPos h4q0_pg (DInterval.mem_sq (ptDI_memG pre.lin0S)) h4q0_m)).2
            have hv1_m := (DInterval.mem_add
              (DInterval.mem_add (ptDI_memG pre.KF_S)
                (DInterval.mem_mul (ptDI_memG pre.ccapS) (ptDI_memG pre.AconstS)))
              (DInterval.mem_divPos h4q1_pg (DInterval.mem_sq (ptDI_memG pre.lin1S)) h4q1_m)).2
            refine ⟨hrel.1, (hpre.two_corner_raw rawTgtS.toReal hq0_pos hq1_pos
              (hv0_m.trans ((SInt.ble_iff_toReal_le _ _).mp hvals_le.1))
              (hv1_m.trans ((SInt.ble_iff_toReal_le _ _).mp hvals_le.2))).trans hrel.2⟩
      -- 2. `|H| ≤ cells_h / 16` and `h_out`:
      have hH_mesh : |H| ≤ (cells_h : ℝ) / 16 := by
        obtain ⟨hh0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩ := checkTwoCornerHCap_sound hh_mesh_ok
        have hle := hpre.two_corner_H _ hh0 hqb0 hqb1 hsl0 hsl1 hv0 hv1
        have hm_ch := (DInterval.mem_ofURat (q := ⟨cells_h, 16⟩) rfl).1
        unfold URat.toReal at hm_ch
        exact hle.trans (by simpa using hm_ch)
      have hh_out : match spec.H_target with
          | none => True
          | some hTgt => hTgt.valid = true ∧ |H| ≤ hTgt.toReal := by
        have hrel := hg.hTgt_rel
        cases hs_ht : spec.H_target with
        | none => trivial
        | some hTgt =>
          cases hg_ht : g.hTargetS with
          | none => rw [hs_ht, hg_ht] at hrel; exact False.elim hrel
          | some hTgtS =>
            rw [hs_ht, hg_ht] at hrel; rw [hg_ht] at hh_tgt_ok; dsimp only at hh_tgt_ok
            obtain ⟨hh0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩ := checkTwoCornerHCap_sound hh_tgt_ok
            exact ⟨hrel.1, (hpre.two_corner_H _ hh0 hqb0 hqb1 hsl0 hsl1 hv0 hv1).trans hrel.2⟩
      -- 3. `d_out`:
      have hD_lo := checkGenPhasePasses_sound hg hP hhyp.attains hpre hcells_pos hcells_le hH_mesh hph_ok
      have hD_dcell : supportGapDefect P ≤ d_cell.toReal :=
        hD_lo.trans (DInterval.mem_ofURat hdcell_v).1
      have hd_out : match spec.d_target with
          | none => True
          | some dTgt => dTgt.valid = true ∧ supportGapDefect P ≤ dTgt.toReal := by
        have hrel := hg.dTgt_rel
        cases hs_dt : spec.d_target with
        | none => trivial
        | some dTgt =>
          cases hg_dt : g.dTarget with
          | none => rw [hs_dt, hg_dt] at hrel; exact False.elim hrel
          | some dTgt' =>
            rw [hs_dt, hg_dt] at hrel; rw [hg_dt] at hdTgt_ok
            rcases hrel with ⟨hdTgt_v, rfl⟩
            exact ⟨hdTgt_v, hD_dcell.trans (URat.toReal_le_of_leVal hdcell_v hdTgt_v hdTgt_ok)⟩
      -- 4. `gap_out`:
      have hgap_out : match spec.gap_target with
          | none => True
          | some (aTgt, bTgt) =>
            aTgt.valid = true ∧ bTgt.valid = true ∧
            ∃ gc : BoundedSupportGap P, gc.left < 0 ∧ 0 < gc.right ∧
              aTgt.toReal ≤ -gc.left ∧ bTgt.toReal ≤ gc.right := by
        have hrel := hg.gapTgt_rel
        cases hs_gt : spec.gap_target with
        | none => trivial
        | some ab =>
          rcases ab with ⟨aTgt, bTgt⟩
          cases hg_gt : g.gapTargetS with
          | none => rw [hs_gt, hg_gt] at hrel; exact False.elim hrel
          | some abS =>
            rcases abS with ⟨alTgtHiS, blTgtHiS⟩
            rw [hs_gt, hg_gt] at hrel; rw [hg_gt] at hgap_ok; dsimp only at hgap_ok
            have hD_eff : supportGapDefect P ≤
                (match g.dInS with
                 | none => (DInterval.ofURat d_cell).hi
                 | some dInS => SInt.min dInS (DInterval.ofURat d_cell).hi).toReal := by
              have hd_hi := hD_dcell.trans (DInterval.mem_ofURat hdcell_v).2
              cases hdIn_opt : g.dInS with
              | none => exact hd_hi
              | some dInS =>
                rw [SInt.toReal_min]; refine le_min ?_ hd_hi
                have hrel_d := hg.dIn_rel; have hh_d := hhyp.d_in_ok
                cases hspec_d : spec.d_in with
                | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
                | some dIn =>
                  rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
                  exact hh_d.trans hrel_d.2
            obtain ⟨rNegTrue, rPosTrue, hRneg_m, hRpos_m, hsupp⟩ := hpre.rays_supp
            split at hgap_ok; swap; · simp at hgap_ok
            rename_i ep hcomp
            have hep_snd := computeGenGapEndpointsDI_sound hP hRneg_m hRpos_m hsupp
              hpre.pl_pos hpre.pu_lt1 hpre.prob_mem hpre.mean_mem hpre.a0_mem hpre.a1_mem
              hpre.b0_lo hpre.b1_lo hpre.rl_pos.le hpre.rho_mem hpre.gamma_mem.2 hD_eff hcomp
            dsimp only at hep_snd
            rw [Bool.and_eq_true] at hgap_ok
            obtain ⟨gc, hgL, hgR, _, hAl_le, _, _, hBl_le, _⟩ := hep_snd
            exact ⟨hrel.1, hrel.2.1, gc, hgL, hgR,
              hrel.2.2.1.trans (((SInt.ble_iff_toReal_le _ _).mp hgap_ok.1).trans hAl_le),
              hrel.2.2.2.trans (((SInt.ble_iff_toReal_le _ _).mp hgap_ok.2).trans hBl_le)⟩
      -- 5. `exports_out`:
      have hexp_out : match spec.final_exports with
          | none => True
          | some ex => GenInitExportsHold ex P := by
        have hrel := hg.exp_rel
        cases hs_ex : spec.final_exports with
        | none => trivial
        | some ex =>
          cases hg_ex : g.finalExports with
          | none => rw [hs_ex, hg_ex] at hrel; exact False.elim hrel
          | some exp' =>
            rw [hs_ex, hg_ex] at hrel; rw [hg_ex] at hexp_ok; dsimp only at hexp_ok
            rcases hrel with ⟨hexp_v, hexp_eq⟩
            subst exp'
            simp only [Bool.and_eq_true] at hexp_ok
            rcases hexp_ok with ⟨⟨⟨⟨⟨⟨hrl_e, hbl_e⟩, hbu_e⟩, hml_e⟩, hmu_e⟩, hgu_e⟩, hth_e⟩
            have hbv := hpre.box_valid
            unfold Box4.valid at hbv; simp only [Bool.and_eq_true] at hbv
            rcases hbv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_bv, _⟩, hbl_bv⟩, hbu_bv⟩, _⟩, hgu_bv⟩, _⟩, hmu_bv⟩, _⟩, _⟩, _⟩, _⟩
            have hexp_v' := hexp_v
            unfold GenInitExports.valid at hexp_v'; simp only [Bool.and_eq_true] at hexp_v'
            rcases hexp_v' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_ev, hbl_ev⟩, hbu_ev⟩, _⟩, hml_ev⟩, hmu_ev⟩, _⟩,
              hgu_ev⟩, hth_ev⟩, hth_lt1⟩
            -- Prove `totalCondVariance P ≤ ex.thOut.toReal`:
            have hth_out : totalCondVariance P ≤ ex.thOut.toReal := by
              set p := (P : Measure ℝ).real (Ioi 0)
              have hp_ioo := hP.real_positive_weight_mem_Ioo
              have hpq_pos : 0 < p * (1 - p) := mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
              set varHiS : SInt :=
                if SInt.ble pre.puS (DInterval.ofURat ⟨1, 2⟩).lo then
                  (DInterval.mul (ptDI002 pre.puS) (DInterval.sub (DInterval.ofNat 1) (ptDI002 pre.puS))).hi
                else if SInt.ble (DInterval.ofURat ⟨1, 2⟩).hi pre.plS then
                  (DInterval.mul (ptDI002 pre.plS) (DInterval.sub (DInterval.ofNat 1) (ptDI002 pre.plS))).hi
                else (DInterval.ofURat ⟨1, 4⟩).hi
              have hpq_le : p * (1 - p) ≤ varHiS.toReal := by
                dsimp [varHiS]
                split_ifs with hpu_h hpl_h
                · have hpu_le : pre.puS.toReal ≤ 1 / 2 :=
                    ((SInt.ble_iff_toReal_le _ _).mp hpu_h).trans mem_half_uratG.1
                  have hid : pre.puS.toReal * (1 - pre.puS.toReal) - p * (1 - p) =
                      (pre.puS.toReal - p) * (1 - p - pre.puS.toReal) := by ring
                  have hnn := mul_nonneg (by linarith only [hpre.prob_mem.2] : 0 ≤ pre.puS.toReal - p)
                    (by linarith only [hpre.prob_mem.2, hpu_le] : 0 ≤ 1 - p - pre.puS.toReal)
                  have hm_v := (DInterval.mem_mul (ptDI_memG pre.puS)
                    (DInterval.mem_sub mem_one_natG (ptDI_memG pre.puS))).2
                  linarith only [hid, hnn, hm_v]
                · have hpl_ge : 1 / 2 ≤ pre.plS.toReal :=
                    mem_half_uratG.2.trans ((SInt.ble_iff_toReal_le _ _).mp hpl_h)
                  have hid : pre.plS.toReal * (1 - pre.plS.toReal) - p * (1 - p) =
                      (p - pre.plS.toReal) * (p + pre.plS.toReal - 1) := by ring
                  have hnn := mul_nonneg (by linarith only [hpre.prob_mem.1] : 0 ≤ p - pre.plS.toReal)
                    (by linarith only [hpre.prob_mem.1, hpl_ge] : 0 ≤ p + pre.plS.toReal - 1)
                  have hm_v := (DInterval.mem_mul (ptDI_memG pre.plS)
                    (DInterval.mem_sub mem_one_natG (ptDI_memG pre.plS))).2
                  linarith only [hid, hnn, hm_v]
                · have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
                  linarith only [hsq, mem_qtr_uratG.2, show 1 / 4 - p * (1 - p) = (p - 1 / 2) ^ 2 by ring]
              have hth_lt : ex.thOut.toReal < 1 := by
                simpa [URat.toReal] using URat.toReal_lt_of_ltVal hth_ev (by decide) hth_lt1
              have h1m_pos : 0 < 1 - ex.thOut.toReal := sub_pos.mpr hth_lt
              have hm_lhs := (DInterval.mem_mul
                (DInterval.mem_sub mem_one_natG (DInterval.mem_ofURat hth_ev))
                (ptDI_memG varHiS)).2
              have hm_rhs := (DInterval.mem_sq (ptDI_memG pre.mlS)).1
              have hle_b := (SInt.ble_iff_toReal_le _ _).mp hth_e
              have hml2 : pre.mlS.toReal ^ 2 ≤ halfAbsMean P ^ 2 :=
                pow_le_pow_left₀ hpre.ml_pos.le hpre.mean_mem.1 2
              have hm_id : halfAbsMean P ^ 2 = (1 - totalCondVariance P) * (p * (1 - p)) := by
                have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
                    Mixture.signGap P * (1 - (P (Ioi 0) : ℝ)) := by
                  linarith [Mixture.signCenter_eq_neg_gap_mul_prob hP]
                have h1 := setIntegral_eq_prob_mul_partitionComponent P (Ioi 0) (fun x => x)
                have hcomp_m : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
                    Mixture.signCenter P + Mixture.signGap P := by unfold Mixture.signGap; ring
                rw [hcomp_m, hc_pos_mean] at h1
                have hm_eq : halfAbsMean P = (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) * Mixture.signGap P := by
                  unfold halfAbsMean; linarith only [h1]
                dsimp [p]
                rw [hm_eq, hP.one_sub_totalCondVariance_eq, ← probMeasure_coe_eq_measureReal P (Ioi 0)]
                ring
              have hprod_le : (1 - ex.thOut.toReal) * (p * (1 - p)) ≤
                  (1 - totalCondVariance P) * (p * (1 - p)) := by
                have hm1 := mul_le_mul_of_nonneg_left hpq_le h1m_pos.le
                linarith only [hm1, hm_lhs, hle_b, hm_rhs, hml2, hm_id]
              have h1m_le := le_of_mul_le_mul_right hprod_le hpq_pos
              linarith only [h1m_le]
            exact {
              valid := hexp_v
              rho_lo := (URat.toReal_le_of_leVal (URat.valid_of_pos hrl_ev) hrl_bv hrl_e).trans hmem.1.1
              beta_lo := (SRat.toReal_le_of_leVal hbl_ev hbl_bv hbl_e).trans hmem.2.1.1
              beta_hi := hmem.2.1.2.trans (SRat.toReal_le_of_leVal hbu_bv hbu_ev hbu_e)
              mean_lo := (DInterval.mem_ofURat (URat.valid_of_pos hml_ev)).2.trans
                (((SInt.ble_iff_toReal_le _ _).mp hml_e).trans hpre.mean_mem.1)
              mean_hi := hmem.2.2.2.2.trans (URat.toReal_le_of_leVal hmu_bv (URat.valid_of_pos hmu_ev) hmu_e)
              gamma_hi := hmem.2.2.1.2.trans (SRat.toReal_le_of_leVal hgu_bv hgu_ev hgu_e)
              condVar_hi := hth_out
            }
      exact {
        not_forbid := hnot_forbid
        raw_out := hraw_out
        d_out := hd_out
        h_out := hh_out
        gap_out := hgap_out
        exports_out := hexp_out
      }

/-- Structural induction over `tree : GenInitTree4`. -/
theorem checkGenInitTree4_sound
    {spec : GenInitStageSpec} {g : GenInitGlobalDI} {rhoHi : URat} {H0_ray : Nat}
    (hg : GenInitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H) :
    ∀ (tree : GenInitTree4) (box : Box4),
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkGenInitTree4 g box tree = true →
      GenInitStageOut spec P H
  | .leafEmpty, box, hmem, hok =>
      False.elim (checkGenEmptyBox4_sound hg hhyp hmem hok)
  | .leafEmptyD cells_h d_cell, box, hmem, hok =>
      False.elim (checkGenEmptyDBox4_sound hg hhyp hmem hok)
  | .leafOk cells_h d_cell, box, hmem, hok =>
      checkGenActiveBox4_sound hg hhyp hmem hok
  | .split axis mid left right, box, hmem, hok => by
      unfold checkGenInitTree4 at hok
      cases hsp : box.splitAt axis mid with
      | none => rw [hsp] at hok; simp at hok
      | some pair =>
        rcases pair with ⟨bL, bR⟩
        rw [hsp] at hok
        simp only [forceCountBool_eq] at hok
        obtain ⟨hokL, hokR⟩ := guard_pos_eq_trueG hok
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkGenInitTree4_sound hg hhyp left bL hmL hokL
        · exact checkGenInitTree4_sound hg hhyp right bR hmR hokR

/-- Top-level soundness of `checkGenInitStageSpec`. -/
theorem checkGenInitStageSpec_sound
    {spec : GenInitStageSpec} {rhoHi : URat} {H0_ray : Nat}
    (hcert : checkGenInitStageSpec spec = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : GenInitStageHyp spec rhoHi H0_ray P H)
    (hroot : spec.root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    GenInitStageOut spec P H := by
  unfold checkGenInitStageSpec at hcert
  cases hg_opt : buildGenInitGlobalDI spec with
  | none => rw [hg_opt] at hcert; simp at hcert
  | some g =>
    rw [hg_opt] at hcert
    exact checkGenInitTree4_sound (buildGenInitGlobalDI_sound hg_opt) hhyp spec.tree spec.root hroot hcert

private theorem minOptURat_upper {Q : ℝ} {a b : Option URat}
    (ha : match a with | none => True | some x => x.valid = true ∧ Q ≤ x.toReal)
    (hb : match b with | none => True | some y => y.valid = true ∧ Q ≤ y.toReal) :
    match minOptURat a b with
    | none => True
    | some z => z.valid = true ∧ Q ≤ z.toReal := by
  unfold minOptURat
  cases a with
  | none => exact hb
  | some x =>
    cases b with
    | none => exact ha
    | some y =>
      by_cases hxy : URat.leVal x y = true <;> simp [hxy, ha, hb]

/-- Soundness of `checkGenInitChainAux`: propagates `raw` and `d` upper bounds across all stages
in `stages` and returns certified terminal bounds at the final stage. -/
theorem checkGenInitChainAux_sound
    {pL pU R_pos R_neg c0 cap I_high_sq5 rhoHi : URat} {H0_ray : Nat}
    {negRays posRays : List (SRat × Nat)} {root : Box4}
    {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hP : StandardizedLaw P)
    (hatt : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hc_gt : esseenConstant < optimalConstant 5)
    (hc0_le : c0.toReal ≤ esseenConstant)
    (hcap_le : optimalConstant 5 ≤ cap.toReal)
    (hprob : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hrho_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hneg_rays : checkNegRayTable 5 rhoHi H0_ray negRays = true)
    (hpos_rays : checkPosRayTable 5 rhoHi H0_ray posRays = true)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-R_neg.toReal) R_pos.toReal)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ I_high_sq5.toReal)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    ∀ (stages : List GenInitStageItem) (rawIn dIn : Option URat)
      {dEffOpt hOutOpt : Option URat} {gapOutOpt : Option (URat × URat)}
      {expOpt : Option GenInitExports} {forbidOk : Bool},
      (match rawIn with
       | none => True
       | some rIn => rIn.valid = true ∧ conservationRemainder P 5 H (optimalConstant 5) ≤ rIn.toReal) →
      (match dIn with
       | none => True
       | some d => d.valid = true ∧ supportGapDefect P ≤ d.toReal) →
      checkGenInitChainAux pL pU R_pos R_neg c0 cap I_high_sq5
        negRays posRays root rawIn dIn stages =
        some (dEffOpt, hOutOpt, gapOutOpt, expOpt, forbidOk) →
      R_pos.valid = true ∧ R_neg.valid = true ∧ 0 < R_pos.toReal ∧ 0 < R_neg.toReal ∧
      forbidOk = false ∧
      (match dEffOpt with
       | none => True
       | some dOut => dOut.valid = true ∧ supportGapDefect P ≤ dOut.toReal) ∧
      (match hOutOpt with
       | none => True
       | some hOut => hOut.valid = true ∧ |H| ≤ hOut.toReal) ∧
      (match gapOutOpt with
       | none => True
       | some (aT, bT) =>
         aT.valid = true ∧ bT.valid = true ∧
         ∃ gc : BoundedSupportGap P, gc.left < 0 ∧ 0 < gc.right ∧
           aT.toReal ≤ -gc.left ∧ bT.toReal ≤ gc.right) ∧
      (match expOpt with
       | none => True
       | some exp => GenInitExportsHold exp P) := by
  intro stages
  induction stages with
  | nil =>
    intro rawIn dIn _ _ _ _ _ _ _ h
    simp [checkGenInitChainAux] at h
  | cons st rest ih =>
    cases rest with
    | nil =>
      intro rawIn dIn dEffOpt hOutOpt gapOutOpt expOpt forbidOk hrawIn hdIn h
      unfold checkGenInitChainAux at h
      obtain ⟨hcert, h⟩ := guard_pos_eq_someG h
      injection h with htuple
      rcases Prod.mk.inj htuple with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
      rcases Prod.mk.inj hrest3 with ⟨rfl, rfl⟩
      have hout := checkGenInitStageSpec_sound hcert
        { std := hP, attains := hatt, c_gt_ce := hc_gt, c0_le_ce := hc0_le, c_le_cap := hcap_le,
          prob_mem := hprob, rho_hi := hrho_hi, neg_rays_ok := hneg_rays, pos_rays_ok := hpos_rays,
          supp_fb := hsupp_fb, high_le := hhigh,
          raw_in_ok := by dsimp only; cases rawIn with | none => trivial | some _ => exact hrawIn.2,
          d_in_ok := by dsimp only; cases dIn with | none => trivial | some _ => exact hdIn.2 }
        hroot
      unfold checkGenInitStageSpec at hcert
      split at hcert
      · simp at hcert
      · rename_i g hg_opt
        have hg := buildGenInitGlobalDI_sound hg_opt
        exact ⟨hg.Rpos_val, hg.Rneg_val, hg.Rpos_gt0, hg.Rneg_gt0, hout.not_forbid,
          minOptURat_upper hdIn hout.d_out, hout.h_out, hout.gap_out, hout.exports_out⟩
    | cons st2 rest' =>
      intro rawIn dIn dEffOpt hOutOpt gapOutOpt expOpt forbidOk hrawIn hdIn h
      have h' : (if checkGenInitStageSpec {
          pL := pL, pU := pU, R_pos := R_pos, R_neg := R_neg,
          c0 := c0, cap := cap, I_high_sq5 := I_high_sq5,
          negRays := negRays, posRays := posRays, root := root,
          raw_in := rawIn, d_in := dIn,
          raw_target := st.raw_target, d_target := st.d_target,
          H_target := st.H_target, gap_target := st.gap_target,
          final_exports := st.final_exports, forbid_ok := false, tree := st.tree } then
          checkGenInitChainAux pL pU R_pos R_neg c0 cap I_high_sq5 negRays posRays root
            (minOptURat rawIn st.raw_target) (minOptURat dIn st.d_target) (st2 :: rest')
        else none) = some (dEffOpt, hOutOpt, gapOutOpt, expOpt, forbidOk) := h
      obtain ⟨hcert, hrec⟩ := guard_pos_eq_someG h'
      have hout := checkGenInitStageSpec_sound hcert
        { std := hP, attains := hatt, c_gt_ce := hc_gt, c0_le_ce := hc0_le, c_le_cap := hcap_le,
          prob_mem := hprob, rho_hi := hrho_hi, neg_rays_ok := hneg_rays, pos_rays_ok := hpos_rays,
          supp_fb := hsupp_fb, high_le := hhigh,
          raw_in_ok := by dsimp only; cases rawIn with | none => trivial | some _ => exact hrawIn.2,
          d_in_ok := by dsimp only; cases dIn with | none => trivial | some _ => exact hdIn.2 }
        hroot
      exact ih (minOptURat rawIn st.raw_target) (minOptURat dIn st.d_target)
        (minOptURat_upper hrawIn hout.raw_out) (minOptURat_upper hdIn hout.d_out) hrec


/-! ### 3.4. Algebraic Resource Contraction, Count Export, Root Entry, and Panel Bundles -/

private theorem mem_99_100_uratG : (DInterval.ofURat ⟨99, 100⟩).mem (99 / 100 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨99, 100⟩) (by decide)
  have heq : (⟨99, 100⟩ : URat).toReal = (99 / 100 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem bernoulli_var_bounds_sound
    {pL pU : URat} (hpL_v : pL.valid = true) (hpU_v : pU.valid = true)
    (_hpU_le1 : pU.toReal ≤ 1)
    {p : ℝ} (hp : p ∈ Icc pL.toReal pU.toReal) :
    (bernoulliVarBoundsDI pL pU).1.toReal ≤ p * (1 - p) ∧
      p * (1 - p) ≤ (bernoulliVarBoundsDI pL pU).2.toReal := by
  unfold bernoulliVarBoundsDI; dsimp only
  obtain ⟨hp1, hp2⟩ := hp
  have hpLI := DInterval.mem_ofURat hpL_v
  have hpUI := DInterval.mem_ofURat hpU_v
  have hvL_m := DInterval.mem_mul hpLI (DInterval.mem_sub mem_one_natG hpLI)
  have hvR_m := DInterval.mem_mul hpUI (DInterval.mem_sub mem_one_natG hpUI)
  have hconc : min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal)) ≤ p * (1 - p) := by
    by_cases hsum : pL.toReal + pU.toReal ≤ 1
    · refine (min_le_left _ _).trans ?_
      have hid : p * (1 - p) - pL.toReal * (1 - pL.toReal) =
          (p - pL.toReal) * (1 - p - pL.toReal) := by ring
      have hnn := mul_nonneg (sub_nonneg.mpr hp1) (by linarith only [hp2, hsum] : 0 ≤ 1 - p - pL.toReal)
      linarith only [hid, hnn]
    · have hsum_gt : 1 < pL.toReal + pU.toReal := not_le.mp hsum
      refine (min_le_right _ _).trans ?_
      have hid : p * (1 - p) - pU.toReal * (1 - pU.toReal) =
          (pU.toReal - p) * (p + pU.toReal - 1) := by ring
      have hnn := mul_nonneg (sub_nonneg.mpr hp2) (by linarith only [hp1, hsum_gt] : 0 ≤ p + pU.toReal - 1)
      linarith only [hid, hnn]
  have hsNeg : (SInt.min (DInterval.mul (DInterval.ofURat pL) (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat pL))).lo
      (DInterval.mul (DInterval.ofURat pU) (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat pU))).lo).toReal ≤
      p * (1 - p) := by
    rw [SInt.toReal_min]
    exact (min_le_min hvL_m.1 hvR_m.1).trans hconc
  have hpq_qtr : p * (1 - p) ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal := by
    have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
    linarith only [hsq, mem_qtr_uratG.2, show 1 / 4 - p * (1 - p) = (p - 1 / 2) ^ 2 by ring]
  refine ⟨hsNeg, ?_⟩
  by_cases hstrad : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true
  · simp only [hstrad, ↓reduceIte]; exact hpq_qtr
  · simp only [hstrad, Bool.false_eq_true, ↓reduceIte, SInt.toReal_min, SInt.toReal_max]
    refine le_min hpq_qtr ?_
    by_cases hpL_h : URat.leVal pL ⟨1, 2⟩ = true
    · have hpU_nh : URat.leVal ⟨1, 2⟩ pU = false := by
        cases h2 : URat.leVal ⟨1, 2⟩ pU
        · rfl
        · exfalso; rw [hpL_h, h2] at hstrad; simp at hstrad
      have hpU_le_half : pU.toReal ≤ 1 / 2 := by
        by_contra hgt
        have hgt' : 1 / 2 < pU.toReal := not_le.mp hgt
        have hhalf_eq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by unfold URat.toReal; norm_num
        have hle_b : URat.leVal ⟨1, 2⟩ pU = true :=
          (urat_leVal_iff_toReal_le (by decide) hpU_v).mpr (by linarith only [hhalf_eq, hgt'])
        rw [hle_b] at hpU_nh; cases hpU_nh
      have hid : pU.toReal * (1 - pU.toReal) - p * (1 - p) =
          (pU.toReal - p) * (1 - p - pU.toReal) := by ring
      have hnn := mul_nonneg (sub_nonneg.mpr hp2) (by linarith only [hp2, hpU_le_half] : 0 ≤ 1 - p - pU.toReal)
      exact (by linarith only [hid, hnn] : p * (1 - p) ≤ pU.toReal * (1 - pU.toReal)).trans
        (hvR_m.2.trans (le_max_right _ _))
    · have hpL_ge_half : 1 / 2 ≤ pL.toReal := by
        by_contra hlt
        have hlt' : pL.toReal < 1 / 2 := not_le.mp hlt
        have hhalf_eq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by unfold URat.toReal; norm_num
        have hle_b : URat.leVal pL ⟨1, 2⟩ = true :=
          (urat_leVal_iff_toReal_le hpL_v (by decide)).mpr (by linarith only [hhalf_eq, hlt'])
        exact hpL_h hle_b
      have hid : pL.toReal * (1 - pL.toReal) - p * (1 - p) =
          (p - pL.toReal) * (p + pL.toReal - 1) := by ring
      have hnn := mul_nonneg (sub_nonneg.mpr hp1) (by linarith only [hp1, hpL_ge_half] : 0 ≤ p + pL.toReal - 1)
      exact (by linarith only [hid, hnn] : p * (1 - p) ≤ pL.toReal * (1 - pL.toReal)).trans
        (hvL_m.2.trans (le_max_left _ _))

/-- Postcondition of `algResourceStepDI`, `algResourceLoopDI`, and `runAlgebraicResourceDI`. -/
def AlgResourceResultHold (P : ProbabilityMeasure ℝ) (gc : BoundedSupportGap P)
    (res : AlgResourceResult) : Prop :=
  match res with
  | .excluded => False
  | .ok st =>
    0 < st.AS.toReal ∧ st.AS.toReal ≤ -gc.left ∧
    0 < st.BS.toReal ∧ st.BS.toReal ≤ gc.right ∧
    totalCondVariance P ≤ st.thS.toReal ∧ st.thS.toReal < 1 ∧
    0 < st.gTrueLoS.toReal ∧ 0 < st.hTrueLoS.toReal ∧
    0 ≤ st.resHiS.toReal ∧
    st.binLoS.toReal +
      st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right) +
      st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P) ≤ supportGapDefect P ∧
    st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right) +
      st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P) ≤ st.resHiS.toReal ∧
    5 * Mixture.signNoiseBudget P ≤ st.lamGeomHiS.toReal

private theorem algResourceSqrtsDI_sound
    {Θ pL pU : ℝ}
    {oneMinThI pLI pUI oneSubPLI oneSubPUI : DInterval}
    {sNegS sPosS : SInt} {sq : AlgResourceSqrts}
    (h1mth_pg : oneMinThI.posGuard = true)
    (h1pL_pg : oneSubPLI.posGuard = true)
    (hpU_pg : pUI.posGuard = true)
    (h1mth_mem : oneMinThI.mem (1 - Θ))
    (hpLI : pLI.mem pL) (hpUI : pUI.mem pU)
    (h1pLI : oneSubPLI.mem (1 - pL)) (h1pUI : oneSubPUI.mem (1 - pU))
    (hsq : algResourceSqrtsDI oneMinThI pLI pUI oneSubPLI oneSubPUI sNegS sPosS = some sq) :
    0 < sq.mlThI.lo.toReal ∧
    0 < sq.sqSPosI.hi.toReal ∧
    0 ≤ sq.sqOneMinThI.lo.toReal ∧
    sq.mlThI.mem (Real.sqrt ((1 - Θ) * sNegS.toReal)) ∧
    sq.abarNegI.mem (Real.sqrt ((1 - Θ) * pL / (1 - pL))) ∧
    sq.abarPosI.mem (Real.sqrt ((1 - Θ) * (1 - pU) / pU)) ∧
    sq.sqOneMinThI.mem (Real.sqrt (1 - Θ)) ∧
    sq.sqSPosI.mem (Real.sqrt sPosS.toReal) ∧
    sq.hScaleHiI.mem (Real.sqrt (sPosS.toReal / (1 - Θ))) := by
  unfold algResourceSqrtsDI at hsq
  cases hsq1 : DInterval.sqrtChecked (DInterval.mul oneMinThI (ptDI002 sNegS)) with
  | none => rw [hsq1] at hsq; cases hsq
  | some mlThI =>
  rw [hsq1] at hsq; dsimp -zetaDelta only at hsq
  cases hsq2 : DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneMinThI pLI) oneSubPLI) with
  | none => rw [hsq2] at hsq; cases hsq
  | some abarNegI =>
  rw [hsq2] at hsq; dsimp -zetaDelta only at hsq
  cases hsq3 : DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneMinThI oneSubPUI) pUI) with
  | none => rw [hsq3] at hsq; cases hsq
  | some abarPosI =>
  rw [hsq3] at hsq; dsimp -zetaDelta only at hsq
  cases hsq4 : DInterval.sqrtChecked oneMinThI with
  | none => rw [hsq4] at hsq; cases hsq
  | some sqOneMinThI =>
  rw [hsq4] at hsq; dsimp -zetaDelta only at hsq
  cases hsq5 : DInterval.sqrtChecked (ptDI002 sPosS) with
  | none => rw [hsq5] at hsq; cases hsq
  | some sqSPosI =>
  rw [hsq5] at hsq; dsimp -zetaDelta only at hsq
  cases hsq6 : DInterval.sqrtChecked (DInterval.divPos (ptDI002 sPosS) oneMinThI) with
  | none => rw [hsq6] at hsq; cases hsq
  | some hScaleHiI =>
  rw [hsq6] at hsq; dsimp -zetaDelta only at hsq
  obtain ⟨hml_sq_b, hsq⟩ := guard_none_eq_someG hsq
  rw [Bool.and_eq_true] at hml_sq_b
  injection hsq with hsq_eq
  subst hsq_eq
  dsimp only
  exact ⟨sint_blt_zeroG hml_sq_b.1, sint_blt_zeroG hml_sq_b.2,
    (nonnegDI_sqrtChecked hsq4).lo_nonneg,
    DInterval.mem_sqrtChecked hsq1 (DInterval.mem_mul h1mth_mem (ptDI_memG sNegS)),
    DInterval.mem_sqrtChecked hsq2 (DInterval.mem_divPos h1pL_pg (DInterval.mem_mul h1mth_mem hpLI) h1pLI),
    DInterval.mem_sqrtChecked hsq3 (DInterval.mem_divPos hpU_pg (DInterval.mem_mul h1mth_mem h1pUI) hpUI),
    DInterval.mem_sqrtChecked hsq4 h1mth_mem,
    DInterval.mem_sqrtChecked hsq5 (ptDI_memG sPosS),
    DInterval.mem_sqrtChecked hsq6 (DInterval.mem_divPos h1mth_pg (ptDI_memG sPosS) h1mth_mem)⟩

private theorem algResourceGeomBinDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {pL pU Θ : ℝ} {oneMinThI : DInterval} {sq : AlgResourceSqrts}
    {sNegS sPosS distLoS gapFloorLoS dCapHiS ACurS BCurS : SInt}
    {gb : AlgResourceGeomBin}
    (hpL_pos : 0 < pL) (hpU_lt1 : pU < 1)
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL pU)
    (h1mth_mem : oneMinThI.mem (1 - Θ))
    (h1mΘ_pos : 0 < 1 - Θ) (hΘ_lt1 : Θ < 1)
    (hsNeg_pos : 0 < sNegS.toReal) (hsPos_pos : 0 < sPosS.toReal)
    (hsNeg_le : sNegS.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hsPos_ge : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ sPosS.toReal)
    (hdist_sq : distLoS.toReal ^ 2 ≤ sqIntervalDist pstar pL pU)
    (hgap_fl : gapFloorLoS.toReal ≤ -gc.left + gc.right)
    (hD_cap : supportGapDefect P ≤ dCapHiS.toReal)
    (hA_pos : 0 < ACurS.toReal) (hB_pos : 0 < BCurS.toReal)
    (hA_le : ACurS.toReal ≤ -gc.left) (hB_le : BCurS.toReal ≤ gc.right)
    (hth_le : totalCondVariance P ≤ Θ)
    (hmlTh_pos : 0 < sq.mlThI.lo.toReal)
    (hsqSP_pos : 0 < sq.sqSPosI.hi.toReal)
    (hsq1Th_nn : 0 ≤ sq.sqOneMinThI.lo.toReal)
    (hmlTh_m : sq.mlThI.mem (Real.sqrt ((1 - Θ) * sNegS.toReal)))
    (habarNeg_m : sq.abarNegI.mem (Real.sqrt ((1 - Θ) * pL / (1 - pL))))
    (habarPos_m : sq.abarPosI.mem (Real.sqrt ((1 - Θ) * (1 - pU) / pU)))
    (hsq1Th_m : sq.sqOneMinThI.mem (Real.sqrt (1 - Θ)))
    (hsqSP_m : sq.sqSPosI.mem (Real.sqrt sPosS.toReal))
    (hgb : algResourceGeomBinDI oneMinThI sq distLoS gapFloorLoS dCapHiS ACurS BCurS = some gb) :
    0 < gb.ANewS.toReal ∧ gb.ANewS.toReal ≤ -gc.left ∧
    0 < gb.BNewS.toReal ∧ gb.BNewS.toReal ≤ gc.right ∧
    0 ≤ gb.resHiS.toReal ∧
    dCapHiS.toReal - gb.binLoS.toReal ≤ gb.resHiS.toReal ∧
    6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
          (negCentralInward P (-gc.left) + posCentralInward P gc.right) +
        3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P ≤
      supportGapDefect P - gb.binLoS.toReal ∧
    6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
          (negCentralInward P (-gc.left) + posCentralInward P gc.right) +
        3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P ≤
      dCapHiS.toReal - gb.binLoS.toReal := by
  unfold algResourceGeomBinDI at hgb
  set gapCurLoS := SInt.max gapFloorLoS (DInterval.add (ptDI002 ACurS) (ptDI002 BCurS)).lo
  set denShiftI := DInterval.mulNat 6 (DInterval.mul (ptDI002 sq.mlThI.lo) (ptDI002 gapCurLoS))
  obtain ⟨hdenS_pg, hgb⟩ := guard_none_eq_someG hgb
  set shiftHiS := (DInterval.divPos (ptDI002 dCapHiS) denShiftI).hi
  set ANewS := SInt.max ACurS (DInterval.sub (ptDI002 sq.abarNegI.lo) (ptDI002 shiftHiS)).lo
  set BNewS := SInt.max BCurS (DInterval.sub (ptDI002 sq.abarPosI.lo) (ptDI002 shiftHiS)).lo
  set cBinI := DInterval.add (DInterval.ofNat 6) (DInterval.mulNat 2 (ptDI002 sigma10DI.lo))
  set binLoS := (DInterval.mul
    (DInterval.divPos (DInterval.mul cBinI (DInterval.mul oneMinThI (ptDI002 sq.sqOneMinThI.lo)))
      (ptDI002 sq.sqSPosI.hi))
    (DInterval.sq (ptDI002 distLoS))).lo
  set resHiS := (DInterval.sub (ptDI002 dCapHiS) (ptDI002 binLoS)).hi
  injection hgb with hgb_eq
  subst hgb_eq
  have hb0_triv : (0 : ℝ) ≤ (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
      bernoulliDefectProfile (P (Ioi 0) : ℝ) := by
    have := (binaryCellDefect_le_bernoulli_part hP hp_mem hth_le hΘ_lt1.le hsPos_ge).1
    have hrat0 : 0 ≤ rationalBinaryCellDefect Θ pL pU := by
      unfold rationalBinaryCellDefect sqIntervalDist; positivity
    linarith only [this, hrat0]
  obtain ⟨_, hres0, _⟩ := hP.residual_defect_budget_of_central_gap gc
    (neg_pos.mpr hgL) hgR le_rfl le_rfl hb0_triv hD_cap
  rw [sub_zero] at hres0
  have hgeom0 := hP.geometry_updates_of_residual_defect gc
    hpL_pos hpU_lt1 hp_mem hsNeg_pos hsNeg_le hΘ_lt1 hth_le
    (neg_pos.mpr hgL) hgR le_rfl le_rfl hres0
  have hgapCur_le : gapCurLoS.toReal ≤ -gc.left + gc.right := by
    dsimp [gapCurLoS]; rw [SInt.toReal_max]
    exact max_le hgap_fl
      ((DInterval.mem_add (ptDI_memG ACurS) (ptDI_memG BCurS)).1.trans
        (add_le_add hA_le hB_le))
  have hdenS_pos_real : 0 < denShiftI.lo.toReal := (DInterval.posGuard_iff _).mp hdenS_pg
  have hdenS_m := DInterval.mem_mulNat 6
    (DInterval.mem_mul (ptDI_memG sq.mlThI.lo) (ptDI_memG gapCurLoS))
  push_cast at hdenS_m
  have hgapCur_pos : 0 < gapCurLoS.toReal := by
    have hprod_pos : 0 < 6 * (sq.mlThI.lo.toReal * gapCurLoS.toReal) :=
      lt_of_lt_of_le hdenS_pos_real hdenS_m.1
    nlinarith only [hprod_pos, hmlTh_pos]
  have hdenS_le_true : 6 * (sq.mlThI.lo.toReal * gapCurLoS.toReal) ≤
      6 * Real.sqrt ((1 - Θ) * sNegS.toReal) * (-gc.left + gc.right) := by
    have hm1 := mul_le_mul hmlTh_m.1 hgapCur_le hgapCur_pos.le (Real.sqrt_nonneg _)
    linarith only [hm1,
      show 6 * (Real.sqrt ((1 - Θ) * sNegS.toReal) * (-gc.left + gc.right)) =
        6 * Real.sqrt ((1 - Θ) * sNegS.toReal) * (-gc.left + gc.right) by ring]
  have hshift_ge : dCapHiS.toReal /
      (6 * Real.sqrt ((1 - Θ) * sNegS.toReal) * (-gc.left + gc.right)) ≤ shiftHiS.toReal := by
    have hd_nn : 0 ≤ dCapHiS.toReal := hP.supportGapDefect_nonneg.trans hD_cap
    have h1 := div_le_div_of_nonneg_left hd_nn
      (by positivity : 0 < 6 * (sq.mlThI.lo.toReal * gapCurLoS.toReal)) hdenS_le_true
    exact h1.trans (DInterval.mem_divPos hdenS_pg (ptDI_memG dCapHiS) hdenS_m).2
  have hANew_pos : 0 < ANewS.toReal := by
    dsimp [ANewS]; rw [SInt.toReal_max]; exact lt_of_lt_of_le hA_pos (le_max_left _ _)
  have hBNew_pos : 0 < BNewS.toReal := by
    dsimp [BNewS]; rw [SInt.toReal_max]; exact lt_of_lt_of_le hB_pos (le_max_left _ _)
  have hANew_le : ANewS.toReal ≤ -gc.left := by
    dsimp [ANewS]; rw [SInt.toReal_max]
    refine max_le hA_le ?_
    have hsub := (DInterval.mem_sub (ptDI_memG sq.abarNegI.lo) (ptDI_memG shiftHiS)).1
    have hab_le : sq.abarNegI.lo.toReal ≤ Real.sqrt ((1 - Θ) * pL / (1 - pL)) := by
      simpa [mul_div_assoc] using habarNeg_m.1
    have hg_max := (le_max_right _ _).trans hgeom0.2.1
    linarith only [hsub, hab_le, hshift_ge, hg_max]
  have hBNew_le : BNewS.toReal ≤ gc.right := by
    dsimp [BNewS]; rw [SInt.toReal_max]
    refine max_le hB_le ?_
    have hsub := (DInterval.mem_sub (ptDI_memG sq.abarPosI.lo) (ptDI_memG shiftHiS)).1
    have hab_le : sq.abarPosI.lo.toReal ≤ Real.sqrt ((1 - Θ) * (1 - pU) / pU) := by
      simpa [mul_div_assoc] using habarPos_m.1
    have hg_max := (le_max_right _ _).trans hgeom0.2.2
    linarith only [hsub, hab_le, hshift_ge, hg_max]
  have hsqSP_pg : (ptDI002 sq.sqSPosI.hi).posGuard = true :=
    (DInterval.posGuard_iff _).mpr hsqSP_pos
  have hbin_le : binLoS.toReal ≤
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
        bernoulliDefectProfile (P (Ioi (0 : ℝ)) : ℝ) := by
    refine le_trans ?_ (binaryCellDefect_le_bernoulli_part hP hp_mem hth_le hΘ_lt1.le hsPos_ge).2
    unfold exactBinaryCellDefect
    have hcBin_m := DInterval.mem_add mem_six_natG (DInterval.mem_mulNat 2 (ptDI_memG sigma10DI.lo))
    push_cast at hcBin_m
    have hdiv_m := DInterval.mem_divPos hsqSP_pg
      (DInterval.mem_mul hcBin_m (DInterval.mem_mul h1mth_mem (ptDI_memG sq.sqOneMinThI.lo)))
      (ptDI_memG sq.sqSPosI.hi)
    have hbin_m := (DInterval.mem_mul hdiv_m (DInterval.mem_sq (ptDI_memG distLoS))).1
    have hsig_lo1 := sigma10DI_lo_gt_one
    have hsig_mem := mem_sigma10DI
    have hnum_le : (6 + 2 * sigma10DI.lo.toReal) * ((1 - Θ) * sq.sqOneMinThI.lo.toReal) ≤
        (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) := by
      have h1 : (1 - Θ) * sq.sqOneMinThI.lo.toReal ≤ (1 - Θ) * Real.sqrt (1 - Θ) :=
        mul_le_mul_of_nonneg_left hsq1Th_m.1 h1mΘ_pos.le
      have h2 := mul_le_mul (by linarith only [hsig_mem.1] : 6 + 2 * sigma10DI.lo.toReal ≤
          6 + 2 * Real.sqrt 10) h1 (mul_nonneg h1mΘ_pos.le hsq1Th_nn) (by positivity)
      linarith only [h2, show (6 + 2 * Real.sqrt 10) * ((1 - Θ) * Real.sqrt (1 - Θ)) =
        (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) by ring]
    have hnum_nn : 0 ≤ (6 + 2 * sigma10DI.lo.toReal) * ((1 - Θ) * sq.sqOneMinThI.lo.toReal) :=
      mul_nonneg (by linarith) (mul_nonneg h1mΘ_pos.le hsq1Th_nn)
    have hquot_le : ((6 + 2 * sigma10DI.lo.toReal) * ((1 - Θ) * sq.sqOneMinThI.lo.toReal)) /
        sq.sqSPosI.hi.toReal ≤
        (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt sPosS.toReal :=
      (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr hsPos_pos) hsqSP_m.2).trans
        (div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _))
    exact hbin_m.trans (mul_le_mul hquot_le hdist_sq (sq_nonneg _)
      (div_nonneg (by positivity) (Real.sqrt_nonneg _)))
  obtain ⟨hres_D, hres_d, hd_sub_nn⟩ :=
    hP.residual_defect_budget_of_central_gap gc hANew_pos hBNew_pos hANew_le hBNew_le
      hbin_le hD_cap
  have hresHi_ge : dCapHiS.toReal - binLoS.toReal ≤ resHiS.toReal :=
    (DInterval.mem_sub (ptDI_memG dCapHiS) (ptDI_memG binLoS)).2
  exact ⟨hANew_pos, hANew_le, hBNew_pos, hBNew_le, hd_sub_nn.trans hresHi_ge,
    hresHi_ge, hres_D, hres_d⟩

private theorem algResourceOutContractDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {pL pU rNeg rPos dCapHi : ℝ}
    {oneMinThI pLI oneSubPUI rNegI rPosI : DInterval}
    {hScaleHiS sNegS sPosS wMaxHiS thCurS : SInt}
    {gb : AlgResourceGeomBin} {st : AlgResourceStepOut}
    (hpL_pos : 0 < pL) (hpU_lt1 : pU < 1)
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL pU)
    (h1mth_mem : oneMinThI.mem (1 - thCurS.toReal))
    (h1mΘ_pos : 0 < 1 - thCurS.toReal) (hΘ_lt1 : thCurS.toReal < 1)
    (hpLI : pLI.mem pL) (h1pUI : oneSubPUI.mem (1 - pU))
    (hrNegI : rNegI.mem rNeg) (hrPosI : rPosI.mem rPos)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg) rPos)
    (hsNeg_pos : 0 < sNegS.toReal) (hsPos_pos : 0 < sPosS.toReal)
    (hsNeg_le : sNegS.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hsPos_ge : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ sPosS.toReal)
    (hwMax : max (P (Ioi (0 : ℝ)) : ℝ) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ wMaxHiS.toReal)
    (hth_le : totalCondVariance P ≤ thCurS.toReal)
    (hhScale_hi : Real.sqrt (sPosS.toReal / (1 - thCurS.toReal)) ≤ hScaleHiS.toReal)
    (hANew_pos : 0 < gb.ANewS.toReal) (hANew_le : gb.ANewS.toReal ≤ -gc.left)
    (hBNew_pos : 0 < gb.BNewS.toReal) (hBNew_le : gb.BNewS.toReal ≤ gc.right)
    (hresHi_nn : 0 ≤ gb.resHiS.toReal)
    (hresHi_ge : dCapHi - gb.binLoS.toReal ≤ gb.resHiS.toReal)
    (hres_D : 6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
          (negCentralInward P (-gc.left) + posCentralInward P gc.right) +
        3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P ≤
      supportGapDefect P - gb.binLoS.toReal)
    (hres_d : 6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
          (negCentralInward P (-gc.left) + posCentralInward P gc.right) +
        3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P ≤
      dCapHi - gb.binLoS.toReal)
    (hoc : algResourceOutContractDI oneMinThI pLI oneSubPUI rNegI rPosI
      hScaleHiS sNegS sPosS wMaxHiS thCurS gb = some st) :
    AlgResourceResultHold P gc (.ok st) := by
  unfold algResourceOutContractDI at hoc
  set Θ := thCurS.toReal
  set oneI := DInterval.ofNat 1
  set KLoS := SInt.min
    (DInterval.mulNat 3 (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) oneI) (ptDI002 gb.BNewS))).lo
    (DInterval.mulNat 3 (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 3)) (ptDI002 gb.ANewS))).lo
  set gTrueLoS := (DInterval.mulNat 6
    (DInterval.mul oneMinThI (DInterval.add (ptDI002 gb.ANewS) (ptDI002 gb.BNewS)))).lo
  set hTrueLoS := (DInterval.divPos (DInterval.mul (ptDI002 KLoS) oneMinThI)
    (DInterval.mulNat 5 (ptDI002 sPosS))).lo
  obtain ⟨hgh_b, hoc⟩ := guard_none_eq_someG hoc
  rw [Bool.and_eq_true] at hgh_b
  have hgTrue_pos := sint_blt_zeroG hgh_b.1
  have hhTrue_pos := sint_blt_zeroG hgh_b.2
  set o0HiS := (DInterval.sub (DInterval.mul (ptDI002 hScaleHiS) rNegI) pLI).hi
  set o1HiS := (DInterval.sub (DInterval.mul (ptDI002 hScaleHiS) rPosI) oneSubPUI).hi
  set oMaxHiS := SInt.maxZero (SInt.max o0HiS o1HiS)
  set cOutHiS := (DInterval.mulNat 5 (DInterval.mul (ptDI002 wMaxHiS) (ptDI002 oMaxHiS))).hi
  set denGeomI := DInterval.add (ptDI002 gTrueLoS)
    (DInterval.mul (ptDI002 cOutHiS) (ptDI002 hTrueLoS))
  obtain ⟨hdenG_pg, hoc⟩ := guard_none_eq_someG hoc
  set lamGeomHiS := (DInterval.divPos
    (DInterval.mul (ptDI002 cOutHiS) (ptDI002 gb.resHiS)) denGeomI).hi
  set denThI := DInterval.add (DInterval.mulNat 5 (ptDI002 sNegS)) (ptDI002 lamGeomHiS)
  obtain ⟨hdenT_pg, hoc⟩ := guard_none_eq_someG hoc
  set thCandHiS := (DInterval.divPos (ptDI002 lamGeomHiS) denThI).hi
  set thNewS := SInt.min thCurS thCandHiS
  injection hoc with hst_eq
  subst hst_eq
  unfold AlgResourceResultHold
  set dY := negNormInward P (-gc.left) + posNormInward P gc.right
  set lam := 5 * Mixture.signNoiseBudget P
  obtain ⟨_, _, ha0_nn, ha1_nn, _, hB0_in, hB1_in, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous gc hgL hgR
  have hdY_nn : 0 ≤ dY := add_nonneg ha0_nn ha1_nn
  have hlam_nn : 0 ≤ lam := mul_nonneg (by norm_num) (Mixture.signNoiseBudget_nonneg P)
  have hm_dY : halfAbsMean P * (negCentralInward P (-gc.left) + posCentralInward P gc.right) =
      (1 - totalCondVariance P) * dY := by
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
    dsimp [dY]
    rw [← bernoulliInwardSum_eq_normInward hP]
    unfold bernoulliInwardSum negSignMeanMag posSignMeanMag
    have hsum_ℓ : Mixture.signGap P * (P (Ioi 0) : ℝ) +
        Mixture.signGap P * (1 - (P (Ioi 0) : ℝ)) = Mixture.signGap P := by ring
    rw [hsum_ℓ, hm_eq, hP.one_sub_totalCondVariance_eq]
    field_simp [hℓ_pos.ne']
  have hgTrue_dY : gTrueLoS.toReal * dY ≤
      6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
        (negCentralInward P (-gc.left) + posCentralInward P gc.right) := by
    have hm_g := (DInterval.mem_mulNat 6
      (DInterval.mem_mul h1mth_mem
        (DInterval.mem_add (ptDI_memG gb.ANewS) (ptDI_memG gb.BNewS)))).1
    push_cast at hm_g
    have h1 : gTrueLoS.toReal ≤ 6 * (1 - totalCondVariance P) * (gb.ANewS.toReal + gb.BNewS.toReal) :=
      hm_g.trans (by
        have hm_th := mul_le_mul_of_nonneg_right
          (by linarith only [hth_le] : 1 - Θ ≤ 1 - totalCondVariance P)
          (by positivity : 0 ≤ gb.ANewS.toReal + gb.BNewS.toReal)
        linarith only [hm_th])
    have h2 := mul_le_mul_of_nonneg_right h1 hdY_nn
    calc gTrueLoS.toReal * dY
        ≤ 6 * (1 - totalCondVariance P) * (gb.ANewS.toReal + gb.BNewS.toReal) * dY := h2
      _ = 6 * (gb.ANewS.toReal + gb.BNewS.toReal) * ((1 - totalCondVariance P) * dY) := by ring
      _ = 6 * halfAbsMean P * (gb.ANewS.toReal + gb.BNewS.toReal) *
            (negCentralInward P (-gc.left) + posCentralInward P gc.right) := by
          rw [← hm_dY]; ring
  have hhTrue_lam : hTrueLoS.toReal * lam ≤
      3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P := by
    have hsig_mem := mem_sigma10DI
    have hK_le : KLoS.toReal ≤ min (3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal)
        (3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal) := by
      dsimp [KLoS]; rw [SInt.toReal_min]
      have hk1 := (DInterval.mem_mulNat 3
        (DInterval.mem_mul (DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_one_natG)
          (ptDI_memG gb.BNewS))).1
      have hk2 := (DInterval.mem_mulNat 3
        (DInterval.mem_mul (DInterval.mem_add (ptDI_memG sigma10DI.lo) mem_three_natG)
          (ptDI_memG gb.ANewS))).1
      push_cast at hk1 hk2
      refine min_le_min ?_ ?_
      · exact hk1.trans (by nlinarith only [hsig_mem.1, hBNew_pos])
      · exact hk2.trans (by nlinarith only [hsig_mem.1, hANew_pos])
    have hK_θ : KLoS.toReal * totalCondVariance P ≤
        3 * (Real.sqrt 10 + 1) * gb.BNewS.toReal * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * gb.ANewS.toReal * negCondVariance P := by
      rw [← hP.posCondVariance_add_negCondVariance, mul_add]
      have ht1 := mul_le_mul_of_nonneg_right (hK_le.trans (min_le_left _ _))
        (posCondVariance_nonneg P)
      have ht2 := mul_le_mul_of_nonneg_right (hK_le.trans (min_le_right _ _))
        (negCondVariance_nonneg P)
      linarith only [ht1, ht2]
    have h5sP_pg := posGuard_mulNat_pt (by decide : 1 ≤ 5) hsPos_pos
    have h5sP_m := DInterval.mem_mulNat 5 (ptDI_memG sPosS); push_cast at h5sP_m
    have hh_m := (DInterval.mem_divPos h5sP_pg
      (DInterval.mem_mul (ptDI_memG KLoS) h1mth_mem) h5sP_m).1
    have h1mθ_pos : 0 < 1 - totalCondVariance P := lt_of_lt_of_le h1mΘ_pos (by linarith only [hth_le])
    have hlam_le_θ : lam ≤ 5 * sPosS.toReal * totalCondVariance P / (1 - Θ) := by
      dsimp [lam]; rw [hP.signNoiseBudget_eq_pq_mul_condVariance_div]
      have h1 : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) / (1 - totalCondVariance P) ≤
          sPosS.toReal / (1 - Θ) :=
        (div_le_div_of_nonneg_right hsPos_ge h1mθ_pos.le).trans
          (div_le_div_of_nonneg_left hsPos_pos.le h1mΘ_pos (by linarith only [hth_le]))
      have hm_θ := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (totalCondVariance_nonneg P))
      linarith only [hm_θ,
        show (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) / (1 - totalCondVariance P) *
          (5 * totalCondVariance P) =
          5 * ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) * totalCondVariance P /
            (1 - totalCondVariance P)) by ring,
        show sPosS.toReal / (1 - Θ) * (5 * totalCondVariance P) =
          5 * sPosS.toReal * totalCondVariance P / (1 - Θ) by ring]
    calc hTrueLoS.toReal * lam
        ≤ hTrueLoS.toReal * (5 * sPosS.toReal * totalCondVariance P / (1 - Θ)) :=
          mul_le_mul_of_nonneg_left hlam_le_θ hhTrue_pos.le
      _ ≤ (KLoS.toReal * (1 - Θ) / (5 * sPosS.toReal)) *
            (5 * sPosS.toReal * totalCondVariance P / (1 - Θ)) :=
          mul_le_mul_of_nonneg_right hh_m
            (div_nonneg (mul_nonneg (by positivity) (totalCondVariance_nonneg P)) h1mΘ_pos.le)
      _ = KLoS.toReal * totalCondVariance P := by
          field_simp [hsPos_pos.ne', h1mΘ_pos.ne']
      _ ≤ _ := hK_θ
  have hsim_D : gb.binLoS.toReal + gTrueLoS.toReal * dY + hTrueLoS.toReal * lam ≤
      supportGapDefect P := by
    linarith only [hres_D, hgTrue_dY, hhTrue_lam]
  have hsim_res : gTrueLoS.toReal * dY + hTrueLoS.toReal * lam ≤ gb.resHiS.toReal := by
    linarith only [hres_d, hgTrue_dY, hhTrue_lam, hresHi_ge]
  have hlam_cOut : lam ≤ cOutHiS.toReal * dY := by
    set p := (P (Ioi (0 : ℝ)) : ℝ)
    have hh2_eq : (signScaleH P) ^ 2 = p * (1 - p) / (1 - totalCondVariance P) := by
      have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
        dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
      rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
      rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith,
        hP.signNoiseBudget_eq_pq_mul_condVariance_div]
      have h1mθ_pos : 0 < 1 - totalCondVariance P := lt_of_lt_of_le h1mΘ_pos (by linarith only [hth_le])
      field_simp [h1mθ_pos.ne']; ring
    have hh_le : signScaleH P ≤ hScaleHiS.toReal := by
      have h1mθ_pos : 0 < 1 - totalCondVariance P := lt_of_lt_of_le h1mΘ_pos (by linarith only [hth_le])
      have hquot : p * (1 - p) / (1 - totalCondVariance P) ≤ sPosS.toReal / (1 - Θ) :=
        (div_le_div_of_nonneg_right hsPos_ge h1mθ_pos.le).trans
          (div_le_div_of_nonneg_left hsPos_pos.le h1mΘ_pos (by linarith only [hth_le]))
      rw [← Real.sqrt_sq (signScaleH_pos hP).le, hh2_eq]
      exact (Real.sqrt_le_sqrt hquot).trans hhScale_hi
    have hrNeg_nn : 0 ≤ rNeg := by
      by_contra hlt
      have hneg2 := hP.pos_and_neg_secondMoment_pos.2
      unfold negSecondMoment at hneg2
      have hae0 : ∀ᵐ x ∂(P : Measure ℝ).restrict (Iio 0), x ^ 2 ≤ 0 := by
        filter_upwards [ae_restrict_of_ae hsupp, self_mem_ae_restrict measurableSet_Iio] with x hx hneg_x
        exfalso; rw [mem_Iio] at hneg_x; linarith [hx.1, hlt]
      have hle0 := integral_nonpos_of_ae hae0
      linarith
    have hrPos_nn : 0 ≤ rPos := by
      by_contra hlt
      have hpos2 := hP.pos_and_neg_secondMoment_pos.1
      unfold posSecondMoment at hpos2
      have hae0 : ∀ᵐ x ∂(P : Measure ℝ).restrict (Ioi 0), x ^ 2 ≤ 0 := by
        filter_upwards [ae_restrict_of_ae hsupp, self_mem_ae_restrict measurableSet_Ioi] with x hx hpos_x
        exfalso; rw [mem_Ioi] at hpos_x; linarith [hx.2, hlt]
      have hle0 := integral_nonpos_of_ae hae0
      linarith
    have ho0_ge : signScaleH P * rNeg - p ≤ oMaxHiS.toReal := by
      dsimp [oMaxHiS]; rw [SInt.toReal_maxZero, SInt.toReal_max]
      refine le_trans ?_ ((le_max_left _ _).trans (le_max_right 0 _))
      have hm_o := (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG hScaleHiS) hrNegI) hpLI).2
      have hm_r := mul_le_mul_of_nonneg_right hh_le hrNeg_nn
      linarith only [hm_o, hm_r, hp_mem.1]
    have ho1_ge : signScaleH P * rPos - (1 - p) ≤ oMaxHiS.toReal := by
      dsimp [oMaxHiS]; rw [SInt.toReal_maxZero, SInt.toReal_max]
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right 0 _))
      have hm_o := (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG hScaleHiS) hrPosI) h1pUI).2
      have hm_r := mul_le_mul_of_nonneg_right hh_le hrPos_nn
      linarith only [hm_o, hm_r, hp_mem.2]
    have hoMax_nn : 0 ≤ oMaxHiS.toReal := by
      dsimp [oMaxHiS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
    obtain ⟨hbdd_out0, hbdd_out1⟩ := signNoise_outward_bounds_of_ae_Icc hP hsupp ho0_ge ho1_ge
    have hbdd0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, -oMaxHiS.toReal ≤ u ∧ u ≤ negNormInward P (-gc.left) := by
      filter_upwards [hbdd_out0, hB0_in] with u h1 h2; exact ⟨h1, h2⟩
    have hbdd1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -posNormInward P gc.right ≤ u ∧ u ≤ oMaxHiS.toReal := by
      filter_upwards [hB1_in, hbdd_out1] with u h1 h2; exact ⟨h1, h2⟩
    have hs0_le := (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
      hoMax_nn ha0_nn hbdd0).1
    have hs1_le := (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
      ha1_nn hoMax_nn hbdd1).1
    have hw_sum : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    have hs_le : Mixture.signNoiseBudget P ≤ wMaxHiS.toReal * oMaxHiS.toReal * dY := by
      unfold Mixture.signNoiseBudget
      rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
      have hp_le_w : p ≤ wMaxHiS.toReal := (le_max_left _ _).trans hwMax
      have hq_le_w : 1 - p ≤ wMaxHiS.toReal := (le_max_right _ _).trans hwMax
      have ht0 : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤
          wMaxHiS.toReal * (oMaxHiS.toReal * negNormInward P (-gc.left)) :=
        mul_le_mul hq_le_w hs0_le (integral_nonneg fun _ => sq_nonneg _)
          ((by linarith [hp_mem.2, hpU_lt1] : 0 ≤ 1 - p).trans hq_le_w)
      have ht1 : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
          wMaxHiS.toReal * (posNormInward P gc.right * oMaxHiS.toReal) :=
        mul_le_mul hp_le_w hs1_le (integral_nonneg fun _ => sq_nonneg _)
          ((hpL_pos.le.trans hp_mem.1).trans hp_le_w)
      dsimp [dY]
      linarith only [ht0, ht1,
        show wMaxHiS.toReal * (oMaxHiS.toReal * negNormInward P (-gc.left)) +
          wMaxHiS.toReal * (posNormInward P gc.right * oMaxHiS.toReal) =
          wMaxHiS.toReal * oMaxHiS.toReal *
            (negNormInward P (-gc.left) + posNormInward P gc.right) by ring]
    have hcOut_m := (DInterval.mem_mulNat 5
      (DInterval.mem_mul (ptDI_memG wMaxHiS) (ptDI_memG oMaxHiS))).2
    push_cast at hcOut_m
    have hm_dY_c := mul_le_mul_of_nonneg_right hcOut_m hdY_nn
    dsimp [lam]
    linarith only [hs_le, hm_dY_c,
      show 5 * (wMaxHiS.toReal * oMaxHiS.toReal) * dY =
        5 * (wMaxHiS.toReal * oMaxHiS.toReal * dY) by ring]
  have hcOut_nn : 0 ≤ cOutHiS.toReal := by
    have hw_pos : 0 < wMaxHiS.toReal :=
      lt_of_lt_of_le (hpL_pos.trans_le hp_mem.1) ((le_max_left _ _).trans hwMax)
    exact (nonnegDI_mulNat_any 5
      (nonnegDI_mul (nonnegDI_pt_of_pos hw_pos) (nonnegDI_pt_maxZero _))).hi_nonneg
  have hlam_geom : lam ≤ lamGeomHiS.toReal := by
    have hdenG_m := DInterval.mem_add (ptDI_memG gTrueLoS)
      (DInterval.mem_mul (ptDI_memG cOutHiS) (ptDI_memG hTrueLoS))
    have hdenG_pos := lt_of_lt_of_le ((DInterval.posGuard_iff _).mp hdenG_pg) hdenG_m.1
    have hmul_c := mul_le_mul_of_nonneg_left hsim_res hcOut_nn
    have hmul_g := mul_le_mul_of_nonneg_left hlam_cOut hgTrue_pos.le
    have hlin : (gTrueLoS.toReal + cOutHiS.toReal * hTrueLoS.toReal) * lam ≤
        cOutHiS.toReal * gb.resHiS.toReal := by
      linarith only [hmul_c, hmul_g,
        show cOutHiS.toReal * (gTrueLoS.toReal * dY + hTrueLoS.toReal * lam) =
          gTrueLoS.toReal * (cOutHiS.toReal * dY) +
            cOutHiS.toReal * hTrueLoS.toReal * lam by ring,
        show (gTrueLoS.toReal + cOutHiS.toReal * hTrueLoS.toReal) * lam =
          gTrueLoS.toReal * lam + cOutHiS.toReal * hTrueLoS.toReal * lam by ring]
    have hdiv1 : lam ≤ (cOutHiS.toReal * gb.resHiS.toReal) /
        (gTrueLoS.toReal + cOutHiS.toReal * hTrueLoS.toReal) :=
      (le_div_iff₀' (by positivity)).mpr hlin
    exact hdiv1.trans ((DInterval.mem_divPos hdenG_pg
      (DInterval.mem_mul (ptDI_memG cOutHiS) (ptDI_memG gb.resHiS)) hdenG_m).2)
  have hth_new : totalCondVariance P ≤ thNewS.toReal := by
    dsimp [thNewS, thCandHiS]; rw [SInt.toReal_min]
    refine le_min hth_le ?_
    have hdenT_m := DInterval.mem_add (DInterval.mem_mulNat 5 (ptDI_memG sNegS))
      (ptDI_memG lamGeomHiS)
    push_cast at hdenT_m
    have h1mθ_nn : 0 ≤ 1 - totalCondVariance P :=
      sub_nonneg.mpr hP.totalCondVariance_lt_one.le
    have h1mθ_pos : 0 < 1 - totalCondVariance P :=
      sub_pos.mpr hP.totalCondVariance_lt_one
    have hid_lam : (1 - totalCondVariance P) * lam =
        5 * ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) * totalCondVariance P := by
      dsimp [lam]; rw [hP.signNoiseBudget_eq_pq_mul_condVariance_div]
      field_simp [h1mθ_pos.ne']
    have hstep1 : 5 * sNegS.toReal * totalCondVariance P ≤
        (1 - totalCondVariance P) * lamGeomHiS.toReal := by
      have h1 : 5 * sNegS.toReal * totalCondVariance P ≤
          5 * ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) * totalCondVariance P :=
        mul_le_mul_of_nonneg_right (by linarith only [hsNeg_le]) (totalCondVariance_nonneg P)
      have h2 : (1 - totalCondVariance P) * lam ≤ (1 - totalCondVariance P) * lamGeomHiS.toReal :=
        mul_le_mul_of_nonneg_left hlam_geom h1mθ_nn
      linarith only [h1, hid_lam, h2]
    have hdiv_th : totalCondVariance P ≤
        lamGeomHiS.toReal / (5 * sNegS.toReal + lamGeomHiS.toReal) := by
      rw [le_div_iff₀ (by linarith [hsNeg_pos, hlam_nn.trans hlam_geom])]
      linarith only [hstep1]
    exact hdiv_th.trans
      (DInterval.mem_divPos hdenT_pg (ptDI_memG lamGeomHiS) hdenT_m).2
  have hth_lt1 : thNewS.toReal < 1 := by
    dsimp [thNewS]; rw [SInt.toReal_min]; exact lt_of_le_of_lt (min_le_left _ _) hΘ_lt1
  exact ⟨hANew_pos, hANew_le, hBNew_pos, hBNew_le, hth_new, hth_lt1,
    hgTrue_pos, hhTrue_pos, hresHi_nn, hsim_D, hsim_res, hlam_geom⟩

/-- Soundness of one `DInterval` algebraic resource contraction step (`algResourceStepDI`). -/
theorem algResourceStepDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P)
    {pL pU rNeg rPos dOut : ℝ}
    {pLI pUI oneSubPLI oneSubPUI rNegI rPosI : DInterval}
    {sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS : SInt}
    (hpL_pos : 0 < pL) (hpU_lt1 : pU < 1)
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL pU)
    (hpLI : pLI.mem pL) (hpUI : pUI.mem pU)
    (h1pLI : oneSubPLI.mem (1 - pL)) (h1pUI : oneSubPUI.mem (1 - pU))
    (hrNegI : rNegI.mem rNeg) (hrPosI : rPosI.mem rPos)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg) rPos)
    (hsNeg_le : sNegS.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hsPos_ge : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ sPosS.toReal)
    (_hdist_nn : 0 ≤ distLoS.toReal)
    (hdist_sq : distLoS.toReal ^ 2 ≤ sqIntervalDist pstar pL pU)
    (hgap_fl : gapFloorLoS.toReal ≤ -gc.left + gc.right)
    (hdOut_le : supportGapDefect P ≤ dOut)
    (hdCap_ge : dOut ≤ dCapHiS.toReal)
    (hwMax : max (P (Ioi (0 : ℝ)) : ℝ) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ wMaxHiS.toReal)
    (hA_le : ACurS.toReal ≤ -gc.left) (hB_le : BCurS.toReal ≤ gc.right)
    (hth_le : totalCondVariance P ≤ thCurS.toReal)
    {res : AlgResourceResult}
    (hstep : algResourceStepDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
      sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS = some res) :
    AlgResourceResultHold P gc res := by
  unfold algResourceStepDI at hstep
  set oneI := DInterval.ofNat 1
  set oneMinThI := DInterval.sub oneI (ptDI002 thCurS)
  dsimp -zetaDelta only at hstep
  obtain ⟨hguards, hstep⟩ := guard_none_eq_someG hstep
  simp only [Bool.and_eq_true] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨h1mth_pg, hA_pos_b⟩, hB_pos_b⟩, hsNeg_pos_b⟩, hsPos_pos_b⟩, h1pL_pg⟩, hpU_pg⟩
  have h1mth_mem : oneMinThI.mem (1 - thCurS.toReal) :=
    DInterval.mem_sub mem_one_natG (ptDI_memG thCurS)
  have h1mΘ_pos : 0 < 1 - thCurS.toReal :=
    lt_of_lt_of_le ((DInterval.posGuard_iff _).mp h1mth_pg) h1mth_mem.1
  have hΘ_lt1 : thCurS.toReal < 1 := by linarith only [h1mΘ_pos]
  have hA_pos := sint_blt_zeroG hA_pos_b
  have hB_pos := sint_blt_zeroG hB_pos_b
  have hsNeg_pos := sint_blt_zeroG hsNeg_pos_b
  have hsPos_pos := sint_blt_zeroG hsPos_pos_b
  have hgL : gc.left < 0 := by linarith only [hA_pos, hA_le]
  have hgR : 0 < gc.right := lt_of_lt_of_le hB_pos hB_le
  cases hsq : algResourceSqrtsDI oneMinThI pLI pUI oneSubPLI oneSubPUI sNegS sPosS with
  | none => rw [hsq] at hstep; cases hstep
  | some sq =>
    rw [hsq] at hstep; dsimp -zetaDelta only at hstep
    obtain ⟨hmlTh_pos, hsqSP_pos, hsq1Th_nn, hmlTh_m, habarNeg_m, habarPos_m,
      hsq1Th_m, hsqSP_m, hhScale_m⟩ :=
      algResourceSqrtsDI_sound h1mth_pg h1pL_pg hpU_pg h1mth_mem hpLI hpUI h1pLI h1pUI hsq
    cases hgb : algResourceGeomBinDI oneMinThI sq distLoS gapFloorLoS dCapHiS ACurS BCurS with
    | none => rw [hgb] at hstep; cases hstep
    | some gb =>
      rw [hgb] at hstep; dsimp -zetaDelta only at hstep
      obtain ⟨hANew_pos, hANew_le, hBNew_pos, hBNew_le, hresHi_nn, hresHi_ge, hres_D, hres_d⟩ :=
        algResourceGeomBinDI_sound hP gc hgL hgR hpL_pos hpU_lt1 hp_mem h1mth_mem h1mΘ_pos hΘ_lt1
          hsNeg_pos hsPos_pos hsNeg_le hsPos_ge hdist_sq hgap_fl (hdOut_le.trans hdCap_ge)
          hA_pos hB_pos hA_le hB_le hth_le hmlTh_pos hsqSP_pos hsq1Th_nn
          hmlTh_m habarNeg_m habarPos_m hsq1Th_m hsqSP_m hgb
      by_cases hexcl_b : SInt.blt gb.resHiS SInt.zero = true
      · simp (config := { zetaDelta := false }) only [hexcl_b, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        exact absurd (sint_blt_negG hexcl_b) (not_lt.mpr hresHi_nn)
      · simp (config := { zetaDelta := false }) only [hexcl_b, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hoc : algResourceOutContractDI oneMinThI pLI oneSubPUI rNegI rPosI
            sq.hScaleHiI.hi sNegS sPosS wMaxHiS thCurS gb with
        | none => rw [hoc] at hstep; cases hstep
        | some st =>
          rw [hoc] at hstep; dsimp -zetaDelta only at hstep
          injection hstep with hres_eq; subst hres_eq
          exact algResourceOutContractDI_sound hP gc hgL hgR hpL_pos hpU_lt1 hp_mem
            h1mth_mem h1mΘ_pos hΘ_lt1 hpLI h1pUI hrNegI hrPosI hsupp
            hsNeg_pos hsPos_pos hsNeg_le hsPos_ge hwMax hth_le hhScale_m.2
            hANew_pos hANew_le hBNew_pos hBNew_le hresHi_nn hresHi_ge hres_D hres_d hoc

/-- Structural induction over `steps` for `algResourceLoopDI`. -/
theorem algResourceLoopDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P)
    {pL pU rNeg rPos dOut : ℝ}
    {pLI pUI oneSubPLI oneSubPUI rNegI rPosI : DInterval}
    {sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS : SInt}
    (hpL_pos : 0 < pL) (hpU_lt1 : pU < 1)
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL pU)
    (hpLI : pLI.mem pL) (hpUI : pUI.mem pU)
    (h1pLI : oneSubPLI.mem (1 - pL)) (h1pUI : oneSubPUI.mem (1 - pU))
    (hrNegI : rNegI.mem rNeg) (hrPosI : rPosI.mem rPos)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg) rPos)
    (hsNeg_le : sNegS.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hsPos_ge : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ sPosS.toReal)
    (_hdist_nn : 0 ≤ distLoS.toReal)
    (hdist_sq : distLoS.toReal ^ 2 ≤ sqIntervalDist pstar pL pU)
    (hgap_fl : gapFloorLoS.toReal ≤ -gc.left + gc.right)
    (hdOut_le : supportGapDefect P ≤ dOut)
    (hdCap_ge : dOut ≤ dCapHiS.toReal)
    (hwMax : max (P (Ioi (0 : ℝ)) : ℝ) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ wMaxHiS.toReal) :
    ∀ (steps : Nat) {ACurS BCurS thCurS : SInt} {res : AlgResourceResult},
      ACurS.toReal ≤ -gc.left →
      BCurS.toReal ≤ gc.right →
      totalCondVariance P ≤ thCurS.toReal →
      algResourceLoopDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
        sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS steps = some res →
      AlgResourceResultHold P gc res
  | 0, _, _, _, _, _, _, _, h => by simp [algResourceLoopDI] at h
  | 1, _, _, _, _, hA, hB, hth, h =>
      algResourceStepDI_sound hP gc hpL_pos hpU_lt1 hp_mem hpLI hpUI h1pLI h1pUI
        hrNegI hrPosI hsupp hsNeg_le hsPos_ge _hdist_nn hdist_sq hgap_fl
        hdOut_le hdCap_ge hwMax hA hB hth h
  | steps' + 2, ACurS, BCurS, thCurS, _, hA, hB, hth, h => by
      unfold algResourceLoopDI at h
      cases hst1 : algResourceStepDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
          sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS with
      | none => rw [hst1] at h; cases h
      | some r1 =>
        rw [hst1] at h
        have hs1 := algResourceStepDI_sound hP gc hpL_pos hpU_lt1 hp_mem hpLI hpUI h1pLI h1pUI
          hrNegI hrPosI hsupp hsNeg_le hsPos_ge _hdist_nn hdist_sq hgap_fl
          hdOut_le hdCap_ge hwMax hA hB hth hst1
        cases r1 with
        | excluded => exact False.elim hs1
        | ok st1 =>
          unfold AlgResourceResultHold at hs1
          exact algResourceLoopDI_sound hP gc hpL_pos hpU_lt1 hp_mem hpLI hpUI h1pLI h1pUI
            hrNegI hrPosI hsupp hsNeg_le hsPos_ge _hdist_nn hdist_sq hgap_fl
            hdOut_le hdCap_ge hwMax (steps' + 1) hs1.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 h

private theorem algDistLoDI_sound {pL pU : URat}
    (hpLI : (DInterval.ofURat pL).mem pL.toReal)
    (hpUI : (DInterval.ofURat pU).mem pU.toReal) :
    0 ≤ (algDistLoDI pL pU).toReal ∧
      (algDistLoDI pL pU).toReal ^ 2 ≤ sqIntervalDist pstar pL.toReal pU.toReal := by
  unfold algDistLoDI
  set pstarI := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) sigma10DI) 2
  have hnn : 0 ≤ (SInt.maxZero (SInt.max (DInterval.sub (DInterval.ofURat pL) pstarI).lo
      (DInterval.sub pstarI (DInterval.ofURat pU)).lo)).toReal := by
    rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  refine ⟨hnn, ?_⟩
  unfold sqIntervalDist
  have hpstar_m : pstarI.mem pstar := by
    unfold pstar
    have hm := DInterval.mem_divNat (DInterval.mem_sub mem_four_natG mem_sigma10DI) (by decide : 1 ≤ 2)
    push_cast at hm; exact hm
  have hle : (SInt.maxZero (SInt.max (DInterval.sub (DInterval.ofURat pL) pstarI).lo
      (DInterval.sub pstarI (DInterval.ofURat pU)).lo)).toReal ≤
      max 0 (max (pL.toReal - pstar) (pstar - pU.toReal)) := by
    rw [SInt.toReal_maxZero, SInt.toReal_max]
    exact max_le_max le_rfl (max_le_max (DInterval.mem_sub hpLI hpstar_m).1
      (DInterval.mem_sub hpstar_m hpUI).1)
  exact pow_le_pow_left₀ hnn hle 2

private theorem algFinishSqrtMaxZeroDI_sound {maxSqS gapFloorLoS : SInt} {X : ℝ}
    (hX_pos : 0 < X)
    (hmax_sq : maxSqS.toReal ≤ X ^ 2)
    (hfin : algFinishSqrtMaxZeroDI maxSqS = some gapFloorLoS) :
    gapFloorLoS.toReal ≤ X := by
  unfold algFinishSqrtMaxZeroDI at hfin
  cases hgf : DInterval.sqrtChecked (ptDI002 maxSqS) with
  | none => rw [hgf] at hfin; cases hfin
  | some gapFloorI =>
    rw [hgf] at hfin; injection hfin with h_eq; subst h_eq
    rw [SInt.toReal_maxZero]
    refine max_le hX_pos.le ?_
    have hgf_m := DInterval.mem_sqrtChecked hgf (ptDI_memG maxSqS)
    calc gapFloorI.lo.toReal
        ≤ Real.sqrt maxSqS.toReal := hgf_m.1
      _ ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hmax_sq
      _ = X := Real.sqrt_sq hX_pos.le

private theorem algGapFloorCoreDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {dCapHiS rlLoS muHiS guHiS gapFloorLoS : SInt} {sig10I : DInterval}
    (hrl_nn : 0 ≤ rlLoS.toReal)
    (hD_cap : supportGapDefect P ≤ dCapHiS.toReal)
    (hrl_m : rlLoS.toReal ≤ thirdAbsoluteMoment P)
    (hmu_m : halfAbsMean P ≤ muHiS.toReal)
    (hgu_m : thirdSignedMoment P ≤ guHiS.toReal)
    (hsig_mem : sig10I.mem (Real.sqrt 10))
    (hsig_gt1 : 1 < sig10I.lo.toReal)
    (hgf_opt : algGapFloorCoreDI dCapHiS rlLoS muHiS guHiS sig10I = some gapFloorLoS) :
    gapFloorLoS.toReal ≤ -gc.left + gc.right := by
  unfold algGapFloorCoreDI at hgf_opt
  set sigM1I := DInterval.sub sig10I (DInterval.ofNat 1)
  obtain ⟨hg2, hgf_opt⟩ := guard_none_eq_someG hgf_opt
  rw [Bool.and_eq_true] at hg2
  obtain ⟨hsigM1_pg, hmu_pos_b⟩ := hg2
  set sq1LoS := SInt.maxZero
    (DInterval.sub (DInterval.mulNat 2 (ptDI002 rlLoS))
      (DInterval.divPos (DInterval.mulNat 2 (ptDI002 dCapHiS)) sigM1I)).lo
  set priceLoS := algPriceLoCoreDI dCapHiS rlLoS guHiS sigM1I.lo sig10I.lo
  set sq2LoS := algSq2LoDI priceLoS muHiS
  have hAB_pos : 0 < -gc.left + gc.right := by linarith only [hgL, hgR]
  obtain ⟨hcsq1, hcsq2⟩ := centralGap_sum_sq_ge hP gc hgL hgR
  have hsigM1_m : sigM1I.mem (Real.sqrt 10 - 1) := DInterval.mem_sub hsig_mem mem_one_natG
  have hsq1_le : sq1LoS.toReal ≤ (-gc.left + gc.right) ^ 2 := by
    change (SInt.maxZero
      (DInterval.sub (DInterval.mulNat 2 (ptDI002 rlLoS))
        (DInterval.divPos (DInterval.mulNat 2 (ptDI002 dCapHiS)) sigM1I)).lo).toReal ≤
      (-gc.left + gc.right) ^ 2
    rw [SInt.toReal_maxZero]
    refine max_le (sq_nonneg _) ?_
    have h2d_m := DInterval.mem_mulNat 2 (ptDI_memG dCapHiS); push_cast at h2d_m
    have h2r_m := DInterval.mem_mulNat 2 (ptDI_memG rlLoS); push_cast at h2r_m
    have hsub := (DInterval.mem_sub h2r_m (DInterval.mem_divPos hsigM1_pg h2d_m hsigM1_m)).1
    have hd_div : 2 * supportGapDefect P / (Real.sqrt 10 - 1) ≤
        (2 * dCapHiS.toReal) / (Real.sqrt 10 - 1) :=
      div_le_div_of_nonneg_right (by linarith only [hD_cap])
        (by linarith only [hsig_gt1, hsig_mem.1])
    linarith only [hsub, hrl_m, hd_div, hcsq1]
  have hsq2_le : sq2LoS.toReal ≤ (-gc.left + gc.right) ^ 2 := by
    change (algSq2LoDI priceLoS muHiS).toReal ≤ (-gc.left + gc.right) ^ 2
    unfold algSq2LoDI
    by_cases hpr_b : SInt.blt SInt.zero priceLoS = true
    · simp (config := { zetaDelta := false }) only [hpr_b, ↓reduceIte]
      have hpr_le : priceLoS.toReal ≤
          max ((Real.sqrt 10 - 1) * thirdAbsoluteMoment P)
            (Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P) - supportGapDefect P := by
        change (algPriceLoCoreDI dCapHiS rlLoS guHiS sigM1I.lo sig10I.lo).toReal ≤ _
        unfold algPriceLoCoreDI
        have hm_p := (DInterval.mem_sub
          (ptDI_memG (SInt.max (DInterval.mul (ptDI002 sigM1I.lo) (ptDI002 rlLoS)).lo
            (DInterval.sub (DInterval.mul (ptDI002 sig10I.lo) (ptDI002 rlLoS)) (ptDI002 guHiS)).lo))
          (ptDI_memG dCapHiS)).1
        have hmax_le : (SInt.max (DInterval.mul (ptDI002 sigM1I.lo) (ptDI002 rlLoS)).lo
            (DInterval.sub (DInterval.mul (ptDI002 sig10I.lo) (ptDI002 rlLoS)) (ptDI002 guHiS)).lo).toReal ≤
            max ((Real.sqrt 10 - 1) * thirdAbsoluteMoment P)
              (Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P) := by
          rw [SInt.toReal_max]
          refine max_le_max ?_ ?_
          · exact (DInterval.mem_mul (ptDI_memG sigM1I.lo) (ptDI_memG rlLoS)).1.trans
              (mul_le_mul hsigM1_m.1 hrl_m hrl_nn (by linarith only [hsig_gt1, hsig_mem.1]))
          · have hm_s := (DInterval.mem_sub (DInterval.mem_mul (ptDI_memG sig10I.lo) (ptDI_memG rlLoS))
              (ptDI_memG guHiS)).1
            have h1 := mul_le_mul hsig_mem.1 hrl_m hrl_nn (Real.sqrt_nonneg 10)
            linarith only [hm_s, h1, hgu_m]
        linarith only [hm_p, hmax_le, hD_cap]
      have h3mu_pg := posGuard_mulNat_pt (by decide : 1 ≤ 3) (sint_blt_zeroG hmu_pos_b)
      have h3mu_m := DInterval.mem_mulNat 3 (ptDI_memG muHiS); push_cast at h3mu_m
      have h2pr_m := DInterval.mem_mulNat 2 (ptDI_memG priceLoS); push_cast at h2pr_m
      have hdiv_m := (DInterval.mem_divPos h3mu_pg h2pr_m h3mu_m).1
      have hquot : (2 * priceLoS.toReal) / (3 * muHiS.toReal) ≤ (-gc.left + gc.right) ^ 2 := by
        rw [div_le_iff₀ (by linarith only [sint_blt_zeroG hmu_pos_b])]
        have hm_ab : (3 / 2 : ℝ) * halfAbsMean P * (-gc.left + gc.right) ^ 2 ≤
            (3 / 2 : ℝ) * muHiS.toReal * (-gc.left + gc.right) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hmu_m]) (sq_nonneg _)
        linarith only [hpr_le, hcsq2, hm_ab]
      exact hdiv_m.trans hquot
    · simp (config := { zetaDelta := false }) only [hpr_b, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      exact sq_nonneg _
  have hmax_sq : (SInt.max sq1LoS sq2LoS).toReal ≤ (-gc.left + gc.right) ^ 2 := by
    rw [SInt.toReal_max]; exact max_le hsq1_le hsq2_le
  exact algFinishSqrtMaxZeroDI_sound hAB_pos hmax_sq hgf_opt

private theorem algGapFloorDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {dOut : URat} {ex : GenInitExports} {gapFloorLoS : SInt}
    (hdOut_v : dOut.valid = true)
    (hdOut : supportGapDefect P ≤ dOut.toReal)
    (hexp : GenInitExportsHold ex P)
    (hgf_opt : algGapFloorDI dOut ex = some gapFloorLoS) :
    gapFloorLoS.toReal ≤ -gc.left + gc.right := by
  have hexp_v := hexp.valid
  unfold GenInitExports.valid at hexp_v; simp only [Bool.and_eq_true] at hexp_v
  rcases hexp_v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_ev, _⟩, _⟩, _⟩, _⟩, hmu_ev⟩, _⟩, hgu_ev⟩, _⟩, _⟩
  exact algGapFloorCoreDI_sound hP gc hgL hgR
    (nonnegDI_ofURat ex.rlOut).lo_nonneg
    (hdOut.trans (DInterval.mem_ofURat hdOut_v).2)
    ((DInterval.mem_ofURat (URat.valid_of_pos hrl_ev)).1.trans hexp.rho_lo)
    (hexp.mean_hi.trans (DInterval.mem_ofURat (URat.valid_of_pos hmu_ev)).2)
    (hexp.gamma_hi.trans (DInterval.mem_ofSRat hgu_ev).2)
    mem_sigma10DI sigma10DI_lo_gt_one hgf_opt

/-- Soundness of `runAlgebraicResourceDI`. -/
theorem runAlgebraicResourceDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {pL pU rhoHi rNeg rPos dOut A_in B_in : URat} {ex : GenInitExports} {steps : Nat}
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg.toReal) rPos.toReal)
    (hdOut : supportGapDefect P ≤ dOut.toReal)
    (hAin : A_in.toReal ≤ -gc.left) (hBin : B_in.toReal ≤ gc.right)
    (hexp : GenInitExportsHold ex P)
    {res : AlgResourceResult}
    (hrun : runAlgebraicResourceDI pL pU rhoHi rNeg rPos dOut A_in B_in ex steps = some res) :
    AlgResourceResultHold P gc res := by
  unfold runAlgebraicResourceDI at hrun
  obtain ⟨hhdr, hrun⟩ := guard_none_eq_someG hrun
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpL_pos, hpU_v⟩, _⟩, hpU_99⟩, _⟩, hrNeg_pos⟩, hrPos_pos⟩,
    hdOut_v⟩, hAin_pos⟩, hBin_pos⟩, hexp_v⟩, _⟩
  have hpL_v := URat.valid_of_pos hpL_pos
  have hpL_gt0 := URat.toReal_pos_of_pos hpL_pos
  have hpU_le99 : pU.toReal ≤ 99 / 100 := by
    have h := URat.toReal_le_of_leVal hpU_v (by decide) hpU_99
    unfold URat.toReal at h; norm_num at h; exact h
  have hpU_lt1 : pU.toReal < 1 := by linarith only [hpU_le99]
  obtain ⟨hsNeg_le, hsPos_ge⟩ := bernoulli_var_bounds_sound hpL_v hpU_v hpU_lt1.le hp_mem
  have hpLI := DInterval.mem_ofURat hpL_v
  have hpUI := DInterval.mem_ofURat hpU_v
  have h1pLI := DInterval.mem_sub mem_one_natG hpLI
  have h1pUI := DInterval.mem_sub mem_one_natG hpUI
  have hrNegI := DInterval.mem_ofURat (URat.valid_of_pos hrNeg_pos)
  have hrPosI := DInterval.mem_ofURat (URat.valid_of_pos hrPos_pos)
  obtain ⟨hdist_nn, hdist_sq⟩ := algDistLoDI_sound hpLI hpUI
  have hexp_v' := hexp_v
  unfold GenInitExports.valid at hexp_v'; simp only [Bool.and_eq_true] at hexp_v'
  rcases hexp_v' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hth_ev⟩, _⟩
  cases hgf_opt : algGapFloorDI dOut ex with
  | none => rw [hgf_opt] at hrun; cases hrun
  | some gapFloorLoS =>
    rw [hgf_opt] at hrun
    obtain ⟨_hth_lt1_b, hrun⟩ := guard_none_eq_someG hrun
    have hgap_fl := algGapFloorDI_sound hP gc hgL hgR hdOut_v hdOut hexp hgf_opt
    have hp_lo := hp_mem.1; have hp_hi := hp_mem.2
    have hwMax : max (P (Ioi (0 : ℝ)) : ℝ) (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤
        (SInt.max (DInterval.ofURat pU).hi (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat pL)).hi).toReal := by
      rw [SInt.toReal_max]
      exact max_le_max (hp_hi.trans hpUI.2) ((by linarith only [hp_lo] : 1 - (P (Ioi 0) : ℝ) ≤ 1 - pL.toReal).trans h1pLI.2)
    exact algResourceLoopDI_sound hP gc hpL_gt0 hpU_lt1 hp_mem hpLI hpUI h1pLI h1pUI
      hrNegI hrPosI hsupp hsNeg_le hsPos_ge hdist_nn hdist_sq hgap_fl
      hdOut (DInterval.mem_ofURat hdOut_v).2 hwMax steps
      ((DInterval.mem_ofURat (URat.valid_of_pos hAin_pos)).1.trans hAin)
      ((DInterval.mem_ofURat (URat.valid_of_pos hBin_pos)).1.trans hBin)
      (hexp.condVar_hi.trans (DInterval.mem_ofURat hth_ev).2) hrun

/-- Soundness of `checkAlgebraicResourceExclude`. -/
theorem checkAlgebraicResourceExclude_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {pL pU rhoHi rNeg rPos dOut A_in B_in : URat} {exp : GenInitExports} {steps : Nat}
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg.toReal) rPos.toReal)
    (hdOut : supportGapDefect P ≤ dOut.toReal)
    (hAin : A_in.toReal ≤ -gc.left) (hBin : B_in.toReal ≤ gc.right)
    (hexp : GenInitExportsHold exp P)
    (hchk : checkAlgebraicResourceExclude pL pU rhoHi rNeg rPos dOut A_in B_in exp steps = true) :
    False := by
  unfold checkAlgebraicResourceExclude at hchk
  cases hrun : runAlgebraicResourceDI pL pU rhoHi rNeg rPos dOut A_in B_in exp steps with
  | none => rw [hrun] at hchk; cases hchk
  | some res =>
    rw [hrun] at hchk
    cases res with
    | excluded => exact runAlgebraicResourceDI_sound hP gc hgL hgR hp_mem hsupp hdOut hAin hBin hexp hrun
    | ok _ => cases hchk

/-- Soundness of `checkAlgebraicResourceToCount`: constructs `General5CountHyp countSpec P H`
plus `canonicalNegInward P ≤ countSpec.rootBox.a0U.toReal`. -/
theorem checkAlgebraicResourceToCount_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (gc : BoundedSupportGap P) (hgL : gc.left < 0) (hgR : 0 < gc.right)
    {pL pU rhoHi rNeg rPos dOut hOut A_in B_in : URat} {exp : GenInitExports}
    {steps : Nat} {countSpec : General5CountSpec}
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hrho_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNeg.toReal) rPos.toReal)
    (hdOut : supportGapDefect P ≤ dOut.toReal)
    (hhOut : |H| ≤ hOut.toReal)
    (hAin : A_in.toReal ≤ -gc.left) (hBin : B_in.toReal ≤ gc.right)
    (hexp : GenInitExportsHold exp P)
    (hchk : checkAlgebraicResourceToCount pL pU rhoHi rNeg rPos dOut hOut
      A_in B_in exp steps countSpec = true) :
    countSpec.valid = true ∧
      countSpec.rootBox.pL = pL ∧ countSpec.rootBox.pU = pU ∧
      canonicalNegInward P ≤ countSpec.rootBox.a0U.toReal ∧
      General5CountHyp countSpec P H := by
  unfold checkAlgebraicResourceToCount at hchk
  obtain ⟨hhdr, hchk⟩ := guard_false_eq_trueG hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs_v, hhOut_v⟩, hpL_eq⟩, hpU_eq⟩, hrhoLo_b⟩, hrhoHi_b⟩,
    hrNeg_b⟩, hrPos_b⟩, hmLo_b⟩, hmHi_b⟩, hgam_b⟩, hhMax_b⟩, hdCap_b⟩
  cases hrun : runAlgebraicResourceDI pL pU rhoHi rNeg rPos dOut A_in B_in exp steps with
  | none => rw [hrun] at hchk; cases hchk
  | some res =>
    rw [hrun] at hchk
    have hsnd := runAlgebraicResourceDI_sound hP gc hgL hgR hp_mem hsupp hdOut hAin hBin hexp hrun
    cases res with
    | excluded => exact False.elim hsnd
    | ok st =>
      unfold AlgResourceResultHold at hsnd
      dsimp only at hchk hsnd
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hgapA_b, hgapB_b⟩, hlam_b⟩, hbCh_b⟩, hgCh_b⟩, hhCh_b⟩, ha0U_b⟩, hlamU_b⟩
      obtain ⟨_, hAS_le, _, hBS_le, _, _, hgTrue_pos, hhTrue_pos, hres_nn,
        hsim_D, hsim_res, hlam_geom⟩ := hsnd
      -- Unpack `countSpec.valid` and `exp.valid` for `URat`/`SRat` validities:
      have hcs_v' := hcs_v
      unfold General5CountSpec.valid at hcs_v'; simp only [Bool.and_eq_true] at hcs_v'
      rcases hcs_v' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hlamU_pos⟩, ha0U_pos⟩, hrhoLo_pos⟩, _⟩,
        hrhoHi_pos⟩, _⟩, hrNeg_cs_pos⟩, hrPos_cs_pos⟩, hmLo_pos⟩, hmHi_pos⟩, hgam_cs_v⟩,
        hgapA_pos⟩, hgapB_pos⟩, hhMax_v⟩, hdCap_v⟩, hlamT_v⟩, hbCh_v⟩, hgCh_p⟩, hhCh_v⟩
      have hgCh_v := URat.valid_of_pos hgCh_p
      have hexp_v := hexp.valid
      unfold GenInitExports.valid at hexp_v; simp only [Bool.and_eq_true] at hexp_v
      rcases hexp_v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_ev, _⟩, _⟩, _⟩, hml_ev⟩, hmu_ev⟩, _⟩, hgu_ev⟩, _⟩, _⟩
      -- Note `runAlgebraicResourceDI` checked `rhoHi.pos`, `rNeg.pos`, `rPos.pos`, `dOut.valid`:
      have hrun_hdr : rhoHi.valid = true ∧ rNeg.valid = true ∧ rPos.valid = true ∧ dOut.valid = true := by
        unfold runAlgebraicResourceDI at hrun
        obtain ⟨hh, _⟩ := guard_none_eq_someG hrun
        simp only [Bool.and_eq_true] at hh
        rcases hh with ⟨⟨⟨⟨⟨⟨⟨⟨_, hrHi_p⟩, hrN_p⟩, hrP_p⟩, hdO_v⟩, _⟩, _⟩, _⟩, _⟩
        exact ⟨URat.valid_of_pos hrHi_p, URat.valid_of_pos hrN_p, URat.valid_of_pos hrP_p, hdO_v⟩
      have hgapA_le : countSpec.gapA.toReal ≤ -gc.left :=
        (DInterval.mem_ofURat (URat.valid_of_pos hgapA_pos)).2.trans
          (((SInt.ble_iff_toReal_le _ _).mp hgapA_b).trans hAS_le)
      have hgapB_le : countSpec.gapB.toReal ≤ gc.right :=
        (DInterval.mem_ofURat (URat.valid_of_pos hgapB_pos)).2.trans
          (((SInt.ble_iff_toReal_le _ _).mp hgapB_b).trans hBS_le)
      have hsupp_gap : ∀ y ∈ (P : Measure ℝ).support,
          y ∉ Ioo (-countSpec.gapA.toReal) countSpec.gapB.toReal := by
        intro y hy hmem_y
        exact gc.not_mem_support ⟨by linarith only [hgapA_le, hmem_y.1],
          lt_of_lt_of_le hmem_y.2 hgapB_le⟩ hy
      have hzero_not_supp : (0 : ℝ) ∉ (P : Measure ℝ).support := fun hz =>
        gc.not_mem_support ⟨hgL, hgR⟩ hz
      obtain ⟨gc_u, _, huniq⟩ := hP.existsUnique_boundedSupportGap_at_zero hzero_not_supp
      have hgc_eq : ∀ g' : BoundedSupportGap P, g'.left < 0 → 0 < g'.right → g' = gc := by
        intro g' h1 h2
        exact (huniq g' ⟨h1, h2⟩).trans (huniq gc ⟨hgL, hgR⟩).symm
      have hcanon_eq : canonicalNegInward P = negNormInward P (-gc.left) := by
        unfold canonicalNegInward
        split
        · next hex' =>
          exact congrArg (fun g' => negNormInward P (-g'.left))
            (hgc_eq _ (Classical.choose_spec hex').1 (Classical.choose_spec hex').2)
        · next hne => exact False.elim (hne ⟨gc, hgL, hgR⟩)
      obtain ⟨_, _, ha0_nn, ha1_nn, _⟩ := hP.supportGapDefect_ge_joint_and_simultaneous gc hgL hgR
      have hdY_nn : 0 ≤ negNormInward P (-gc.left) + posNormInward P gc.right := add_nonneg ha0_nn ha1_nn
      have hlam_nn : 0 ≤ 5 * Mixture.signNoiseBudget P :=
        mul_nonneg (by norm_num) (Mixture.signNoiseBudget_nonneg P)
      have ha0U_v := URat.valid_of_pos ha0U_pos
      have hlamU_v := URat.valid_of_pos hlamU_pos
      have ha0U_gt0 := URat.toReal_pos_of_pos ha0U_pos
      have hlamU_gt0 := URat.toReal_pos_of_pos hlamU_pos
      have hres_le_ga0 : st.resHiS.toReal ≤ st.gTrueLoS.toReal * countSpec.rootBox.a0U.toReal :=
        ((SInt.ble_iff_toReal_le _ _).mp ha0U_b).trans
          (DInterval.mem_mul (ptDI_memG st.gTrueLoS) (DInterval.mem_ofURat ha0U_v)).1
      have hres_le_hlam : st.resHiS.toReal ≤ st.hTrueLoS.toReal * countSpec.rootBox.lamU.toReal :=
        ((SInt.ble_iff_toReal_le _ _).mp hlamU_b).trans
          (DInterval.mem_mul (ptDI_memG st.hTrueLoS) (DInterval.mem_ofURat hlamU_v)).1
      have hcanon_le : canonicalNegInward P ≤ countSpec.rootBox.a0U.toReal := by
        rw [hcanon_eq]
        have h1 : st.gTrueLoS.toReal * negNormInward P (-gc.left) ≤
            st.gTrueLoS.toReal * countSpec.rootBox.a0U.toReal := by
          have ht1 : st.gTrueLoS.toReal * negNormInward P (-gc.left) ≤
              st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right) :=
            mul_le_mul_of_nonneg_left (by linarith only [ha1_nn]) hgTrue_pos.le
          have ht2 : 0 ≤ st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P) :=
            mul_nonneg hhTrue_pos.le hlam_nn
          linarith only [ht1, ht2, hsim_res, hres_le_ga0]
        exact le_of_mul_le_mul_left h1 hgTrue_pos
      refine ⟨hcs_v, hpL_eq, hpU_eq, hcanon_le, {
        std := hP
        supp_gap := hsupp_gap
        mean_lo := (URat.toReal_le_of_leVal (URat.valid_of_pos hmLo_pos)
          (URat.valid_of_pos hml_ev) hmLo_b).trans hexp.mean_lo
        mean_hi := hexp.mean_hi.trans
          (URat.toReal_le_of_leVal (URat.valid_of_pos hmu_ev) (URat.valid_of_pos hmHi_pos) hmHi_b)
        abs_H_le := hhOut.trans (URat.toReal_le_of_leVal hhOut_v hhMax_v hhMax_b)
        defect_le := hdOut.trans (URat.toReal_le_of_leVal hrun_hdr.2.2.2 hdCap_v hdCap_b)
        supp_mem := by
          have hrN_le := URat.toReal_le_of_leVal hrun_hdr.2.1 (URat.valid_of_pos hrNeg_cs_pos) hrNeg_b
          have hrP_le := URat.toReal_le_of_leVal hrun_hdr.2.2.1 (URat.valid_of_pos hrPos_cs_pos) hrPos_b
          filter_upwards [hsupp] with x hx
          exact ⟨by linarith only [hx.1, hrN_le], hx.2.trans hrP_le⟩
        gamma_hi := hexp.gamma_hi.trans (SRat.toReal_le_of_leVal hgu_ev hgam_cs_v hgam_b)
        rho_lo := (URat.toReal_le_of_leVal (URat.valid_of_pos hrhoLo_pos)
          (URat.valid_of_pos hrl_ev) hrhoLo_b).trans hexp.rho_lo
        rho_hi := hrho_hi.trans
          (URat.toReal_le_of_leVal hrun_hdr.1 (URat.valid_of_pos hrhoHi_pos) hrhoHi_b)
        lam_max := hlam_geom.trans
          (((SInt.ble_iff_toReal_le _ _).mp hlam_b).trans (DInterval.mem_ofURat hlamT_v).1)
        inward_budget := by
          intro g' hg'L hg'R
          rw [hgc_eq g' hg'L hg'R]
          have hb_le := (DInterval.mem_ofURat hbCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hbCh_b)
          have hg_le := (DInterval.mem_ofURat hgCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hgCh_b)
          have hh_le := (DInterval.mem_ofURat hhCh_v).2.trans ((SInt.ble_iff_toReal_le _ _).mp hhCh_b)
          have hm1 := mul_le_mul_of_nonneg_right hg_le hdY_nn
          have hm2 := mul_le_mul_of_nonneg_right hh_le hlam_nn
          linarith only [hb_le, hm1, hm2, hsim_D]
        inward_affine := by
          intro g' hg'L hg'R
          rw [hgc_eq g' hg'L hg'R]
          rcases eq_or_lt_of_le hres_nn with hR0 | hR_pos
          · have hdY0 : negNormInward P (-gc.left) + posNormInward P gc.right = 0 := by
              nlinarith only [hsim_res, hR0, hgTrue_pos, hhTrue_pos, hdY_nn, hlam_nn]
            have hlam0 : 5 * Mixture.signNoiseBudget P = 0 := by
              nlinarith only [hsim_res, hR0, hgTrue_pos, hhTrue_pos, hdY_nn, hlam_nn]
            rw [hdY0, hlam0, zero_div, sub_zero, mul_one]
            exact ha0U_gt0.le
          · have hq1 : (negNormInward P (-gc.left) + posNormInward P gc.right) /
                countSpec.rootBox.a0U.toReal ≤
                (st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right)) /
                  st.resHiS.toReal := by
              rw [div_le_div_iff₀ ha0U_gt0 hR_pos]
              have hm := mul_le_mul_of_nonneg_left hres_le_ga0 hdY_nn
              linarith only [hm, show (negNormInward P (-gc.left) + posNormInward P gc.right) *
                (st.gTrueLoS.toReal * countSpec.rootBox.a0U.toReal) =
                st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right) *
                  countSpec.rootBox.a0U.toReal by ring]
            have hq2 : (5 * Mixture.signNoiseBudget P) / countSpec.rootBox.lamU.toReal ≤
                (st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P)) / st.resHiS.toReal := by
              rw [div_le_div_iff₀ hlamU_gt0 hR_pos]
              have hm := mul_le_mul_of_nonneg_left hres_le_hlam hlam_nn
              linarith only [hm, show (5 * Mixture.signNoiseBudget P) *
                (st.hTrueLoS.toReal * countSpec.rootBox.lamU.toReal) =
                st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P) *
                  countSpec.rootBox.lamU.toReal by ring]
            have hsum_le1 : (negNormInward P (-gc.left) + posNormInward P gc.right) /
                countSpec.rootBox.a0U.toReal +
                (5 * Mixture.signNoiseBudget P) / countSpec.rootBox.lamU.toReal ≤ 1 := by
              calc _ ≤ (st.gTrueLoS.toReal * (negNormInward P (-gc.left) + posNormInward P gc.right) +
                        st.hTrueLoS.toReal * (5 * Mixture.signNoiseBudget P)) / st.resHiS.toReal :=
                        (add_le_add hq1 hq2).trans_eq (add_div _ _ _).symm
                _ ≤ st.resHiS.toReal / st.resHiS.toReal :=
                      div_le_div_of_nonneg_right hsim_res hR_pos.le
                _ = 1 := div_self hR_pos.ne'
            have hmul_a0 := mul_le_mul_of_nonneg_left hsum_le1 ha0U_gt0.le
            have hcancel : countSpec.rootBox.a0U.toReal *
                ((negNormInward P (-gc.left) + posNormInward P gc.right) /
                  countSpec.rootBox.a0U.toReal +
                  (5 * Mixture.signNoiseBudget P) / countSpec.rootBox.lamU.toReal) =
                (negNormInward P (-gc.left) + posNormInward P gc.right) +
                  countSpec.rootBox.a0U.toReal *
                    ((5 * Mixture.signNoiseBudget P) / countSpec.rootBox.lamU.toReal) := by
              rw [mul_add, mul_div_cancel₀ _ ha0U_gt0.ne']
            linarith only [hmul_a0, hcancel]
      }⟩

/-- Soundness of `checkGeneral5RootEntry`: constructs nearest count `k ≤ 5`, variance share
`α ∈ [0, 1]`, and phase `u ∈ [-1/2, 1/2]` satisfying `spec.rootBox.mem`. -/
theorem checkGeneral5RootEntry_sound
    {spec : General5CountSpec}
    (hchk : checkGeneral5RootEntry spec = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : General5CountHyp spec P H)
    (hp_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.rootBox.pL.toReal spec.rootBox.pU.toReal)
    (ha0_hi : canonicalNegInward P ≤ spec.rootBox.a0U.toReal) :
    ∃ k : ℕ, k ≤ 5 ∧ ∃ α u : ℝ,
      (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
        (1 - α) * Mixture.signNoiseBudget P ∧
      (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
        α * Mixture.signNoiseBudget P ∧
      5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u ∧
      spec.rootBox.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) := by
  have hP := hyp.std
  unfold checkGeneral5RootEntry at hchk
  obtain ⟨hsv, hchk⟩ := guard_false_eq_trueG hchk
  obtain ⟨hrb_eqs, hchk⟩ := guard_false_eq_trueG hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hrb_eqs
  rcases hrb_eqs with ⟨⟨⟨⟨⟨⟨hlamL_eq, hlamU_b⟩, halL_eq⟩, halU_eq⟩, huL_eq⟩, huU_eq⟩, ha0L_eq⟩
  obtain ⟨hmLo_pg, hz_bds⟩ := guard_false_eq_trueG hchk
  rw [Bool.and_eq_true] at hz_bds
  have hsv' := hsv
  unfold General5CountSpec.valid at hsv'; simp only [Bool.and_eq_true] at hsv'
  rcases hsv' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hrb_vg⟩, hlamU_pos⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, hmLo_pos⟩, _⟩, _⟩,
    hgapA_pos⟩, hgapB_pos⟩, hhMax_v⟩, _⟩, hlamT_v⟩, _⟩, _⟩, _⟩
  obtain ⟨hpL_pos, hpL_v, hpU_v, _, hpU_le99, _⟩ := box5_validGen_props hrb_vg
  have hpU_le1 : spec.rootBox.pU.toReal ≤ 1 := by linarith only [hpU_le99]
  have hp_lo := hp_mem.1
  have hp_hi := hp_mem.2
  obtain ⟨_, hsPos_ge⟩ := bernoulli_var_bounds_sound hpL_v hpU_v hpU_le1 hp_mem
  set sPosS := (bernoulliVarBoundsDI spec.rootBox.pL spec.rootBox.pU).2
  set mLoI := DInterval.ofURat spec.mLo
  set hhAbsHiI := DInterval.mul (DInterval.divPos (ptDI002 sPosS) mLoI) (DInterval.ofURat spec.hMax)
  have hmLo_m := DInterval.mem_ofURat (URat.valid_of_pos hmLo_pos)
  have hmLo_gt0 := URat.toReal_pos_of_pos hmLo_pos
  have hh_eq := (halfAbsMean_eq_pq_div_signScaleH hP).2
  have hh_pos := signScaleH_pos hP
  have hsPos_nn : 0 ≤ sPosS.toReal :=
    (mul_nonneg (NNReal.coe_nonneg _) (by linarith [hp_hi, hpU_le1])).trans hsPos_ge
  have hh_le : signScaleH P ≤ sPosS.toReal / spec.mLo.toReal := by
    rw [hh_eq]
    exact (div_le_div_of_nonneg_right hsPos_ge hP.halfAbsMean_pos.le).trans
      (div_le_div_of_nonneg_left hsPos_nn hmLo_gt0 hyp.mean_lo)
  have hhH_abs : |signScaleH P * H| ≤ hhAbsHiI.hi.toReal := by
    rw [abs_mul, abs_of_pos hh_pos]
    have h1 := mul_le_mul hh_le hyp.abs_H_le (abs_nonneg H)
      (div_nonneg hsPos_nn hmLo_gt0.le)
    have hdiv_m := DInterval.mem_divPos hmLo_pg (ptDI_memG sPosS) hmLo_m
    exact h1.trans (DInterval.mem_mul hdiv_m (DInterval.mem_ofURat hhMax_v)).2
  obtain ⟨hhH_lo, hhH_hi⟩ := abs_le.mp hhH_abs
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set z := 5 * p + signScaleH P * H
  have hpLI := DInterval.mem_ofURat hpL_v
  have hpUI := DInterval.mem_ofURat hpU_v
  have hz_gt : (-1 / 2 : ℝ) < z := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hz_bds.1
    have hm := (DInterval.mem_sub (DInterval.mem_mulNat 5 hpLI) (ptDI_memG hhAbsHiI.hi)).1
    push_cast at hm
    dsimp [z]; linarith only [mem_neg_half_sratG.2, hlt, hm, hp_lo, hhH_lo]
  have hz_lt : z < (11 / 2 : ℝ) := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hz_bds.2
    have hm := (DInterval.mem_add (DInterval.mem_mulNat 5 hpUI) (ptDI_memG hhAbsHiI.hi)).2
    push_cast at hm
    dsimp [z]; linarith only [mem_11_2_uratG.1, hlt, hm, hp_hi, hhH_hi]
  set j : ℤ := round z
  have hj := abs_sub_round z
  obtain ⟨hj_lo, hj_hi⟩ := abs_le.mp hj
  have hj_gt_m1 : (-1 : ℝ) < (j : ℝ) := by linarith
  have hj_lt_6 : (j : ℝ) < 6 := by linarith
  have hj_gt_m1' : (-1 : ℤ) < j := by exact_mod_cast hj_gt_m1
  have hj_lt_6' : j < (6 : ℤ) := by exact_mod_cast hj_lt_6
  have hc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
  have hcr : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hc
  have hex_vs : ∃ α ∈ Icc (0 : ℝ) 1,
      (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
        (1 - α) * Mixture.signNoiseBudget P ∧
      (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
        α * Mixture.signNoiseBudget P := by
    set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    set s := Mixture.signNoiseBudget P
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    have hq_eq : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by linarith
    have hs_sum : (1 - p) * s0 + p * s1 = s := by
      dsimp [s, s0, s1]; unfold Mixture.signNoiseBudget; rw [hq_eq]
    have hp_nn : 0 ≤ p := NNReal.coe_nonneg _
    have hq_nn : 0 ≤ 1 - p := by rw [← hq_eq]; exact NNReal.coe_nonneg _
    have hterm0 : 0 ≤ (1 - p) * s0 := mul_nonneg hq_nn (integral_nonneg fun x => sq_nonneg x)
    have hterm1 : 0 ≤ p * s1 := mul_nonneg hp_nn (integral_nonneg fun x => sq_nonneg x)
    rcases eq_or_lt_of_le (Mixture.signNoiseBudget_nonneg P) with hs0_eq | hs_pos
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · linarith
      · linarith
    · refine ⟨(p * s1) / s, ⟨div_nonneg hterm1 hs_pos.le, (div_le_one hs_pos).mpr (by linarith)⟩, ?_, ?_⟩
      · calc (1 - p) * s0 = s - p * s1 := by linarith [hs_sum]
          _ = (1 - (p * s1) / s) * s := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
      · exact (div_mul_cancel₀ _ hs_pos.ne').symm
  obtain ⟨α, hα_mem, hα0, hα1⟩ := hex_vs
  obtain ⟨_, _, _, _, ha0_nn, _⟩ := general5_canonical_inward_props hgapA_pos hgapB_pos hyp
  have hlam_hi : 5 * Mixture.signNoiseBudget P ≤ spec.rootBox.lamU.toReal :=
    hyp.lam_max.trans (URat.toReal_le_of_leVal hlamT_v (URat.valid_of_pos hlamU_pos) hlamU_b)
  have hlam_nn : 0 ≤ 5 * Mixture.signNoiseBudget P :=
    mul_nonneg (by norm_num) (Mixture.signNoiseBudget_nonneg P)
  refine ⟨j.toNat, by omega, α, z - (j : ℝ), hα0, hα1, by rw [hcr]; dsimp [z, p]; ring, ?_⟩
  unfold Box5.mem
  rw [hlamL_eq, halL_eq, halU_eq, huL_eq, huU_eq, ha0L_eq]
  have hz0 : (⟨0, 1⟩ : URat).toReal = 0 := by unfold URat.toReal; norm_num
  have hz1 : (⟨1, 1⟩ : URat).toReal = 1 := by unfold URat.toReal; norm_num
  have huL_r : (⟨true, 1, 2⟩ : SRat).toReal = -1 / 2 := by unfold SRat.toReal; norm_num
  have huU_r : (⟨false, 1, 2⟩ : SRat).toReal = 1 / 2 := by unfold SRat.toReal; norm_num
  rw [hz0, hz1, huL_r, huU_r]
  exact ⟨hp_mem, ⟨hlam_nn, hlam_hi⟩, hα_mem, ⟨by linarith [hj_lo], hj_hi⟩, ⟨ha0_nn, ha0_hi⟩⟩

/-- **Unified single-panel soundness (`checkGenPanelBundle_sound`):**
any panel bundle `b : GenPanelBundle` passing `checkGenPanelBundle = true` excludes attaining
`n = 5` maximizers `(P, H)` across `(P (Ioi 0) : ℝ) ∈ [b.pL, b.pU]` and `ρ ∈ [rhoMin, rhoHi]`. -/
theorem checkGenPanelBundle_sound
    {rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 scoreFloor : URat}
    {H0_ray : Nat} {negRays posRays : List (SRat × Nat)}
    {b : GenPanelBundle}
    (hb_ok : checkGenPanelBundle rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5
      negRays posRays scoreFloor b = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hc_gt : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hatt : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hc0_le : c0.toReal ≤ esseenConstant)
    (hcap_le : optimalConstant 5 ≤ cap.toReal)
    (hfloor_le : scoreFloor.toReal ≤ esseenConstant)
    (hneg_rays : checkNegRayTable 5 rhoHi H0_ray negRays = true)
    (hpos_rays : checkPosRayTable 5 rhoHi H0_ray posRays = true)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-R_neg.toReal) R_pos.toReal)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ I_high_sq5.toReal)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hρ_lo : rhoMin.toReal ≤ thirdAbsoluteMoment P)
    (hrho_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal) : False := by
  unfold checkGenPanelBundle at hb_ok
  obtain ⟨hroot_ok, hb_ok⟩ := guard_false_eq_trueG hb_ok
  rw [checkGenMomentRootBox_eq] at hroot_ok
  obtain ⟨_, hroot_mem⟩ := checkMomentRootBox_sound hP hroot_ok hp hρ_lo hrho_hi
  cases hchain : checkGenInitChainAux b.pL b.pU R_pos R_neg c0 cap I_high_sq5
      negRays posRays b.rootBox none none b.stages with
  | none => rw [hchain] at hb_ok; cases hb_ok
  | some out =>
    rcases out with ⟨dEffOpt, hOutOpt, gapOutOpt, expOpt, forbidOk⟩
    rw [hchain] at hb_ok
    obtain ⟨hRpos_v, hRneg_v, hRpos_gt0, hRneg_gt0, hforbid_false,
      hd_out, hh_out, hgap_out, hexp_out⟩ :=
      checkGenInitChainAux_sound hP hatt hc_gt hc0_le hcap_le hp hrho_hi
        hneg_rays hpos_rays hsupp_fb hhigh hroot_mem b.stages none none trivial trivial hchain
    cases hterm : b.terminal with
    | initExcluded =>
      rw [hterm, hforbid_false] at hb_ok; cases hb_ok
    | algExcluded steps =>
      rw [hterm] at hb_ok
      cases hd : dEffOpt with
      | none => rw [hd] at hb_ok; cases hb_ok
      | some dOut =>
        cases hgp : gapOutOpt with
        | none => rw [hd, hgp] at hb_ok; cases hb_ok
        | some ab =>
          rcases ab with ⟨A_in, B_in⟩
          cases hexp_o : expOpt with
          | none => rw [hd, hgp, hexp_o] at hb_ok; cases hb_ok
          | some ex =>
            rw [hd, hgp, hexp_o] at hb_ok; dsimp only at hb_ok
            rw [hd] at hd_out; rw [hgp] at hgap_out; rw [hexp_o] at hexp_out
            obtain ⟨_, _, gc, hgL, hgR, hAin, hBin⟩ := hgap_out
            have hexp_v := hexp_out.valid
            unfold GenInitExports.valid at hexp_v; simp only [Bool.and_eq_true] at hexp_v
            rcases hexp_v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbl_ev⟩, hbu_ev⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            rw [selectGenRayURatNeg_eq, selectGenRayURatPos_eq] at hb_ok
            have hselN := selectRayURatNeg_sound hP hneg_rays hbl_ev hRneg_v
              optimalConstant_four_lt_esseenConstant.le hc_gt hatt hrho_hi hexp_out.beta_lo
              hRneg_gt0 (fun y hy => (hsupp_fb y hy).1)
            have hselP := selectRayURatPos_sound hP hpos_rays hbu_ev hRpos_v
              optimalConstant_four_lt_esseenConstant.le hc_gt hatt hrho_hi hexp_out.beta_hi
              hRpos_gt0 (fun y hy => (hsupp_fb y hy).2)
            have hsupp_ae : ∀ᵐ x ∂(P : Measure ℝ),
                x ∈ Icc (-(selectRayURatNeg negRays ex.blOut R_neg).toReal)
                  (selectRayURatPos posRays ex.buOut R_pos).toReal := by
              filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
              exact ⟨hselN.2.2 y hy, hselP.2.2 y hy⟩
            exact checkAlgebraicResourceExclude_sound hP gc hgL hgR hp hsupp_ae
              hd_out.2 hAin hBin hexp_out hb_ok
    | countForest steps countSpec roots =>
      rw [hterm] at hb_ok
      obtain ⟨hsf_ok, hb_ok⟩ := guard_false_eq_trueG hb_ok
      rw [Bool.and_eq_true] at hsf_ok
      cases hd : dEffOpt with
      | none => rw [hd] at hb_ok; cases hb_ok
      | some dOut =>
        cases hh : hOutOpt with
        | none => rw [hd, hh] at hb_ok; cases hb_ok
        | some hOut =>
          cases hgp : gapOutOpt with
          | none => rw [hd, hh, hgp] at hb_ok; cases hb_ok
          | some ab =>
            rcases ab with ⟨A_in, B_in⟩
            cases hexp_o : expOpt with
            | none => rw [hd, hh, hgp, hexp_o] at hb_ok; cases hb_ok
            | some ex =>
              rw [hd, hh, hgp, hexp_o] at hb_ok; dsimp only at hb_ok
              simp only [Bool.and_eq_true] at hb_ok
              rcases hb_ok with ⟨⟨halg_ok, hent_ok⟩, hfor_ok⟩
              rw [hd] at hd_out; rw [hh] at hh_out; rw [hgp] at hgap_out; rw [hexp_o] at hexp_out
              obtain ⟨_, _, gc, hgL, hgR, hAin, hBin⟩ := hgap_out
              have hexp_v := hexp_out.valid
              unfold GenInitExports.valid at hexp_v; simp only [Bool.and_eq_true] at hexp_v
              rcases hexp_v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbl_ev⟩, hbu_ev⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
              rw [selectGenRayURatNeg_eq, selectGenRayURatPos_eq] at halg_ok
              have hselN := selectRayURatNeg_sound hP hneg_rays hbl_ev hRneg_v
                optimalConstant_four_lt_esseenConstant.le hc_gt hatt hrho_hi hexp_out.beta_lo
                hRneg_gt0 (fun y hy => (hsupp_fb y hy).1)
              have hselP := selectRayURatPos_sound hP hpos_rays hbu_ev hRpos_v
                optimalConstant_four_lt_esseenConstant.le hc_gt hatt hrho_hi hexp_out.beta_hi
                hRpos_gt0 (fun y hy => (hsupp_fb y hy).2)
              have hsupp_ae : ∀ᵐ x ∂(P : Measure ℝ),
                  x ∈ Icc (-(selectRayURatNeg negRays ex.blOut R_neg).toReal)
                    (selectRayURatPos posRays ex.buOut R_pos).toReal := by
                filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
                exact ⟨hselN.2.2 y hy, hselP.2.2 y hy⟩
              obtain ⟨hcs_v, hpL_eq, hpU_eq, ha0_hi, hchyp⟩ :=
                checkAlgebraicResourceToCount_sound hP gc hgL hgR hp hrho_hi hsupp_ae
                  hd_out.2 hh_out.2 hAin hBin hexp_out halg_ok
              have hp_rb : (P (Ioi (0 : ℝ)) : ℝ) ∈
                  Icc countSpec.rootBox.pL.toReal countSpec.rootBox.pU.toReal := by
                rwa [hpL_eq, hpU_eq]
              obtain ⟨k, hk, α, u, hα0, hα1, hku, hrb_mem⟩ :=
                checkGeneral5RootEntry_sound hent_ok hchyp hp_rb ha0_hi
              have hscore := checkGeneral5Forest_sound hchyp hfor_ok hk hα0 hα1 hku hrb_mem
              have hsc_v : countSpec.scoreCap.valid = true := by
                unfold General5CountSpec.valid at hcs_v; simp only [Bool.and_eq_true] at hcs_v
                exact URat.valid_of_pos hcs_v.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
              have hcap_ce : countSpec.scoreCap.toReal ≤ esseenConstant :=
                (URat.toReal_le_of_leVal hsc_v hsf_ok.1 hsf_ok.2).trans hfloor_le
              linarith only [hscore, hatt, hcap_ce, hc_gt]

/-- **Unified contiguous-chain soundness (`checkGenPanelChain_sound`):**
any contiguous list `panels` passing `checkGenPanelChain ... pStart pEnd panels = true` excludes
attaining `n = 5` maximizers across the entire closed probability interval `[pStart, pEnd]`. -/
theorem checkGenPanelChain_sound
    {rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 scoreFloor : URat}
    {H0_ray : Nat} {negRays posRays : List (SRat × Nat)}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hc_gt : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hatt : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hc0_le : c0.toReal ≤ esseenConstant)
    (hcap_le : optimalConstant 5 ≤ cap.toReal)
    (hfloor_le : scoreFloor.toReal ≤ esseenConstant)
    (hneg_rays : checkNegRayTable 5 rhoHi H0_ray negRays = true)
    (hpos_rays : checkPosRayTable 5 rhoHi H0_ray posRays = true)
    (hsupp_fb : ∀ y ∈ (P : Measure ℝ).support, y ∈ Icc (-R_neg.toReal) R_pos.toReal)
    (hhigh : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ I_high_sq5.toReal)
    (hρ_lo : rhoMin.toReal ≤ thirdAbsoluteMoment P)
    (hρ_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal) :
    ∀ (panels : List GenPanelBundle) {pStart pEnd : URat},
      checkGenPanelChain rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5
        negRays posRays scoreFloor pStart pEnd panels = true →
      (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pStart.toReal pEnd.toReal →
      False
  | [], _, _, hchk, _ => by simp [checkGenPanelChain] at hchk
  | [b], pStart, pEnd, hchk, hp => by
      unfold checkGenPanelChain at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨rfl, rfl⟩, hb_ok⟩
      exact checkGenPanelBundle_sound hb_ok hP hc_gt hatt hc0_le hcap_le hfloor_le
        hneg_rays hpos_rays hsupp_fb hhigh hp hρ_lo hρ_hi
  | b :: b2 :: rest, pStart, pEnd, hchk, hp => by
      unfold checkGenPanelChain at hchk
      simp only [forceCountBool_eq, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨rfl, hstep⟩ := hchk
      obtain ⟨hb_ok, hrest_ok⟩ := guard_pos_eq_trueG hstep
      rcases le_total (P (Ioi (0 : ℝ)) : ℝ) b.pU.toReal with hle | hge
      · exact checkGenPanelBundle_sound hb_ok hP hc_gt hatt hc0_le hcap_le hfloor_le
          hneg_rays hpos_rays hsupp_fb hhigh ⟨hp.1, hle⟩ hρ_lo hρ_hi
      · exact checkGenPanelChain_sound hP hc_gt hatt hc0_le hcap_le hfloor_le
          hneg_rays hpos_rays hsupp_fb hhigh hρ_lo hρ_hi (b2 :: rest) hrest_ok ⟨hge, hp.2⟩

end IrreducibleGenInit

/-! ## 4. Corrupted-Certificate Rejection Controls -/

def sampleBadGenInitStageSpec : GenInitStageSpec := {
  pL := ⟨2, 5⟩
  pU := ⟨41, 100⟩
  R_pos := ⟨11, 5⟩
  R_neg := ⟨11, 5⟩
  c0 := ⟨819, 2000⟩
  cap := ⟨53, 125⟩
  I_high_sq5 := ⟨337, 1000⟩
  negRays := []
  posRays := []
  root := ⟨⟨1, 1⟩, ⟨11, 10⟩, ⟨true, 1, 2⟩, ⟨false, 1, 2⟩,
           ⟨true, 11, 10⟩, ⟨false, 11, 10⟩, ⟨2, 5⟩, ⟨1, 2⟩⟩
  raw_in := none
  d_in := some ⟨5, 2⟩
  raw_target := some ⟨1, 100⟩
  d_target := none
  H_target := none
  gap_target := none
  final_exports := none
  forbid_ok := true
  tree := .leafEmpty
}

/-- Malformed / overclaiming `GenInitStageSpec`, `checkAlgebraicResourceExclude`,
`checkGeneral5RootEntry`, and `checkGenPanelChain` inputs are rejected (`= false`). -/
theorem checkGenInitialAndBundle_rejects_corrupted :
    checkGenInitStageSpec sampleBadGenInitStageSpec = false ∧
    checkGenInitStageSpec
      { sampleBadGenInitStageSpec with
        tree := .split 4 ⟨false, 1, 1⟩ .leafEmpty .leafEmpty } = false ∧
    checkAlgebraicResourceExclude ⟨2, 5⟩ ⟨41, 100⟩ ⟨11, 10⟩ ⟨11, 5⟩ ⟨11, 5⟩
      ⟨5, 2⟩ ⟨1, 10⟩ ⟨1, 10⟩
      ⟨⟨1, 1⟩, ⟨true, 1, 2⟩, ⟨false, 1, 2⟩, ⟨2, 5⟩, ⟨1, 2⟩, ⟨false, 1, 1⟩, ⟨1, 2⟩⟩ 1 = false ∧
    checkGeneral5RootEntry { sampleBadGenSpec with hMax := ⟨10, 1⟩ } = false ∧
    checkGenPanelChain ⟨1, 1⟩ ⟨11, 10⟩ ⟨11, 5⟩ ⟨11, 5⟩ ⟨819, 2000⟩ ⟨53, 125⟩
      ⟨337, 1000⟩ [] [] ⟨40973218, 100000000⟩ ⟨2, 5⟩ ⟨41, 100⟩ [] = false := by
  exact ⟨by prawitz_kernel_eq_rfl, by prawitz_kernel_eq_rfl, by prawitz_kernel_eq_rfl,
         by prawitz_kernel_eq_rfl, by prawitz_kernel_eq_rfl⟩

end BerryEsseen

end
