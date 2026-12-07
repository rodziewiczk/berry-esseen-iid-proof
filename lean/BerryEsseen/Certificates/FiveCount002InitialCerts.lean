module

public import BerryEsseen.Certificates.FiveCount002InitialDefs
public import BerryEsseen.Certificates.FiveCount002Helpers
public import BerryEsseen.Certificates.FiveToNineHighCerts
public import BerryEsseen.Probability.FiveCount002Acquisition

/-!
# Real Soundness of the 3-Stage `DInterval` Conservation Initializer (`FiveCount002InitialCerts`)

Proves end-to-end real soundness (`checkInitStageSpec_sound`) for the pure `Bool` / `DInterval`
verifier `checkInitStageSpec` defined in `BerryEsseen.Certificates.FiveCount002InitialDefs`,
connecting every checked tree certificate (`InitTree4`) to the measure-theoretic and analytic
theorems in `BerryEsseen.Probability.FiveCount002Acquisition` without zero-atom or strictness loss.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Stage Hypotheses, Stage Conclusions, and Elementary `DInterval` / `Box4` Helpers -/

/-- Stage-level actual-law hypotheses for `spec : InitStageSpec` on an attaining five-summand
maximizer `(P, H)`. -/
structure InitStageHyp (spec : InitStageSpec) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  std : StandardizedLaw P
  attains : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
    (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5
  c_ge_ce : esseenConstant ≤ optimalConstant 5
  c0_le_ce : spec.c0.toReal ≤ esseenConstant
  c_le_cap : optimalConstant 5 ≤ spec.cap.toReal
  prob_mem : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal
  supp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.R_neg.toReal) spec.R_pos.toReal
  high_le : Real.sqrt (5 : ℝ) * fourierHighIntegral P 5 ≤ spec.I_high_sq5.toReal
  raw_in_ok : match spec.raw_in with
    | none => True
    | some rIn => conservationRemainder P 5 H (optimalConstant 5) ≤ rIn.toReal
  d_in_ok : match spec.d_in with
    | none => True
    | some dIn => supportGapDefect P ≤ dIn.toReal

/-- Stage-level conclusions certified by `checkInitStageSpec spec = true` for `(P, H)`. -/
structure InitStageOut (spec : InitStageSpec) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  raw_out : match spec.raw_target with
    | none => True
    | some rTgt => conservationRemainder P 5 H (optimalConstant 5) ≤ rTgt.toReal
  d_out : match spec.d_target with
    | none => True
    | some dTgt => supportGapDefect P ≤ dTgt.toReal
  h_out : match spec.H_target with
    | none => True
    | some hTgt => |H| ≤ hTgt.toReal
  gap_out : match spec.gap_target with
    | none => True
    | some (aTgt, bTgt) =>
      ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-aTgt.toReal) bTgt.toReal

private theorem ptDI_mem (s : SInt) : (ptDI002 s).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem mem_minDI {a b : DInterval} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (⟨SInt.min a.lo b.lo, SInt.min a.hi b.hi⟩ : DInterval).mem (min x y) := by
  unfold DInterval.mem
  rw [SInt.toReal_min, SInt.toReal_min]
  exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩

private theorem sint_ble_zero {s : SInt} (h : SInt.ble SInt.zero s = true) :
    0 ≤ s.toReal := by
  have hb := (SInt.ble_iff_toReal_le SInt.zero s).mp h
  rwa [SInt.toReal_zero] at hb

private theorem sint_blt_zero {s : SInt} (h : SInt.blt SInt.zero s = true) :
    0 < s.toReal := by
  have hb := (SInt.blt_iff_toReal_lt SInt.zero s).mp h
  rwa [SInt.toReal_zero] at hb

private theorem sint_blt_neg {s : SInt} (h : SInt.blt s SInt.zero = true) :
    s.toReal < 0 := by
  have hb := (SInt.blt_iff_toReal_lt s SInt.zero).mp h
  rwa [SInt.toReal_zero] at hb

private theorem guard_false_eq_true {c rest : Bool}
    (h : (if !c then false else rest) = true) : c = true ∧ rest = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_pos_eq_true {c rest : Bool}
    (h : (if c then rest else false) = true) : c = true ∧ rest = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_true_or {c rest : Bool}
    (h : (if c then true else rest) = true) : c = true ∨ rest = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl rfl

private theorem guard_none_eq_some {α : Type*} {c : Bool} {rest : Option α} {v : α}
    (h : (if !c then none else rest) = some v) : c = true ∧ rest = some v := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem guard_pos_eq_some {α : Type*} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then rest else none) = some v) : c = true ∧ rest = some v := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

/-- Coverage of `Box4.splitAt`: any point in `b` lies in `bL` or `bR`. -/
theorem Box4.splitAt_sound {b bL bR : Box4} {axis : Nat} {mid : SRat} {ρ β γ m : ℝ}
    (hsplit : b.splitAt axis mid = some (bL, bR))
    (hmem : b.mem ρ β γ m) :
    bL.mem ρ β γ m ∨ bR.mem ρ β γ m := by
  unfold Box4.splitAt at hsplit
  obtain ⟨_hmv, hsplit⟩ := guard_none_eq_some hsplit
  rcases hmem with ⟨hρ, hβ, hγ, hm⟩
  rcases axis with _ | _ | _ | _ | axis
  · dsimp only at hsplit
    cases hneg : mid.neg with
    | true => simp [hneg] at hsplit
    | false =>
      simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hsplit
      obtain ⟨_, hsplit⟩ := guard_pos_eq_some hsplit
      injection hsplit with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rcases le_total ρ (⟨mid.num, mid.den⟩ : URat).toReal with hle | hge
      · exact Or.inl ⟨⟨hρ.1, hle⟩, hβ, hγ, hm⟩
      · exact Or.inr ⟨⟨hge, hρ.2⟩, hβ, hγ, hm⟩
  · dsimp only at hsplit
    obtain ⟨_, hsplit⟩ := guard_pos_eq_some hsplit
    injection hsplit with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases le_total β mid.toReal with hle | hge
    · exact Or.inl ⟨hρ, ⟨hβ.1, hle⟩, hγ, hm⟩
    · exact Or.inr ⟨hρ, ⟨hge, hβ.2⟩, hγ, hm⟩
  · dsimp only at hsplit
    obtain ⟨_, hsplit⟩ := guard_pos_eq_some hsplit
    injection hsplit with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases le_total γ mid.toReal with hle | hge
    · exact Or.inl ⟨hρ, hβ, ⟨hγ.1, hle⟩, hm⟩
    · exact Or.inr ⟨hρ, hβ, ⟨hge, hγ.2⟩, hm⟩
  · dsimp only at hsplit
    cases hneg : mid.neg with
    | true => simp [hneg] at hsplit
    | false =>
      simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hsplit
      obtain ⟨_, hsplit⟩ := guard_pos_eq_some hsplit
      injection hsplit with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rcases le_total m (⟨mid.num, mid.den⟩ : URat).toReal with hle | hge
      · exact Or.inl ⟨hρ, hβ, hγ, ⟨hm.1, hle⟩⟩
      · exact Or.inr ⟨hρ, hβ, hγ, ⟨hge, hm.2⟩⟩
  · dsimp only at hsplit; simp at hsplit

/-- Invariant for `buildPhiMesh16Aux j`: entry `k` of `mesh` encloses `φ((j + k) / (16 √5))`. -/
def PhiMeshInv (j : Nat) (mesh : List DInterval) : Prop :=
  ∀ k : Nat, k < mesh.length → ∀ d : DInterval, mesh[k]? = some d →
    d.mem (gaussianPDFReal 0 1 (((j + k : Nat) : ℝ) / (16 * Real.sqrt (5 : ℝ))))

/-- Soundness of `buildPhiMesh16Aux`: produces a list of length `len` satisfying `PhiMeshInv idx`. -/
theorem buildPhiMesh16Aux_sound :
    ∀ (len idx : Nat) (mesh : List DInterval),
      buildPhiMesh16Aux idx len = some mesh →
      mesh.length = len ∧ PhiMeshInv idx mesh
  | 0, idx, mesh, h => by
      simp only [buildPhiMesh16Aux, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun k hk => by simp at hk⟩
  | len' + 1, idx, mesh, h => by
      unfold buildPhiMesh16Aux at h
      cases he : DInterval.expNegUnitChecked (DInterval.ofURat ⟨Nat.mul idx idx, 2560⟩) with
      | none => rw [he] at h; simp at h
      | some e =>
        rw [he] at h
        simp only [forceCountDI_eq] at h
        cases hrest : buildPhiMesh16Aux (Nat.add idx 1) len' with
        | none => rw [hrest] at h; simp at h
        | some rest =>
          rw [hrest] at h
          injection h with hEq
          subst hEq
          obtain ⟨hlen_rest, hinv_rest⟩ := buildPhiMesh16Aux_sound len' (Nat.add idx 1) rest hrest
          refine ⟨by simp [hlen_rest], ?_⟩
          intro k hk d hd
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
            subst hd
            have hu_mem : (DInterval.ofURat ⟨Nat.mul idx idx, 2560⟩).mem
                (((idx : ℝ) * (idx : ℝ)) / 2560) := by
              have hm := DInterval.mem_ofURat (q := ⟨Nat.mul idx idx, 2560⟩) rfl
              unfold URat.toReal at hm
              have hmul : (Nat.mul idx idx : ℝ) = (idx : ℝ) * (idx : ℝ) := by
                change ((idx * idx : Nat) : ℝ) = _; push_cast; rfl
              rwa [hmul, show ((2560 : Nat) : ℝ) = (2560 : ℝ) by norm_num] at hm
            have he_mem := DInterval.mem_expNegUnitChecked he hu_mem
            have hph_mem := DInterval.mem_mul mem_phi0DI he_mem
            have hpdf_eq : gaussianPDFReal 0 1 0 * Real.exp (-(((idx : ℝ) * (idx : ℝ)) / 2560)) =
                gaussianPDFReal 0 1 (((idx + 0 : Nat) : ℝ) / (16 * Real.sqrt (5 : ℝ))) := by
              rw [Nat.add_zero]
              symm
              rw [gaussianPDFReal_std_eq]
              congr 1; congr 1
              have hsq5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
              rw [div_pow, mul_pow, hsq5]
              ring
            rwa [hpdf_eq] at hph_mem
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.getElem?_cons_succ] at hd
            have hstep := hinv_rest k' hk d hd
            have hadd : Nat.add idx 1 + k' = idx + (k' + 1) := by
              change (idx + 1) + k' = idx + (k' + 1); omega
            rwa [hadd] at hstep

/-- Real soundness invariant of `g : InitGlobalDI` wrt `spec : InitStageSpec`. -/
structure InitGlobalSound (spec : InitStageSpec) (g : InitGlobalDI) : Prop where
  pL_gt0 : 0 < spec.pL.toReal
  pL_le_pU : spec.pL.toReal ≤ spec.pU.toReal
  pU_lt1 : spec.pU.toReal < 1
  Rneg_ge1 : 1 ≤ spec.R_neg.toReal
  Rneg_le_Rpos : spec.R_neg.toReal ≤ spec.R_pos.toReal
  c0_gt0 : 0 < spec.c0.toReal
  pL_lo_le : g.pL_lo.toReal ≤ spec.pL.toReal
  pU_hi_ge : spec.pU.toReal ≤ g.pU_hi.toReal
  Rpos_mem : g.RposI.mem spec.R_pos.toReal
  Rneg_mem : g.RnegI.mem spec.R_neg.toReal
  K4_mem : g.K4I.mem ((spec.R_pos.toReal + 1) ^ 2 / (spec.R_pos.toReal + 1 / 2))
  K5_mem : g.K5I.mem
    ((spec.R_pos.toReal ^ 3 + 2 * spec.R_pos.toReal ^ 2 + 3 * spec.R_pos.toReal + 3 / 2) /
      (spec.R_pos.toReal + 1 / 2))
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
    | some dIn, some dInS => dIn.toReal ≤ dInS.toReal
    | _, _ => False
  rawTgt_rel : match spec.raw_target, g.rawTargetS with
    | none, none => True
    | some rTgt, some rTgtS => rTgtS.toReal ≤ rTgt.toReal
    | _, _ => False
  dTgt_rel : match spec.d_target, g.dTarget with
    | none, none => True
    | some dTgt, some dTgt' => dTgt'.valid = true ∧ dTgt' = dTgt
    | _, _ => False
  hTgt_rel : match spec.H_target, g.hTargetS with
    | none, none => True
    | some hTgt, some hTgtS => hTgtS.toReal ≤ hTgt.toReal
    | _, _ => False
  gapTgt_rel : match spec.gap_target, g.gapTargetS with
    | none, none => True
    | some (aT, bT), some (alHiS, blHiS) =>
      aT.toReal ≤ alHiS.toReal ∧ bT.toReal ≤ blHiS.toReal
    | _, _ => False
  mesh_len : g.phiMesh.length = 50
  mesh_inv : PhiMeshInv 0 g.phiMesh

/-- Soundness of `buildInitGlobalDI`. -/
theorem buildInitGlobalDI_sound {spec : InitStageSpec} {g : InitGlobalDI}
    (hb : buildInitGlobalDI spec = some g) :
    InitGlobalSound spec g := by
  unfold buildInitGlobalDI at hb
  obtain ⟨hhdr, hb1⟩ := guard_none_eq_some hb
  clear hb
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, _hc0_le_cap⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hc0_pos⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, _hml_pos⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, _hrl_ge1⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hRneg_le_Rpos⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hRneg_ge1⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hpU_lt1⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hpL_le_pU⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hpL_pos⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, _hroot_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hih_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hcap_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hc0_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hRneg_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hhdr, hRpos_val⟩ := hhdr
  rw [Bool.and_eq_true] at hhdr
  obtain ⟨hpL_val, hpU_val⟩ := hhdr
  -- Unpack the 6 options + `buildPhiMesh16Aux 0 50`:
  have ⟨phiMesh, hmesh, hdenR_pos, hg_eq,
      hrawIn_eq, hdIn_eq, hrawTgt_eq, hdTgt_eq, hhTgt_eq, hgapTgt_eq⟩ :
      ∃ phiMesh,
        buildPhiMesh16Aux 0 50 = some phiMesh ∧
        (DInterval.add (DInterval.ofURat spec.R_pos) (DInterval.ofURat ⟨1, 2⟩)).posGuard = true ∧
        g = {
          pL_lo := (DInterval.ofURat spec.pL).lo
          pU_hi := (DInterval.ofURat spec.pU).hi
          RposI := DInterval.ofURat spec.R_pos
          RnegI := DInterval.ofURat spec.R_neg
          K4I := DInterval.divPos
            (DInterval.sq (DInterval.add (DInterval.ofURat spec.R_pos) (DInterval.ofNat 1)))
            (DInterval.add (DInterval.ofURat spec.R_pos) (DInterval.ofURat ⟨1, 2⟩))
          K5I := DInterval.divPos
            (DInterval.add
              (DInterval.add (DInterval.pow (DInterval.ofURat spec.R_pos) 3)
                (DInterval.mulNat 2 (DInterval.sq (DInterval.ofURat spec.R_pos))))
              (DInterval.add (DInterval.mulNat 3 (DInterval.ofURat spec.R_pos))
                (DInterval.ofURat ⟨3, 2⟩)))
            (DInterval.add (DInterval.ofURat spec.R_pos) (DInterval.ofURat ⟨1, 2⟩))
          c0_lo := (DInterval.ofURat spec.c0).lo
          cap_hi := (DInterval.ofURat spec.cap).hi
          ihighI := DInterval.ofURat spec.I_high_sq5
          cpiS := (DInterval.mulNat 2 DInterval.invPiVal).hi
          lg2_nm1I := DInterval.ofURat (fiveToNineLGMCaps 5).lg2_nm1
          lg4_nm1I := DInterval.ofURat (fiveToNineLGMCaps 5).lg4_nm1
          lg6_nI := DInterval.ofURat (fiveToNineLGMCaps 5).lg6_n
          lg4_nI := DInterval.ofURat (fiveToNineLGMCaps 5).lg4_n
          lg3_nm1I := DInterval.ofURat (fiveToNineLGMCaps 5).lg3_nm1
          lg5_minI := DInterval.ofURat (fiveToNineLGMCaps 5).lg5_min
          rawInI := g.rawInI
          dInS := g.dInS
          rawTargetS := g.rawTargetS
          dTarget := g.dTarget
          hTargetS := g.hTargetS
          gapTargetS := g.gapTargetS
          phiMesh := phiMesh
        } ∧
        (match spec.raw_in with
         | none => g.rawInI = none
         | some rIn => (rIn.valid && URat.leVal rIn ⟨2, 1⟩) = true ∧
             g.rawInI = some (DInterval.ofURat rIn)) ∧
        (match spec.d_in with
         | none => g.dInS = none
         | some dIn => dIn.valid = true ∧ g.dInS = some (DInterval.ofURat dIn).hi) ∧
        (match spec.raw_target with
         | none => g.rawTargetS = none
         | some rT => rT.valid = true ∧ g.rawTargetS = some (DInterval.ofURat rT).lo) ∧
        (match spec.d_target with
         | none => g.dTarget = none
         | some dT => dT.valid = true ∧ g.dTarget = some dT) ∧
        (match spec.H_target with
         | none => g.hTargetS = none
         | some hT => hT.valid = true ∧ g.hTargetS = some (DInterval.ofURat hT).lo) ∧
        (match spec.gap_target with
         | none => g.gapTargetS = none
         | some (aT, bT) => (aT.valid && bT.valid) = true ∧
             g.gapTargetS = some ((DInterval.ofURat aT).hi, (DInterval.ofURat bT).hi)) := by
    clear _hc0_le_cap hc0_pos _hml_pos _hrl_ge1 hRneg_le_Rpos hRneg_ge1
      hpU_lt1 hpL_le_pU hpL_pos _hroot_val hih_val hcap_val hc0_val hRneg_val
      hRpos_val hpL_val hpU_val
    rcases spec with ⟨pL, pU, R_pos, R_neg, c0, cap, I_high_sq5, root,
      raw_in, d_in, raw_target, d_target, H_target, gap_target, tree⟩
    rcases raw_in with _ | rIn <;>
    rcases d_in with _ | dIn <;>
    rcases raw_target with _ | rT <;>
    rcases d_target with _ | dT <;>
    rcases H_target with _ | hT <;>
    rcases gap_target with _ | ⟨aT, bT⟩ <;>
    { dsimp only at hb1 ⊢
      repeat (split at hb1 <;> try (exfalso; simp at hb1; done))
      injection hb1 with hg
      subst hg
      refine ⟨_, by assumption, by simp_all, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all }
  have hrawIn_rel : match spec.raw_in, g.rawInI with
      | none, none => True
      | some rIn, some rI => rIn.toReal ≤ 2 ∧ rI.mem rIn.toReal
      | _, _ => False := by
    cases hr : spec.raw_in with
    | none => rw [hr] at hrawIn_eq; rw [hrawIn_eq]; trivial
    | some rIn =>
      rw [hr] at hrawIn_eq
      rcases hrawIn_eq with ⟨hc, hgi⟩
      rw [hgi]
      rw [Bool.and_eq_true] at hc
      have h2 := URat.toReal_le_of_leVal hc.1 (by decide) hc.2
      unfold URat.toReal at h2; norm_num at h2
      exact ⟨h2, DInterval.mem_ofURat hc.1⟩
  have hdIn_rel : match spec.d_in, g.dInS with
      | none, none => True
      | some dIn, some dS => dIn.toReal ≤ dS.toReal
      | _, _ => False := by
    cases hd : spec.d_in with
    | none => rw [hd] at hdIn_eq; rw [hdIn_eq]; trivial
    | some dIn =>
      rw [hd] at hdIn_eq
      rcases hdIn_eq with ⟨hc, hgi⟩
      rw [hgi]; exact (DInterval.mem_ofURat hc).2
  have hrawTgt_rel : match spec.raw_target, g.rawTargetS with
      | none, none => True
      | some rT, some rS => rS.toReal ≤ rT.toReal
      | _, _ => False := by
    cases hr : spec.raw_target with
    | none => rw [hr] at hrawTgt_eq; rw [hrawTgt_eq]; trivial
    | some rT =>
      rw [hr] at hrawTgt_eq
      rcases hrawTgt_eq with ⟨hc, hgi⟩
      rw [hgi]; exact (DInterval.mem_ofURat hc).1
  have hdTgt_rel : match spec.d_target, g.dTarget with
      | none, none => True
      | some dT, some dT' => dT'.valid = true ∧ dT' = dT
      | _, _ => False := by
    cases hd : spec.d_target with
    | none => rw [hd] at hdTgt_eq; rw [hdTgt_eq]; trivial
    | some dT =>
      rw [hd] at hdTgt_eq
      rcases hdTgt_eq with ⟨hc, hgi⟩
      rw [hgi]; exact ⟨hc, rfl⟩
  have hhTgt_rel : match spec.H_target, g.hTargetS with
      | none, none => True
      | some hT, some hS => hS.toReal ≤ hT.toReal
      | _, _ => False := by
    cases hh : spec.H_target with
    | none => rw [hh] at hhTgt_eq; rw [hhTgt_eq]; trivial
    | some hT =>
      rw [hh] at hhTgt_eq
      rcases hhTgt_eq with ⟨hc, hgi⟩
      rw [hgi]; exact (DInterval.mem_ofURat hc).1
  have hgapTgt_rel : match spec.gap_target, g.gapTargetS with
      | none, none => True
      | some (aT, bT), some (alHi, blHi) =>
        aT.toReal ≤ alHi.toReal ∧ bT.toReal ≤ blHi.toReal
      | _, _ => False := by
    cases hgT : spec.gap_target with
    | none => rw [hgT] at hgapTgt_eq; rw [hgapTgt_eq]; trivial
    | some ab =>
      rcases ab with ⟨aT, bT⟩
      rw [hgT] at hgapTgt_eq
      rcases hgapTgt_eq with ⟨hc, hgi⟩
      rw [hgi]
      rw [Bool.and_eq_true] at hc
      exact ⟨(DInterval.mem_ofURat hc.1).2, (DInterval.mem_ofURat hc.2).2⟩
  rw [hg_eq]
  obtain ⟨hmesh_len, hmesh_inv⟩ := buildPhiMesh16Aux_sound 50 0 phiMesh hmesh
  have hRpos := DInterval.mem_ofURat hRpos_val
  have hRneg := DInterval.mem_ofURat hRneg_val
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    unfold URat.toReal at hm; norm_num at hm; exact hm
  have h32 : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
    unfold URat.toReal at hm; norm_num at hm; exact hm
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hdenR_mem := DInterval.mem_add hRpos hhalf
  have hK4 := DInterval.mem_divPos hdenR_pos (DInterval.mem_sq (DInterval.mem_add hRpos hone)) hdenR_mem
  have hnum5 := DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_pow hRpos 3) (DInterval.mem_mulNat 2 (DInterval.mem_sq hRpos)))
    (DInterval.mem_add (DInterval.mem_mulNat 3 hRpos) h32)
  have hK5 := DInterval.mem_divPos hdenR_pos hnum5 hdenR_mem
  have hcpi : 2 / Real.pi ≤ (DInterval.mulNat 2 DInterval.invPiVal).hi.toReal := by
    have hm := (DInterval.mem_mulNat 2 DInterval.mem_invPiVal).2
    push_cast at hm
    rwa [← div_eq_mul_one_div] at hm
  have hlgm := fiveToNineLGMCaps_sound (n := 5) (by decide) (by decide)
  dsimp only at hlgm
  refine {
    pL_gt0 := by
      have h := URat.toReal_lt_of_ltVal (by decide) hpL_val hpL_pos
      simpa [URat.toReal] using h
    pL_le_pU := URat.toReal_le_of_leVal hpL_val hpU_val hpL_le_pU
    pU_lt1 := by
      have h := URat.toReal_lt_of_ltVal hpU_val (by decide) hpU_lt1
      simpa [URat.toReal] using h
    Rneg_ge1 := by
      have h := URat.toReal_le_of_leVal (by decide) hRneg_val hRneg_ge1
      simpa [URat.toReal] using h
    Rneg_le_Rpos := URat.toReal_le_of_leVal hRneg_val hRpos_val hRneg_le_Rpos
    c0_gt0 := by
      have h := URat.toReal_lt_of_ltVal (by decide) hc0_val hc0_pos
      simpa [URat.toReal] using h
    pL_lo_le := (DInterval.mem_ofURat hpL_val).1
    pU_hi_ge := (DInterval.mem_ofURat hpU_val).2
    Rpos_mem := hRpos
    Rneg_mem := hRneg
    K4_mem := hK4
    K5_mem := by simpa [add_assoc] using hK5
    c0_lo_nn := by
      unfold DInterval.ofURat SInt.toReal SInt.toInt
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
      positivity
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
    rawIn_rel := hrawIn_rel
    dIn_rel := hdIn_rel
    rawTgt_rel := hrawTgt_rel
    dTgt_rel := hdTgt_rel
    hTgt_rel := hhTgt_rel
    gapTgt_rel := hgapTgt_rel
    mesh_len := hmesh_len
    mesh_inv := hmesh_inv
  }

/-! ## 2. Shared Box Moment & Signwise Hankel Enclosures -/

/-- Unpacks `box.valid = true` and `box.mem ρ β γ m` into `DInterval` scalar bounds on
`ρ, β, γ, m, a_+, a_-, b_+, b_-`. -/
private theorem box_signwise_scalar_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {box : Box4} (hbv : box.valid = true)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    let oneI := DInterval.ofNat 1
    let rlS := (DInterval.ofURat box.rl).lo
    let ruS := (DInterval.ofURat box.ru).hi
    let blS := (DInterval.ofSRat box.bl).lo
    let buS := (DInterval.ofSRat box.bu).hi
    let glS := (DInterval.ofSRat box.gl).lo
    let guS := (DInterval.ofSRat box.gu).hi
    let mlS := (DInterval.ofURat box.ml).lo
    let muS := (DInterval.ofURat box.mu).hi
    let asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
    let asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
    let asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
    let asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
    let bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
    let bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
    let bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
    let bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
    thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal ∧
      signedSecondMoment P ∈ Icc blS.toReal buS.toReal ∧
      thirdSignedMoment P ∈ Icc glS.toReal guS.toReal ∧
      halfAbsMean P ∈ Icc mlS.toReal muS.toReal ∧
      posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal ∧
      negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal ∧
      posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal ∧
      negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal := by
  dsimp only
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
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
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
  have hasl0 := (DInterval.mem_divNat (DInterval.mem_add hone (ptDI_mem blS)) (by decide : 1 ≤ 2)).1
  have hasu0 := (DInterval.mem_divNat (DInterval.mem_add hone (ptDI_mem buS)) (by decide : 1 ≤ 2)).2
  have hasl1 := (DInterval.mem_divNat (DInterval.mem_sub hone (ptDI_mem buS)) (by decide : 1 ≤ 2)).1
  have hasu1 := (DInterval.mem_divNat (DInterval.mem_sub hone (ptDI_mem blS)) (by decide : 1 ≤ 2)).2
  have hbsl0 := (DInterval.mem_divNat (DInterval.mem_add (ptDI_mem rlS) (ptDI_mem glS)) (by decide : 1 ≤ 2)).1
  have hbsu0 := (DInterval.mem_divNat (DInterval.mem_add (ptDI_mem ruS) (ptDI_mem guS)) (by decide : 1 ≤ 2)).2
  have hbsl1 := (DInterval.mem_divNat (DInterval.mem_sub (ptDI_mem rlS) (ptDI_mem guS)) (by decide : 1 ≤ 2)).1
  have hbsu1 := (DInterval.mem_divNat (DInterval.mem_sub (ptDI_mem ruS) (ptDI_mem glS)) (by decide : 1 ≤ 2)).2
  refine ⟨hρ', hβ', hγ', hm', ?_, ?_, ?_, ?_⟩
  · rw [hap_eq]; exact ⟨by linarith [hasl0, hβ'.1], by linarith [hasu0, hβ'.2]⟩
  · rw [han_eq]; exact ⟨by linarith [hasl1, hβ'.2], by linarith [hasu1, hβ'.1]⟩
  · rw [hbp_eq]; exact ⟨by linarith [hbsl0, hρ'.1, hγ'.1], by linarith [hbsu0, hρ'.2, hγ'.2]⟩
  · rw [hbn_eq]; exact ⟨by linarith [hbsl1, hρ'.1, hγ'.2], by linarith [hbsu1, hρ'.2, hγ'.1]⟩

/-- Helper bounding `|γ - ρ * β|` from below by `distS.toReal`. -/
private theorem box_dist_le_abs_diff {ρ β γ : ℝ} {rlS ruS blS buS glS guS : SInt}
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
    have h1 := (DInterval.mem_mul (ptDI_mem rlS) (ptDI_mem blS)).1
    have h2 := (DInterval.mem_mul (ptDI_mem ruS) (ptDI_mem blS)).1
    have hm1 : ρ * blS.toReal ≤ ρ * β := mul_le_mul_of_nonneg_left hβ.1 hρ_nn
    by_cases hbl0 : 0 ≤ blS.toReal
    · exact (min_le_left _ _).trans (h1.trans ((mul_le_mul_of_nonneg_right hρ.1 hbl0).trans hm1))
    · exact (min_le_right _ _).trans (h2.trans
        ((mul_le_mul_of_nonpos_right hρ.2 (not_le.mp hbl0).le).trans hm1))
  have hrb_hi : ρ * β ≤ (SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
      (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi).toReal := by
    rw [SInt.toReal_max]
    have h1 := (DInterval.mem_mul (ptDI_mem rlS) (ptDI_mem buS)).2
    have h2 := (DInterval.mem_mul (ptDI_mem ruS) (ptDI_mem buS)).2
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
  · have hsub := (DInterval.mem_sub (ptDI_mem glS) (ptDI_mem rb_hiS)).1
    have hle : glS.toReal - rb_hiS.toReal ≤ γ - ρ * β := by linarith only [hγ.1, hrb_hi]
    exact (hsub.trans hle).trans (le_abs_self _)
  · have hsub := (DInterval.mem_sub (ptDI_mem rb_loS) (ptDI_mem guS)).1
    have hle : rb_loS.toReal - guS.toReal ≤ -(γ - ρ * β) := by linarith only [hγ.2, hrb_lo]
    exact (hsub.trans hle).trans (neg_le_abs _)

/-- Helper proving signwise probability enclosure `(P : Measure ℝ).real (Ioi 0) ∈ [plS.toReal, puS.toReal]`. -/
private theorem box_prob_bounds_sound {spec : InitStageSpec} {g : InitGlobalDI}
    (hg : InitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hp_spec : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.R_neg.toReal) spec.R_pos.toReal)
    {mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S : SInt}
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hml0 : 0 ≤ mlS.toReal)
    (hasu0_pos : 0 < asu0S.toReal) (hasu1_pos : 0 < asu1S.toReal)
    (hDU0_pos : 0 < (DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)).hi.toReal)
    (hDU1_pos : 0 < (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)).hi.toReal)
    (hRpos_pg : g.RposI.posGuard = true) (hRneg_pg : g.RnegI.posGuard = true) :
    let oneI := DInterval.ofNat 1
    let DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
    let DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
    let pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
    let num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
    let den_hk0 := DInterval.mul g.RposI (ptDI002 DU0I.hi)
    let pl_hk :=
      if den_hk0.posGuard then
        (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RposI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
      else SInt.zero
    let plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
    let ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
    let num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
    let den_hk1 := DInterval.mul g.RnegI (ptDI002 DU1I.hi)
    let ql_hk :=
      if den_hk1.posGuard then
        (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RnegI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero
    let qlS := SInt.max ql_cs ql_hk
    let puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
    (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
  dsimp only
  have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc spec.pL.toReal spec.pU.toReal := by
    rwa [← probMeasure_coe_eq_measureReal P (Ioi 0)]
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ spec.R_pos.toReal := by
    filter_upwards [hsupp] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ spec.R_neg.toReal := by
    filter_upwards [hsupp] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  set DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  have hDU0_ge : spec.R_pos.toReal * asu0S.toReal - bsl0S.toReal ≤ DU0I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem asu0S)) (ptDI_mem bsl0S)).2
  have hDU1_ge : spec.R_neg.toReal * asu1S.toReal - bsl1S.toReal ≤ DU1I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem asu1S)) (ptDI_mem bsl1S)).2
  have hasu0_pg : (ptDI002 asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
  have hasu1_pg : (ptDI002 asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
  -- Lower bound `pl_cs ≤ p`:
  have hpl_cs : (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo.toReal ≤
      (P : Measure ℝ).real (Ioi 0) := by
    have hm_div := (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptDI_mem mlS)) (ptDI_mem asu0S)).1
    have hcs : mlS.toReal ^ 2 / asu0S.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
      rw [div_le_iff₀ hasu0_pos]
      have h1 : mlS.toReal ^ 2 ≤ halfAbsMean P ^ 2 := pow_le_pow_left₀ hml0 hm.1 2
      have h2 := hP.halfAbsMean_sq_le_pos_prob_mul_second
      have h3 : (P : Measure ℝ).real (Ioi 0) * posSecondMoment P ≤
          (P : Measure ℝ).real (Ioi 0) * asu0S.toReal :=
        mul_le_mul_of_nonneg_left ha0.2 measureReal_nonneg
      linarith only [h1, h2, h3]
    exact hm_div.trans hcs
  -- Lower bound `pl_hk ≤ p`:
  set num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set den_hk0 := DInterval.mul g.RposI (ptDI002 DU0I.hi)
  have hpl_hk : (if den_hk0.posGuard then
      (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RposI)
        (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
      else SInt.zero).toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
    split_ifs with hpg
    · have hp_hk := hhk0.2.2.2.2.1 DU0I.hi.toReal hDU0_pos hDU0_ge
      have hnum_le : num_hk0.toReal ≤ max 0 (spec.R_pos.toReal * mlS.toReal - asu0S.toReal) := by
        dsimp [num_hk0]; rw [SInt.toReal_maxZero]
        exact max_le_max le_rfl
          (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem mlS)) (ptDI_mem asu0S)).1
      have hsq_le : num_hk0.toReal ^ 2 ≤ (max 0 (spec.R_pos.toReal * mlS.toReal - asu0S.toReal)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [num_hk0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
      have hden_mem : den_hk0.mem (spec.R_pos.toReal * DU0I.hi.toReal) :=
        DInterval.mem_mul hg.Rpos_mem (ptDI_mem DU0I.hi)
      have hterm := DInterval.mem_add
        (DInterval.mem_divPos hRpos_pg (ptDI_mem mlS) hg.Rpos_mem)
        (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_mem num_hk0)) hden_mem)
      have hdiv_le : num_hk0.toReal ^ 2 / (spec.R_pos.toReal * DU0I.hi.toReal) ≤
          (max 0 (spec.R_pos.toReal * mlS.toReal - asu0S.toReal)) ^ 2 /
            (spec.R_pos.toReal * DU0I.hi.toReal) :=
        div_le_div_of_nonneg_right hsq_le (mul_pos hhk0.1 hDU0_pos).le
      linarith only [hterm.1, hdiv_le, hp_hk]
    · rw [SInt.toReal_zero]; exact measureReal_nonneg
  -- Lower bound `ql_cs ≤ P(Iio 0)`:
  have hql_cs : (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo.toReal ≤
      (P : Measure ℝ).real (Iio 0) := by
    have hm_div := (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptDI_mem mlS)) (ptDI_mem asu1S)).1
    have hcs : mlS.toReal ^ 2 / asu1S.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
      rw [div_le_iff₀ hasu1_pos]
      have h1 : mlS.toReal ^ 2 ≤ halfAbsMean P ^ 2 := pow_le_pow_left₀ hml0 hm.1 2
      have h2 := hP.halfAbsMean_sq_le_neg_prob_mul_second
      have h3 : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤
          (P : Measure ℝ).real (Iio 0) * asu1S.toReal :=
        mul_le_mul_of_nonneg_left ha1.2 measureReal_nonneg
      linarith only [h1, h2, h3]
    exact hm_div.trans hcs
  -- Lower bound `ql_hk ≤ P(Iio 0)`:
  set num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set den_hk1 := DInterval.mul g.RnegI (ptDI002 DU1I.hi)
  have hql_hk : (if den_hk1.posGuard then
      (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RnegI)
        (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero).toReal ≤ (P : Measure ℝ).real (Iio 0) := by
    split_ifs with hpg
    · have hq_hk := hhk1.2.2.2.2.1 DU1I.hi.toReal hDU1_pos hDU1_ge
      have hnum_le : num_hk1.toReal ≤ max 0 (spec.R_neg.toReal * mlS.toReal - asu1S.toReal) := by
        dsimp [num_hk1]; rw [SInt.toReal_maxZero]
        exact max_le_max le_rfl
          (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem mlS)) (ptDI_mem asu1S)).1
      have hsq_le : num_hk1.toReal ^ 2 ≤ (max 0 (spec.R_neg.toReal * mlS.toReal - asu1S.toReal)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [num_hk1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
      have hden_mem : den_hk1.mem (spec.R_neg.toReal * DU1I.hi.toReal) :=
        DInterval.mem_mul hg.Rneg_mem (ptDI_mem DU1I.hi)
      have hterm := DInterval.mem_add
        (DInterval.mem_divPos hRneg_pg (ptDI_mem mlS) hg.Rneg_mem)
        (DInterval.mem_divPos hpg (DInterval.mem_sq (ptDI_mem num_hk1)) hden_mem)
      have hdiv_le : num_hk1.toReal ^ 2 / (spec.R_neg.toReal * DU1I.hi.toReal) ≤
          (max 0 (spec.R_neg.toReal * mlS.toReal - asu1S.toReal)) ^ 2 /
            (spec.R_neg.toReal * DU1I.hi.toReal) :=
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
        (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RnegI)
          (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
      else SInt.zero)
    have hql_le : qlS.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
      dsimp [qlS]; rw [SInt.toReal_max]; exact max_le hql_cs hql_hk
    have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    have hsub := (DInterval.mem_sub hone (ptDI_mem qlS)).2
    linarith only [hp_add_q, hql_le, hsub]

/-- Helper proving `fourthMoment P ≤ McS.toReal` (both radial and signwise-Hankel branches). -/
private theorem box_fourthMoment_le_McS {spec : InitStageSpec} {g : InitGlobalDI}
    (hg : InitGlobalSound spec g)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.R_neg.toReal) spec.R_pos.toReal)
    {rlS ruS glS guS mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S : SInt}
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hdenm0_pos : 0 < (DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)).hi.toReal)
    (hdenm1_pos : 0 < (DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)).hi.toReal) :
    let oneI := DInterval.ofNat 1
    let denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
    let denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
    let DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
    let DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
    let corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
    let corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
    let c4u0S := (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi
    let c4u1S := (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi
    let MradS := SInt.min (DInterval.mul g.RposI (ptDI002 ruS)).hi
      (DInterval.add oneI (DInterval.mul g.K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
    let diffRI := DInterval.sub g.RposI g.RnegI
    let Mc_hankS := (DInterval.sub
      (DInterval.divNat
        (DInterval.add (DInterval.mul (DInterval.add g.RposI g.RnegI) (ptDI002 ruS))
          (DInterval.mul diffRI (ptDI002 guS))) 2)
      (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
    let McS := SInt.min MradS Mc_hankS
    posFourthMoment P ≤ c4u0S.toReal ∧
      negFourthMoment P ≤ c4u1S.toReal ∧
      compensatedRadialM4 spec.R_pos.toReal ruS.toReal ≤ MradS.toReal ∧
      fourthMoment P ≤ McS.toReal := by
  dsimp only
  have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R_pos.toReal := by
    filter_upwards [hsupp] with x hx
    exact abs_le.mpr ⟨by linarith only [hx.1, hg.Rneg_le_Rpos], hx.2⟩
  have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ spec.R_pos.toReal := by
    filter_upwards [hsupp] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ spec.R_neg.toReal := by
    filter_upwards [hsupp] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  set denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
  set DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
  set DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
  set corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
  set corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
  have hdenm0_pg : (ptDI002 denm0I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hdenm0_pos
  have hdenm1_pg : (ptDI002 denm1I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hdenm1_pos
  have hdenm0_ge : spec.R_pos.toReal * muS.toReal - asl0S.toReal ≤ denm0I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem muS)) (ptDI_mem asl0S)).2
  have hdenm1_ge : spec.R_neg.toReal * muS.toReal - asl1S.toReal ≤ denm1I.hi.toReal :=
    (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem muS)) (ptDI_mem asl1S)).2
  have hcorr0_le : corr0S.toReal ≤
      (max 0 (spec.R_pos.toReal * asl0S.toReal - bsu0S.toReal)) ^ 2 / denm0I.hi.toReal := by
    have hdl : DL0_lo.toReal ≤ max 0 (spec.R_pos.toReal * asl0S.toReal - bsu0S.toReal) := by
      dsimp [DL0_lo]; rw [SInt.toReal_maxZero]
      exact max_le_max le_rfl
        (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem asl0S)) (ptDI_mem bsu0S)).1
    have hsq : DL0_lo.toReal ^ 2 ≤ (max 0 (spec.R_pos.toReal * asl0S.toReal - bsu0S.toReal)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [DL0_lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
    exact (DInterval.mem_divPos hdenm0_pg (DInterval.mem_sq (ptDI_mem DL0_lo))
      (ptDI_mem denm0I.hi)).1.trans (div_le_div_of_nonneg_right hsq hdenm0_pos.le)
  have hcorr1_le : corr1S.toReal ≤
      (max 0 (spec.R_neg.toReal * asl1S.toReal - bsu1S.toReal)) ^ 2 / denm1I.hi.toReal := by
    have hdl : DL1_lo.toReal ≤ max 0 (spec.R_neg.toReal * asl1S.toReal - bsu1S.toReal) := by
      dsimp [DL1_lo]; rw [SInt.toReal_maxZero]
      exact max_le_max le_rfl
        (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem asl1S)) (ptDI_mem bsu1S)).1
    have hsq : DL1_lo.toReal ^ 2 ≤ (max 0 (spec.R_neg.toReal * asl1S.toReal - bsu1S.toReal)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [DL1_lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
    exact (DInterval.mem_divPos hdenm1_pg (DInterval.mem_sq (ptDI_mem DL1_lo))
      (ptDI_mem denm1I.hi)).1.trans (div_le_div_of_nonneg_right hsq hdenm1_pos.le)
  obtain ⟨hc4_pos_t, hc4_pos_u⟩ := hhk0.2.2.2.2.2.1 denm0I.hi.toReal corr0S.toReal hdenm0_pos hdenm0_ge hcorr0_le
  obtain ⟨hc4_neg_t, hc4_neg_u⟩ := hhk1.2.2.2.2.2.1 denm1I.hi.toReal corr1S.toReal hdenm1_pos hdenm1_ge hcorr1_le
  have hc4u0 : posFourthMoment P ≤
      (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi.toReal :=
    hc4_pos_u.trans (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem bsu0S)) (ptDI_mem corr0S)).2
  have hc4u1 : negFourthMoment P ≤
      (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi.toReal :=
    hc4_neg_u.trans (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem bsu1S)) (ptDI_mem corr1S)).2
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hMrad_le : compensatedRadialM4 spec.R_pos.toReal ruS.toReal ≤
      (SInt.min (DInterval.mul g.RposI (ptDI002 ruS)).hi
        (DInterval.add (DInterval.ofNat 1)
          (DInterval.mul g.K4I (DInterval.sub (ptDI002 ruS) (DInterval.ofNat 1)))).hi).toReal := by
    unfold compensatedRadialM4
    rw [SInt.toReal_min]
    exact min_le_min (DInterval.mem_mul hg.Rpos_mem (ptDI_mem ruS)).2
      (DInterval.mem_add hone (DInterval.mem_mul hg.K4_mem
        (DInterval.mem_sub (ptDI_mem ruS) hone))).2
  have hM4_rad : fourthMoment P ≤ compensatedRadialM4 spec.R_pos.toReal ruS.toReal :=
    hP.fourthMoment_le_compensatedRadialM4 hsupp_sym hρ.2
  have hM4_hank : fourthMoment P ≤
      (DInterval.sub
        (DInterval.divNat
          (DInterval.add (DInterval.mul (DInterval.add g.RposI g.RnegI) (ptDI002 ruS))
            (DInterval.mul (DInterval.sub g.RposI g.RnegI) (ptDI002 guS))) 2)
        (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi.toReal := by
    have hsum4 := (posFourthMoment_add_negFourthMoment h4).symm
    have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
      linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
    have hlin_sum : spec.R_pos.toReal * posThirdMoment P + spec.R_neg.toReal * negThirdMoment P ≤
        ((spec.R_pos.toReal + spec.R_neg.toReal) * ruS.toReal +
          (spec.R_pos.toReal - spec.R_neg.toReal) * guS.toReal) / 2 := by
      rw [hbp_eq, hbn_eq]
      have h1 : (spec.R_pos.toReal + spec.R_neg.toReal) * thirdAbsoluteMoment P ≤
          (spec.R_pos.toReal + spec.R_neg.toReal) * ruS.toReal :=
        mul_le_mul_of_nonneg_left hρ.2 (by linarith only [hg.Rneg_ge1, hg.Rneg_le_Rpos])
      have h2 : (spec.R_pos.toReal - spec.R_neg.toReal) * thirdSignedMoment P ≤
          (spec.R_pos.toReal - spec.R_neg.toReal) * guS.toReal :=
        mul_le_mul_of_nonneg_left hγ.2 (by linarith only [hg.Rneg_le_Rpos])
      linarith only [h1, h2]
    have hdi := (DInterval.mem_sub
      (DInterval.mem_divNat
        (DInterval.mem_add
          (DInterval.mem_mul (DInterval.mem_add hg.Rpos_mem hg.Rneg_mem) (ptDI_mem ruS))
          (DInterval.mem_mul (DInterval.mem_sub hg.Rpos_mem hg.Rneg_mem) (ptDI_mem guS)))
        (by decide : 1 ≤ 2))
      (DInterval.mem_add (ptDI_mem corr0S) (ptDI_mem corr1S))).2
    linarith only [hsum4, hc4_pos_t, hc4_neg_t, hlin_sum, hdi]
  refine ⟨hc4u0, hc4u1, hMrad_le, ?_⟩
  rw [SInt.toReal_min]
  exact le_min (hM4_rad.trans hMrad_le) hM4_hank

/-! ## 3. Cell Emptiness Soundness (`checkEmptyBox4_sound`) -/

set_option maxHeartbeats 1600000 in
/-- Soundness of `checkEmptyBox4`: no law `(P, H)` satisfying `InitStageHyp spec P H`
can lie in a cell with `checkEmptyBox4 g box = true`. -/
theorem checkEmptyBox4_sound {spec : InitStageSpec} {g : InitGlobalDI}
    (hg : InitGlobalSound spec g) {box : Box4}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : InitStageHyp spec P H)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hemp : checkEmptyBox4 g box = true) : False := by
  have hP := hhyp.std
  unfold checkEmptyBox4 at hemp
  obtain ⟨hbv, hemp⟩ := guard_false_eq_true hemp
  obtain ⟨hρ, hβ, hγ, hm, ha0, ha1, hb0, hb1⟩ := box_signwise_scalar_bounds hP hbv hmem
  set oneI := DInterval.ofNat 1
  set rlS := (DInterval.ofURat box.rl).lo
  set ruS := (DInterval.ofURat box.ru).hi
  set blS := (DInterval.ofSRat box.bl).lo
  set buS := (DInterval.ofSRat box.bu).hi
  set glS := (DInterval.ofSRat box.gl).lo
  set guS := (DInterval.ofSRat box.gu).hi
  set mlS := (DInterval.ofURat box.ml).lo
  set muS := (DInterval.ofURat box.mu).hi
  set asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
  set asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
  set asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
  set asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
  set bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
  set bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
  set bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
  set bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
  set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
  have hone : oneI.mem (1 : ℝ) := by simpa [oneI] using DInterval.mem_ofNat 1
  have hbmin_nn : 0 ≤ bminS.toReal := by
    dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hbmin_le_abs : bminS.toReal ≤ |signedSecondMoment P| := by
    dsimp [bminS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
    exact max_le (abs_nonneg _) (max_le (hβ.1.trans (le_abs_self _))
      ((neg_le_neg hβ.2).trans (neg_le_abs _)))
  have hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 := by
    have h1 := pow_le_pow_left₀ hbmin_nn hbmin_le_abs 2
    rwa [sq_abs] at h1
  have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc spec.pL.toReal spec.pU.toReal := by
    simpa only [← probMeasure_coe_eq_measureReal P (Ioi 0)] using hhyp.prob_mem
  -- E1 check:
  rcases guard_true_or hemp with he1 | hemp
  · obtain ⟨hml0_b, he1⟩ := guard_pos_eq_true he1
    have hml0 := sint_ble_zero hml0_b
    have hm2_ge : (DInterval.sq (ptDI002 mlS)).lo.toReal ≤ halfAbsMean P ^ 2 :=
      (DInterval.mem_sq (ptDI_mem mlS)).1.trans (pow_le_pow_left₀ hml0 hm.1 2)
    simp only [Bool.or_eq_true] at he1
    rcases he1 with (hcp | hcq) | hcb
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcp
      have hhi := (DInterval.mem_mul (ptDI_mem g.pU_hi) (ptDI_mem asu0S)).2
      have hcs := hP.halfAbsMean_sq_le_pos_prob_mul_second
      have hmul : (P : Measure ℝ).real (Ioi 0) * posSecondMoment P ≤
          g.pU_hi.toReal * asu0S.toReal :=
        mul_le_mul (hp_real.2.trans hg.pU_hi_ge) ha0.2 hP.pos_and_neg_secondMoment_pos.1.le
          (hg.pL_gt0.le.trans (hg.pL_le_pU.trans hg.pU_hi_ge))
      linarith only [hlt, hm2_ge, hhi, hcs, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcq
      have hhi := (DInterval.mem_mul (DInterval.mem_sub hone (ptDI_mem g.pL_lo))
        (ptDI_mem asu1S)).2
      have hcs := hP.halfAbsMean_sq_le_neg_prob_mul_second
      have hq_le : (P : Measure ℝ).real (Iio 0) ≤ 1 - g.pL_lo.toReal := by
        have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
          measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
        have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
          rw [measureReal_compl measurableSet_Ioi, probReal_univ]
        linarith only [hmono, hcompl, hg.pL_lo_le, hp_real.1]
      have hmul : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤
          (1 - g.pL_lo.toReal) * asu1S.toReal :=
        mul_le_mul hq_le ha1.2 hP.pos_and_neg_secondMoment_pos.2.le
          (by linarith only [hg.pL_lo_le, hg.pL_le_pU, hg.pU_lt1])
      linarith only [hlt, hm2_ge, hhi, hcs, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcb
      have hhi := (DInterval.mem_divNat
        (DInterval.mem_sub hone (DInterval.mem_sq (ptDI_mem bminS))) (by decide : 1 ≤ 4)).2
      rw [Nat.cast_ofNat] at hhi
      have h4m := hP.four_mul_halfAbsMean_sq_le.1
      linarith only [hlt, hm2_ge, hhi, h4m, hbmin_sq]
  -- E2 check:
  rcases guard_true_or hemp with he2 | hemp
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at he2
    rcases he2 with (⟨⟨⟨ha_nn, _⟩, _⟩, hlt_b⟩ | ⟨⟨⟨ha_nn, _⟩, _⟩, hlt_b⟩) | ⟨⟨_, _⟩, hlt_b⟩
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_sq (ptDI_mem asl0S)).1.trans
        (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 2)
      have hhi := (DInterval.mem_mul (ptDI_mem muS) (ptDI_mem bsu0S)).2
      have hmul : halfAbsMean P * posThirdMoment P ≤ muS.toReal * bsu0S.toReal :=
        mul_le_mul hm.2 hb0.2 hP.pos_and_neg_thirdMoment_pos.1.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, hP.posSecondMoment_sq_le, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_sq (ptDI_mem asl1S)).1.trans
        (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 2)
      have hhi := (DInterval.mem_mul (ptDI_mem muS) (ptDI_mem bsu1S)).2
      have hmul : halfAbsMean P * negThirdMoment P ≤ muS.toReal * bsu1S.toReal :=
        mul_le_mul hm.2 hb1.2 hP.pos_and_neg_thirdMoment_pos.2.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, hP.negSecondMoment_sq_le, hmul]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
      have hlo := (DInterval.mem_add hone (DInterval.mem_sq (ptDI_mem bminS))).1
      have hhi := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptDI_mem muS) (ptDI_mem ruS))).2
      rw [Nat.cast_ofNat] at hhi
      have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
      have h1b : 1 + signedSecondMoment P ^ 2 ≤ 2 * (halfAbsMean P * thirdAbsoluteMoment P) := by
        have h1b' := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hP.thirdAbsoluteMoment_pos)).mp hge
        linarith only [h1b']
      have hmul : halfAbsMean P * thirdAbsoluteMoment P ≤ muS.toReal * ruS.toReal :=
        mul_le_mul hm.2 hρ.2 hP.thirdAbsoluteMoment_pos.le (hP.halfAbsMean_pos.le.trans hm.2)
      linarith only [hlt, hlo, hhi, h1b, hbmin_sq, hmul]
  -- E3 check:
  set DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  set denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
  have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ spec.R_pos.toReal := by
    filter_upwards [hhyp.supp_mem] with x hx _; exact hx.2
  have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ spec.R_neg.toReal := by
    filter_upwards [hhyp.supp_mem] with x hx _; linarith only [hx.1]
  have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
  have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
  rcases guard_true_or hemp with he3 | hemp
  · simp only [Bool.or_eq_true] at he3
    rcases he3 with ((hc | hc) | hc) | hc
    · have hlt := sint_blt_neg hc
      have hhi := (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem asu0S)) (ptDI_mem bsl0S)).2
      linarith only [hlt, hhi, hhk0.2.1]
    · have hlt := sint_blt_neg hc
      have hhi := (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem asu1S)) (ptDI_mem bsl1S)).2
      linarith only [hlt, hhi, hhk1.2.1]
    · have hlt := sint_blt_neg hc
      have hhi := (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem muS)) (ptDI_mem asl0S)).2
      linarith only [hlt, hhi, hhk0.2.2.1]
    · have hlt := sint_blt_neg hc
      have hhi := (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem muS)) (ptDI_mem asl1S)).2
      linarith only [hlt, hhi, hhk1.2.2.1]
  -- E4 check:
  rcases guard_true_or hemp with he4 | hemp
  · split at he4; swap; · cases he4
    rename_i plS puS hpb_eq
    obtain ⟨hpb_cond, hpb_eq⟩ := guard_pos_eq_some hpb_eq
    injection hpb_eq with hpair
    obtain ⟨hpl_eq, hpu_eq⟩ := Prod.mk.inj hpair
    simp only [Bool.and_eq_true] at hpb_cond
    rcases hpb_cond with ⟨⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hRp_pg⟩, hRn_pg⟩, hml_b⟩
    have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
      have hpb0 := box_prob_bounds_sound hg hP hhyp.prob_mem hhyp.supp_mem hm ha0 ha1 hb0 hb1
        (sint_ble_zero hml_b) (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
        (sint_blt_zero hDU0_b) (sint_blt_zero hDU1_b) hRp_pg hRn_pg
      subst hpl_eq hpu_eq
      exact hpb0
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp he4
    linarith only [hpb.1, hpb.2, hlt]
  -- E5a check (`dlowerS`):
  set dlowerS := SInt.maxZero
    (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (DInterval.mulNat 6 (ptDI002 muS))).lo
  have hdlower_nn : 0 ≤ dlowerS.toReal := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hdlower_le_D : dlowerS.toReal ≤ supportGapDefect P := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]
    refine max_le hP.supportGapDefect_nonneg ?_
    have hlo := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptDI_mem sigma10DI.lo) (ptDI_mem rlS))
        (ptDI_mem guS))
      (DInterval.mem_mulNat 6 (ptDI_mem muS))).1
    rw [Nat.cast_ofNat] at hlo
    have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P := by
      by_cases hrl0 : 0 ≤ rlS.toReal
      · exact mul_le_mul mem_sigma10DI.1 hρ.1 hrl0 (Real.sqrt_nonneg 10)
      · calc sigma10DI.lo.toReal * rlS.toReal ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [sigma10DI_lo_gt_one]) (not_le.mp hrl0).le
          _ ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
            mul_nonneg (Real.sqrt_nonneg 10) hP.thirdAbsoluteMoment_pos.le
    linarith only [hlo, h1, hγ.2, hm.2, hP.supportGapDefect_ge_compulsory]
  rcases guard_true_or hemp with he5d | hemp
  · split at he5d; swap; · cases he5d
    rename_i dInS hdIn_opt
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5d
    have hrel := hg.dIn_rel
    have hh_in := hhyp.d_in_ok
    cases hspec_d : spec.d_in with
    | none => rw [hspec_d, hdIn_opt] at hrel; exact hrel
    | some dIn =>
      rw [hspec_d, hdIn_opt] at hrel
      rw [hspec_d] at hh_in
      linarith only [hlt, hdlower_le_D, hh_in, hrel]
  -- E5b check (`e5_c`):
  rcases guard_true_or hemp with he5c | hemp
  · split at he5c; swap; · cases he5c
    rename_i rInI hrIn_opt
    obtain ⟨hrl_pos_b, he5c⟩ := guard_pos_eq_true he5c
    have hrl_pos := sint_blt_zero hrl_pos_b
    have hrel := hg.rawIn_rel
    have hh_r := hhyp.raw_in_ok
    cases hspec_r : spec.raw_in with
    | none => rw [hspec_r, hrIn_opt] at hrel; exact hrel
    | some rIn =>
      rw [hspec_r, hrIn_opt] at hrel
      rw [hspec_r] at hh_r
      obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
      have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains hP 5 (by decide) H
        hhyp.attains hhyp.c_ge_ce (N := 5) (by norm_num) (by norm_num)
        hh_r (by linarith only [hrIn_le2]) hdlower_nn hdlower_le_D hrl_pos hρ.1
      have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (3988 / 10000 : ℝ) := by
        have hm9 := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
        unfold URat.toReal at hm9; norm_num at hm9 ⊢; exact hm9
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
              (DInterval.mem_mul h997
                (DInterval.mem_sub hone (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2))))
              (ptDI_mem dlowerS))
            (by decide : 1 ≤ 6))
        simpa [show 5 * rIn.toReal / (2 * 5) = rIn.toReal / 2 by ring, mul_assoc] using hm_sub
      set num_eI := DInterval.sub (DInterval.divNat rInI 5)
        (DInterval.divNat
          (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
              (DInterval.sub oneI (DInterval.divNat rInI 2)))
            (ptDI002 dlowerS)) 6)
      rcases guard_true_or he5c with hnum_neg | he5c
      · have hlt := sint_blt_neg hnum_neg
        linarith only [hlt, hnum_mem.2, hexcl.1]
      · have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5c
        have hrl_pg : (ptDI002 rlS).posGuard = true := (DInterval.posGuard_iff _).mpr hrl_pos
        have h40974 : (DInterval.ofURat ⟨40974, 100000⟩).mem (40974 / 100000 : ℝ) := by
          have hm4 := DInterval.mem_ofURat (q := ⟨40974, 100000⟩) (by decide)
          unfold URat.toReal at hm4; norm_num at hm4 ⊢; exact hm4
        have hccap_e := (DInterval.mem_add h40974
          (DInterval.mem_divPos hrl_pg (ptDI_mem num_eI.hi) (ptDI_mem rlS))).2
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
        linarith only [hlt, hc_le_min, hg.c0_lo_le, hhyp.c0_le_ce, hhyp.c_ge_ce]
  -- E5c check (`e5_gram`):
  rcases guard_true_or hemp with he5g | hemp
  · obtain ⟨hg_cond1, he5g⟩ := guard_pos_eq_true he5g
    obtain ⟨_hdiff_nn, he5g⟩ := guard_pos_eq_true he5g
    obtain ⟨hdenb_pg, he5g⟩ := guard_pos_eq_true he5g
    simp only [Bool.and_eq_true] at hg_cond1
    rcases hg_cond1 with ⟨⟨⟨⟨hdm0_b, hdm1_b⟩, hrl0_b⟩, _⟩, _⟩
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R_pos.toReal := by
      filter_upwards [hhyp.supp_mem] with x hx
      exact abs_le.mpr ⟨by linarith only [hx.1, hg.Rneg_le_Rpos], hx.2⟩
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have hgram := hP.fourthMoment_ge_gram_projection h4
    obtain ⟨_, _, _, hM4_Mc⟩ := box_fourthMoment_le_McS hg hP hhyp.supp_mem
      hρ hγ hm ha0 ha1 hb0 hb1 (sint_blt_zero hdm0_b) (sint_blt_zero hdm1_b)
    obtain ⟨hdist0, hdist_le⟩ := box_dist_le_abs_diff (sint_ble_zero hrl0_b) hρ hβ hγ
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp he5g
    set distS := SInt.maxZero (SInt.max
      (DInterval.sub (ptDI002 glS)
        (ptDI002 (SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
          (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi))).lo
      (DInterval.sub
        (ptDI002 (SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
          (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo)) (ptDI002 guS)).lo)
    set den_b := DInterval.sub oneI (DInterval.sq (ptDI002 bminS))
    have hdenb_mem := DInterval.mem_sub hone (DInterval.mem_sq (ptDI_mem bminS))
    have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptDI_mem rlS))
      (DInterval.mem_divPos hdenb_pg (DInterval.mem_sq (ptDI_mem distS)) hdenb_mem)).1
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
      pow_le_pow_left₀ (sint_ble_zero hrl0_b) hρ.1 2
    linarith only [hlt, hM4_Mc, hgram, hgram_lo, hquot_le, hρ2_le]
  -- E5d check (central-gap endpoint contradiction):
  split at hemp; swap; · cases hemp
  rename_i dInS plS puS hdIn_opt hpb_eq
  obtain ⟨hpb_cond, hpb_eq⟩ := guard_pos_eq_some hpb_eq
  injection hpb_eq with hpair
  obtain ⟨hpl_eq, hpu_eq⟩ := Prod.mk.inj hpair
  simp only [Bool.and_eq_true] at hpb_cond
  rcases hpb_cond with ⟨⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hRp_pg⟩, hRn_pg⟩, hml_b⟩
  have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
    have hpb0 := box_prob_bounds_sound hg hP hhyp.prob_mem hhyp.supp_mem hm ha0 ha1 hb0 hb1
      (sint_ble_zero hml_b) (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
      (sint_blt_zero hDU0_b) (sint_blt_zero hDU1_b) hRp_pg hRn_pg
    subst hpl_eq hpu_eq
    exact hpb0
  obtain ⟨hlic_cond, hemp⟩ := guard_pos_eq_true hemp
  obtain ⟨hsp_pos_b, hemp⟩ := guard_pos_eq_true hemp
  obtain ⟨hden_ab, hemp⟩ := guard_pos_eq_true hemp
  simp only [Bool.and_eq_true] at hlic_cond hden_ab
  rcases hlic_cond with ⟨⟨⟨⟨⟨hpl_pos_b, hpu_lt1_b⟩, hml_pos_b⟩, hrl0_b⟩, _⟩, _⟩
  have hrel_d := hg.dIn_rel
  have hh_d := hhyp.d_in_ok
  cases hspec_d : spec.d_in with
  | none => rw [hspec_d, hdIn_opt] at hrel_d; exact hrel_d
  | some dIn =>
    rw [hspec_d, hdIn_opt] at hrel_d
    rw [hspec_d] at hh_d
    have hD_le : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d
    set sp_inS := (DInterval.sub
      (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (ptDI002 dInS)).lo
    have hsp_pos := sint_blt_zero hsp_pos_b
    have hsp_le : sp_inS.toReal ≤
        Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - dInS.toReal := by
      have hlo := (DInterval.mem_sub
        (DInterval.mem_sub (DInterval.mem_mul (ptDI_mem sigma10DI.lo) (ptDI_mem rlS))
          (ptDI_mem guS)) (ptDI_mem dInS)).1
      have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
        mul_le_mul mem_sigma10DI.1 hρ.1 (sint_ble_zero hrl0_b) (Real.sqrt_nonneg 10)
      linarith only [hlo, h1, hγ.2]
    have hpu_lt1 : puS.toReal < 1 := by
      have h := (SInt.blt_iff_toReal_lt _ _).mp hpu_lt1_b
      rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at h
    obtain ⟨gc, _, _, hA_lo, hA_hi, hB_lo, hB_hi, _, _⟩ :=
      hP.central_gap_licensed_bounds hhyp.supp_mem
        (sint_blt_zero hpl_pos_b) hpu_lt1 hpb (sint_blt_zero hml_pos_b) hm
        ha0.2 ha1.2 hb0.2 hb1.2 (sint_ble_zero hrl0_b) hρ
        sigma10DI_lo_gt_one mem_sigma10DI.1 hD_le hsp_pos hsp_le
    have hml_pg : (ptDI002 mlS).posGuard = true :=
      (DInterval.posGuard_iff _).mpr (sint_blt_zero hml_pos_b)
    have hAu_ge : -gc.left ≤
        (SInt.min g.RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi).toReal := by
      rw [SInt.toReal_min]
      exact hA_hi.trans (min_le_min hg.Rneg_mem.2
        (DInterval.mem_divPos hml_pg (ptDI_mem asu1S) (ptDI_mem mlS)).2)
    have hBu_ge : gc.right ≤
        (SInt.min g.RposI.hi (DInterval.divPos (ptDI002 asu0S) (ptDI002 mlS)).hi).toReal := by
      rw [SInt.toReal_min]
      exact hB_hi.trans (min_le_min hg.Rpos_mem.2
        (DInterval.mem_divPos hml_pg (ptDI_mem asu0S) (ptDI_mem mlS)).2)
    have hm6A := DInterval.mem_mulNat 6 (DInterval.mem_sub hone (ptDI_mem plS))
    rw [Nat.cast_ofNat] at hm6A
    have hm6B := DInterval.mem_mulNat 6 (ptDI_mem puS)
    rw [Nat.cast_ofNat] at hm6B
    have hAl0_le := (DInterval.mem_divPos hden_ab.1 (ptDI_mem sp_inS) hm6A).1.trans hA_lo
    have hBl0_le := (DInterval.mem_divPos hden_ab.2 (ptDI_mem sp_inS) hm6B).1.trans hB_lo
    simp only [Bool.or_eq_true] at hemp
    rcases hemp with hltA | hltB
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hltA
      linarith only [hlt, hAl0_le, hAu_ge]
    · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hltB
      linarith only [hlt, hBl0_le, hBu_ge]

/-! ## 4. Active Leaf Helper Soundness Lemmas -/

/-- `centralGapGAtRDI` encloses `centralGapG aS.toReal rS.toReal rS.toReal`. -/
theorem centralGapGAtRDI_mem (aS rS : SInt) :
    (centralGapGAtRDI aS rS).mem (centralGapG aS.toReal rS.toReal rS.toReal) := by
  unfold centralGapGAtRDI
  have ht1 := DInterval.mem_divNat (DInterval.mem_pow (ptDI_mem rS) 4) (by decide : 1 ≤ 12)
  have ht2 := DInterval.mem_divNat
    (DInterval.mem_mul (ptDI_mem aS) (DInterval.mem_pow (ptDI_mem rS) 3)) (by decide : 1 ≤ 6)
  have ht3 := DInterval.mem_divNat
    (DInterval.mem_mul (DInterval.mem_pow (ptDI_mem aS) 3) (ptDI_mem rS)) (by decide : 1 ≤ 6)
  have ht4 := DInterval.mem_divNat (DInterval.mem_pow (ptDI_mem aS) 4) (by decide : 1 ≤ 12)
  have hm := DInterval.mem_add (DInterval.mem_sub (DInterval.mem_add ht1 ht2) ht3) ht4
  have hid : rS.toReal ^ 4 / 12 + aS.toReal * rS.toReal ^ 3 / 6 -
      aS.toReal ^ 3 * rS.toReal / 6 + aS.toReal ^ 4 / 12 =
      centralGapG aS.toReal rS.toReal rS.toReal := by
    rw [certAtlasA3GAtR]; ring
  norm_num at hm
  simpa only [hid] using hm

/-- `lin8MaxHiSInt` upper-bounds `|c * kk + ph * uv| + sF` across all 8 corners. -/
theorem lin8MaxHiSInt_sound (cS sF_S kLoS kHiS phloS uloS uhiS : SInt) :
    ∀ kk ∈ ({kLoS.toReal, kHiS.toReal} : Set ℝ),
      ∀ ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({uloS.toReal, uhiS.toReal} : Set ℝ),
          |cS.toReal * kk + ph * uv| + sF_S.toReal ≤
            (lin8MaxHiSInt cS sF_S kLoS kHiS phloS uloS uhiS).toReal := by
  unfold lin8MaxHiSInt
  have h25 : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
    unfold URat.toReal at hm; norm_num at hm; exact hm
  have heval : ∀ (kkS : SInt) (phI : DInterval) (ph : ℝ) (uvS : SInt),
      phI.mem ph →
      |cS.toReal * kkS.toReal + ph * uvS.toReal| + sF_S.toReal ≤
        (DInterval.add
          (ptDI002 (SInt.max
            (SInt.absVal (DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 kkS))
              (DInterval.mul phI (ptDI002 uvS))).lo)
            (SInt.absVal (DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 kkS))
              (DInterval.mul phI (ptDI002 uvS))).hi)))
          (ptDI002 sF_S)).hi.toReal := by
    intro kkS phI ph uvS hph
    set termI := DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 kkS)) (DInterval.mul phI (ptDI002 uvS))
    have htm : termI.mem (cS.toReal * kkS.toReal + ph * uvS.toReal) :=
      DInterval.mem_add (DInterval.mem_mul (ptDI_mem cS) (ptDI_mem kkS))
        (DInterval.mem_mul hph (ptDI_mem uvS))
    have habs_le : |cS.toReal * kkS.toReal + ph * uvS.toReal| ≤
        (SInt.max (SInt.absVal termI.lo) (SInt.absVal termI.hi)).toReal := by
      rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := neg_le_abs termI.lo.toReal
        linarith [htm.1, le_max_left |termI.lo.toReal| |termI.hi.toReal|]
      · have h2 := le_abs_self termI.hi.toReal
        linarith [htm.2, le_max_right |termI.lo.toReal| |termI.hi.toReal|]
    have hadd := (DInterval.mem_add
      (ptDI_mem (SInt.max (SInt.absVal termI.lo) (SInt.absVal termI.hi))) (ptDI_mem sF_S)).2
    linarith only [habs_le, hadd]
  intro kk hkk ph hph uv huv
  simp only [SInt.toReal_max]
  rcases hkk with rfl | rfl <;> rcases hph with rfl | rfl <;> rcases huv with rfl | rfl
  · exact (heval kLoS (ptDI002 phloS) _ uloS (ptDI_mem phloS)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (heval kLoS (ptDI002 phloS) _ uhiS (ptDI_mem phloS)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (heval kLoS (DInterval.ofURat ⟨2, 5⟩) _ uloS h25).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (heval kLoS (DInterval.ofURat ⟨2, 5⟩) _ uhiS h25).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (heval kHiS (ptDI002 phloS) _ uloS (ptDI_mem phloS)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (heval kHiS (ptDI002 phloS) _ uhiS (ptDI_mem phloS)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (heval kHiS (DInterval.ofURat ⟨2, 5⟩) _ uloS h25).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (heval kHiS (DInterval.ofURat ⟨2, 5⟩) _ uhiS h25).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- `sharedGapAstarHiSInt` upper-bounds `sharedGapValA gam_pot loss_val` across all 16 corners. -/
theorem sharedGapAstarHiSInt_sound {gamPotI lossValI : DInterval} {gam_pot loss_val : ℝ}
    (hgp : gamPotI.mem gam_pot) (hlv : lossValI.mem loss_val)
    (rlS ruS blS buS glS guS sigLoS sigHiS : SInt) :
    ∀ r_v ∈ ({rlS.toReal, ruS.toReal} : Set ℝ),
      ∀ b_v ∈ ({blS.toReal, buS.toReal} : Set ℝ),
        ∀ g_v ∈ ({glS.toReal, guS.toReal} : Set ℝ),
          ∀ s_v ∈ ({sigLoS.toReal, sigHiS.toReal} : Set ℝ),
            sharedGapValA gam_pot loss_val r_v b_v g_v s_v ≤
              (sharedGapAstarHiSInt gamPotI lossValI
                rlS ruS blS buS glS guS sigLoS sigHiS).toReal := by
  unfold sharedGapAstarHiSInt
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have h5 : (DInterval.ofNat 5).mem (5 : ℝ) := by simpa using DInterval.mem_ofNat 5
  have hcorner : ∀ rS bS gS sS : SInt,
      sharedGapValA gam_pot loss_val rS.toReal bS.toReal gS.toReal sS.toReal ≤
        (DInterval.sub
          (DInterval.sub
            (DInterval.add
              (DInterval.sub
                (DInterval.add
                  (DInterval.mul (ptDI002 bS)
                    (DInterval.add (DInterval.divNat
                      (DInterval.mul (DInterval.add (ptDI002 sS) (DInterval.ofNat 3)) (ptDI002 rS)) 2)
                      (ptDI002 gS)))
                  (DInterval.divNat
                    (DInterval.mul (DInterval.add (ptDI002 sS) (DInterval.ofNat 5))
                      (DInterval.pow (ptDI002 rS) 3)) 8))
                (DInterval.divNat (DInterval.mul (DInterval.sq (ptDI002 rS)) (ptDI002 gS)) 8))
              (DInterval.divNat
                (DInterval.mulNat 3 (DInterval.mul gamPotI (DInterval.sub (ptDI002 rS) (ptDI002 gS)))) 2))
            (DInterval.divNat (ptDI002 rS) 2))
          lossValI).hi.toReal := by
    intro rS bS gS sS
    have ht1 := DInterval.mem_mul (ptDI_mem bS)
      (DInterval.mem_add (DInterval.mem_divNat
        (DInterval.mem_mul (DInterval.mem_add (ptDI_mem sS) h3) (ptDI_mem rS)) (by decide : 1 ≤ 2))
        (ptDI_mem gS))
    have ht2 := DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_add (ptDI_mem sS) h5) (DInterval.mem_pow (ptDI_mem rS) 3))
      (by decide : 1 ≤ 8)
    have ht3 := DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_sq (ptDI_mem rS)) (ptDI_mem gS)) (by decide : 1 ≤ 8)
    have ht4 := DInterval.mem_divNat
      (DInterval.mem_mulNat 3 (DInterval.mem_mul hgp (DInterval.mem_sub (ptDI_mem rS) (ptDI_mem gS))))
      (by decide : 1 ≤ 2)
    have ht5 := DInterval.mem_divNat (ptDI_mem rS) (by decide : 1 ≤ 2)
    have hm := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_sub (DInterval.mem_add ht1 ht2) ht3) ht4) ht5)
      hlv).2
    unfold sharedGapValA
    linarith only [hm,
      show (3 : ℝ) * (gam_pot * (rS.toReal - gS.toReal)) / 2 =
        (3 / 2) * gam_pot * (rS.toReal - gS.toReal) by ring]
  intro r_v hrv b_v hbv g_v hgv s_v hsv
  simp only [SInt.toReal_max]
  rcases hrv with rfl | rfl <;> rcases hbv with rfl | rfl <;>
    rcases hgv with rfl | rfl <;> rcases hsv with rfl | rfl
  · exact (hcorner rlS blS glS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS blS glS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS blS guS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS blS guS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS buS glS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS buS glS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS buS guS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
  · exact (hcorner rlS buS guS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
  · exact (hcorner ruS blS glS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS blS glS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS blS guS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS blS guS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS buS glS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS buS glS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS buS guS sigLoS).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hcorner ruS buS guS sigHiS).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- `checkTwoCornerHCap` discharges all scalar obligations of
`conservationRemainder_and_abs_H_two_corner_bounds.2`. -/
theorem checkTwoCornerHCap_sound
    {KF_S AconstS c0S ccapS rlS glTermS qExtraS lin0S lin1S HcapS : SInt}
    (hok : checkTwoCornerHCap KF_S AconstS c0S ccapS rlS glTermS qExtraS lin0S lin1S HcapS = true) :
    0 ≤ HcapS.toReal ∧
      0 < c0S.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal ∧
      0 < ccapS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal ∧
      lin0S.toReal ≤ 2 * (c0S.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ∧
      lin1S.toReal ≤ 2 * (ccapS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ∧
      (KF_S.toReal + c0S.toReal * AconstS.toReal) + lin0S.toReal * HcapS.toReal -
        (c0S.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ^ 2 < 0 ∧
      (KF_S.toReal + ccapS.toReal * AconstS.toReal) + lin1S.toReal * HcapS.toReal -
        (ccapS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ^ 2 < 0 := by
  unfold checkTwoCornerHCap at hok
  cases hH0 : SInt.ble SInt.zero HcapS with
  | false => simp [hH0] at hok
  | true =>
    simp only [hH0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    have hstep : ∀ cS linS : SInt,
        (let qbI := DInterval.add (DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 rlS)) (ptDI002 glTermS)) (ptDI002 qExtraS)
         if !qbI.posGuard then false
         else
           let slopeRhs := (DInterval.mulNat 2 (DInterval.mul qbI (ptDI002 HcapS))).lo
           let valI := DInterval.sub
             (DInterval.add (DInterval.add (ptDI002 KF_S) (DInterval.mul (ptDI002 cS) (ptDI002 AconstS)))
               (DInterval.mul (ptDI002 linS) (ptDI002 HcapS)))
             (DInterval.mul qbI (DInterval.sq (ptDI002 HcapS)))
           SInt.ble linS slopeRhs && SInt.blt valI.hi SInt.zero) = true →
        0 < cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal ∧
          linS.toReal ≤ 2 * (cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ∧
          (KF_S.toReal + cS.toReal * AconstS.toReal) + linS.toReal * HcapS.toReal -
            (cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal ^ 2 < 0 := by
      intro cS linS hc
      dsimp only at hc
      set qbI := DInterval.add (DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 rlS)) (ptDI002 glTermS)) (ptDI002 qExtraS)
      cases hqb_pg : qbI.posGuard with
      | false => simp [hqb_pg] at hc
      | true =>
        simp only [hqb_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        have hqb_mem : qbI.mem (cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) :=
          DInterval.mem_add (DInterval.mem_add (DInterval.mem_mul (ptDI_mem cS) (ptDI_mem rlS))
            (ptDI_mem glTermS)) (ptDI_mem qExtraS)
        have hqb_pos : 0 < cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal :=
          lt_of_lt_of_le ((DInterval.posGuard_iff qbI).mp hqb_pg) hqb_mem.1
        have hslope_le := ((SInt.ble_iff_toReal_le _ _).mp hc.1).trans
          (DInterval.mem_mulNat 2 (DInterval.mem_mul hqb_mem (ptDI_mem HcapS))).1
        push_cast at hslope_le
        have hval_mem := DInterval.mem_sub
          (DInterval.mem_add
            (DInterval.mem_add (ptDI_mem KF_S) (DInterval.mem_mul (ptDI_mem cS) (ptDI_mem AconstS)))
            (DInterval.mem_mul (ptDI_mem linS) (ptDI_mem HcapS)))
          (DInterval.mem_mul hqb_mem (DInterval.mem_sq (ptDI_mem HcapS)))
        have hval_lt := sint_blt_neg hc.2
        exact ⟨hqb_pos, by linarith only [hslope_le,
          show (2 : ℝ) * ((cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal) =
            2 * (cS.toReal * rlS.toReal + glTermS.toReal + qExtraS.toReal) * HcapS.toReal by ring],
          by linarith only [hval_mem.2, hval_lt]⟩
    obtain ⟨hqb0, hsl0, hv0⟩ := hstep c0S lin0S hok.1
    obtain ⟨hqb1, hsl1, hv1⟩ := hstep ccapS lin1S hok.2
    exact ⟨sint_ble_zero hH0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩

/-- `quadMesh16UpperSInt` upper-bounds `a + b * h - q2 * h^2` across `h ∈ [j / 16, (j + 1) / 16]`. -/
theorem quadMesh16UpperSInt_sound {a b q2 : ℝ} {aHi bHi q2Lo : SInt} {j : Nat}
    (ha : a ≤ aHi.toReal) (hb : b ≤ bHi.toReal) (hq2 : q2Lo.toReal ≤ q2) :
    ∀ h ∈ Icc ((j : ℝ) / 16) (((j + 1 : Nat) : ℝ) / 16),
      a + b * h - q2 * h ^ 2 ≤ (quadMesh16UpperSInt aHi bHi q2Lo j).toReal := by
  intro h hh
  have hl_mem : (DInterval.ofURat ⟨j, 16⟩).mem ((j : ℝ) / 16) := by
    have hm := DInterval.mem_ofURat (q := ⟨j, 16⟩) rfl
    simpa [URat.toReal] using hm
  have hr_mem : (DInterval.ofURat ⟨Nat.add j 1, 16⟩).mem (((j + 1 : Nat) : ℝ) / 16) := by
    have hm := DInterval.mem_ofURat (q := ⟨Nat.add j 1, 16⟩) rfl
    have hj1 : (Nat.add j 1 : Nat) = j + 1 := rfl
    simpa [URat.toReal, hj1] using hm
  have heval : ∀ (hI : DInterval) (x : ℝ), hI.mem x →
      aHi.toReal + bHi.toReal * x - q2Lo.toReal * x ^ 2 ≤
        (DInterval.sub (DInterval.add (ptDI002 aHi) (DInterval.mul (ptDI002 bHi) hI))
          (DInterval.mul (ptDI002 q2Lo) (DInterval.sq hI))).hi.toReal := by
    intro hI x hx
    exact (DInterval.mem_sub
      (DInterval.mem_add (ptDI_mem aHi) (DInterval.mem_mul (ptDI_mem bHi) hx))
      (DInterval.mem_mul (ptDI_mem q2Lo) (DInterval.mem_sq hx))).2
  unfold quadMesh16UpperSInt
  dsimp only
  refine quad_interval_upper_of_scalars (by positivity) hh ha hb hq2 ?_
  cases hq2_np : SInt.ble q2Lo SInt.zero with
  | true =>
    simp only [↓reduceIte, SInt.toReal_max]
    have hnp : q2Lo.toReal ≤ 0 := by
      have h1 := (SInt.ble_iff_toReal_le q2Lo SInt.zero).mp hq2_np
      rwa [SInt.toReal_zero] at h1
    exact Or.inl ⟨hnp, (heval _ _ hl_mem).trans (le_max_left _ _),
      (heval _ _ hr_mem).trans (le_max_right _ _)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hq2_pos : 0 < q2Lo.toReal := by
      apply lt_of_not_ge; intro hle
      have hb' := (SInt.ble_iff_toReal_le q2Lo SInt.zero).mpr (by rwa [SInt.toReal_zero])
      exact Bool.false_ne_true (hq2_np.symm.trans hb')
    cases hslope_l : SInt.ble bHi (DInterval.mulNat 2 (DInterval.mul (ptDI002 q2Lo) (DInterval.ofURat ⟨j, 16⟩))).lo with
    | true =>
      simp only [↓reduceIte]
      have hsl := ((SInt.ble_iff_toReal_le _ _).mp hslope_l).trans
        (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptDI_mem q2Lo) hl_mem)).1
      push_cast at hsl
      exact Or.inr (Or.inl ⟨hq2_pos,
        by linarith only [hsl, show (2 : ℝ) * (q2Lo.toReal * ((j : ℝ) / 16)) =
          2 * q2Lo.toReal * ((j : ℝ) / 16) by ring],
        heval _ _ hl_mem⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hslope_r : SInt.ble (DInterval.mulNat 2 (DInterval.mul (ptDI002 q2Lo) (DInterval.ofURat ⟨Nat.add j 1, 16⟩))).hi bHi with
      | true =>
        simp only [↓reduceIte]
        have hsl := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptDI_mem q2Lo) hr_mem)).2.trans
          ((SInt.ble_iff_toReal_le _ _).mp hslope_r)
        rw [Nat.cast_ofNat] at hsl
        exact Or.inr (Or.inr (Or.inl ⟨hq2_pos,
          by linarith only [hsl, show (2 : ℝ) * (q2Lo.toReal * (((j + 1 : Nat) : ℝ) / 16)) =
            2 * q2Lo.toReal * (((j + 1 : Nat) : ℝ) / 16) by ring],
          heval _ _ hr_mem⟩))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h4pg : (DInterval.mulNat 4 (ptDI002 q2Lo)).posGuard = true := by
          rw [DInterval.posGuard_iff]
          have hexact : (DInterval.mulNat 4 (ptDI002 q2Lo)).lo.toReal = 4 * q2Lo.toReal := by
            unfold DInterval.mulNat ptDI002 SInt.toReal SInt.toInt
            cases q2Lo with
            | mk ng mg =>
              cases ng <;> simp
              · ring
              · rcases mg with _ | m'
                · simp
                · simp; ring
          linarith only [hexact, hq2_pos]
        have hpk := (DInterval.mem_add (ptDI_mem aHi)
          (DInterval.mem_divPos h4pg (DInterval.mem_sq (ptDI_mem bHi))
            (DInterval.mem_mulNat 4 (ptDI_mem q2Lo)))).2
        push_cast at hpk
        exact Or.inr (Or.inr (Or.inr ⟨hq2_pos, hpk⟩))

/-- Soundness of `checkPhaseCornerBin` for a single `(sgnNeg, KvS, UvS, CvS, rhovS)` corner on bin `j`. -/
theorem checkPhaseCornerBin_sound
    {KF_S sF_S AstarS priceS glS sigHiS dCellS KvS UvS CvS rhovS philS phiuS : SInt}
    {sgnNeg : Bool} {j : Nat}
    (hok : checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS
      sgnNeg KvS UvS CvS rhovS philS phiuS j = true) :
    let sgn : ℝ := if sgnNeg then -1 else 1
    ∃ pmax qmax : ℝ,
      (∀ h ∈ Icc ((j : ℝ) / 16) (((j + 1 : Nat) : ℝ) / 16),
        (KF_S.toReal + CvS.toReal * AstarS.toReal - 5 * CvS.toReal * rhovS.toReal) +
          (sF_S.toReal + sgn * CvS.toReal * KvS.toReal) * h -
          CvS.toReal * rhovS.toReal * h ^ 2 ≤ pmax ∧
        (5 / 6 : ℝ) * (3 + sigHiS.toReal) * rhovS.toReal +
          sgn * UvS.toReal * h - (glS.toReal / 2) * h ^ 2 ≤ qmax) ∧
      pmax + philS.toReal * qmax ≤
        dCellS.toReal * ((5 / 6 : ℝ) * philS.toReal + CvS.toReal * priceS.toReal) ∧
      pmax + phiuS.toReal * qmax ≤
        dCellS.toReal * ((5 / 6 : ℝ) * phiuS.toReal + CvS.toReal * priceS.toReal) := by
  dsimp only
  unfold checkPhaseCornerBin at hok
  rw [Bool.and_eq_true] at hok
  set cI := ptDI002 CvS
  set rhoI := ptDI002 rhovS
  set p_aHi := (DInterval.sub (DInterval.add (ptDI002 KF_S) (DInterval.mul cI (ptDI002 AstarS)))
    (DInterval.mulNat 5 (DInterval.mul cI rhoI))).hi
  set ckI := DInterval.mul cI (ptDI002 KvS)
  set p_bHi := (if sgnNeg then DInterval.sub (ptDI002 sF_S) ckI else DInterval.add (ptDI002 sF_S) ckI).hi
  set p_q2Lo := (DInterval.mul cI rhoI).lo
  set pmaxS := quadMesh16UpperSInt p_aHi p_bHi p_q2Lo j
  set q_aHi := (DInterval.divNat
    (DInterval.mulNat 5 (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigHiS)) rhoI)) 6).hi
  set q_bHi := if sgnNeg then SInt.negate UvS else UvS
  set q_q2Lo := (DInterval.divNat (ptDI002 glS) 2).lo
  set qmaxS := quadMesh16UpperSInt q_aHi q_bHi q_q2Lo j
  have hpa : KF_S.toReal + CvS.toReal * AstarS.toReal - 5 * CvS.toReal * rhovS.toReal ≤ p_aHi.toReal := by
    dsimp [p_aHi, cI, rhoI]
    have hm := (DInterval.mem_sub
      (DInterval.mem_add (ptDI_mem KF_S) (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem AstarS)))
      (DInterval.mem_mulNat 5 (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem rhovS)))).2
    push_cast at hm
    linarith only [hm, show (5 : ℝ) * (CvS.toReal * rhovS.toReal) =
      5 * CvS.toReal * rhovS.toReal by ring]
  have hpb : sF_S.toReal + (if sgnNeg then (-1 : ℝ) else 1) * CvS.toReal * KvS.toReal ≤ p_bHi.toReal := by
    dsimp [p_bHi, ckI, cI]
    cases sgnNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact (DInterval.mem_add (ptDI_mem sF_S) (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem KvS))).2
    · simp only [↓reduceIte]
      have hm := (DInterval.mem_sub (ptDI_mem sF_S) (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem KvS))).2
      linarith only [hm, show (-1 : ℝ) * CvS.toReal * KvS.toReal = -(CvS.toReal * KvS.toReal) by ring]
  have hpq2 : p_q2Lo.toReal ≤ CvS.toReal * rhovS.toReal :=
    (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem rhovS)).1
  have hqa : (5 / 6 : ℝ) * (3 + sigHiS.toReal) * rhovS.toReal ≤ q_aHi.toReal := by
    dsimp [q_aHi, rhoI]
    have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
    have hm := (DInterval.mem_divNat
      (DInterval.mem_mulNat 5 (DInterval.mem_mul (DInterval.mem_add h3 (ptDI_mem sigHiS))
        (ptDI_mem rhovS))) (by decide : 1 ≤ 6)).2
    push_cast at hm
    linarith only [hm, show (5 : ℝ) * ((3 + sigHiS.toReal) * rhovS.toReal) / 6 =
      (5 / 6 : ℝ) * (3 + sigHiS.toReal) * rhovS.toReal by ring]
  have hqb : (if sgnNeg then (-1 : ℝ) else 1) * UvS.toReal ≤ q_bHi.toReal := by
    dsimp [q_bHi]
    cases sgnNeg
    · simp
    · simp [SInt.toReal_negate]
  have hqq2 : q_q2Lo.toReal ≤ glS.toReal / 2 := by
    dsimp [q_q2Lo]
    simpa using (DInterval.mem_divNat (ptDI_mem glS) (by decide : 1 ≤ 2)).1
  have hphi_step : ∀ phS : SInt,
      SInt.ble (DInterval.add (ptDI002 pmaxS) (DInterval.mul (ptDI002 phS) (ptDI002 qmaxS))).hi
        (DInterval.mul (ptDI002 dCellS)
          (DInterval.add (DInterval.divNat (DInterval.mulNat 5 (ptDI002 phS)) 6)
            (DInterval.mul cI (ptDI002 priceS)))).lo = true →
      pmaxS.toReal + phS.toReal * qmaxS.toReal ≤
        dCellS.toReal * ((5 / 6 : ℝ) * phS.toReal + CvS.toReal * priceS.toReal) := by
    intro phS hble
    have hle := (SInt.ble_iff_toReal_le _ _).mp hble
    have hlhs := (DInterval.mem_add (ptDI_mem pmaxS)
      (DInterval.mem_mul (ptDI_mem phS) (ptDI_mem qmaxS))).2
    have hrhs := (DInterval.mem_mul (ptDI_mem dCellS)
      (DInterval.mem_add
        (DInterval.mem_divNat (DInterval.mem_mulNat 5 (ptDI_mem phS)) (by decide : 1 ≤ 6))
        (DInterval.mem_mul (ptDI_mem CvS) (ptDI_mem priceS)))).1
    push_cast at hrhs
    linarith only [hle, hlhs, hrhs,
      show (5 : ℝ) * phS.toReal / 6 = (5 / 6 : ℝ) * phS.toReal by ring]
  refine ⟨pmaxS.toReal, qmaxS.toReal, fun h hh => ⟨?_, ?_⟩,
    hphi_step philS hok.1, hphi_step phiuS hok.2⟩
  · exact quadMesh16UpperSInt_sound hpa hpb hpq2 h hh
  · exact quadMesh16UpperSInt_sound hqa hqb hqq2 h hh

/-- Structural induction proving `checkPhaseMeshLoops` supplies the `hmesh` hypothesis of
`supportGapDefect_le_of_phase_mesh16`. -/
theorem checkPhaseMeshLoops_sound
    {KF_S sF_S AstarS priceS c0S ccapS rlS ruS glS sigHiS
     kLoS kHiS uloS uhiS dCellS minCPriceLo : SInt}
    (hmin_cp : minCPriceLo.toReal ≤ min (c0S.toReal * priceS.toReal) (ccapS.toReal * priceS.toReal))
    (H : ℝ) :
    ∀ (rem j : Nat) (mesh : List DInterval),
      rem + 1 ≤ mesh.length →
      PhiMeshInv j mesh →
      checkPhaseMeshLoops KF_S sF_S AstarS priceS c0S ccapS rlS ruS glS sigHiS
        kLoS kHiS uloS uhiS dCellS minCPriceLo rem j mesh = true →
      ∀ m : Nat, j ≤ m → m < j + rem →
        ∃ phil phiu : ℝ,
          0 ≤ phil ∧ 0 < (5 / 6 : ℝ) * phil + min (c0S.toReal * priceS.toReal) (ccapS.toReal * priceS.toReal) ∧
          (|H| ∈ Icc ((m : ℝ) / 16) (((m + 1 : Nat) : ℝ) / 16) →
            gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ∈ Icc phil phiu) ∧
          (∀ sgn K_v U_v : ℝ,
            ((sgn = 1 ∧ K_v = kHiS.toReal ∧ U_v = uhiS.toReal) ∨
              (sgn = -1 ∧ K_v = kLoS.toReal ∧ U_v = uloS.toReal)) →
            ∀ C_v ∈ ({c0S.toReal, ccapS.toReal} : Set ℝ),
              ∀ ρ_v ∈ ({rlS.toReal, ruS.toReal} : Set ℝ),
                ∃ pmax qmax : ℝ,
                  (∀ h ∈ Icc ((m : ℝ) / 16) (((m + 1 : Nat) : ℝ) / 16),
                    (KF_S.toReal + C_v * AstarS.toReal - 5 * C_v * ρ_v) +
                      (sF_S.toReal + sgn * C_v * K_v) * h - C_v * ρ_v * h ^ 2 ≤ pmax ∧
                    (5 / 6 : ℝ) * (3 + sigHiS.toReal) * ρ_v + sgn * U_v * h -
                      (glS.toReal / 2) * h ^ 2 ≤ qmax) ∧
                  pmax + phil * qmax ≤ dCellS.toReal * ((5 / 6 : ℝ) * phil + C_v * priceS.toReal) ∧
                  pmax + phiu * qmax ≤ dCellS.toReal * ((5 / 6 : ℝ) * phiu + C_v * priceS.toReal))
  | 0, j, _, _, _, _, m, hjm, hlt => by omega
  | rem' + 1, j, mesh, hlen, hinv, hok, m, hjm, hlt => by
      rcases mesh with _ | ⟨ph_j, _ | ⟨ph_jp1, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · unfold checkPhaseMeshLoops at hok
        dsimp only at hok
        obtain ⟨hden_ok, hok⟩ := guard_false_eq_true hok
        rw [Bool.and_eq_true] at hden_ok
        simp only [forceCountBool_eq] at hok
        obtain ⟨hstep_ok, hok⟩ := guard_pos_eq_true hok
        rcases eq_or_lt_of_le hjm with rfl | hgt
        · -- Current bin `m = j`:
          rw [Bool.and_eq_true] at hstep_ok
          obtain ⟨hokPos, hokNeg⟩ := hstep_ok
          simp only [Bool.and_eq_true] at hokPos hokNeg
          rcases hokPos with ⟨⟨⟨hp00, hp01⟩, hp10⟩, hp11⟩
          rcases hokNeg with ⟨⟨⟨hn00, hn01⟩, hn10⟩, hn11⟩
          have hph_j_mem : ph_j.mem (gaussianPDFReal 0 1 ((j : ℝ) / (16 * Real.sqrt (5 : ℝ)))) := by
            simpa [Nat.add_zero] using hinv 0 (by simp) ph_j rfl
          have hph_jp1_mem : ph_jp1.mem
              (gaussianPDFReal 0 1 (((j + 1 : Nat) : ℝ) / (16 * Real.sqrt (5 : ℝ)))) :=
            hinv 1 (by simp) ph_jp1 rfl
          have hden_pos : 0 < (5 / 6 : ℝ) * ph_jp1.lo.toReal +
              min (c0S.toReal * priceS.toReal) (ccapS.toReal * priceS.toReal) := by
            have hlt0 := sint_blt_zero hden_ok.2
            have hlo := (DInterval.mem_add
              (DInterval.mem_divNat (DInterval.mem_mulNat 5 (ptDI_mem ph_jp1.lo)) (by decide : 1 ≤ 6))
              (ptDI_mem minCPriceLo)).1
            push_cast at hlo
            linarith only [hlt0, hlo, hmin_cp,
              show (5 : ℝ) * ph_jp1.lo.toReal / 6 = (5 / 6 : ℝ) * ph_jp1.lo.toReal by ring]
          refine ⟨ph_jp1.lo.toReal, ph_j.hi.toReal, sint_ble_zero hden_ok.1, hden_pos, ?_, ?_⟩
          · intro hH_bin
            have hsq5_pos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
            have habs_div : |H / Real.sqrt (5 : ℝ)| = |H| / Real.sqrt (5 : ℝ) := by
              rw [abs_div, abs_of_pos hsq5_pos]
            have hub : |H / Real.sqrt (5 : ℝ)| ≤ ((j + 1 : Nat) : ℝ) / (16 * Real.sqrt (5 : ℝ)) := by
              rw [habs_div, show ((j + 1 : Nat) : ℝ) / (16 * Real.sqrt (5 : ℝ)) =
                (((j + 1 : Nat) : ℝ) / 16) / Real.sqrt (5 : ℝ) by ring]
              exact div_le_div_of_nonneg_right hH_bin.2 hsq5_pos.le
            have hlb : (j : ℝ) / (16 * Real.sqrt (5 : ℝ)) ≤ |H / Real.sqrt (5 : ℝ)| := by
              rw [habs_div, show (j : ℝ) / (16 * Real.sqrt (5 : ℝ)) =
                ((j : ℝ) / 16) / Real.sqrt (5 : ℝ) by ring]
              exact div_le_div_of_nonneg_right hH_bin.1 hsq5_pos.le
            have hpdf_abs : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) =
                gaussianPDFReal 0 1 |H / Real.sqrt (5 : ℝ)| := by
              rw [gaussianPDFReal_std_eq (H / Real.sqrt (5 : ℝ)),
                gaussianPDFReal_std_eq |H / Real.sqrt (5 : ℝ)|, sq_abs]
            have hpdf_lo := (gaussianPDFReal_bounds_of_abs_le hub).1
            have hpdf_hi : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ≤
                gaussianPDFReal 0 1 ((j : ℝ) / (16 * Real.sqrt (5 : ℝ))) := by
              rw [hpdf_abs]
              exact (gaussianPDFReal_bounds_of_abs_le
                (x := (j : ℝ) / (16 * Real.sqrt (5 : ℝ)))
                (b := |H / Real.sqrt (5 : ℝ)|)
                (by rwa [abs_of_nonneg (by positivity)])).1
            exact ⟨hph_jp1_mem.1.trans hpdf_lo, hpdf_hi.trans hph_j_mem.2⟩
          · intro sgn K_v U_v hbr C_v hCv ρ_v hρv
            rcases hbr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              rcases hCv with rfl | rfl <;> rcases hρv with rfl | rfl
            · simpa using checkPhaseCornerBin_sound hp00
            · simpa using checkPhaseCornerBin_sound hp01
            · simpa using checkPhaseCornerBin_sound hp10
            · simpa using checkPhaseCornerBin_sound hp11
            · simpa using checkPhaseCornerBin_sound hn00
            · simpa using checkPhaseCornerBin_sound hn01
            · simpa using checkPhaseCornerBin_sound hn10
            · simpa using checkPhaseCornerBin_sound hn11
        · -- Next bins `m ≥ j + 1`:
          have hinv_tail : PhiMeshInv (Nat.add j 1) (ph_jp1 :: rest) := by
            intro k hk d hd
            have hstep := hinv (k + 1) (by simp at hk ⊢; omega) d
              (by simpa [List.getElem?_cons_succ] using hd)
            have hadd : Nat.add j 1 + k = j + (k + 1) := by change (j + 1) + k = j + (k + 1); omega
            rwa [hadd]
          exact checkPhaseMeshLoops_sound hmin_cp H rem' (Nat.add j 1) (ph_jp1 :: rest)
            (by simp at hlen ⊢; omega) hinv_tail hok m
            (by change j + 1 ≤ m; omega) (by change m < (j + 1) + rem'; omega)

/-! ## 5. Active Leaf Soundness (`checkActiveBox4_sound`), Tree Induction, and Stage Soundness -/

set_option maxHeartbeats 2400000 in
/-- Soundness of `checkActiveBox4`: any law `(P, H)` satisfying `InitStageHyp spec P H`
and lying in `box` satisfies `InitStageOut spec P H`. -/
theorem checkActiveBox4_sound {spec : InitStageSpec} {g : InitGlobalDI}
    (hg : InitGlobalSound spec g) {box : Box4} {cells_h : Nat} {d_cell : URat}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : InitStageHyp spec P H)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hact : checkActiveBox4 g box cells_h d_cell = true) :
    InitStageOut spec P H := by
  have hP := hhyp.std
  unfold checkActiveBox4 at hact
  obtain ⟨hhdr, hact⟩ := guard_false_eq_true hact
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨hbv, hdcell_v⟩, hch_ge1_b⟩, hch_le49_b⟩
  have hcells_pos : 1 ≤ cells_h := Nat.le_of_ble_eq_true hch_ge1_b
  have hcells_le49 : cells_h ≤ 49 := Nat.le_of_ble_eq_true hch_le49_b
  obtain ⟨hdTgt_ok, hact⟩ := guard_false_eq_true hact
  obtain ⟨hρ, hβ, hγ, hm, ha0, ha1, hb0, hb1⟩ := box_signwise_scalar_bounds hP hbv hmem
  set oneI := DInterval.ofNat 1
  set rlS := (DInterval.ofURat box.rl).lo
  set ruS := (DInterval.ofURat box.ru).hi
  set blS := (DInterval.ofSRat box.bl).lo
  set buS := (DInterval.ofSRat box.bu).hi
  set glS := (DInterval.ofSRat box.gl).lo
  set guS := (DInterval.ofSRat box.gu).hi
  set mlS := (DInterval.ofURat box.ml).lo
  set muS := (DInterval.ofURat box.mu).hi
  have hone : oneI.mem (1 : ℝ) := by simpa [oneI] using DInterval.mem_ofNat 1
  obtain ⟨hbox_ok, hact⟩ := guard_false_eq_true hact
  simp only [Bool.and_eq_true] at hbox_ok
  rcases hbox_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_pos_b, _⟩, _⟩, _⟩, hml_pos_b⟩, _⟩, hRp_pg⟩, hRn_pg⟩, _⟩, hsq5_pg⟩
  have hrl_pos := sint_blt_zero hrl_pos_b
  have hml_pos := sint_blt_zero hml_pos_b
  set asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
  set asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
  set asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
  set asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
  set bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
  set bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
  set bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
  set bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
  set DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
  set DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
  set denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
  set denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
  obtain ⟨hhk_ok, hact⟩ := guard_false_eq_true hact
  simp only [Bool.and_eq_true] at hhk_ok
  rcases hhk_ok with ⟨⟨⟨⟨⟨hasu0_b, hasu1_b⟩, hDU0_b⟩, hDU1_b⟩, hdm0_b⟩, hdm1_b⟩
  set pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
  set den_hk0 := DInterval.mul g.RposI (ptDI002 DU0I.hi)
  set ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
  set den_hk1 := DInterval.mul g.RnegI (ptDI002 DU1I.hi)
  obtain ⟨hdenhk_ok, hact⟩ := guard_false_eq_true hact
  rw [Bool.and_eq_true] at hdenhk_ok
  set pl_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RposI)
    (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
  set plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
  set ql_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RnegI)
    (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
  set qlS := SInt.max ql_cs ql_hk
  set puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
  -- Probability bounds `p ∈ [plS.toReal, puS.toReal]`:
  have hpb_raw : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
    have hpb0 := box_prob_bounds_sound hg hP hhyp.prob_mem hhyp.supp_mem hm ha0 ha1 hb0 hb1
      hml_pos.le (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
      (sint_blt_zero hDU0_b) (sint_blt_zero hDU1_b) hRp_pg hRn_pg
    dsimp only at hpb0
    have hd0 : (DInterval.mul g.RposI (ptDI002 DU0I.hi)).posGuard = true := hdenhk_ok.1
    have hd1 : (DInterval.mul g.RnegI (ptDI002 DU1I.hi)).posGuard = true := hdenhk_ok.2
    dsimp only [plS, pl_cs, pl_hk, num_hk0, den_hk0, DU0I,
      puS, oneI, qlS, ql_cs, ql_hk, num_hk1, den_hk1, DU1I] at hd0 hd1 ⊢
    simpa only [hd0, hd1, ↓reduceIte] using hpb0
  obtain ⟨hplpu_ok, hact⟩ := guard_false_eq_true hact
  simp only [Bool.and_eq_true] at hplpu_ok
  have hpl_pos := sint_blt_zero hplpu_ok.1.1
  have hpu_lt1 : puS.toReal < 1 := by
    have h := (SInt.blt_iff_toReal_lt _ _).mp hplpu_ok.1.2
    rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at h
  -- Fourth & fifth moments (`c4u0S, c4u1S, McS, etacS`):
  obtain ⟨hc4u0, hc4u1, hMrad_le, hM4_Mc⟩ := box_fourthMoment_le_McS hg hP hhyp.supp_mem
    hρ hγ hm ha0 ha1 hb0 hb1 (sint_blt_zero hdm0_b) (sint_blt_zero hdm1_b)
  set DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
  set DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
  set corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
  set corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
  set c4u0S := (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi
  set c4u1S := (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi
  set MradS := SInt.min (DInterval.mul g.RposI (ptDI002 ruS)).hi
    (DInterval.add oneI (DInterval.mul g.K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
  set diffRI := DInterval.sub g.RposI g.RnegI
  obtain ⟨_hdiff_nn, hact⟩ := guard_false_eq_true hact
  set Mc_hankS := (DInterval.sub
    (DInterval.divNat
      (DInterval.add (DInterval.mul (DInterval.add g.RposI g.RnegI) (ptDI002 ruS))
        (DInterval.mul diffRI (ptDI002 guS))) 2)
    (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
  set McS := SInt.min MradS Mc_hankS
  obtain ⟨hMc3_b, hact⟩ := guard_false_eq_true hact
  have hMc3 : McS.toReal < 3 := by
    have h := (SInt.blt_iff_toReal_lt _ _).mp hMc3_b
    rwa [DInterval.toReal_ofNat_lo, Nat.cast_ofNat] at h
  have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R_pos.toReal := by
    filter_upwards [hhyp.supp_mem] with x hx
    exact abs_le.mpr ⟨by linarith only [hx.1, hg.Rneg_le_Rpos], hx.2⟩
  have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
  have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
  set corr5_0S := (DInterval.divPos
    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo)))
    (ptDI002 DU0I.hi)).lo
  set corr5_1S := (DInterval.divPos
    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo)))
    (ptDI002 DU1I.hi)).lo
  set eta_radS := SInt.min (DInterval.mul g.RposI (ptDI002 MradS)).hi
    (DInterval.add oneI (DInterval.mul g.K5I (DInterval.sub (ptDI002 ruS) oneI))).hi
  set eta_hankS := (DInterval.sub
    (DInterval.add (DInterval.mul g.RposI (ptDI002 c4u0S)) (DInterval.mul g.RnegI (ptDI002 c4u1S)))
    (DInterval.add (ptDI002 corr5_0S) (ptDI002 corr5_1S))).hi
  set etacS := SInt.min eta_radS (SInt.min (DInterval.mul g.RposI (ptDI002 McS)).hi eta_hankS)
  have hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal := by
    have hRpos_nn : 0 ≤ spec.R_pos.toReal := by linarith only [hg.Rneg_ge1, hg.Rneg_le_Rpos]
    -- Radial M5 bound:
    have hM5_rad : fifthAbsoluteMoment P ≤ eta_radS.toReal := by
      have hm5 := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp_sym hρ.2
      unfold compensatedRadialM5 at hm5
      dsimp [eta_radS]; rw [SInt.toReal_min]
      have h1 : spec.R_pos.toReal * compensatedRadialM4 spec.R_pos.toReal ruS.toReal ≤
          (DInterval.mul g.RposI (ptDI002 MradS)).hi.toReal :=
        (mul_le_mul_of_nonneg_left hMrad_le hRpos_nn).trans
          (DInterval.mem_mul hg.Rpos_mem (ptDI_mem MradS)).2
      have h2 := (DInterval.mem_add hone (DInterval.mem_mul hg.K5_mem
        (DInterval.mem_sub (ptDI_mem ruS) hone))).2
      exact hm5.trans (min_le_min h1 h2)
    -- `R_+ * M_4` bound:
    have hM5_RMc : fifthAbsoluteMoment P ≤ (DInterval.mul g.RposI (ptDI002 McS)).hi.toReal := by
      have hle1 : fifthAbsoluteMoment P ≤ spec.R_pos.toReal * fourthMoment P := by
        unfold fifthAbsoluteMoment fourthMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h5 (h4.const_mul spec.R_pos.toReal) ?_
        filter_upwards [hsupp_sym] with x hx
        have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
          have hs : |x| ^ 2 = x ^ 2 := sq_abs x
          calc |x| ^ 5 = |x| * (|x| ^ 2) ^ 2 := by ring
            _ = |x| * (x ^ 2) ^ 2 := by rw [hs]
            _ = |x| * x ^ 4 := by ring
        rw [hx5]; exact mul_le_mul_of_nonneg_right hx (by positivity)
      exact (hle1.trans (mul_le_mul_of_nonneg_left hM4_Mc hRpos_nn)).trans
        (DInterval.mem_mul hg.Rpos_mem (ptDI_mem McS)).2
    -- Signwise Hankel M5 bound:
    have hM5_hk : fifthAbsoluteMoment P ≤ eta_hankS.toReal := by
      have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ spec.R_pos.toReal := by
        filter_upwards [hhyp.supp_mem] with x hx _; exact hx.2
      have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ spec.R_neg.toReal := by
        filter_upwards [hhyp.supp_mem] with x hx _; linarith only [hx.1]
      have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
      have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
      have hDU0_pg : (ptDI002 DU0I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zero hDU0_b)
      have hDU1_pg : (ptDI002 DU1I.hi).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zero hDU1_b)
      have hDU0_ge := (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem asu0S)) (ptDI_mem bsl0S)).2
      have hDU1_ge := (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem asu1S)) (ptDI_mem bsl1S)).2
      have hcorr5_0 : corr5_0S.toReal ≤
          (max 0 (spec.R_pos.toReal * bsl0S.toReal - c4u0S.toReal)) ^ 2 / DU0I.hi.toReal := by
        set d5_0 := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo
        have hdl : d5_0.toReal ≤ max 0 (spec.R_pos.toReal * bsl0S.toReal - c4u0S.toReal) := by
          dsimp [d5_0]; rw [SInt.toReal_maxZero]
          exact max_le_max le_rfl
            (DInterval.mem_sub (DInterval.mem_mul hg.Rpos_mem (ptDI_mem bsl0S)) (ptDI_mem c4u0S)).1
        have hsq := pow_le_pow_left₀ (by dsimp [d5_0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
        exact (DInterval.mem_divPos hDU0_pg (DInterval.mem_sq (ptDI_mem d5_0))
          (ptDI_mem DU0I.hi)).1.trans (div_le_div_of_nonneg_right hsq (sint_blt_zero hDU0_b).le)
      have hcorr5_1 : corr5_1S.toReal ≤
          (max 0 (spec.R_neg.toReal * bsl1S.toReal - c4u1S.toReal)) ^ 2 / DU1I.hi.toReal := by
        set d5_1 := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo
        have hdl : d5_1.toReal ≤ max 0 (spec.R_neg.toReal * bsl1S.toReal - c4u1S.toReal) := by
          dsimp [d5_1]; rw [SInt.toReal_maxZero]
          exact max_le_max le_rfl
            (DInterval.mem_sub (DInterval.mem_mul hg.Rneg_mem (ptDI_mem bsl1S)) (ptDI_mem c4u1S)).1
        have hsq := pow_le_pow_left₀ (by dsimp [d5_1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
        exact (DInterval.mem_divPos hDU1_pg (DInterval.mem_sq (ptDI_mem d5_1))
          (ptDI_mem DU1I.hi)).1.trans (div_le_div_of_nonneg_right hsq (sint_blt_zero hDU1_b).le)
      have hc5_0 := hhk0.2.2.2.2.2.2 DU0I.hi.toReal c4u0S.toReal corr5_0S.toReal
        (sint_blt_zero hDU0_b) hDU0_ge hc4u0 hcorr5_0
      have hc5_1 := hhk1.2.2.2.2.2.2 DU1I.hi.toReal c4u1S.toReal corr5_1S.toReal
        (sint_blt_zero hDU1_b) hDU1_ge hc4u1 hcorr5_1
      have hsum5 := (posFifthMoment_add_negFifthMoment h5).symm
      have hdi := (DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_mul hg.Rpos_mem (ptDI_mem c4u0S))
          (DInterval.mem_mul hg.Rneg_mem (ptDI_mem c4u1S)))
        (DInterval.mem_add (ptDI_mem corr5_0S) (ptDI_mem corr5_1S))).2
      linarith only [hsum5, hc5_0, hc5_1, hdi]
    change fifthAbsoluteMoment P ≤
      (SInt.min eta_radS (SInt.min (DInterval.mul g.RposI (ptDI002 McS)).hi eta_hankS)).toReal
    rw [SInt.toReal_min eta_radS, SInt.toReal_min _ eta_hankS]
    exact le_min hM5_rad (le_min hM5_RMc hM5_hk)
  -- Paired Fourier `KF_S` and `sF_S`:
  set g_abs_loS := SInt.maxZero (SInt.max glS (SInt.negate guS))
  set g_abs_hiS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
  set RgDiffI := DInterval.sub g.RposI (ptDI002 g_abs_hiS)
  obtain ⟨hrg_ok, hact⟩ := guard_false_eq_true hact
  simp only [Bool.and_eq_true] at hrg_ok
  rcases hrg_ok with ⟨⟨⟨hg2_b, hR2g_b⟩, hg37_b⟩, hRg_pg⟩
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
    rw [DInterval.toReal_ofNat_lo, Nat.cast_ofNat] at hlt
    exact (DInterval.mem_sq (ptDI_mem g_abs_hiS)).2.trans_lt hlt
  have hR2g_lt : 2 * g_abs_hiS.toReal < spec.R_pos.toReal := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hR2g_b
    have hm2 := (DInterval.mem_mulNat 2 (ptDI_mem g_abs_hiS)).2
    push_cast at hm2
    exact (hm2.trans_lt hlt).trans_le hg.Rpos_mem.1
  have hg_37 : g_abs_hiS.toReal ≤ 37 / 20 := by
    have hle := (SInt.ble_iff_toReal_le _ _).mp hg37_b
    have hm37 := (DInterval.mem_ofURat (q := ⟨37, 20⟩) (by decide)).1
    unfold URat.toReal at hm37; norm_num at hm37
    exact hle.trans hm37
  have hRg_mem : RgDiffI.mem (spec.R_pos.toReal - g_abs_hiS.toReal) :=
    DInterval.mem_sub hg.Rpos_mem (ptDI_mem g_abs_hiS)
  set A_lowI := DInterval.divNat (DInterval.sub (DInterval.ofNat 2) (DInterval.sq (ptDI002 g_abs_loS))) 24
  set tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptDI002 McS))
  set tStarQuotI := DInterval.divPos tenSub2M (DInterval.mulNat 2 RgDiffI)
  set tStarI : DInterval := ⟨SInt.min g_abs_hiS tStarQuotI.lo, SInt.min g_abs_hiS tStarQuotI.hi⟩
  set Z_linI := DInterval.add (ptDI002 etacS) (DInterval.mulNat 10 (ptDI002 g_abs_hiS))
  set Z_quadI := DInterval.sub
    (DInterval.add (DInterval.mul g.RposI (DInterval.sub (ptDI002 McS) oneI))
      (DInterval.mul tenSub2M tStarI))
    (DInterval.mul RgDiffI (DInterval.sq tStarI))
  set Z_lowI := DInterval.divNat ⟨SInt.min Z_linI.lo Z_quadI.lo, SInt.min Z_linI.hi Z_quadI.hi⟩ 120
  set g2I := DInterval.sq (ptDI002 g_abs_hiS)
  set M6_linI := DInterval.mul g.RposI (ptDI002 etacS)
  set M6_quadI := DInterval.add
    (DInterval.add (DInterval.add oneI (DInterval.mulNat 3 g2I)) (DInterval.sq g2I))
    (DInterval.mul
      (DInterval.add
        (DInterval.add (DInterval.sq g.RposI)
          (DInterval.mulNat 2 (DInterval.mul g.RposI (ptDI002 g_abs_hiS))))
        (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
      (DInterval.sub (DInterval.sub (ptDI002 McS) oneI) (DInterval.sq (ptDI002 g_abs_loS))))
  set M6I : DInterval := ⟨SInt.min M6_linI.lo M6_quadI.lo, SInt.min M6_linI.hi M6_quadI.hi⟩
  set E_lowI := DInterval.add
    (DInterval.add (DInterval.divNat M6I 720) (DInterval.divNat g2I 72))
    (DInterval.divNat
      (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat g2I 144)) 3) 5)
  set B_lowI := DInterval.add A_lowI (DInterval.add (DInterval.divNat Z_lowI 2) (DInterval.divNat E_lowI 4))
  set L0I := DInterval.mul (ptDI002 sqrt5DI.hi)
    (DInterval.add
      (DInterval.add
        (DInterval.mulNat 5 (DInterval.mul Z_lowI g.lg2_nm1I))
        (DInterval.divNat
          (DInterval.mulNat 10 (DInterval.mul (DInterval.mul A_lowI (ptDI002 g_abs_hiS)) g.lg4_nm1I)) 3))
      (DInterval.divNat
        (DInterval.mulNat 125 (DInterval.mul (DInterval.pow (ptDI002 g_abs_hiS) 3) g.lg6_nI)) 1296))
  set LHI := DInterval.mul (ptDI002 sqrt5DI.hi)
    (DInterval.add
      (DInterval.mulNat 5 (DInterval.mul A_lowI g.lg2_nm1I))
      (DInterval.divNat (DInterval.mulNat 25 (DInterval.mul g2I g.lg4_nI)) 72))
  set L2I := DInterval.mulNat 5
    (DInterval.add
      (DInterval.mulNat 5 (DInterval.mul E_lowI g.lg3_nm1I))
      (DInterval.mulNat 10 (DInterval.mul (DInterval.sq B_lowI) g.lg5_minI)))
  set KF_S := (DInterval.mul (ptDI002 g.cpiS)
    (DInterval.add (DInterval.add L0I g.ihighI)
      (DInterval.divPos L2I (ptDI002 sqrt5DI.lo)))).hi
  set sF_S := (DInterval.mul (ptDI002 g.cpiS) LHI).hi
  have hF_rem : |fourierRemainderE P 5 H| ≤ KF_S.toReal + sF_S.toReal * |H| := by
    clear hact
    clear_value oneI DL0_lo DL1_lo corr0S corr1S MradS diffRI Mc_hankS McS
    clear_value corr5_0S corr5_1S eta_radS eta_hankS etacS
    clear_value g_abs_loS g_abs_hiS
    have hlgm := fiveToNineLGMCaps_sound (n := 5) (by decide) (by decide)
    dsimp only at hlgm
    have hsq5_pos : 0 < sqrt5DI.lo.toReal := (DInterval.posGuard_iff sqrt5DI).mp hsq5_pg
    have hf := hP.abs_fourierRemainderE_five_le_paired_of_moments
      hsupp_sym hM4_Mc hMc3 hM5_etac hg_lo_nn hg_lo_le hg_hi_ge hg2_lt2 hR2g_lt hg_37
      hhyp.high_le hg.cpi_ge hsq5_pos mem_sqrt5DI.1 mem_sqrt5DI.2
      hlgm.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.1
      hlgm.2.2.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.2.2.1 hlgm.2.2.2.2.2.2.2.2.2.2.2 H
    dsimp only at hf
    have h2 : (DInterval.ofNat 2).mem (2 : ℝ) := by simpa using DInterval.mem_ofNat 2
    have h10 : (DInterval.ofNat 10).mem (10 : ℝ) := by simpa using DInterval.mem_ofNat 10
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm_h := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      unfold URat.toReal at hm_h; norm_num at hm_h; exact hm_h
    have hA_mem : A_lowI.mem ((2 - g_abs_loS.toReal ^ 2) / 24) := by
      have hm_a := DInterval.mem_divNat
        (DInterval.mem_sub h2 (DInterval.mem_sq (ptDI_mem g_abs_loS))) (by decide : 1 ≤ 24)
      rw [Nat.cast_ofNat] at hm_a; exact hm_a
    have h10m2M_mem : tenSub2M.mem (10 - 2 * McS.toReal) := by
      have hm_t := DInterval.mem_sub h10 (DInterval.mem_mulNat 2 (ptDI_mem McS))
      rw [Nat.cast_ofNat] at hm_t; exact hm_t
    have h2Rg_pg : (DInterval.mulNat 2 RgDiffI).posGuard = true := by
      rw [DInterval.posGuard_iff]
      have hrg_lo_pos := (DInterval.posGuard_iff RgDiffI).mp hRg_pg
      have hexact : (DInterval.mulNat 2 RgDiffI).lo.toReal = 2 * RgDiffI.lo.toReal := by
        unfold DInterval.mulNat SInt.toReal SInt.toInt
        cases RgDiffI.lo with
        | mk ng mg =>
          cases ng <;> simp
          · ring
          · rcases mg with _ | m'
            · simp
            · simp; ring
      linarith only [hexact, hrg_lo_pos]
    have htStar_mem : tStarI.mem
        (min g_abs_hiS.toReal ((10 - 2 * McS.toReal) / (2 * (spec.R_pos.toReal - g_abs_hiS.toReal)))) := by
      have h2Rg_mem := DInterval.mem_mulNat 2 hRg_mem
      rw [Nat.cast_ofNat] at h2Rg_mem
      exact mem_minDI (ptDI_mem g_abs_hiS) (DInterval.mem_divPos h2Rg_pg h10m2M_mem h2Rg_mem)
    clear_value tenSub2M tStarQuotI tStarI
    have hZ_mem : Z_lowI.mem (pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal) := by
      unfold pairedRectZ
      have hm10 := DInterval.mem_mulNat 10 (ptDI_mem g_abs_hiS)
      rw [Nat.cast_ofNat] at hm10
      have hmZ := DInterval.mem_divNat
        (mem_minDI (DInterval.mem_add (ptDI_mem etacS) hm10)
          (DInterval.mem_sub
            (DInterval.mem_add (DInterval.mem_mul hg.Rpos_mem (DInterval.mem_sub (ptDI_mem McS) hone))
              (DInterval.mem_mul h10m2M_mem htStar_mem))
            (DInterval.mem_mul hRg_mem (DInterval.mem_sq htStar_mem))))
        (by decide : 1 ≤ 120)
      rw [Nat.cast_ofNat] at hmZ
      exact hmZ
    clear_value Z_linI Z_quadI Z_lowI
    have hg2_mem : g2I.mem (g_abs_hiS.toReal ^ 2) := DInterval.mem_sq (ptDI_mem g_abs_hiS)
    have hM6_mem : M6I.mem
        (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal) := by
      unfold pairedRectM6
      have hq4 : (g_abs_hiS.toReal ^ 2) ^ 2 = g_abs_hiS.toReal ^ 4 := by ring
      have hquad := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_add hone (DInterval.mem_mulNat 3 hg2_mem))
          (DInterval.mem_sq hg2_mem))
        (DInterval.mem_mul
          (DInterval.mem_add
            (DInterval.mem_add (DInterval.mem_sq hg.Rpos_mem)
              (DInterval.mem_mulNat 2 (DInterval.mem_mul hg.Rpos_mem (ptDI_mem g_abs_hiS))))
            (DInterval.mem_add (DInterval.mem_mulNat 3 hg2_mem) h2))
          (DInterval.mem_sub (DInterval.mem_sub (ptDI_mem McS) hone)
            (DInterval.mem_sq (ptDI_mem g_abs_loS))))
      push_cast at hquad
      rw [hq4] at hquad
      have hid_r : (spec.R_pos.toReal ^ 2 + 2 * (spec.R_pos.toReal * g_abs_hiS.toReal)) +
          (3 * g_abs_hiS.toReal ^ 2 + 2) =
          spec.R_pos.toReal ^ 2 + 2 * spec.R_pos.toReal * g_abs_hiS.toReal +
            3 * g_abs_hiS.toReal ^ 2 + 2 := by ring
      rw [hid_r] at hquad
      exact mem_minDI (DInterval.mem_mul hg.Rpos_mem (ptDI_mem etacS)) hquad
    clear_value g2I M6_linI M6_quadI M6I
    have hE_mem : E_lowI.mem
        (pairedLowE (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
          g_abs_hiS.toReal) := by
      unfold pairedLowE
      have hmE := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_divNat hM6_mem (by decide : 1 ≤ 720))
          (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 72)))
        (DInterval.mem_divNat
          (DInterval.mem_pow (DInterval.mem_add hhalf (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 144))) 3)
          (by decide : 1 ≤ 5))
      push_cast at hmE
      exact hmE
    clear_value E_lowI
    have hB_mem : B_lowI.mem
        (pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
          (pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal)
          (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
          g_abs_hiS.toReal) := by
      unfold pairedLowB
      have hmB := DInterval.mem_add hA_mem
        (DInterval.mem_add (DInterval.mem_divNat hZ_mem (by decide : 1 ≤ 2))
          (DInterval.mem_divNat hE_mem (by decide : 1 ≤ 4)))
      push_cast at hmB
      rwa [← add_assoc] at hmB
    clear_value A_lowI B_lowI
    have hL0_mem := DInterval.mem_mul (ptDI_mem sqrt5DI.hi)
      (DInterval.mem_add
        (DInterval.mem_add
          (DInterval.mem_mulNat 5 (DInterval.mem_mul hZ_mem hg.lg2_mem))
          (DInterval.mem_divNat
            (DInterval.mem_mulNat 10
              (DInterval.mem_mul (DInterval.mem_mul hA_mem (ptDI_mem g_abs_hiS)) hg.lg4_1_mem))
            (by decide : 1 ≤ 3)))
        (DInterval.mem_divNat
          (DInterval.mem_mulNat 125
            (DInterval.mem_mul (DInterval.mem_pow (ptDI_mem g_abs_hiS) 3) hg.lg6_mem))
          (by decide : 1 ≤ 1296)))
    have hLH_mem := DInterval.mem_mul (ptDI_mem sqrt5DI.hi)
      (DInterval.mem_add
        (DInterval.mem_mulNat 5 (DInterval.mem_mul hA_mem hg.lg2_mem))
        (DInterval.mem_divNat (DInterval.mem_mulNat 25 (DInterval.mem_mul hg2_mem hg.lg4_mem))
          (by decide : 1 ≤ 72)))
    have hL2_mem := DInterval.mem_mulNat 5
      (DInterval.mem_add
        (DInterval.mem_mulNat 5 (DInterval.mem_mul hE_mem hg.lg3_mem))
        (DInterval.mem_mulNat 10 (DInterval.mem_mul (DInterval.mem_sq hB_mem) hg.lg5_mem)))
    have hsq5_lo_pg : (ptDI002 sqrt5DI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hsq5_pos
    have hKF_hi := (DInterval.mem_mul (ptDI_mem g.cpiS)
      (DInterval.mem_add (DInterval.mem_add hL0_mem hg.ihigh_mem)
        (DInterval.mem_divPos hsq5_lo_pg hL2_mem (ptDI_mem sqrt5DI.lo)))).2
    have hsF_hi := (DInterval.mem_mul (ptDI_mem g.cpiS) hLH_mem).2
    push_cast at hKF_hi hsF_hi
    have hid_L0 : sqrt5DI.hi.toReal *
        (5 * (pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal *
            (fiveToNineLGMCaps 5).lg2_nm1.toReal) +
          10 * (((2 - g_abs_loS.toReal ^ 2) / 24 * g_abs_hiS.toReal) *
            (fiveToNineLGMCaps 5).lg4_nm1.toReal) / 3 +
          125 * (g_abs_hiS.toReal ^ 3 * (fiveToNineLGMCaps 5).lg6_n.toReal) / 1296) =
        sqrt5DI.hi.toReal *
        (5 * pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal *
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
            (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
            g_abs_hiS.toReal * (fiveToNineLGMCaps 5).lg3_nm1.toReal) +
          10 * (pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
              (pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal)
              (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
              g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg5_min.toReal)) =
        5 * (5 * pairedLowE
            (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
            g_abs_hiS.toReal * (fiveToNineLGMCaps 5).lg3_nm1.toReal +
          10 * pairedLowB ((2 - g_abs_loS.toReal ^ 2) / 24)
              (pairedRectZ spec.R_pos.toReal McS.toReal etacS.toReal g_abs_hiS.toReal)
              (pairedRectM6 spec.R_pos.toReal McS.toReal etacS.toReal g_abs_loS.toReal g_abs_hiS.toReal)
              g_abs_hiS.toReal ^ 2 * (fiveToNineLGMCaps 5).lg5_min.toReal) := by ring
    rw [hid_L0, hid_L2] at hKF_hi
    rw [hid_LH] at hsF_hi
    have hsF_mul := mul_le_mul_of_nonneg_right hsF_hi (abs_nonneg H)
    linarith only [hf, hKF_hi, hsF_mul]
  obtain ⟨hsF_b, hact⟩ := guard_false_eq_true hact
  have hsF_nn : 0 ≤ sF_S.toReal := sint_ble_zero hsF_b
  -- `k1Moment P ∈ [kLoS, kHiS]` and `supportGapOmega P ∈ [uloS, uhiS]`:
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
  set uhiS := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI002 McS)) 3)
    (DInterval.ofURat ⟨1, 2⟩)).hi
  have hk1_mem : k1Moment P ∈ Icc kLoS.toReal kHiS.toReal := by
    have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ spec.R_pos.toReal := by
      filter_upwards [hhyp.supp_mem] with x hx _; exact hx.2
    have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ spec.R_neg.toReal := by
      filter_upwards [hhyp.supp_mem] with x hx _; linarith only [hx.1]
    have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
    have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
    have hasu0_pg : (ptDI002 asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zero hasu0_b)
    have hasu1_pg : (ptDI002 asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr (sint_blt_zero hasu1_b)
    have hc4lo0_le : c4lo0S.toReal ≤ posFourthMoment P := by
      dsimp [c4lo0S]; cases hbsl0 : SInt.ble SInt.zero bsl0S
      · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
        exact integral_nonneg fun _ => by positivity
      · simp only [↓reduceIte]
        exact (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptDI_mem bsl0S))
          (ptDI_mem asu0S)).1.trans (hhk0.2.2.2.1 (sint_ble_zero hbsl0) (sint_blt_zero hasu0_b))
    have hc4lo1_le : c4lo1S.toReal ≤ negFourthMoment P := by
      dsimp [c4lo1S]; cases hbsl1 : SInt.ble SInt.zero bsl1S
      · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
        exact integral_nonneg fun _ => by positivity
      · simp only [↓reduceIte]
        exact (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptDI_mem bsl1S))
          (ptDI_mem asu1S)).1.trans (hhk1.2.2.2.1 (sint_ble_zero hbsl1) (sint_blt_zero hasu1_b))
    have hsf_eq := (posFourthMoment_sub_negFourthMoment h4).symm
    have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hrl_pos.le.trans hρ.1
    have hrg_lo : rg_loS.toReal ≤ thirdAbsoluteMoment P * thirdSignedMoment P := by
      dsimp [rg_loS]; rw [SInt.toReal_min]
      have h1 := (DInterval.mem_mul (ptDI_mem rlS) (ptDI_mem glS)).1
      have h2 := (DInterval.mem_mul (ptDI_mem ruS) (ptDI_mem glS)).1
      have hm1 : thirdAbsoluteMoment P * glS.toReal ≤ thirdAbsoluteMoment P * thirdSignedMoment P :=
        mul_le_mul_of_nonneg_left hγ.1 hρ_nn
      by_cases hgl0 : 0 ≤ glS.toReal
      · exact (min_le_left _ _).trans (h1.trans ((mul_le_mul_of_nonneg_right hρ.1 hgl0).trans hm1))
      · exact (min_le_right _ _).trans (h2.trans
          ((mul_le_mul_of_nonpos_right hρ.2 (not_le.mp hgl0).le).trans hm1))
    have hrg_hi : thirdAbsoluteMoment P * thirdSignedMoment P ≤ rg_hiS.toReal := by
      dsimp [rg_hiS]; rw [SInt.toReal_max]
      have h1 := (DInterval.mem_mul (ptDI_mem rlS) (ptDI_mem guS)).2
      have h2 := (DInterval.mem_mul (ptDI_mem ruS) (ptDI_mem guS)).2
      have hm1 : thirdAbsoluteMoment P * thirdSignedMoment P ≤ thirdAbsoluteMoment P * guS.toReal :=
        mul_le_mul_of_nonneg_left hγ.2 hρ_nn
      by_cases hgu0 : 0 ≤ guS.toReal
      · exact hm1.trans ((mul_le_mul_of_nonneg_right hρ.2 hgu0).trans (h2.trans (le_max_right _ _)))
      · exact hm1.trans ((mul_le_mul_of_nonpos_right hρ.1 (not_le.mp hgu0).le).trans
          (h1.trans (le_max_left _ _)))
    have hkLo_le := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_sub (ptDI_mem c4lo0S) (ptDI_mem c4u1S))
        (DInterval.mem_mulNat 3 (ptDI_mem buS)))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3 (ptDI_mem rg_hiS)) (by decide : 1 ≤ 2))).1
    have hkHi_ge := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_sub (ptDI_mem c4u0S) (ptDI_mem c4lo1S))
        (DInterval.mem_mulNat 3 (ptDI_mem blS)))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3 (ptDI_mem rg_loS)) (by decide : 1 ≤ 2))).2
    push_cast at hkLo_le hkHi_ge
    unfold k1Moment k1FromMoments
    exact ⟨by linarith only [hkLo_le, hsf_eq, hc4lo0_le, hc4u1, hβ.2, hrg_hi],
      by linarith only [hkHi_ge, hsf_eq, hc4u0, hc4lo1_le, hβ.1, hrg_lo]⟩
  have hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal := by
    clear hact
    clear_value DL0_lo DL1_lo corr0S corr1S MradS diffRI Mc_hankS McS
    clear_value corr5_0S corr5_1S eta_radS eta_hankS etacS
    obtain ⟨hol, hou⟩ := hP.supportGapOmega_bounds h4 hM4_Mc
    have hulo : uloS.toReal ≤ -(1 / 2 : ℝ) := by
      have hm_u := (DInterval.mem_ofSRat (q := ⟨true, 1, 2⟩) (by decide)).1
      simpa [SRat.toReal] using hm_u
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm_h := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      unfold URat.toReal at hm_h; norm_num at hm_h; exact hm_h
    have huhi := (DInterval.mem_sub
      (DInterval.mem_divNat (DInterval.mem_mulNat 2 (ptDI_mem McS)) (by decide : 1 ≤ 3)) hhalf).2
    push_cast at huhi
    exact ⟨hulo.trans hol, hou.trans huhi⟩
  -- Constant-term bounds (`AconstS` and `AstarS - priceS * D`):
  obtain ⟨hdist0, hdist_le⟩ := box_dist_le_abs_diff hrl_pos.le hρ hβ hγ
  set rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
    (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
  set rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
    (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
  set distS := SInt.maxZero (SInt.max
    (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
    (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
  set lossValI := DInterval.divNat (DInterval.sq (ptDI002 distS)) 4
  set gamPotI := DInterval.divNat (DInterval.sq (DInterval.sub g.RnegI (ptDI002 rlS))) 8
  set JhS := SInt.min (DInterval.add (ptDI002 ruS) (DInterval.mulNat 2 (ptDI002 muS))).hi
    (DInterval.divNat
      (DInterval.sub (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS))
        (ptDI002 glS)) 3).hi
  set JgHiS := (DInterval.add (ptDI002 JhS) (ptDI002 guS)).hi
  set bjS := SInt.max
    (SInt.max
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 blS) (ptDI002 glS))) 2).hi
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 blS) (ptDI002 JgHiS))) 2).hi)
    (SInt.max
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 buS) (ptDI002 glS))) 2).hi
      (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 buS) (ptDI002 JgHiS))) 2).hi)
  set chargeUnlicS := (DInterval.add
    (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul gamPotI (DInterval.sub (ptDI002 ruS) (ptDI002 glS)))) 2)
    (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (DInterval.sq (ptDI002 ruS)) (ptDI002 JhS))) 8)).hi
  have hJh_ge : supportGapJ P ≤ JhS.toReal := by
    dsimp [JhS]; rw [SInt.toReal_min]
    refine le_min ?_ ?_
    · have h1 := hP.supportGapJ_bounds.2.1
      have hdi := (DInterval.mem_add (ptDI_mem ruS) (DInterval.mem_mulNat 2 (ptDI_mem muS))).2
      push_cast at hdi
      linarith only [h1, hρ.2, hm.2, hdi]
    · have hD_nn : 0 ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
          3 * supportGapJ P := hP.supportGapDefect_nonneg
      have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
      have hdi := (DInterval.mem_divNat
        (DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_add h3 (ptDI_mem sigma10DI.hi)) (ptDI_mem ruS))
          (ptDI_mem glS)) (by decide : 1 ≤ 3)).2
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
      have hdi := (DInterval.mem_add (ptDI_mem JhS) (ptDI_mem guS)).2
      linarith only [hJh_ge, hγ.2, hdi]
    have hc_mem : ∀ b_s jg_s : SInt,
        (3 / 2) * b_s.toReal * jg_s.toReal ≤
          (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 b_s) (ptDI002 jg_s))) 2).hi.toReal := by
      intro b_s jg_s
      have hm_c := (DInterval.mem_divNat
        (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_mem b_s) (ptDI_mem jg_s)))
        (by decide : 1 ≤ 2)).2
      push_cast at hm_c
      linarith only [hm_c,
        show (3 : ℝ) * (b_s.toReal * jg_s.toReal) / 2 = (3 / 2) * b_s.toReal * jg_s.toReal by ring]
    dsimp [bjS]; simp only [SInt.toReal_max]
    -- Bilinear bound over `[blS, buS] × [glS, JgHiS]`:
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
      · have hm_b := mul_le_mul_of_nonneg_right
          (by linarith only [hβ.2] : (3 / 2) * signedSecondMoment P ≤ (3 / 2) * buS.toReal) hjg0
        exact hm_b.trans (le_max_right _ _)
      · have hm_b := mul_le_mul_of_nonpos_right
          (by linarith only [hβ.1] : (3 / 2) * blS.toReal ≤ (3 / 2) * signedSecondMoment P)
          (not_le.mp hjg0).le
        exact hm_b.trans (le_max_left _ _)
    exact hstep_b.trans (max_le
      ((hstep_jg blS).trans ((max_le_max (hc_mem blS glS) (hc_mem blS JgHiS)).trans (le_max_left _ _)))
      ((hstep_jg buS).trans ((max_le_max (hc_mem buS glS) (hc_mem buS JgHiS)).trans (le_max_right _ _))))
  have hgp_mem : gamPotI.mem ((spec.R_neg.toReal - rlS.toReal) ^ 2 / 8) := by
    simpa using DInterval.mem_divNat (DInterval.mem_sq (DInterval.mem_sub hg.Rneg_mem (ptDI_mem rlS)))
      (by decide : 1 ≤ 8)
  have hlv_mem : lossValI.mem (distS.toReal ^ 2 / 4) := by
    simpa using DInterval.mem_divNat (DInterval.mem_sq (ptDI_mem distS)) (by decide : 1 ≤ 4)
  have hcharge_unlic : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
      chargeUnlicS.toReal := by
    have hneg_c := hP.countable_negative_gap_charge_asymmetric hhyp.supp_mem hρ.1
    have hρ2 : thirdAbsoluteMoment P ^ 2 ≤ ruS.toReal ^ 2 :=
      pow_le_pow_left₀ (hrl_pos.le.trans hρ.1) hρ.2 2
    have h1 : (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P ≤
        (3 / 8) * ruS.toReal ^ 2 * JhS.toReal :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ2 (by norm_num)) hJh_ge
        hP.supportGapJ_bounds.1 (by positivity)
    have h2 : (3 / 2) * ((spec.R_neg.toReal - rlS.toReal) ^ 2 / 8) *
        (thirdAbsoluteMoment P - thirdSignedMoment P) ≤
        (3 / 2) * ((spec.R_neg.toReal - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ.2, hγ.1]) (by positivity)
    have hdi := (DInterval.mem_add
      (DInterval.mem_divNat (DInterval.mem_mulNat 3
        (DInterval.mem_mul hgp_mem (DInterval.mem_sub (ptDI_mem ruS) (ptDI_mem glS))))
        (by decide : 1 ≤ 2))
      (DInterval.mem_divNat (DInterval.mem_mulNat 3
        (DInterval.mem_mul (DInterval.mem_sq (ptDI_mem ruS)) (ptDI_mem JhS)))
        (by decide : 1 ≤ 8))).2
    push_cast at hdi
    linarith only [hneg_c, h1, h2, hdi,
      show (3 : ℝ) * (((spec.R_neg.toReal - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal)) / 2 =
        (3 / 2) * ((spec.R_neg.toReal - rlS.toReal) ^ 2 / 8) * (ruS.toReal - glS.toReal) by ring,
      show (3 : ℝ) * (ruS.toReal ^ 2 * JhS.toReal) / 8 =
        (3 / 8) * ruS.toReal ^ 2 * JhS.toReal by ring]
  -- Charge bound (`chargeS`, handling both unlicensed and licensed branches):
  set chargeS : SInt :=
    match g.dInS with
    | none => chargeUnlicS
    | some dInS =>
      let sp_inS := (DInterval.sub
        (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
        (ptDI002 dInS)).lo
      if SInt.blt SInt.zero sp_inS then
        let denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
        let denB := DInterval.mulNat 6 (ptDI002 puS)
        let denSigM1 := DInterval.sub (ptDI002 sigma10DI.lo) oneI
        let denSigP1 := DInterval.add (ptDI002 sigma10DI.lo) oneI
        if denA.posGuard && denB.posGuard && denSigM1.posGuard && denSigP1.posGuard then
          let AuS := SInt.min g.RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi
          let BuS := SInt.min g.RposI.hi (DInterval.divPos (ptDI002 asu0S) (ptDI002 mlS)).hi
          let Al0S := (DInterval.divPos (ptDI002 sp_inS) denA).lo
          let Bl0S := (DInterval.divPos (ptDI002 sp_inS) denB).lo
          if SInt.ble SInt.zero Al0S && SInt.ble Al0S AuS &&
             SInt.ble SInt.zero Bl0S && SInt.ble Bl0S BuS then
            let gMaxHi := SInt.max (centralGapGAtRDI AuS rlS).hi (centralGapGAtRDI AuS ruS).hi
            let centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 muS) (ptDI002 gMaxHi))
            let kpI := DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (ptDI002 ruS) (ptDI002 Bl0S)).hi))
            let kmI := DInterval.sq (DInterval.sub g.RnegI (ptDI002 rlS))
            let tp1 := SInt.maxZero (DInterval.sub (ptDI002 bsu0S)
              (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 Bl0S)))).hi
            let tp2 := (DInterval.divPos (ptDI002 dInS) denSigM1).hi
            let tpS := SInt.min tp1 tp2
            let tm1 := SInt.maxZero (DInterval.sub (ptDI002 bsu1S)
              (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 Al0S)))).hi
            let tm2 := (DInterval.divPos (ptDI002 dInS) denSigP1).hi
            let tmS := SInt.min tm1 tm2
            let outerI := DInterval.divNat
              (DInterval.mulNat 3
                (DInterval.add (DInterval.mul kpI (ptDI002 tpS)) (DInterval.mul kmI (ptDI002 tmS)))) 8
            SInt.min chargeUnlicS (DInterval.add centralI outerI).hi
          else chargeUnlicS
        else chargeUnlicS
      else chargeUnlicS
  have hcharge_le : 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chargeS.toReal := by
    dsimp [chargeS]
    cases hdIn_opt : g.dInS with
    | none => exact hcharge_unlic
    | some dInS =>
      dsimp only
      split_ifs with hsp_b hden_b halbl_b
      · rw [SInt.toReal_min]
        refine le_min hcharge_unlic ?_
        simp only [Bool.and_eq_true] at hden_b halbl_b
        rcases hden_b with ⟨⟨⟨hdenA_pg, hdenB_pg⟩, hsigM1_pg⟩, hsigP1_pg⟩
        rcases halbl_b with ⟨⟨⟨hAl0_nn_b, _⟩, hBl0_nn_b⟩, _⟩
        have hrel_d := hg.dIn_rel
        have hh_d := hhyp.d_in_ok
        cases hspec_d : spec.d_in with
        | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
        | some dIn =>
          rw [hspec_d, hdIn_opt] at hrel_d
          rw [hspec_d] at hh_d
          have hD_le : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d
          set sp_inS := (DInterval.sub
            (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
            (ptDI002 dInS)).lo
          have hsp_le : sp_inS.toReal ≤
              Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - dInS.toReal := by
            have hlo := (DInterval.mem_sub
              (DInterval.mem_sub (DInterval.mem_mul (ptDI_mem sigma10DI.lo) (ptDI_mem rlS))
                (ptDI_mem guS)) (ptDI_mem dInS)).1
            have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
              mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
            linarith only [hlo, h1, hγ.2]
          obtain ⟨gc, _, _, hA_lo, hA_hi, hB_lo, hB_hi, _, hlic_charge⟩ :=
            hP.central_gap_licensed_bounds hhyp.supp_mem hpl_pos hpu_lt1 hpb_raw hml_pos hm
              ha0.2 ha1.2 hb0.2 hb1.2 hrl_pos.le hρ sigma10DI_lo_gt_one mem_sigma10DI.1
              hD_le (sint_blt_zero hsp_b) hsp_le
          set denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
          have hml_pg : (ptDI002 mlS).posGuard = true := (DInterval.posGuard_iff _).mpr hml_pos
          set AuS := SInt.min g.RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi
          set Al0S := (DInterval.divPos (ptDI002 sp_inS) denA).lo
          set Bl0S := (DInterval.divPos (ptDI002 sp_inS) (DInterval.mulNat 6 (ptDI002 puS))).lo
          have hAl_le : Al0S.toReal ≤ -gc.left := by
            have hm6A := DInterval.mem_mulNat 6 (DInterval.mem_sub hone (ptDI_mem plS))
            rw [Nat.cast_ofNat] at hm6A
            exact (DInterval.mem_divPos hdenA_pg (ptDI_mem sp_inS) hm6A).1.trans hA_lo
          have hBl_le : Bl0S.toReal ≤ gc.right := by
            have hm6B := DInterval.mem_mulNat 6 (ptDI_mem puS)
            rw [Nat.cast_ofNat] at hm6B
            exact (DInterval.mem_divPos hdenB_pg (ptDI_mem sp_inS) hm6B).1.trans hB_lo
          have hAu_ge : -gc.left ≤ AuS.toReal := by
            dsimp [AuS]; rw [SInt.toReal_min]
            exact hA_hi.trans (min_le_min hg.Rneg_mem.2
              (DInterval.mem_divPos hml_pg (ptDI_mem asu1S) (ptDI_mem mlS)).2)
          have hch := hlic_charge Al0S.toReal Bl0S.toReal AuS.toReal
            (sint_ble_zero hAl0_nn_b) hAl_le (sint_ble_zero hBl0_nn_b) hBl_le hAu_ge
          set gMaxHi := SInt.max (centralGapGAtRDI AuS rlS).hi (centralGapGAtRDI AuS ruS).hi
          have hgMax_ge : max (centralGapG AuS.toReal rlS.toReal rlS.toReal)
              (centralGapG AuS.toReal ruS.toReal ruS.toReal) ≤ gMaxHi.toReal := by
            dsimp [gMaxHi]; rw [SInt.toReal_max]
            exact max_le_max (centralGapGAtRDI_mem AuS rlS).2 (centralGapGAtRDI_mem AuS ruS).2
          set kpS := SInt.maxZero (DInterval.sub (ptDI002 ruS) (ptDI002 Bl0S)).hi
          have hkm_mem := DInterval.mem_sq (DInterval.mem_sub hg.Rneg_mem (ptDI_mem rlS))
          set tpS := SInt.min
            (SInt.maxZero (DInterval.sub (ptDI002 bsu0S) (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 Bl0S)))).hi)
            (DInterval.divPos (ptDI002 dInS) (DInterval.sub (ptDI002 sigma10DI.lo) oneI)).hi
          set tmS := SInt.min
            (SInt.maxZero (DInterval.sub (ptDI002 bsu1S) (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 Al0S)))).hi)
            (DInterval.divPos (ptDI002 dInS) (DInterval.add (ptDI002 sigma10DI.lo) oneI)).hi
          have htp_ge : min (max 0 (bsu0S.toReal - mlS.toReal * Bl0S.toReal ^ 2))
              (dInS.toReal / (sigma10DI.lo.toReal - 1)) ≤ tpS.toReal := by
            dsimp [tpS]; rw [SInt.toReal_min, SInt.toReal_maxZero]
            refine min_le_min (max_le_max le_rfl ?_) ?_
            · exact (DInterval.mem_sub (ptDI_mem bsu0S)
                (DInterval.mem_mul (ptDI_mem mlS) (DInterval.mem_sq (ptDI_mem Bl0S)))).2
            · exact (DInterval.mem_divPos hsigM1_pg (ptDI_mem dInS)
                (DInterval.mem_sub (ptDI_mem sigma10DI.lo) hone)).2
          have htm_ge : min (max 0 (bsu1S.toReal - mlS.toReal * Al0S.toReal ^ 2))
              (dInS.toReal / (sigma10DI.lo.toReal + 1)) ≤ tmS.toReal := by
            dsimp [tmS]; rw [SInt.toReal_min, SInt.toReal_maxZero]
            refine min_le_min (max_le_max le_rfl ?_) ?_
            · exact (DInterval.mem_sub (ptDI_mem bsu1S)
                (DInterval.mem_mul (ptDI_mem mlS) (DInterval.mem_sq (ptDI_mem Al0S)))).2
            · exact (DInterval.mem_divPos hsigP1_pg (ptDI_mem dInS)
                (DInterval.mem_add (ptDI_mem sigma10DI.lo) hone)).2
          have htp_nn : 0 ≤ min (max 0 (bsu0S.toReal - mlS.toReal * Bl0S.toReal ^ 2))
              (dInS.toReal / (sigma10DI.lo.toReal - 1)) :=
            le_min (le_max_left 0 _) (div_nonneg (hP.supportGapDefect_nonneg.trans hD_le)
              (by linarith [sigma10DI_lo_gt_one]))
          have hdi_tot := (DInterval.mem_add
            (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_mem muS) (ptDI_mem gMaxHi)))
            (DInterval.mem_divNat
              (DInterval.mem_mulNat 3
                (DInterval.mem_add
                  (DInterval.mem_mul (DInterval.mem_sq (ptDI_mem kpS)) (ptDI_mem tpS))
                  (DInterval.mem_mul hkm_mem (ptDI_mem tmS))))
              (by decide : 1 ≤ 8))).2
          push_cast at hdi_tot
          have h1 : muS.toReal * max (centralGapG AuS.toReal rlS.toReal rlS.toReal)
              (centralGapG AuS.toReal ruS.toReal ruS.toReal) ≤ muS.toReal * gMaxHi.toReal :=
            mul_le_mul_of_nonneg_left hgMax_ge (hml_pos.le.trans (hm.1.trans hm.2))
          have h2 : (max (ruS.toReal - Bl0S.toReal) 0) ^ 2 ≤ kpS.toReal ^ 2 := by
            have hle : max (ruS.toReal - Bl0S.toReal) 0 ≤ kpS.toReal := by
              dsimp [kpS]; rw [SInt.toReal_maxZero]
              exact max_le
                ((DInterval.mem_sub (ptDI_mem ruS) (ptDI_mem Bl0S)).2.trans (le_max_right 0 _))
                (le_max_left 0 _)
            exact pow_le_pow_left₀ (le_max_right _ _) hle 2
          have hp_r : (max (ruS.toReal - Bl0S.toReal) 0) ^ 2 *
              min (max 0 (bsu0S.toReal - mlS.toReal * Bl0S.toReal ^ 2))
                (dInS.toReal / (sigma10DI.lo.toReal - 1)) ≤ kpS.toReal ^ 2 * tpS.toReal :=
            mul_le_mul h2 htp_ge htp_nn (sq_nonneg _)
          have hn_r : (spec.R_neg.toReal - rlS.toReal) ^ 2 *
              min (max 0 (bsu1S.toReal - mlS.toReal * Al0S.toReal ^ 2))
                (dInS.toReal / (sigma10DI.lo.toReal + 1)) ≤
              (spec.R_neg.toReal - rlS.toReal) ^ 2 * tmS.toReal :=
            mul_le_mul_of_nonneg_left htm_ge (sq_nonneg _)
          linarith only [hch, hdi_tot, h1, hp_r, hn_r,
            show (3 : ℝ) * (kpS.toReal ^ 2 * tpS.toReal + (spec.R_neg.toReal - rlS.toReal) ^ 2 * tmS.toReal) / 8 =
              (3 / 8) * (kpS.toReal ^ 2 * tpS.toReal + (spec.R_neg.toReal - rlS.toReal) ^ 2 * tmS.toReal) by ring]
      · exact hcharge_unlic
      · exact hcharge_unlic
      · exact hcharge_unlic
  set AconstS := (DInterval.sub
    (DInterval.sub
      (DInterval.add (DInterval.add (ptDI002 bjS) (ptDI002 chargeS))
        (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
      (DInterval.divNat (ptDI002 rlS) 2))
    lossValI).hi
  have hA_const : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      AconstS.toReal := by
    have hac := hP.constantTerm_le_Aconst h5 hrl_pos.le hρ hdist0 hdist_le hbj_le hcharge_le
    have hdi := (DInterval.mem_sub
      (DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_add (ptDI_mem bjS) (ptDI_mem chargeS))
          (DInterval.mem_divNat (DInterval.mem_pow (ptDI_mem ruS) 3) (by decide : 1 ≤ 4)))
        (DInterval.mem_divNat (ptDI_mem rlS) (by decide : 1 ≤ 2)))
      hlv_mem).2
    push_cast at hdi
    linarith only [hac, hdi]
  set convCondLo := (DInterval.mulNat 3
    (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 5)) (ptDI002 rlS))).lo
  obtain ⟨hconv_b, hact⟩ := guard_false_eq_true hact
  have hconv_cond : guS.toReal ≤ 3 * (sigma10DI.lo.toReal + 5) * rlS.toReal := by
    have h5_di : (DInterval.ofNat 5).mem (5 : ℝ) := by simpa using DInterval.mem_ofNat 5
    have hm_c := (DInterval.mem_mulNat 3
      (DInterval.mem_mul (DInterval.mem_add (ptDI_mem sigma10DI.lo) h5_di) (ptDI_mem rlS))).1
    push_cast at hm_c
    have hle := ((SInt.ble_iff_toReal_le _ _).mp hconv_b).trans hm_c
    linarith only [hle, show (3 : ℝ) * ((sigma10DI.lo.toReal + 5) * rlS.toReal) =
      3 * (sigma10DI.lo.toReal + 5) * rlS.toReal by ring]
  set AstarS := sharedGapAstarHiSInt gamPotI lossValI
    rlS ruS blS buS glS guS sigma10DI.lo sigma10DI.hi
  set priceS := (DInterval.add (DInterval.divNat (ptDI002 blS) 2)
    (DInterval.divNat (DInterval.sq (ptDI002 rlS)) 8)).lo
  have hAstar_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      AstarS.toReal - priceS.toReal * supportGapDefect P := by
    have has := hP.constantTerm_le_Astar_sub_price hhyp.supp_mem hrl_pos.le hρ hβ hγ
      (by linarith [sigma10DI_lo_gt_one]) mem_sigma10DI hconv_cond hdist0 hdist_le
      (sharedGapAstarHiSInt_sound hgp_mem hlv_mem rlS ruS blS buS glS guS sigma10DI.lo sigma10DI.hi)
    have hpr_le : priceS.toReal ≤ blS.toReal / 2 + rlS.toReal ^ 2 / 8 := by
      simpa using (DInterval.mem_add (DInterval.mem_divNat (ptDI_mem blS) (by decide : 1 ≤ 2))
        (DInterval.mem_divNat (DInterval.mem_sq (ptDI_mem rlS)) (by decide : 1 ≤ 8))).1
    have hpr_D := mul_le_mul_of_nonneg_right hpr_le hP.supportGapDefect_nonneg
    linarith only [has, hpr_D]
  -- `phloS`, `ccapS`, and `qExtraS`:
  set dlowerS := SInt.maxZero
    (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (DInterval.mulNat 6 (ptDI002 muS))).lo
  have hdlower_nn : 0 ≤ dlowerS.toReal := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hdlower_le_D : dlowerS.toReal ≤ supportGapDefect P := by
    dsimp [dlowerS]; rw [SInt.toReal_maxZero]
    refine max_le hP.supportGapDefect_nonneg ?_
    have hlo := (DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (ptDI_mem sigma10DI.lo) (ptDI_mem rlS)) (ptDI_mem guS))
      (DInterval.mem_mulNat 6 (ptDI_mem muS))).1
    push_cast at hlo
    have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
      mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
    linarith only [hlo, h1, hγ.2, hm.2, hP.supportGapDefect_ge_compulsory]
  set phloS : SInt :=
    match g.rawInI with
    | none => SInt.zero
    | some rInI =>
      SInt.maxZero (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
        (DInterval.sub oneI (DInterval.divNat rInI 2))).lo
  have hphlo_nn : 0 ≤ phloS.toReal := by
    dsimp [phloS]; cases g.rawInI
    · rw [SInt.toReal_zero]
    · rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hφ_hi : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ≤ 2 / 5 :=
    (gaussianPDFReal_bounds_of_abs_le (le_refl |H / Real.sqrt (5 : ℝ)|)).2.trans
      certConstPhi0_upper.le
  have hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) ∈ Icc phloS.toReal (2 / 5) := by
    refine ⟨?_, hφ_hi⟩
    dsimp [phloS]
    cases hrIn_opt : g.rawInI with
    | none => rw [SInt.toReal_zero]; exact gaussianPDFReal_nonneg 0 1 _
    | some rInI =>
      rw [SInt.toReal_maxZero]
      refine max_le (gaussianPDFReal_nonneg 0 1 _) ?_
      have hrel := hg.rawIn_rel
      have hh_r := hhyp.raw_in_ok
      cases hspec_r : spec.raw_in with
      | none => rw [hspec_r, hrIn_opt] at hrel; exact False.elim hrel
      | some rIn =>
        rw [hspec_r, hrIn_opt] at hrel
        rw [hspec_r] at hh_r
        obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
        -- Derive `1 - rIn / 2 ≤ exp(-(H^2 / 10))`:
        have hcons := conservation_positive_identity_of_attains hP 5 (by decide) H hhyp.attains
        have he_nn : 0 ≤ (5 : ℝ) * (optimalConstant 5 - esseenConstant) * thirdAbsoluteMoment P :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhyp.c_ge_ce))
            (hrl_pos.le.trans hρ.1)
        have hd_nn : 0 ≤ (5 : ℝ) * gaussianPDFReal 0 1 0 *
            Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) * supportGapDefect P / 6 := by
          positivity [gaussianPDFReal_nonneg 0 1 0, hP.supportGapDefect_nonneg]
        have hl_nn : 0 ≤ (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H := by
          positivity [hP.contactGapL_nonneg 5 H]
        have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
          have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith [certConstCE_lower]
          nlinarith only [hce_gt, hP.thirdAbsoluteMoment_ge_one]
        have h25_le : (2 : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (5 : ℝ))))) ≤ rIn.toReal := by
          have hm_ce := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hce_rho (by norm_num : (0 : ℝ) ≤ 5)) h1m_exp
          linarith only [hcons, hh_r, he_nn, hd_nn, hl_nn, hm_ce]
        have hexp_ge : 1 - rIn.toReal / 2 ≤ Real.exp (-(H ^ 2 / (2 * (5 : ℝ)))) := by
          linarith only [h25_le]
        have h997_phi : (997 / 2500 : ℝ) ≤ gaussianPDFReal 0 1 0 := phi0_gt_997_div_2500.le
        have hprod := mul_le_mul h997_phi hexp_ge (by linarith only [hrIn_le2])
          (gaussianPDFReal_nonneg 0 1 0)
        have h997_di : (DInterval.ofURat ⟨997, 2500⟩).mem (997 / 2500 : ℝ) := by
          have hm9 := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
          unfold URat.toReal at hm9; norm_num at hm9; exact hm9
        have hlo_di := (DInterval.mem_mul h997_di
          (DInterval.mem_sub hone (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2)))).1
        push_cast at hlo_di
        have hth := gaussianPDFReal_normalized_threshold 5 (by decide) H
        push_cast at hth
        rw [hth]
        linarith only [hlo_di, hprod]
  -- Define `ccapS` as a total `SInt` and extract all 5 tail booleans from `hact`:
  set ccapS : SInt :=
    match g.rawInI with
    | none => g.cap_hi
    | some rInI =>
      let num_eI := DInterval.sub (DInterval.divNat rInI 5)
        (DInterval.divNat
          (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
              (DInterval.sub oneI (DInterval.divNat rInI 2)))
            (ptDI002 dlowerS)) 6)
      let ccap_e := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
        (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi
      SInt.min g.cap_hi ccap_e
  have hC_mem : optimalConstant 5 ∈ Icc g.c0_lo.toReal ccapS.toReal := by
    refine ⟨hg.c0_lo_le.trans (hhyp.c0_le_ce.trans hhyp.c_ge_ce), ?_⟩
    dsimp [ccapS]
    cases hrIn_opt : g.rawInI with
    | none => exact hhyp.c_le_cap.trans hg.cap_hi_ge
    | some rInI =>
      dsimp only
      rw [SInt.toReal_min]
      refine le_min (hhyp.c_le_cap.trans hg.cap_hi_ge) ?_
      have hrel := hg.rawIn_rel
      have hh_r := hhyp.raw_in_ok
      cases hspec_r : spec.raw_in with
      | none => rw [hspec_r, hrIn_opt] at hrel; exact False.elim hrel
      | some rIn =>
        rw [hspec_r, hrIn_opt] at hrel
        rw [hspec_r] at hh_r
        obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel
        have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains hP 5 (by decide) H
          hhyp.attains hhyp.c_ge_ce (N := 5) (by norm_num) (by norm_num)
          hh_r (by linarith only [hrIn_le2]) hdlower_nn hdlower_le_D hrl_pos hρ.1
        have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (3988 / 10000 : ℝ) := by
          have hm9 := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
          unfold URat.toReal at hm9; norm_num at hm9 ⊢; exact hm9
        set num_eI := DInterval.sub (DInterval.divNat rInI 5)
          (DInterval.divNat
            (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                (DInterval.sub oneI (DInterval.divNat rInI 2)))
              (ptDI002 dlowerS)) 6)
        have hnum_hi : rIn.toReal / 5 - (3988 / 10000 : ℝ) * (1 - 5 * rIn.toReal / (2 * 5)) *
            dlowerS.toReal / 6 ≤ num_eI.hi.toReal := by
          have hm_sub := (DInterval.mem_sub
            (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 5))
            (DInterval.mem_divNat
              (DInterval.mem_mul
                (DInterval.mem_mul h997
                  (DInterval.mem_sub hone (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2))))
                (ptDI_mem dlowerS))
              (by decide : 1 ≤ 6))).2
          simpa [show 5 * rIn.toReal / (2 * 5) = rIn.toReal / 2 by ring, mul_assoc] using hm_sub
        have hrl_pg : (ptDI002 rlS).posGuard = true := (DInterval.posGuard_iff _).mpr hrl_pos
        have h40974 : (DInterval.ofURat ⟨40974, 100000⟩).mem (40974 / 100000 : ℝ) := by
          have hm4 := DInterval.mem_ofURat (q := ⟨40974, 100000⟩) (by decide)
          unfold URat.toReal at hm4; norm_num at hm4 ⊢; exact hm4
        have hdiv_le := div_le_div_of_nonneg_right hnum_hi hrl_pos.le
        have hadd_hi := (DInterval.mem_add h40974
          (DInterval.mem_divPos hrl_pg (ptDI_mem num_eI.hi) (ptDI_mem rlS))).2
        linarith only [hexcl.2, hdiv_le, hadd_hi]
  set glTermS := SInt.min
    (DInterval.divNat (DInterval.mul (ptDI002 phloS) (ptDI002 glS)) 2).lo
    (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI002 glS)) 2).lo
  have hgl_term : glTermS.toReal ≤
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (5 : ℝ)) / 2 := by
    dsimp [glTermS]; rw [SInt.toReal_min]
    have h25 : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
      have hm25 := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
      unfold URat.toReal at hm25; norm_num at hm25; exact hm25
    have hl1 := (DInterval.mem_divNat (DInterval.mem_mul (ptDI_mem phloS) (ptDI_mem glS))
      (by decide : 1 ≤ 2)).1
    have hl2 := (DInterval.mem_divNat (DInterval.mem_mul h25 (ptDI_mem glS))
      (by decide : 1 ≤ 2)).1
    push_cast at hl1 hl2
    have hφ_nn := gaussianPDFReal_nonneg 0 1 (H / Real.sqrt (5 : ℝ))
    have hm_γ := mul_le_mul_of_nonneg_right hγ.1 hφ_nn
    by_cases hgl0 : 0 ≤ glS.toReal
    · have hm_ph := mul_le_mul_of_nonneg_right hφ_mem.1 hgl0
      exact (min_le_left _ _).trans (by linarith only [hl1, hm_ph, hm_γ])
    · have hm_ph := mul_le_mul_of_nonpos_right hφ_mem.2 (not_le.mp hgl0).le
      exact (min_le_right _ _).trans (by linarith only [hl2, hm_ph, hm_γ])
  set lin0S := lin8MaxHiSInt g.c0_lo sF_S kLoS kHiS phloS uloS uhiS
  set lin1S := lin8MaxHiSInt ccapS sF_S kLoS kHiS phloS uloS uhiS
  set qExtraS : SInt :=
    match g.rawInI, g.dInS with
    | some rInI, some dInS =>
      let qExLo := (DInterval.divNat
        (DInterval.mul
          (DInterval.sub oneI (DInterval.divNat rInI 2))
          (DInterval.sub
            (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptDI002 rlS))
            (DInterval.divNat (ptDI002 dInS) 15))) 2).lo
      if SInt.blt SInt.zero qExLo then qExLo else SInt.zero
    | _, _ => SInt.zero
  have h2c := conservationRemainder_and_abs_H_two_corner_bounds
    (P := P) (n := 5) (H := H) (c := optimalConstant 5) (q_extra := qExtraS.toReal)
    hg.c0_lo_nn hC_mem hphlo_nn hφ_mem hk1_mem hu_mem hsF_nn hF_rem hA_const hρ.1 hgl_term
    (lin8MaxHiSInt_sound g.c0_lo sF_S kLoS kHiS phloS uloS uhiS)
    (lin8MaxHiSInt_sound ccapS sF_S kLoS kHiS phloS uloS uhiS)
  set hMeshCapS := (DInterval.ofURat ⟨cells_h, 16⟩).lo
  set dCellS := (DInterval.ofURat d_cell).lo
  set minCPriceLo := SInt.min
    (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 priceS)).lo
    (DInterval.mul (ptDI002 ccapS) (ptDI002 priceS)).lo
  set dCellHiS := (DInterval.ofURat d_cell).hi
  set dEffHiS : SInt :=
    match g.dInS with
    | none => dCellHiS
    | some dInS => SInt.min dInS dCellHiS
  set spOutS := (DInterval.sub
    (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
    (ptDI002 dEffHiS)).lo
  set rawOkLocal : Bool :=
    match g.rawTargetS with
    | none => true
    | some rawTgtS =>
      let q0I := DInterval.add (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 rlS)) (ptDI002 glTermS)
      let q1I := DInterval.add (DInterval.mul (ptDI002 ccapS) (ptDI002 rlS)) (ptDI002 glTermS)
      if q0I.posGuard && q1I.posGuard then
        let den0 := DInterval.mulNat 4 q0I
        let den1 := DInterval.mulNat 4 q1I
        let val0Hi := (DInterval.add
          (DInterval.add (ptDI002 KF_S) (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 AconstS)))
          (DInterval.divPos (DInterval.sq (ptDI002 lin0S)) den0)).hi
        let val1Hi := (DInterval.add
          (DInterval.add (ptDI002 KF_S) (DInterval.mul (ptDI002 ccapS) (ptDI002 AconstS)))
          (DInterval.divPos (DInterval.sq (ptDI002 lin1S)) den1)).hi
        SInt.ble val0Hi rawTgtS && SInt.ble val1Hi rawTgtS
      else false
  set hMeshOkLocal : Bool :=
    checkTwoCornerHCap KF_S AconstS g.c0_lo ccapS rlS glTermS qExtraS lin0S lin1S hMeshCapS
  set hTgtOkLocal : Bool :=
    match g.hTargetS with
    | none => true
    | some hTgtS =>
      checkTwoCornerHCap KF_S AconstS g.c0_lo ccapS rlS glTermS qExtraS lin0S lin1S hTgtS
  set phaseOkLocal : Bool :=
    checkPhaseMeshLoops KF_S sF_S AstarS priceS g.c0_lo ccapS rlS ruS glS sigma10DI.hi
      kLoS kHiS uloS uhiS dCellS minCPriceLo cells_h 0 g.phiMesh
  set gapOkLocal : Bool :=
    match g.gapTargetS with
    | none => true
    | some (alTgtHiS, blTgtHiS) =>
      if !SInt.blt SInt.zero spOutS then false
      else
        let denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
        let denB := DInterval.mulNat 6 (ptDI002 puS)
        if !(denA.posGuard && denB.posGuard) then false
        else
          let AlOutS := (DInterval.divPos (ptDI002 spOutS) denA).lo
          let BlOutS := (DInterval.divPos (ptDI002 spOutS) denB).lo
          SInt.ble alTgtHiS AlOutS && SInt.ble blTgtHiS BlOutS
  have ⟨hraw_ok, hh_mesh_ok, hh_tgt_ok, hph_ok, hgap_ok⟩ :
      rawOkLocal = true ∧ hMeshOkLocal = true ∧ hTgtOkLocal = true ∧
      phaseOkLocal = true ∧ gapOkLocal = true := by
    clear h2c hgl_term hC_mem hφ_mem hphlo_nn hA_const hcharge_le
      hAstar_bound hconv_cond hgp_mem hlv_mem hcharge_unlic
      hu_mem hk1_mem hsF_nn hF_rem
      hRg_mem hg_37 hR2g_lt hg2_lt2 hg_hi_ge hg_lo_le hg_lo_nn
      hM5_etac hMc3 hM4_Mc hMrad_le hc4u1 hc4u0
      hpu_lt1 hpl_pos hpb_raw hdTgt_ok hg
    cases g with
    | mk pL_lo pU_hi RposI RnegI K4I K5I c0_lo cap_hi ihighI cpiS
         lg2_nm1I lg4_nm1I lg6_nI lg4_nI lg3_nm1I lg5_minI
         rawInI dInS rawTargetS dTarget hTargetS gapTargetS phiMesh =>
      dsimp only [rawOkLocal, hMeshOkLocal, hTgtOkLocal, phaseOkLocal, gapOkLocal,
        AconstS, chargeS, glTermS, phloS, ccapS, qExtraS, lin0S, lin1S,
        minCPriceLo, spOutS, dEffHiS] at hact ⊢
      rcases rawInI with _ | rInI
      · rcases dInS with _ | dInS <;>
        rcases rawTargetS with _ | rawTgtS <;>
        rcases hTargetS with _ | hTgtS <;>
        rcases gapTargetS with _ | ⟨alHi, blHi⟩ <;>
        { dsimp only at hact ⊢
          obtain ⟨h1, hact⟩ := guard_false_eq_true hact
          obtain ⟨h23, hact⟩ := guard_false_eq_true hact
          rw [Bool.and_eq_true] at h23
          obtain ⟨h4, h5⟩ := guard_false_eq_true hact
          exact ⟨h1, h23.1, h23.2, h4, h5⟩ }
      · dsimp only at hact ⊢
        cases hc1 : SInt.ble SInt.zero
          (DInterval.sub (DInterval.divNat rInI 5)
            (DInterval.divNat
              (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                  (DInterval.sub oneI (DInterval.divNat rInI 2)))
                (ptDI002 dlowerS)) 6)).hi
        · simp [hc1] at hact
        · simp only [hc1, ↓reduceIte] at hact
          cases hc2 : SInt.ble c0_lo
            (SInt.min cap_hi
              (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
                (DInterval.divPos
                  (ptDI002 (DInterval.sub (DInterval.divNat rInI 5)
                    (DInterval.divNat
                      (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                          (DInterval.sub oneI (DInterval.divNat rInI 2)))
                        (ptDI002 dlowerS)) 6)).hi)
                  (ptDI002 rlS))).hi)
          · simp [hc2] at hact
          · simp only [hc2, ↓reduceIte] at hact
            rcases dInS with _ | dInS <;>
            rcases rawTargetS with _ | rawTgtS <;>
            rcases hTargetS with _ | hTgtS <;>
            rcases gapTargetS with _ | ⟨alHi, blHi⟩ <;>
            { try dsimp only at hact
              try dsimp only
              obtain ⟨h1, hact⟩ := guard_false_eq_true hact
              obtain ⟨h23, hact⟩ := guard_false_eq_true hact
              rw [Bool.and_eq_true] at h23
              obtain ⟨h4, h5⟩ := guard_false_eq_true hact
              exact ⟨h1, h23.1, h23.2, h4, h5⟩ }
  -- Unpack `rawOk`:
  have hraw_out : match spec.raw_target with
      | none => True
      | some rTgt => conservationRemainder P 5 H (optimalConstant 5) ≤ rTgt.toReal := by
    have hrel := hg.rawTgt_rel
    cases hs_rt : spec.raw_target with
    | none => trivial
    | some rTgt =>
      cases hg_rt : g.rawTargetS with
      | none => rw [hs_rt, hg_rt] at hrel; exact False.elim hrel
      | some rawTgtS =>
        rw [hs_rt, hg_rt] at hrel
        dsimp only [rawOkLocal] at hraw_ok
        rw [hg_rt] at hraw_ok
        dsimp only at hraw_ok
        set q0I := DInterval.add (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 rlS)) (ptDI002 glTermS)
        set q1I := DInterval.add (DInterval.mul (ptDI002 ccapS) (ptDI002 rlS)) (ptDI002 glTermS)
        obtain ⟨hq01_pg, hraw_ok'⟩ := guard_pos_eq_true hraw_ok
        rw [Bool.and_eq_true] at hq01_pg hraw_ok'
        have hq0_mem := DInterval.mem_add (DInterval.mem_mul (ptDI_mem g.c0_lo) (ptDI_mem rlS)) (ptDI_mem glTermS)
        have hq1_mem := DInterval.mem_add (DInterval.mem_mul (ptDI_mem ccapS) (ptDI_mem rlS)) (ptDI_mem glTermS)
        have hq0_pos := lt_of_lt_of_le ((DInterval.posGuard_iff q0I).mp hq01_pg.1) hq0_mem.1
        have hq1_pos := lt_of_lt_of_le ((DInterval.posGuard_iff q1I).mp hq01_pg.2) hq1_mem.1
        have h4q0_pg : (DInterval.mulNat 4 q0I).posGuard = true := by
          rw [DInterval.posGuard_iff]
          have hlo_p := (DInterval.posGuard_iff q0I).mp hq01_pg.1
          have hexact : (DInterval.mulNat 4 q0I).lo.toReal = 4 * q0I.lo.toReal := by
            unfold DInterval.mulNat SInt.toReal SInt.toInt
            cases q0I.lo with
            | mk ng mg =>
              cases ng <;> simp
              · ring
              · rcases mg with _ | m'
                · simp
                · simp; ring
          linarith only [hexact, hlo_p]
        have h4q1_pg : (DInterval.mulNat 4 q1I).posGuard = true := by
          rw [DInterval.posGuard_iff]
          have hlo_p := (DInterval.posGuard_iff q1I).mp hq01_pg.2
          have hexact : (DInterval.mulNat 4 q1I).lo.toReal = 4 * q1I.lo.toReal := by
            unfold DInterval.mulNat SInt.toReal SInt.toInt
            cases q1I.lo with
            | mk ng mg =>
              cases ng <;> simp
              · ring
              · rcases mg with _ | m'
                · simp
                · simp; ring
          linarith only [hexact, hlo_p]
        have hm4q0 := DInterval.mem_mulNat 4 hq0_mem
        rw [Nat.cast_ofNat] at hm4q0
        have hm4q1 := DInterval.mem_mulNat 4 hq1_mem
        rw [Nat.cast_ofNat] at hm4q1
        have hv0 := (DInterval.mem_add
          (DInterval.mem_add (ptDI_mem KF_S) (DInterval.mem_mul (ptDI_mem g.c0_lo) (ptDI_mem AconstS)))
          (DInterval.mem_divPos h4q0_pg (DInterval.mem_sq (ptDI_mem lin0S)) hm4q0)).2.trans
          ((SInt.ble_iff_toReal_le _ _).mp hraw_ok'.1)
        have hv1 := (DInterval.mem_add
          (DInterval.mem_add (ptDI_mem KF_S) (DInterval.mem_mul (ptDI_mem ccapS) (ptDI_mem AconstS)))
          (DInterval.mem_divPos h4q1_pg (DInterval.mem_sq (ptDI_mem lin1S)) hm4q1)).2.trans
          ((SInt.ble_iff_toReal_le _ _).mp hraw_ok'.2)
        exact (h2c.1 rawTgtS.toReal hq0_pos hq1_pos hv0 hv1).trans hrel
  -- Prove `0 ≤ conservationRemainder P 5 H (optimalConstant 5) - qExtraS.toReal * H^2`:
  have hrem_extra : 0 ≤ conservationRemainder P 5 H (optimalConstant 5) - qExtraS.toReal * H ^ 2 := by
    have hrem_nn := conservationRemainder_nonneg_of_attains hP 5 (by decide) H hhyp.attains hhyp.c_ge_ce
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
              (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptDI002 rlS))
              (DInterval.divNat (ptDI002 dInS) 15))) 2).lo
        cases hqex_pos_b : SInt.blt SInt.zero qExLo with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero, zero_mul, sub_zero]
          exact hrem_nn
        | true =>
          simp only [↓reduceIte]
          have hrel_r := hg.rawIn_rel
          have hh_r := hhyp.raw_in_ok
          have hrel_d := hg.dIn_rel
          have hh_d := hhyp.d_in_ok
          cases hspec_r : spec.raw_in with
          | none => rw [hspec_r, hrIn_opt] at hrel_r; exact False.elim hrel_r
          | some rIn =>
            cases hspec_d : spec.d_in with
            | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
            | some dIn =>
              rw [hspec_r, hrIn_opt] at hrel_r; rw [hspec_r] at hh_r
              rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
              obtain ⟨hrIn_le2, hrIn_mem⟩ := hrel_r
              have hD_le : supportGapDefect P ≤ dInS.toReal := hh_d.trans hrel_d
              have h4095 : (DInterval.ofURat ⟨4095, 10000⟩).mem (4095 / 10000 : ℝ) := by
                have hm4 := DInterval.mem_ofURat (q := ⟨4095, 10000⟩) (by decide)
                unfold URat.toReal at hm4; norm_num at hm4 ⊢; exact hm4
              have hqEx_le : qExLo.toReal ≤
                  extraPhaseCurvature rIn.toReal 5 dInS.toReal (thirdAbsoluteMoment P) := by
                have hlo := (DInterval.mem_divNat
                  (DInterval.mem_mul
                    (DInterval.mem_sub hone (DInterval.mem_divNat hrIn_mem (by decide : 1 ≤ 2)))
                    (DInterval.mem_sub
                      (DInterval.mem_mul h4095 (ptDI_mem rlS))
                      (DInterval.mem_divNat (ptDI_mem dInS) (by decide : 1 ≤ 15))))
                  (by decide : 1 ≤ 2)).1
                push_cast at hlo
                have hfac_nn : 0 ≤ 1 - rIn.toReal / 2 := by linarith only [hrIn_le2]
                have hm_ρ : (1 - rIn.toReal / 2) * ((4095 / 10000 : ℝ) * rlS.toReal - dInS.toReal / 15) ≤
                    (1 - rIn.toReal / 2) *
                      ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hρ.1]) hfac_nn
                unfold extraPhaseCurvature
                linarith only [hlo, hm_ρ,
                  show (1 / 2 : ℝ) * (1 - 5 * rIn.toReal / (2 * 5)) *
                    ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15) =
                    ((1 - rIn.toReal / 2) *
                      ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15)) / 2 by ring]
              have hq_pos : 0 < extraPhaseCurvature rIn.toReal 5 dInS.toReal (thirdAbsoluteMoment P) :=
                lt_of_lt_of_le (sint_blt_zero hqex_pos_b) hqEx_le
              have href := conservation_refined_budget_with_extra_curvature_of_attains hP 5 (by decide) H
                hhyp.attains hhyp.c_ge_ce (N := 5) (by norm_num) (by norm_num)
                hh_r (by linarith only [hrIn_le2])
                (mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 5)) hq_pos
              have he_nn : 0 ≤ (5 : ℝ) * (optimalConstant 5 - esseenConstant) * thirdAbsoluteMoment P :=
                mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hhyp.c_ge_ce))
                  (hrl_pos.le.trans hρ.1)
              have hd_nn : 0 ≤ (997 / 15000 : ℝ) * (5 : ℝ) * supportGapDefect P :=
                mul_nonneg (by norm_num) hP.supportGapDefect_nonneg
              have hl_nn : 0 ≤ (5 : ℝ) * Real.sqrt (5 : ℝ) * contactGapL P 5 H := by
                positivity [hP.contactGapL_nonneg 5 H]
              have hqH2 := mul_le_mul_of_nonneg_right hqEx_le (sq_nonneg H)
              linarith only [href, he_nn, hd_nn, hl_nn, hqH2]
  -- Unpack `hMeshOk && hTgtOk`:
  have hH_mesh : |H| ≤ (cells_h : ℝ) / 16 := by
    obtain ⟨hh0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩ := checkTwoCornerHCap_sound hh_mesh_ok
    have hle := h2c.2 _ hh0 hrem_extra hqb0 hqb1 hsl0 hsl1 hv0 hv1
    have hm_ch := (DInterval.mem_ofURat (q := ⟨cells_h, 16⟩) rfl).1
    unfold URat.toReal at hm_ch
    exact hle.trans (by simpa [hMeshCapS] using hm_ch)
  have hh_out : match spec.H_target with
      | none => True
      | some hTgt => |H| ≤ hTgt.toReal := by
    have hrel := hg.hTgt_rel
    cases hs_ht : spec.H_target with
    | none => trivial
    | some hTgt =>
      cases hg_ht : g.hTargetS with
      | none => rw [hs_ht, hg_ht] at hrel; exact False.elim hrel
      | some hTgtS =>
        rw [hs_ht, hg_ht] at hrel
        dsimp only [hTgtOkLocal] at hh_tgt_ok
        rw [hg_ht] at hh_tgt_ok
        dsimp only at hh_tgt_ok
        obtain ⟨hh0, hqb0, hqb1, hsl0, hsl1, hv0, hv1⟩ := checkTwoCornerHCap_sound hh_tgt_ok
        exact (h2c.2 _ hh0 hrem_extra hqb0 hqb1 hsl0 hsl1 hv0 hv1).trans hrel
  -- Unpack `phaseOk` (`supportGapDefect P ≤ d_cell.toReal`):
  have hmin_cp : minCPriceLo.toReal ≤
      min (g.c0_lo.toReal * priceS.toReal) (ccapS.toReal * priceS.toReal) := by
    dsimp [minCPriceLo]; rw [SInt.toReal_min]
    exact min_le_min (DInterval.mem_mul (ptDI_mem g.c0_lo) (ptDI_mem priceS)).1
      (DInterval.mem_mul (ptDI_mem ccapS) (ptDI_mem priceS)).1
  have hD_dCellS : supportGapDefect P ≤ dCellS.toReal := by
    refine supportGapDefect_le_of_phase_mesh16 hP hhyp.attains
      hg.c0_lo_nn hC_mem hrl_pos.le hρ hγ.1 mem_sigma10DI.2 hF_rem hAstar_bound
      hk1_mem hu_mem hcells_pos hH_mesh ?_
    intro j hj
    exact checkPhaseMeshLoops_sound hmin_cp H cells_h 0 g.phiMesh
      (by rw [hg.mesh_len]; omega) hg.mesh_inv hph_ok j (Nat.zero_le j) (by omega)
  have hD_dcell : supportGapDefect P ≤ d_cell.toReal :=
    hD_dCellS.trans (DInterval.mem_ofURat hdcell_v).1
  have hd_out : match spec.d_target with
      | none => True
      | some dTgt => supportGapDefect P ≤ dTgt.toReal := by
    have hrel := hg.dTgt_rel
    cases hs_dt : spec.d_target with
    | none => trivial
    | some dTgt =>
      cases hg_dt : g.dTarget with
      | none => rw [hs_dt, hg_dt] at hrel; exact False.elim hrel
      | some dTgt' =>
        rw [hs_dt, hg_dt] at hrel
        rw [hg_dt] at hdTgt_ok
        rcases hrel with ⟨hdTgt_v, rfl⟩
        exact hD_dcell.trans (URat.toReal_le_of_leVal hdcell_v hdTgt_v hdTgt_ok)
  -- Unpack `gapTargetS`:
  have hgap_out : match spec.gap_target with
      | none => True
      | some (aTgt, bTgt) =>
        ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-aTgt.toReal) bTgt.toReal := by
    have hrel := hg.gapTgt_rel
    cases hs_gt : spec.gap_target with
    | none => trivial
    | some ab =>
      rcases ab with ⟨aTgt, bTgt⟩
      cases hg_gt : g.gapTargetS with
      | none => rw [hs_gt, hg_gt] at hrel; exact False.elim hrel
      | some abS =>
        rcases abS with ⟨alTgtHiS, blTgtHiS⟩
        rw [hs_gt, hg_gt] at hrel
        have hD_eff : supportGapDefect P ≤ dEffHiS.toReal := by
          have hd_hi : supportGapDefect P ≤ dCellHiS.toReal :=
            hD_dcell.trans (DInterval.mem_ofURat hdcell_v).2
          dsimp [dEffHiS]
          cases hdIn_opt : g.dInS with
          | none => exact hd_hi
          | some dInS =>
            rw [SInt.toReal_min]
            refine le_min ?_ hd_hi
            have hrel_d := hg.dIn_rel
            have hh_d := hhyp.d_in_ok
            cases hspec_d : spec.d_in with
            | none => rw [hspec_d, hdIn_opt] at hrel_d; exact False.elim hrel_d
            | some dIn =>
              rw [hspec_d, hdIn_opt] at hrel_d; rw [hspec_d] at hh_d
              exact hh_d.trans hrel_d
        dsimp only [gapOkLocal] at hgap_ok
        rw [hg_gt] at hgap_ok
        dsimp only at hgap_ok
        obtain ⟨hsp_b, hgap_act⟩ := guard_false_eq_true hgap_ok
        have hsp_pos : 0 < spOutS.toReal := sint_blt_zero hsp_b
        obtain ⟨hden_ab, hgap_act⟩ := guard_false_eq_true hgap_act
        rw [Bool.and_eq_true] at hden_ab hgap_act
        have hsp_le : spOutS.toReal ≤
            Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - dEffHiS.toReal := by
          have hlo := (DInterval.mem_sub
            (DInterval.mem_sub (DInterval.mem_mul (ptDI_mem sigma10DI.lo) (ptDI_mem rlS))
              (ptDI_mem guS)) (ptDI_mem dEffHiS)).1
          have h1 : sigma10DI.lo.toReal * rlS.toReal ≤ Real.sqrt 10 * thirdAbsoluteMoment P :=
            mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
          linarith only [hlo, h1, hγ.2]
        obtain ⟨_, _, _, _, _, _, _, hdisj, _⟩ :=
          hP.central_gap_licensed_bounds hhyp.supp_mem hpl_pos hpu_lt1 hpb_raw hml_pos hm
            ha0.2 ha1.2 hb0.2 hb1.2 hrl_pos.le hρ sigma10DI_lo_gt_one mem_sigma10DI.1
            hD_eff hsp_pos hsp_le
        have hm6A_out := DInterval.mem_mulNat 6 (DInterval.mem_sub hone (ptDI_mem plS))
        rw [Nat.cast_ofNat] at hm6A_out
        have hm6B_out := DInterval.mem_mulNat 6 (ptDI_mem puS)
        rw [Nat.cast_ofNat] at hm6B_out
        have ha_le : aTgt.toReal ≤ spOutS.toReal / (6 * (1 - plS.toReal)) :=
          hrel.1.trans (((SInt.ble_iff_toReal_le _ _).mp hgap_act.1).trans
            (DInterval.mem_divPos hden_ab.1 (ptDI_mem spOutS) hm6A_out).1)
        have hb_le : bTgt.toReal ≤ spOutS.toReal / (6 * puS.toReal) :=
          hrel.2.trans (((SInt.ble_iff_toReal_le _ _).mp hgap_act.2).trans
            (DInterval.mem_divPos hden_ab.2 (ptDI_mem spOutS) hm6B_out).1)
        intro y hy hmem_y
        exact hdisj y hy ⟨by linarith only [ha_le, hmem_y.1], lt_of_lt_of_le hmem_y.2 hb_le⟩
  exact { raw_out := hraw_out, d_out := hd_out, h_out := hh_out, gap_out := hgap_out }

/-- Structural induction over `tree : InitTree4` establishing `InitStageOut spec P H`. -/
theorem checkInitTree4_sound {spec : InitStageSpec} {g : InitGlobalDI}
    (hg : InitGlobalSound spec g) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hhyp : InitStageHyp spec P H) :
    ∀ (tree : InitTree4) (box : Box4),
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitTree4 g box tree = true →
      InitStageOut spec P H
  | .leafEmpty, box, hmem, hok =>
      False.elim (checkEmptyBox4_sound hg hhyp hmem hok)
  | .leafOk cells_h d_cell, box, hmem, hok =>
      checkActiveBox4_sound hg hhyp hmem hok
  | .split axis mid left right, box, hmem, hok => by
      unfold checkInitTree4 at hok
      cases hsp : box.splitAt axis mid with
      | none => rw [hsp] at hok; simp at hok
      | some pair =>
        rcases pair with ⟨bL, bR⟩
        rw [hsp] at hok
        simp only [forceCountBool_eq] at hok
        obtain ⟨hokL, hokR⟩ := guard_pos_eq_true hok
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkInitTree4_sound hg hhyp left bL hmL hokL
        · exact checkInitTree4_sound hg hhyp right bR hmR hokR

/-- **Top-level soundness of `checkInitStageSpec` (`checkInitStageSpec_sound`):**
whenever `checkInitStageSpec spec = true`, any attaining five-summand maximizer `(P, H)`
satisfying `InitStageHyp spec P H` and `(ρ, β, γ, m) ∈ spec.root` satisfies all conclusions of
`InitStageOut spec P H`. -/
theorem checkInitStageSpec_sound {spec : InitStageSpec}
    (hcert : checkInitStageSpec spec = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hhyp : InitStageHyp spec P H)
    (hroot : spec.root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    InitStageOut spec P H := by
  unfold checkInitStageSpec at hcert
  cases hg_opt : buildInitGlobalDI spec with
  | none => rw [hg_opt] at hcert; simp at hcert
  | some g =>
    rw [hg_opt] at hcert
    exact checkInitTree4_sound (buildInitGlobalDI_sound hg_opt) hhyp spec.tree spec.root hroot hcert

end BerryEsseen

end
