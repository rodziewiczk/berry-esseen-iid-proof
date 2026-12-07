module

public import BerryEsseen.Certificates.FiveCount002Defs
public import BerryEsseen.Certificates.FiveToNineHighDefs

/-!
# Zero-Contraction 3-Stage `DInterval` Initializer Definitions (`FiveCount002InitialDefs`)

Implements the pure `Bool` / `Nat` / `URat` / `SRat` / `SInt` / `DInterval` data structures
and witness-driven binary-tree verifier (`checkInitStageSpec`) for five-summand `B0`
conservation acquisition (`INITIAL5_B0` stages 0, 1, 2).

All real soundness theorems are proved in `BerryEsseen.Certificates.FiveCount002InitialCerts`,
and the kernel-checked `panel039` trees (`n5.count-002`) live in
`BerryEsseen.Certificates.Data.FiveCount002InitialTrees`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Four-Dimensional Moment Box (`Box4`), Split Tree (`InitTree4`), and Stage Spec -/

/-- Exact 4D rational moment box `[rl, ru] × [bl, bu] × [gl, gu] × [ml, mu]` enclosing
`(thirdAbsoluteMoment P, signedSecondMoment P, thirdSignedMoment P, halfAbsMean P)`. -/
structure Box4 where
  rl : URat
  ru : URat
  bl : SRat
  bu : SRat
  gl : SRat
  gu : SRat
  ml : URat
  mu : URat
deriving Repr, DecidableEq

/-- Well-formedness and non-inversion of a `Box4`. -/
def Box4.valid (b : Box4) : Bool :=
  b.rl.valid && b.ru.valid && b.bl.valid && b.bu.valid &&
  b.gl.valid && b.gu.valid && b.ml.valid && b.mu.valid &&
  URat.leVal b.rl b.ru && SRat.leVal b.bl b.bu &&
  SRat.leVal b.gl b.gu && URat.leVal b.ml b.mu

/-- Real membership `(ρ, β, γ, m) ∈ b`. -/
noncomputable def Box4.mem (b : Box4) (ρ β γ m : ℝ) : Prop :=
  (b.rl.toReal ≤ ρ ∧ ρ ≤ b.ru.toReal) ∧
  (b.bl.toReal ≤ β ∧ β ≤ b.bu.toReal) ∧
  (b.gl.toReal ≤ γ ∧ γ ≤ b.gu.toReal) ∧
  (b.ml.toReal ≤ m ∧ m ≤ b.mu.toReal)

/-- Splits `b : Box4` along `axis ∈ {0, 1, 2, 3}` at `mid : SRat`. -/
def Box4.splitAt (b : Box4) (axis : Nat) (mid : SRat) : Option (Box4 × Box4) :=
  if !mid.valid then none
  else
    match axis with
    | 0 =>
      if mid.neg then none
      else
        let mU : URat := ⟨mid.num, mid.den⟩
        if URat.leVal b.rl mU && URat.leVal mU b.ru then
          some ({ b with ru := mU }, { b with rl := mU })
        else none
    | 1 =>
      if SRat.leVal b.bl mid && SRat.leVal mid b.bu then
        some ({ b with bu := mid }, { b with bl := mid })
      else none
    | 2 =>
      if SRat.leVal b.gl mid && SRat.leVal mid b.gu then
        some ({ b with gu := mid }, { b with gl := mid })
      else none
    | 3 =>
      if mid.neg then none
      else
        let mU : URat := ⟨mid.num, mid.den⟩
        if URat.leVal b.ml mU && URat.leVal mU b.mu then
          some ({ b with mu := mU }, { b with ml := mU })
        else none
    | _ => none

/-- Adaptive binary split tree over `Box4` carrying explicit integer mesh count `cells_h`
and rational defect witness `d_cell` at each active leaf (eliminating all `sqrt` and division
inside threshold/phase verification). -/
inductive InitTree4 where
  | leafEmpty : InitTree4
  | leafOk (cells_h : Nat) (d_cell : URat) : InitTree4
  | split (axis : Nat) (mid : SRat) (left right : InitTree4) : InitTree4
deriving Repr, DecidableEq

/-- Complete specification of one conservation-acquisition stage on `n = 5`. -/
structure InitStageSpec where
  pL : URat
  pU : URat
  R_pos : URat
  R_neg : URat
  c0 : URat
  cap : URat
  I_high_sq5 : URat
  root : Box4
  raw_in : Option URat
  d_in : Option URat
  raw_target : Option URat
  d_target : Option URat
  H_target : Option URat
  gap_target : Option (URat × URat)
  tree : InitTree4
deriving Repr, DecidableEq

/-! ## 2. Precomputed Stage Constants (`InitGlobalDI`) and Mesh-16 Gaussian PDF Table -/

/-- Exact point `DInterval` `[s, s]`. -/
@[inline] def ptDI002 (s : SInt) : DInterval :=
  ⟨s, s⟩

/-- Builds the `len`-entry list `[φ(k / (16 √5))]_{k = idx .. idx + len - 1}` (`k ≤ 49`,
so `k^2 / 2560 ∈ [0, 1]`) via single-call `DInterval.expNegUnitChecked`. -/
def buildPhiMesh16Aux (idx len : Nat) : Option (List DInterval) :=
  match len with
  | 0 => some []
  | len' + 1 =>
    match DInterval.expNegUnitChecked (DInterval.ofURat ⟨Nat.mul idx idx, 2560⟩) with
    | none => none
    | some e =>
      forceCountDI (DInterval.mul phi0DI e) fun ph =>
        match buildPhiMesh16Aux (Nat.add idx 1) len' with
        | none => none
        | some rest => some (ph :: rest)

/-- Precomputed `DInterval` / `SInt` stage constants shared across all leaves of `InitTree4`. -/
structure InitGlobalDI where
  pL_lo : SInt
  pU_hi : SInt
  RposI : DInterval
  RnegI : DInterval
  K4I : DInterval
  K5I : DInterval
  c0_lo : SInt
  cap_hi : SInt
  ihighI : DInterval
  cpiS : SInt
  lg2_nm1I : DInterval
  lg4_nm1I : DInterval
  lg6_nI : DInterval
  lg4_nI : DInterval
  lg3_nm1I : DInterval
  lg5_minI : DInterval
  rawInI : Option DInterval
  dInS : Option SInt
  rawTargetS : Option SInt
  dTarget : Option URat
  hTargetS : Option SInt
  gapTargetS : Option (SInt × SInt)
  phiMesh : List DInterval

/-- Validates the header of `spec : InitStageSpec` and precomputes `InitGlobalDI`. -/
def buildInitGlobalDI (spec : InitStageSpec) : Option InitGlobalDI :=
  if !(spec.pL.valid && spec.pU.valid && spec.R_pos.valid && spec.R_neg.valid &&
       spec.c0.valid && spec.cap.valid && spec.I_high_sq5.valid && spec.root.valid &&
       URat.ltVal ⟨0, 1⟩ spec.pL && URat.leVal spec.pL spec.pU && URat.ltVal spec.pU ⟨1, 1⟩ &&
       URat.leVal ⟨1, 1⟩ spec.R_neg && URat.leVal spec.R_neg spec.R_pos &&
       URat.leVal ⟨1, 1⟩ spec.root.rl && URat.ltVal ⟨0, 1⟩ spec.root.ml &&
       URat.ltVal ⟨0, 1⟩ spec.c0 && URat.leVal spec.c0 spec.cap) then
    none
  else
    let rawInOpt : Option (Option DInterval) :=
      match spec.raw_in with
      | none => some none
      | some rIn =>
        if rIn.valid && URat.leVal rIn ⟨2, 1⟩ then some (some (DInterval.ofURat rIn))
        else none
    let dInOpt : Option (Option SInt) :=
      match spec.d_in with
      | none => some none
      | some dIn =>
        if dIn.valid then some (some (DInterval.ofURat dIn).hi) else none
    let rawTgtOpt : Option (Option SInt) :=
      match spec.raw_target with
      | none => some none
      | some rT =>
        if rT.valid then some (some (DInterval.ofURat rT).lo) else none
    let dTgtOpt : Option (Option URat) :=
      match spec.d_target with
      | none => some none
      | some dT => if dT.valid then some (some dT) else none
    let hTgtOpt : Option (Option SInt) :=
      match spec.H_target with
      | none => some none
      | some hT =>
        if hT.valid then some (some (DInterval.ofURat hT).lo) else none
    let gapTgtOpt : Option (Option (SInt × SInt)) :=
      match spec.gap_target with
      | none => some none
      | some (aT, bT) =>
        if aT.valid && bT.valid then
          some (some ((DInterval.ofURat aT).hi, (DInterval.ofURat bT).hi))
        else none
    match rawInOpt, dInOpt, rawTgtOpt, dTgtOpt, hTgtOpt, gapTgtOpt, buildPhiMesh16Aux 0 50 with
    | some rawInI, some dInS, some rawTgtS, some dTgt, some hTgtS, some gapTgtS, some phiMesh =>
      let RposI := DInterval.ofURat spec.R_pos
      let RnegI := DInterval.ofURat spec.R_neg
      let oneI := DInterval.ofNat 1
      let halfI := DInterval.ofURat ⟨1, 2⟩
      let denR := DInterval.add RposI halfI
      if !denR.posGuard then none
      else
        let K4I := DInterval.divPos (DInterval.sq (DInterval.add RposI oneI)) denR
        let num5 := DInterval.add
          (DInterval.add (DInterval.pow RposI 3) (DInterval.mulNat 2 (DInterval.sq RposI)))
          (DInterval.add (DInterval.mulNat 3 RposI) (DInterval.ofURat ⟨3, 2⟩))
        let K5I := DInterval.divPos num5 denR
        let lgm := fiveToNineLGMCaps 5
        some {
          pL_lo := (DInterval.ofURat spec.pL).lo
          pU_hi := (DInterval.ofURat spec.pU).hi
          RposI := RposI
          RnegI := RnegI
          K4I := K4I
          K5I := K5I
          c0_lo := (DInterval.ofURat spec.c0).lo
          cap_hi := (DInterval.ofURat spec.cap).hi
          ihighI := DInterval.ofURat spec.I_high_sq5
          cpiS := (DInterval.mulNat 2 DInterval.invPiVal).hi
          lg2_nm1I := DInterval.ofURat lgm.lg2_nm1
          lg4_nm1I := DInterval.ofURat lgm.lg4_nm1
          lg6_nI := DInterval.ofURat lgm.lg6_n
          lg4_nI := DInterval.ofURat lgm.lg4_n
          lg3_nm1I := DInterval.ofURat lgm.lg3_nm1
          lg5_minI := DInterval.ofURat lgm.lg5_min
          rawInI := rawInI
          dInS := dInS
          rawTargetS := rawTgtS
          dTarget := dTgt
          hTargetS := hTgtS
          gapTargetS := gapTgtS
          phiMesh := phiMesh
        }
    | _, _, _, _, _, _, _ => none

/-! ## 3. Cell Emptiness Checker (`checkEmptyBox4`) -/

/-- Pure `Bool` cell emptiness checker: returns `true` only when no `StandardizedLaw P`
satisfying the stage hypotheses can have `(ρ, β, γ, m) ∈ box`. -/
def checkEmptyBox4 (g : InitGlobalDI) (box : Box4) : Bool :=
  if !box.valid then false
  else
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
    let bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
    -- E1: `m^2 ≤ min(pU * a_+, (1 - pL) * a_-, (1 - β^2) / 4)`
    let e1 : Bool :=
      if SInt.ble SInt.zero mlS then
        let m2_lo := (DInterval.sq (ptDI002 mlS)).lo
        let cap_p := (DInterval.mul (ptDI002 g.pU_hi) (ptDI002 asu0S)).hi
        let cap_q := (DInterval.mul (DInterval.sub oneI (ptDI002 g.pL_lo)) (ptDI002 asu1S)).hi
        let cap_b := (DInterval.divNat (DInterval.sub oneI (DInterval.sq (ptDI002 bminS))) 4).hi
        SInt.blt cap_p m2_lo || SInt.blt cap_q m2_lo || SInt.blt cap_b m2_lo
      else false
    if e1 then true
    else
      -- E2: `a_+^2 ≤ m * b_+`, `a_-^2 ≤ m * b_-`, `1 + β^2 ≤ 2 * m * ρ`
      let e2_pos := SInt.ble SInt.zero asl0S && SInt.ble SInt.zero bsu0S && SInt.ble SInt.zero muS &&
        SInt.blt (DInterval.mul (ptDI002 muS) (ptDI002 bsu0S)).hi (DInterval.sq (ptDI002 asl0S)).lo
      let e2_neg := SInt.ble SInt.zero asl1S && SInt.ble SInt.zero bsu1S && SInt.ble SInt.zero muS &&
        SInt.blt (DInterval.mul (ptDI002 muS) (ptDI002 bsu1S)).hi (DInterval.sq (ptDI002 asl1S)).lo
      let e2_cs := SInt.ble SInt.zero muS && SInt.ble SInt.zero ruS &&
        SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptDI002 muS) (ptDI002 ruS))).hi
          (DInterval.add oneI (DInterval.sq (ptDI002 bminS))).lo
      if e2_pos || e2_neg || e2_cs then true
      else
        -- E3: Hankel diagonal nonnegativity `0 ≤ DU0, DU1, denm0, denm1`
        let DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
        let DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
        let denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
        let denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
        if SInt.blt DU0I.hi SInt.zero || SInt.blt DU1I.hi SInt.zero ||
           SInt.blt denm0I.hi SInt.zero || SInt.blt denm1I.hi SInt.zero then true
        else
          -- E4: Probability bounds `pl ≤ p ≤ pu`
          let probBounds : Option (SInt × SInt) :=
            if SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
               SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
               g.RposI.posGuard && g.RnegI.posGuard && SInt.ble SInt.zero mlS then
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
              some (plS, puS)
            else none
          let e4 : Bool :=
            match probBounds with
            | some (plS, puS) => SInt.blt puS plS
            | none => false
          if e4 then true
          else
            -- E5a: Compulsory defect `dlower > d_in`
            let dlowerS := SInt.maxZero
              (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
                (DInterval.mulNat 6 (ptDI002 muS))).lo
            let e5_d : Bool :=
              match g.dInS with
              | some dInS => SInt.blt dInS dlowerS
              | none => false
            if e5_d then true
            else
              -- E5b: Score exclusion `num_e < 0` or `ccap < c0`
              let e5_c : Bool :=
                match g.rawInI with
                | some rInI =>
                  if SInt.blt SInt.zero rlS then
                    let num_eI := DInterval.sub (DInterval.divNat rInI 5)
                      (DInterval.divNat
                        (DInterval.mul
                          (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                            (DInterval.sub oneI (DInterval.divNat rInI 2)))
                          (ptDI002 dlowerS)) 6)
                    if SInt.blt num_eI.hi SInt.zero then true
                    else
                      let ccap_e := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
                        (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi
                      let ccapS := SInt.min g.cap_hi ccap_e
                      SInt.blt ccapS g.c0_lo
                  else false
                | none => false
              if e5_c then true
              else
                -- E5c: Gram projection `Mc < rl^2 + dist^2 / (1 - bmin^2)`
                let e5_gram : Bool :=
                  if SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi &&
                     SInt.ble SInt.zero rlS && SInt.ble rlS ruS &&
                     SInt.blt (DInterval.sq (ptDI002 bminS)).hi oneI.lo then
                    let DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
                    let DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
                    let corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
                    let corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
                    let MradS := SInt.min (DInterval.mul g.RposI (ptDI002 ruS)).hi
                      (DInterval.add oneI (DInterval.mul g.K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
                    let diffRI := DInterval.sub g.RposI g.RnegI
                    if diffRI.nonnegGuard then
                      let Mc_hankS := (DInterval.sub
                        (DInterval.divNat
                          (DInterval.add (DInterval.mul (DInterval.add g.RposI g.RnegI) (ptDI002 ruS))
                            (DInterval.mul diffRI (ptDI002 guS))) 2)
                        (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
                      let McS := SInt.min MradS Mc_hankS
                      let rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
                        (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
                      let rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
                        (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
                      let distS := SInt.maxZero (SInt.max
                        (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
                        (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
                      let den_b := DInterval.sub oneI (DInterval.sq (ptDI002 bminS))
                      if den_b.posGuard then
                        let gram_loS := (DInterval.add (DInterval.sq (ptDI002 rlS))
                          (DInterval.divPos (DInterval.sq (ptDI002 distS)) den_b)).lo
                        SInt.blt McS gram_loS
                      else false
                    else false
                  else false
                if e5_gram then true
                else
                  -- E5d: Central-gap endpoint contradiction `Au < Al0` or `Bu < Bl0`
                  match g.dInS, probBounds with
                  | some dInS, some (plS, puS) =>
                    if SInt.blt SInt.zero plS && SInt.blt puS oneI.lo && SInt.blt SInt.zero mlS &&
                       SInt.ble SInt.zero rlS && SInt.ble rlS ruS &&
                       SInt.blt oneI.hi sigma10DI.lo then
                      let sp_inS := (DInterval.sub
                        (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
                        (ptDI002 dInS)).lo
                      if SInt.blt SInt.zero sp_inS then
                        let denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
                        let denB := DInterval.mulNat 6 (ptDI002 puS)
                        if denA.posGuard && denB.posGuard then
                          let AuS := SInt.min g.RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi
                          let BuS := SInt.min g.RposI.hi (DInterval.divPos (ptDI002 asu0S) (ptDI002 mlS)).hi
                          let Al0S := (DInterval.divPos (ptDI002 sp_inS) denA).lo
                          let Bl0S := (DInterval.divPos (ptDI002 sp_inS) denB).lo
                          SInt.blt AuS Al0S || SInt.blt BuS Bl0S
                        else false
                      else false
                    else false
                  | _, _ => false

/-! ## 4. Active Leaf Helpers (`centralGapGAtRDI`, `quadUpperScalarSInt`, `checkPhaseMeshLoops`) -/

/-- Outward `DInterval` enclosure of `centralGapG a r r = r^4 / 12 + a r^3 / 6 - a^3 r / 6 + a^4 / 12`. -/
def centralGapGAtRDI (aS rS : SInt) : DInterval :=
  let aI := ptDI002 aS
  let rI := ptDI002 rS
  let t1 := DInterval.divNat (DInterval.pow rI 4) 12
  let t2 := DInterval.divNat (DInterval.mul aI (DInterval.pow rI 3)) 6
  let t3 := DInterval.divNat (DInterval.mul (DInterval.pow aI 3) rI) 6
  let t4 := DInterval.divNat (DInterval.pow aI 4) 12
  DInterval.add (DInterval.sub (DInterval.add t1 t2) t3) t4

/-- Computes `max_{|c * kk + ph * uv| + sF}` over the 8 corners
`(kk, ph, uv) ∈ {kLo, kHi} × {phlo, 2/5} × {ulo, uhi}` as an upper `SInt`. -/
def lin8MaxHiSInt (cS sF_S kLoS kHiS phloS uloS uhiS : SInt) : SInt :=
  let phhiI := DInterval.ofURat ⟨2, 5⟩
  let eval1 (kkS : SInt) (phI : DInterval) (uvS : SInt) : SInt :=
    let termI := DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 kkS)) (DInterval.mul phI (ptDI002 uvS))
    let absHi := SInt.max (SInt.absVal termI.lo) (SInt.absVal termI.hi)
    (DInterval.add (ptDI002 absHi) (ptDI002 sF_S)).hi
  let phloI := ptDI002 phloS
  let m0 := SInt.max (eval1 kLoS phloI uloS) (eval1 kLoS phloI uhiS)
  let m1 := SInt.max (eval1 kLoS phhiI uloS) (eval1 kLoS phhiI uhiS)
  let m2 := SInt.max (eval1 kHiS phloI uloS) (eval1 kHiS phloI uhiS)
  let m3 := SInt.max (eval1 kHiS phhiI uloS) (eval1 kHiS phhiI uhiS)
  SInt.max (SInt.max m0 m1) (SInt.max m2 m3)

/-- Computes the 16-corner maximum of `sharedGapValA gam_pot loss_val r_v b_v g_v s_v` as an upper `SInt`. -/
def sharedGapAstarHiSInt (gamPotI lossValI : DInterval)
    (rlS ruS blS buS glS guS sigLoS sigHiS : SInt) : SInt :=
  let threeI := DInterval.ofNat 3
  let fiveI := DInterval.ofNat 5
  let evalCorner (rS bS gS sS : SInt) : SInt :=
    let rI := ptDI002 rS
    let bI := ptDI002 bS
    let gI := ptDI002 gS
    let sI := ptDI002 sS
    let t1 := DInterval.mul bI
      (DInterval.add (DInterval.divNat (DInterval.mul (DInterval.add sI threeI) rI) 2) gI)
    let t2 := DInterval.divNat (DInterval.mul (DInterval.add sI fiveI) (DInterval.pow rI 3)) 8
    let t3 := DInterval.divNat (DInterval.mul (DInterval.sq rI) gI) 8
    let t4 := DInterval.divNat (DInterval.mulNat 3 (DInterval.mul gamPotI (DInterval.sub rI gI))) 2
    let t5 := DInterval.divNat rI 2
    (DInterval.sub (DInterval.sub (DInterval.add (DInterval.sub (DInterval.add t1 t2) t3) t4) t5) lossValI).hi
  let maxS (rS bS gS : SInt) : SInt :=
    SInt.max (evalCorner rS bS gS sigLoS) (evalCorner rS bS gS sigHiS)
  let maxGS (rS bS : SInt) : SInt :=
    SInt.max (maxS rS bS glS) (maxS rS bS guS)
  let maxBGS (rS : SInt) : SInt :=
    SInt.max (maxGS rS blS) (maxGS rS buS)
  SInt.max (maxBGS rlS) (maxBGS ruS)

/-- Zero-`sqrt` two-corner check certifying `|H| ≤ H_capS.toReal` via
`conservationRemainder_and_abs_H_two_corner_bounds.2`. -/
def checkTwoCornerHCap (KF_S AconstS c0S ccapS rlS glTermS qExtraS lin0S lin1S HcapS : SInt) : Bool :=
  if !SInt.ble SInt.zero HcapS then false
  else
    let checkAt (cS linS : SInt) : Bool :=
      let qbI := DInterval.add (DInterval.add (DInterval.mul (ptDI002 cS) (ptDI002 rlS)) (ptDI002 glTermS)) (ptDI002 qExtraS)
      if !qbI.posGuard then false
      else
        let slopeRhs := (DInterval.mulNat 2 (DInterval.mul qbI (ptDI002 HcapS))).lo
        let valI := DInterval.sub
          (DInterval.add
            (DInterval.add (ptDI002 KF_S) (DInterval.mul (ptDI002 cS) (ptDI002 AconstS)))
            (DInterval.mul (ptDI002 linS) (ptDI002 HcapS)))
          (DInterval.mul qbI (DInterval.sq (ptDI002 HcapS)))
        SInt.ble linS slopeRhs && SInt.blt valI.hi SInt.zero
    checkAt c0S lin0S && checkAt ccapS lin1S

/-- Computes an upper `SInt` bound on `a_hi + b_hi * h - q2_lo * h^2` across `h ∈ [j / 16, (j + 1) / 16]`
matching the 4 exact branches of `quad_interval_upper_of_scalars`. -/
def quadMesh16UpperSInt (aHi bHi q2Lo : SInt) (j : Nat) : SInt :=
  let lI := DInterval.ofURat ⟨j, 16⟩
  let rI := DInterval.ofURat ⟨Nat.add j 1, 16⟩
  let evalEnd (hI : DInterval) : SInt :=
    (DInterval.sub (DInterval.add (ptDI002 aHi) (DInterval.mul (ptDI002 bHi) hI))
      (DInterval.mul (ptDI002 q2Lo) (DInterval.sq hI))).hi
  if SInt.ble q2Lo SInt.zero then
    SInt.max (evalEnd lI) (evalEnd rI)
  else
    -- `0 < q2Lo` (`(ptDI002 q2Lo).posGuard = true`):
    let two_q2_l := (DInterval.mulNat 2 (DInterval.mul (ptDI002 q2Lo) lI)).lo
    let two_q2_r := (DInterval.mulNat 2 (DInterval.mul (ptDI002 q2Lo) rI)).hi
    if SInt.ble bHi two_q2_l then
      evalEnd lI
    else if SInt.ble two_q2_r bHi then
      evalEnd rI
    else
      let four_q2 := DInterval.mulNat 4 (ptDI002 q2Lo)
      (DInterval.add (ptDI002 aHi) (DInterval.divPos (DInterval.sq (ptDI002 bHi)) four_q2)).hi

/-- Checks one `(sgn_neg, K_v, U_v, C_v, ρ_v)` corner on mesh bin `j` at `philS` and `phiuS`. -/
def checkPhaseCornerBin (KF_S sF_S AstarS priceS glS sigHiS dCellS : SInt)
    (sgnNeg : Bool) (KvS UvS CvS rhovS philS phiuS : SInt) (j : Nat) : Bool :=
  let cI := ptDI002 CvS
  let rhoI := ptDI002 rhovS
  let p_aHi := (DInterval.sub (DInterval.add (ptDI002 KF_S) (DInterval.mul cI (ptDI002 AstarS)))
    (DInterval.mulNat 5 (DInterval.mul cI rhoI))).hi
  let ckI := DInterval.mul cI (ptDI002 KvS)
  let p_bHi := (if sgnNeg then DInterval.sub (ptDI002 sF_S) ckI else DInterval.add (ptDI002 sF_S) ckI).hi
  let p_q2Lo := (DInterval.mul cI rhoI).lo
  let pmaxS := quadMesh16UpperSInt p_aHi p_bHi p_q2Lo j
  let q_aHi := (DInterval.divNat
    (DInterval.mulNat 5 (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigHiS)) rhoI)) 6).hi
  let q_bHi := if sgnNeg then SInt.negate UvS else UvS
  let q_q2Lo := (DInterval.divNat (ptDI002 glS) 2).lo
  let qmaxS := quadMesh16UpperSInt q_aHi q_bHi q_q2Lo j
  let cPriceI := DInterval.mul cI (ptDI002 priceS)
  let checkPhi (phS : SInt) : Bool :=
    let lhsHi := (DInterval.add (ptDI002 pmaxS) (DInterval.mul (ptDI002 phS) (ptDI002 qmaxS))).hi
    let rhsLo := (DInterval.mul (ptDI002 dCellS)
      (DInterval.add (DInterval.divNat (DInterval.mulNat 5 (ptDI002 phS)) 6) cPriceI)).lo
    SInt.ble lhsHi rhsLo
  checkPhi philS && checkPhi phiuS

/-- Structural loop over `j = 0 .. cells_h - 1` walking `phiMesh : List DInterval` in O(1) per bin. -/
def checkPhaseMeshLoops (KF_S sF_S AstarS priceS c0S ccapS rlS ruS glS sigHiS
    kLoS kHiS uloS uhiS dCellS minCPriceLo : SInt)
    (rem j : Nat) (mesh : List DInterval) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    match mesh with
    | ph_j :: ph_jp1 :: rest =>
      let philS := ph_jp1.lo
      let phiuS := ph_j.hi
      let denPos := SInt.ble SInt.zero philS &&
        SInt.blt SInt.zero
          (DInterval.add (DInterval.divNat (DInterval.mulNat 5 (ptDI002 philS)) 6) (ptDI002 minCPriceLo)).lo
      if !denPos then false
      else
        let okPos :=
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS false kHiS uhiS c0S rlS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS false kHiS uhiS c0S ruS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS false kHiS uhiS ccapS rlS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS false kHiS uhiS ccapS ruS philS phiuS j
        let okNeg :=
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS true kLoS uloS c0S rlS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS true kLoS uloS c0S ruS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS true kLoS uloS ccapS rlS philS phiuS j &&
          checkPhaseCornerBin KF_S sF_S AstarS priceS glS sigHiS dCellS true kLoS uloS ccapS ruS philS phiuS j
        forceCountBool (okPos && okNeg) fun stepOk =>
          if stepOk then
            checkPhaseMeshLoops KF_S sF_S AstarS priceS c0S ccapS rlS ruS glS sigHiS
              kLoS kHiS uloS uhiS dCellS minCPriceLo rem' (Nat.add j 1) (ph_jp1 :: rest)
          else false
    | _ => false

/-! ## 5. Active Leaf Verifier (`checkActiveBox4`) and Tree Verifier (`checkInitStageSpec`) -/

/-- Pure `Bool` active-leaf verifier certifying all requested stage targets (`raw_target`,
`d_target`, `H_target`, `gap_target`) on `box` using leaf witnesses `(cells_h, d_cell)`. -/
def checkActiveBox4 (g : InitGlobalDI) (box : Box4) (cells_h : Nat) (d_cell : URat) : Bool :=
  if !(box.valid && d_cell.valid && Nat.ble 1 cells_h && Nat.ble cells_h 49) then false
  else
    let dTgtOk : Bool :=
      match g.dTarget with
      | none => true
      | some dTgt => URat.leVal d_cell dTgt
    if !dTgtOk then false
    else
      let oneI := DInterval.ofNat 1
      let rlS := (DInterval.ofURat box.rl).lo
      let ruS := (DInterval.ofURat box.ru).hi
      let blS := (DInterval.ofSRat box.bl).lo
      let buS := (DInterval.ofSRat box.bu).hi
      let glS := (DInterval.ofSRat box.gl).lo
      let guS := (DInterval.ofSRat box.gu).hi
      let mlS := (DInterval.ofURat box.ml).lo
      let muS := (DInterval.ofURat box.mu).hi
      if !(SInt.blt SInt.zero rlS && SInt.ble rlS ruS &&
           SInt.ble blS buS && SInt.ble glS guS &&
           SInt.blt SInt.zero mlS && SInt.ble mlS muS &&
           g.RposI.posGuard && g.RnegI.posGuard &&
           SInt.blt oneI.hi sigma10DI.lo && sqrt5DI.posGuard) then false
      else
        let asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
        let asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
        let asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
        let asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
        let bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
        let bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
        let bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
        let bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
        let DU0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
        let DU1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
        let denm0I := DInterval.sub (DInterval.mul g.RposI (ptDI002 muS)) (ptDI002 asl0S)
        let denm1I := DInterval.sub (DInterval.mul g.RnegI (ptDI002 muS)) (ptDI002 asl1S)
        if !(SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
             SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
             SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) then false
        else
          -- Probability enclosure `[plS, puS]`
          let pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
          let num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
          let den_hk0 := DInterval.mul g.RposI (ptDI002 DU0I.hi)
          let ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
          let num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
          let den_hk1 := DInterval.mul g.RnegI (ptDI002 DU1I.hi)
          if !(den_hk0.posGuard && den_hk1.posGuard) then false
          else
            let pl_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RposI)
              (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
            let plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
            let ql_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) g.RnegI)
              (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
            let qlS := SInt.max ql_cs ql_hk
            let puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
            if !(SInt.blt SInt.zero plS && SInt.blt puS oneI.lo && SInt.ble plS puS) then false
            else
              -- Signwise Hankel `c4u`, `McS`, `etacS`
              let DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
              let DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
              let corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
              let corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
              let c4u0S := (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsu0S)) (ptDI002 corr0S)).hi
              let c4u1S := (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsu1S)) (ptDI002 corr1S)).hi
              let MradS := SInt.min (DInterval.mul g.RposI (ptDI002 ruS)).hi
                (DInterval.add oneI (DInterval.mul g.K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
              let diffRI := DInterval.sub g.RposI g.RnegI
              if !diffRI.nonnegGuard then false
              else
                let Mc_hankS := (DInterval.sub
                  (DInterval.divNat
                    (DInterval.add (DInterval.mul (DInterval.add g.RposI g.RnegI) (ptDI002 ruS))
                      (DInterval.mul diffRI (ptDI002 guS))) 2)
                  (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
                let McS := SInt.min MradS Mc_hankS
                if !SInt.blt McS (DInterval.ofNat 3).lo then false
                else
                  let corr5_0S := (DInterval.divPos
                    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul g.RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo)))
                    (ptDI002 DU0I.hi)).lo
                  let corr5_1S := (DInterval.divPos
                    (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul g.RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo)))
                    (ptDI002 DU1I.hi)).lo
                  let eta_radS := SInt.min (DInterval.mul g.RposI (ptDI002 MradS)).hi
                    (DInterval.add oneI (DInterval.mul g.K5I (DInterval.sub (ptDI002 ruS) oneI))).hi
                  let eta_hankS := (DInterval.sub
                    (DInterval.add (DInterval.mul g.RposI (ptDI002 c4u0S)) (DInterval.mul g.RnegI (ptDI002 c4u1S)))
                    (DInterval.add (ptDI002 corr5_0S) (ptDI002 corr5_1S))).hi
                  let etacS := SInt.min eta_radS (SInt.min (DInterval.mul g.RposI (ptDI002 McS)).hi eta_hankS)
                  -- Paired Fourier `KF_S`, `sF_S`
                  let g_abs_loS := SInt.maxZero (SInt.max glS (SInt.negate guS))
                  let g_abs_hiS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
                  let RgDiffI := DInterval.sub g.RposI (ptDI002 g_abs_hiS)
                  if !(SInt.blt (DInterval.sq (ptDI002 g_abs_hiS)).hi (DInterval.ofNat 2).lo &&
                       SInt.blt (DInterval.mulNat 2 (ptDI002 g_abs_hiS)).hi g.RposI.lo &&
                       SInt.ble g_abs_hiS (DInterval.ofURat ⟨37, 20⟩).lo &&
                       RgDiffI.posGuard) then false
                  else
                    let A_lowI := DInterval.divNat
                      (DInterval.sub (DInterval.ofNat 2) (DInterval.sq (ptDI002 g_abs_loS))) 24
                    let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptDI002 McS))
                    let tStarQuotI := DInterval.divPos tenSub2M (DInterval.mulNat 2 RgDiffI)
                    let tStarI : DInterval := ⟨SInt.min g_abs_hiS tStarQuotI.lo, SInt.min g_abs_hiS tStarQuotI.hi⟩
                    let Z_linI := DInterval.add (ptDI002 etacS) (DInterval.mulNat 10 (ptDI002 g_abs_hiS))
                    let Z_quadI := DInterval.sub
                      (DInterval.add (DInterval.mul g.RposI (DInterval.sub (ptDI002 McS) oneI))
                        (DInterval.mul tenSub2M tStarI))
                      (DInterval.mul RgDiffI (DInterval.sq tStarI))
                    let Z_lowI := DInterval.divNat
                      ⟨SInt.min Z_linI.lo Z_quadI.lo, SInt.min Z_linI.hi Z_quadI.hi⟩ 120
                    let g2I := DInterval.sq (ptDI002 g_abs_hiS)
                    let M6_linI := DInterval.mul g.RposI (ptDI002 etacS)
                    let M6_quadI := DInterval.add
                      (DInterval.add (DInterval.add oneI (DInterval.mulNat 3 g2I)) (DInterval.sq g2I))
                      (DInterval.mul
                        (DInterval.add
                          (DInterval.add (DInterval.sq g.RposI)
                            (DInterval.mulNat 2 (DInterval.mul g.RposI (ptDI002 g_abs_hiS))))
                          (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.ofNat 2)))
                        (DInterval.sub (DInterval.sub (ptDI002 McS) oneI) (DInterval.sq (ptDI002 g_abs_loS))))
                    let M6I : DInterval := ⟨SInt.min M6_linI.lo M6_quadI.lo, SInt.min M6_linI.hi M6_quadI.hi⟩
                    let E_lowI := DInterval.add
                      (DInterval.add (DInterval.divNat M6I 720) (DInterval.divNat g2I 72))
                      (DInterval.divNat
                        (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat g2I 144)) 3) 5)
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
                    if !SInt.ble SInt.zero sF_S then false
                    else
                      -- `kLoS, kHiS, uloS, uhiS, AconstS, AstarS, priceS`
                      let c4lo0S :=
                        if SInt.ble SInt.zero bsl0S then
                          (DInterval.divPos (DInterval.sq (ptDI002 bsl0S)) (ptDI002 asu0S)).lo
                        else SInt.zero
                      let c4lo1S :=
                        if SInt.ble SInt.zero bsl1S then
                          (DInterval.divPos (DInterval.sq (ptDI002 bsl1S)) (ptDI002 asu1S)).lo
                        else SInt.zero
                      let rg_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 glS)).lo
                        (DInterval.mul (ptDI002 ruS) (ptDI002 glS)).lo
                      let rg_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 guS)).hi
                        (DInterval.mul (ptDI002 ruS) (ptDI002 guS)).hi
                      let kLoS := (DInterval.sub
                        (DInterval.sub (DInterval.sub (ptDI002 c4lo0S) (ptDI002 c4u1S)) (DInterval.mulNat 3 (ptDI002 buS)))
                        (DInterval.divNat (DInterval.mulNat 3 (ptDI002 rg_hiS)) 2)).lo
                      let kHiS := (DInterval.sub
                        (DInterval.sub (DInterval.sub (ptDI002 c4u0S) (ptDI002 c4lo1S)) (DInterval.mulNat 3 (ptDI002 blS)))
                        (DInterval.divNat (DInterval.mulNat 3 (ptDI002 rg_loS)) 2)).hi
                      let uloS := (DInterval.ofSRat ⟨true, 1, 2⟩).lo
                      let uhiS := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI002 McS)) 3)
                        (DInterval.ofURat ⟨1, 2⟩)).hi
                      let rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
                        (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
                      let rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
                        (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
                      let distS := SInt.maxZero (SInt.max
                        (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
                        (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
                      let lossValI := DInterval.divNat (DInterval.sq (ptDI002 distS)) 4
                      let gamPotI := DInterval.divNat (DInterval.sq (DInterval.sub g.RnegI (ptDI002 rlS))) 8
                      let JhS := SInt.min (DInterval.add (ptDI002 ruS) (DInterval.mulNat 2 (ptDI002 muS))).hi
                        (DInterval.divNat
                          (DInterval.sub (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS))
                            (ptDI002 glS)) 3).hi
                      let JgHiS := (DInterval.add (ptDI002 JhS) (ptDI002 guS)).hi
                      let bjCorner (bS jgS : SInt) : SInt :=
                        (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (ptDI002 bS) (ptDI002 jgS))) 2).hi
                      let bjS := SInt.max
                        (SInt.max (bjCorner blS glS) (bjCorner blS JgHiS))
                        (SInt.max (bjCorner buS glS) (bjCorner buS JgHiS))
                      let chargeUnlicS := (DInterval.add
                        (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul gamPotI (DInterval.sub (ptDI002 ruS) (ptDI002 glS)))) 2)
                        (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul (DInterval.sq (ptDI002 ruS)) (ptDI002 JhS))) 8)).hi
                      let chargeS : SInt :=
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
                      let AconstS := (DInterval.sub
                        (DInterval.sub
                          (DInterval.add (DInterval.add (ptDI002 bjS) (ptDI002 chargeS))
                            (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                          (DInterval.divNat (ptDI002 rlS) 2))
                        lossValI).hi
                      let convCondLo := (DInterval.mulNat 3
                        (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 5)) (ptDI002 rlS))).lo
                      if !SInt.ble guS convCondLo then false
                      else
                        let AstarS := sharedGapAstarHiSInt gamPotI lossValI
                          rlS ruS blS buS glS guS sigma10DI.lo sigma10DI.hi
                        let priceS := (DInterval.add (DInterval.divNat (ptDI002 blS) 2)
                          (DInterval.divNat (DInterval.sq (ptDI002 rlS)) 8)).lo
                        -- Stage-dependent `phloS`, `ccapS`, and `qExtraS`
                        let dlowerS := SInt.maxZero
                          (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
                            (DInterval.mulNat 6 (ptDI002 muS))).lo
                        let phloS : SInt :=
                          match g.rawInI with
                          | none => SInt.zero
                          | some rInI =>
                            SInt.maxZero
                              (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                                (DInterval.sub oneI (DInterval.divNat rInI 2))).lo
                        let ccapOpt : Option SInt :=
                          match g.rawInI with
                          | none => some g.cap_hi
                          | some rInI =>
                            let num_eI := DInterval.sub (DInterval.divNat rInI 5)
                              (DInterval.divNat
                                (DInterval.mul
                                  (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
                                    (DInterval.sub oneI (DInterval.divNat rInI 2)))
                                  (ptDI002 dlowerS)) 6)
                            if SInt.ble SInt.zero num_eI.hi then
                              let ccap_e := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
                                (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi
                              let ccapS := SInt.min g.cap_hi ccap_e
                              if SInt.ble g.c0_lo ccapS then some ccapS else none
                            else none
                        match ccapOpt with
                        | none => false
                        | some ccapS =>
                          let glTermS := SInt.min
                            (DInterval.divNat (DInterval.mul (ptDI002 phloS) (ptDI002 glS)) 2).lo
                            (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI002 glS)) 2).lo
                          let lin0S := lin8MaxHiSInt g.c0_lo sF_S kLoS kHiS phloS uloS uhiS
                          let lin1S := lin8MaxHiSInt ccapS sF_S kLoS kHiS phloS uloS uhiS
                          -- Check `raw_target` if requested:
                          let rawOk : Bool :=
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
                          if !rawOk then false
                          else
                            -- Extra curvature `qExtraS` (0 if unlicensed, positive if `raw_in, d_in` present and positive):
                            let qExtraS : SInt :=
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
                            -- Certify `|H| ≤ cells_h / 16` AND `|H| ≤ H_target` (if requested):
                            let hMeshCapS := (DInterval.ofURat ⟨cells_h, 16⟩).lo
                            let hMeshOk := checkTwoCornerHCap KF_S AconstS g.c0_lo ccapS
                              rlS glTermS qExtraS lin0S lin1S hMeshCapS
                            let hTgtOk : Bool :=
                              match g.hTargetS with
                              | none => true
                              | some hTgtS =>
                                checkTwoCornerHCap KF_S AconstS g.c0_lo ccapS
                                  rlS glTermS qExtraS lin0S lin1S hTgtS
                            if !(hMeshOk && hTgtOk) then false
                            else
                              -- Certify `supportGapDefect P ≤ d_cell` via mesh-16 trilinear loops:
                              let dCellS := (DInterval.ofURat d_cell).lo
                              let minCPriceLo := SInt.min
                                (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 priceS)).lo
                                (DInterval.mul (ptDI002 ccapS) (ptDI002 priceS)).lo
                              let phaseOk := checkPhaseMeshLoops
                                KF_S sF_S AstarS priceS g.c0_lo ccapS rlS ruS glS sigma10DI.hi
                                kLoS kHiS uloS uhiS dCellS minCPriceLo cells_h 0 g.phiMesh
                              if !phaseOk then false
                              else
                                -- Certify `gap_target = some (Al_tgt, Bl_tgt)` if requested:
                                match g.gapTargetS with
                                | none => true
                                | some (alTgtHiS, blTgtHiS) =>
                                  let dCellHiS := (DInterval.ofURat d_cell).hi
                                  let dEffHiS :=
                                    match g.dInS with
                                    | none => dCellHiS
                                    | some dInS => SInt.min dInS dCellHiS
                                  let spOutS := (DInterval.sub
                                    (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
                                    (ptDI002 dEffHiS)).lo
                                  if !SInt.blt SInt.zero spOutS then false
                                  else
                                    let denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
                                    let denB := DInterval.mulNat 6 (ptDI002 puS)
                                    if !(denA.posGuard && denB.posGuard) then false
                                    else
                                      let AlOutS := (DInterval.divPos (ptDI002 spOutS) denA).lo
                                      let BlOutS := (DInterval.divPos (ptDI002 spOutS) denB).lo
                                      SInt.ble alTgtHiS AlOutS && SInt.ble blTgtHiS BlOutS

/-- Structural recursion verifying an `InitTree4` over `box : Box4`. -/
def checkInitTree4 (g : InitGlobalDI) (box : Box4) (tree : InitTree4) : Bool :=
  match tree with
  | .leafEmpty => checkEmptyBox4 g box
  | .leafOk cells_h d_cell => checkActiveBox4 g box cells_h d_cell
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      forceCountBool (checkInitTree4 g bL left) fun okL =>
        if okL then checkInitTree4 g bR right else false

/-- Top-level pure `Bool` verifier for an `InitStageSpec`. -/
def checkInitStageSpec (spec : InitStageSpec) : Bool :=
  match buildInitGlobalDI spec with
  | none => false
  | some g => checkInitTree4 g spec.root spec.tree

end BerryEsseen
