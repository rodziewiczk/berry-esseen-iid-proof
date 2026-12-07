module

public import BerryEsseen.Certificates.FiveCount002InitialDefs
public import BerryEsseen.Certificates.FiveGeneralCountDefs

/-!
# General Five-Summand Conservation Initializer & Algebraic Resource Export Definitions (`FiveGeneralInitialDefs`)

Generalizes `BerryEsseen.Certificates.FiveCount002InitialDefs` to arbitrary probability panels
`(0, 99 / 100]` and arbitrary third-moment bands `[ρLo, ρHi]` (`B0`, `BN`, `B2`, `B3`), adding:

1. **Cellwise one-sided support-ray refinement (`selectGenCellRnegDI`, `selectGenCellRposDI`)** and
   asymmetric support radii `(R_neg, R_pos)` without assuming `R_neg ≤ R_pos`.
2. **Quadratic central-gap endpoint barriers (`quadGapLowerSInt`), quadratic defect floor (`mqLoS`),
   outer-excess contradiction (`doutS < 0`), and `.leafEmptyD` exclusion leaves (`GenInitTree4`).**
3. **Central-gap phase-price alternative (`AcentralS`, `priceCentralS`)** alongside `sharedGapAstarHiSInt`.
4. **Stage-chain verifier (`checkGenInitChain`) and 8-step `DInterval` algebraic resource export
   (`checkAlgebraicResourceExclude`, `checkAlgebraicResourceToCount`, `checkGeneral5RootEntry`)**
   producing kernel-checked `General5CountSpec` hypotheses with zero manual per-panel glue.

All real soundness theorems are proved in `BerryEsseen.Certificates.FiveGeneralInitialCerts`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Tree, Export, and Stage Data Structures -/

/-- Adaptive 4D split tree supporting moment/Hankel emptiness (`.leafEmpty`), defect-refined
gap-endpoint emptiness (`.leafEmptyD`), and active target-certifying leaves (`.leafOk`). -/
inductive GenInitTree4 where
  | leafEmpty : GenInitTree4
  | leafEmptyD (cells_h : Nat) (d_cell : URat) : GenInitTree4
  | leafOk (cells_h : Nat) (d_cell : URat) : GenInitTree4
  | split (axis : Nat) (mid : SRat) (left right : GenInitTree4) : GenInitTree4
deriving Repr, DecidableEq

/-- Moment and conditional-variance bounds exported across all `.leafOk` leaves of a final
conservation-initializer stage. -/
structure GenInitExports where
  rlOut : URat
  blOut : SRat
  buOut : SRat
  mlOut : URat
  muOut : URat
  guOut : SRat
  thOut : URat
deriving Repr, DecidableEq

/-- Complete specification of one general conservation-acquisition stage at `n = 5`. -/
structure GenInitStageSpec where
  pL : URat
  pU : URat
  R_pos : URat
  R_neg : URat
  c0 : URat
  cap : URat
  I_high_sq5 : URat
  negRays : List (SRat × Nat)
  posRays : List (SRat × Nat)
  root : Box4
  raw_in : Option URat
  d_in : Option URat
  raw_target : Option URat
  d_target : Option URat
  H_target : Option URat
  gap_target : Option (URat × URat)
  final_exports : Option GenInitExports
  forbid_ok : Bool
  tree : GenInitTree4
deriving Repr, DecidableEq

/-- Precomputed `DInterval` / `SInt` constants shared across all nodes of a `GenInitStageSpec`. -/
structure GenInitGlobalDI where
  pL_lo : SInt
  pU_hi : SInt
  RposFbI : DInterval
  RnegFbI : DInterval
  negRays : List (SRat × Nat)
  posRays : List (SRat × Nat)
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
  finalExports : Option GenInitExports
  forbidOk : Bool
  phiMesh : List DInterval

/-- Validates `GenInitExports` fields. -/
def GenInitExports.valid (e : GenInitExports) : Bool :=
  e.rlOut.pos && e.blOut.valid && e.buOut.valid && SRat.leVal e.blOut e.buOut &&
  e.mlOut.pos && e.muOut.pos && URat.leVal e.mlOut e.muOut &&
  e.guOut.valid && e.thOut.valid && URat.ltVal e.thOut ⟨1, 1⟩

def parseGenRawInDI (raw_in : Option URat) : Option (Option DInterval) :=
  match raw_in with
  | none => some none
  | some rIn =>
    if rIn.valid && URat.leVal rIn ⟨2, 1⟩ then some (some (DInterval.ofURat rIn))
    else none

def parseGenDInDI (d_in : Option URat) : Option (Option SInt) :=
  match d_in with
  | none => some none
  | some dIn => if dIn.valid then some (some (DInterval.ofURat dIn).hi) else none

def parseGenRawTgtDI (raw_target : Option URat) : Option (Option SInt) :=
  match raw_target with
  | none => some none
  | some rT => if rT.valid then some (some (DInterval.ofURat rT).lo) else none

def parseGenDTgtDI (d_target : Option URat) : Option (Option URat) :=
  match d_target with
  | none => some none
  | some dT => if dT.valid then some (some dT) else none

def parseGenHTgtDI (H_target : Option URat) : Option (Option SInt) :=
  match H_target with
  | none => some none
  | some hT => if hT.valid then some (some (DInterval.ofURat hT).lo) else none

def parseGenGapTgtDI (gap_target : Option (URat × URat)) : Option (Option (SInt × SInt)) :=
  match gap_target with
  | none => some none
  | some (aT, bT) =>
    if aT.valid && bT.valid then
      some (some ((DInterval.ofURat aT).hi, (DInterval.ofURat bT).hi))
    else none

def parseGenExpDI (final_exports : Option GenInitExports) : Option (Option GenInitExports) :=
  match final_exports with
  | none => some none
  | some e => if e.valid then some (some e) else none

/-- Validates `spec : GenInitStageSpec` and builds `GenInitGlobalDI`. -/
def buildGenInitGlobalDI (spec : GenInitStageSpec) : Option GenInitGlobalDI :=
  if !(spec.pL.valid && spec.pU.valid && spec.R_pos.valid && spec.R_neg.valid &&
       spec.c0.valid && spec.cap.valid && spec.I_high_sq5.valid && spec.root.valid &&
       URat.ltVal ⟨0, 1⟩ spec.pL && URat.leVal spec.pL spec.pU && URat.ltVal spec.pU ⟨1, 1⟩ &&
       URat.ltVal ⟨0, 1⟩ spec.R_neg && URat.ltVal ⟨0, 1⟩ spec.R_pos &&
       URat.leVal ⟨1, 1⟩ spec.root.rl && URat.ltVal ⟨0, 1⟩ spec.root.ml &&
       URat.ltVal ⟨0, 1⟩ spec.c0 && URat.leVal spec.c0 spec.cap) then
    none
  else
    match parseGenRawInDI spec.raw_in with
    | none => none
    | some rawInI =>
    match parseGenDInDI spec.d_in with
    | none => none
    | some dInS =>
    match parseGenRawTgtDI spec.raw_target with
    | none => none
    | some rawTgtS =>
    match parseGenDTgtDI spec.d_target with
    | none => none
    | some dTgt =>
    match parseGenHTgtDI spec.H_target with
    | none => none
    | some hTgtS =>
    match parseGenGapTgtDI spec.gap_target with
    | none => none
    | some gapTgtS =>
    match parseGenExpDI spec.final_exports with
    | none => none
    | some finExp =>
    match buildPhiMesh16Aux 0 50 with
    | none => none
    | some phiMesh =>
      let lgm := fiveToNineLGMCaps 5
      some {
        pL_lo := (DInterval.ofURat spec.pL).lo
        pU_hi := (DInterval.ofURat spec.pU).hi
        RposFbI := DInterval.ofURat spec.R_pos
        RnegFbI := DInterval.ofURat spec.R_neg
        negRays := spec.negRays
        posRays := spec.posRays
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
        finalExports := finExp
        forbidOk := spec.forbid_ok
        phiMesh := phiMesh
      }

/-! ## 2. Cellwise Support-Ray Selectors & Central-Gap Quadratic Endpoint Barriers -/

/-- Cellwise `DInterval` negative-radius selector (mirroring `selectCellRnegDI`). -/
def selectGenCellRnegDI (rays : List (SRat × Nat)) (blS : SInt) (fb : DInterval) : DInterval :=
  match rays with
  | [] => fb
  | (bLo, R40) :: rest =>
    let radI := DInterval.ofURat ⟨R40, 40⟩
    if SInt.ble (DInterval.ofSRat bLo).hi blS && SInt.blt radI.hi fb.hi then
      radI
    else
      selectGenCellRnegDI rest blS fb

/-- Cellwise `DInterval` positive-radius selector (mirroring `selectCellRposDI`). -/
def selectGenCellRposDI (rays : List (SRat × Nat)) (buS : SInt) (fb : DInterval) : DInterval :=
  match rays with
  | [] => fb
  | (bHi, R40) :: rest =>
    let radI := DInterval.ofURat ⟨R40, 40⟩
    if SInt.ble buS (DInterval.ofSRat bHi).lo && SInt.blt radI.hi fb.hi then
      radI
    else
      selectGenCellRposDI rest buS fb

/-- Central-gap endpoint and quadratic-defect data on a `Box4` cell. -/
structure GenGapEndpoints where
  Al0S : SInt
  AuS : SInt
  Bl0S : SInt
  BuS : SInt
  qmS : SInt
  mqLoS : SInt
  doutS : SInt

/-- Outcome of `computeGenGapEndpointsDI`: `none` if central gap is unlicensed, `some .empty` if
endpoint inversion (`Al0S > AuS` or `Bl0S > BuS`) or outer-defect negativity (`doutS < 0`) excludes
the cell, and `some (.ok ep)` otherwise. -/
inductive GenGapEpResult where
  | empty : GenGapEpResult
  | ok (ep : GenGapEndpoints) : GenGapEpResult

/-- Positive-root lower bound `(6 v_+ + √((6 v_+)^2 + 4 zHi Δ)) / (2 zHi)` from
`StandardizedLaw.central_gap_quadratic_barriers`. -/
def quadGapLowerSInt (vS bS : SInt) (wlI wuI : DInterval) (muS dEffHiS : SInt) : SInt :=
  if !SInt.blt SInt.zero bS then SInt.zero
  else
    let vPosS := SInt.maxZero vS
    let deltaI := DInterval.sub (DInterval.mul wlI (ptDI002 bS)) (ptDI002 dEffHiS)
    if !SInt.blt SInt.zero deltaI.lo then SInt.zero
    else
      let zHiS := (DInterval.mul (DInterval.add wuI (DInterval.ofNat 6)) (ptDI002 muS)).hi
      let twoZ := DInterval.mulNat 2 (ptDI002 zHiS)
      if !twoZ.posGuard then SInt.zero
      else
        let sixV := DInterval.mulNat 6 (ptDI002 vPosS)
        let radI := DInterval.add (DInterval.sq sixV)
          (DInterval.mul (DInterval.mulNat 4 (ptDI002 zHiS)) (ptDI002 deltaI.lo))
        match DInterval.sqrtChecked radI with
        | none => SInt.zero
        | some sqI =>
          SInt.maxZero (DInterval.divPos (DInterval.add sixV (ptDI002 sqI.lo)) twoZ).lo

/-- Computes central-gap endpoint bounds `(Al0S, AuS, Bl0S, BuS)` and quadratic defect floor
`mqLoS ≤ m * (√(σ + 1) A - √(σ - 1) B)^2` under defect upper cap `dEffHiS`. -/
def computeGenGapEndpointsDI
    (plS puS mlS muS asl0S asu0S asl1S asu1S bsl0S bsl1S rlS guS : SInt)
    (RposI RnegI : DInterval) (dEffHiS : SInt) : Option GenGapEpResult :=
  let oneI := DInterval.ofNat 1
  let denSigM1 := DInterval.sub (ptDI002 sigma10DI.lo) oneI
  let denSigP1 := DInterval.add (ptDI002 sigma10DI.lo) oneI
  let spMaxS := SInt.max (DInterval.mul denSigM1 (ptDI002 rlS)).lo
    (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS)).lo
  let sp_S := (DInterval.sub (ptDI002 spMaxS) (ptDI002 dEffHiS)).lo
  if !SInt.blt SInt.zero sp_S then none
  else
    let denA := DInterval.mulNat 6 (DInterval.sub oneI (ptDI002 plS))
    let denB := DInterval.mulNat 6 (ptDI002 puS)
    if !(denA.posGuard && denB.posGuard && denSigM1.posGuard && denSigP1.posGuard &&
         SInt.blt SInt.zero mlS) then none
    else
      let AuS := SInt.min RnegI.hi (DInterval.divPos (ptDI002 asu1S) (ptDI002 mlS)).hi
      let BuS := SInt.min RposI.hi (DInterval.divPos (ptDI002 asu0S) (ptDI002 mlS)).hi
      let wuPosI := DInterval.sub (ptDI002 sigma10DI.hi) oneI
      let wuNegI := DInterval.add (ptDI002 sigma10DI.hi) oneI
      let qAlS := quadGapLowerSInt asl1S bsl1S denSigP1 wuNegI muS dEffHiS
      let qBlS := quadGapLowerSInt asl0S bsl0S denSigM1 wuPosI muS dEffHiS
      let Al0S := SInt.max (DInterval.divPos (ptDI002 sp_S) denA).lo qAlS
      let Bl0S := SInt.max (DInterval.divPos (ptDI002 sp_S) denB).lo qBlS
      if SInt.blt AuS Al0S || SInt.blt BuS Bl0S then some .empty
      else
        match DInterval.sqrtChecked denSigP1, DInterval.sqrtChecked denSigM1,
              DInterval.sqrtChecked wuNegI, DInterval.sqrtChecked wuPosI with
        | some sq_p1, some sq_m1, some su_p1, some su_m1 =>
          let q1 := (DInterval.sub (DInterval.mul (ptDI002 sq_p1.lo) (ptDI002 Al0S))
            (DInterval.mul (ptDI002 su_m1.hi) (ptDI002 BuS))).lo
          let q2 := (DInterval.sub (DInterval.mul (ptDI002 sq_m1.lo) (ptDI002 Bl0S))
            (DInterval.mul (ptDI002 su_p1.hi) (ptDI002 AuS))).lo
          let qmS := (DInterval.sq (ptDI002 (SInt.maxZero (SInt.max q1 q2)))).lo
          let mqLoS := (DInterval.mul (ptDI002 mlS) (ptDI002 qmS)).lo
          let doutS := (DInterval.sub (ptDI002 dEffHiS) (ptDI002 mqLoS)).hi
          if SInt.blt doutS SInt.zero then some .empty
          else some (.ok { Al0S := Al0S, AuS := AuS, Bl0S := Bl0S, BuS := BuS,
                           qmS := qmS, mqLoS := mqLoS, doutS := doutS })
        | _, _, _, _ => none

/-! ## 3. General Cell Emptiness Checker (`checkGenEmptyBox4`) -/

/-- Pure `Bool` cell emptiness checker over `box : Box4`. -/
def checkGenEmptyBox4 (g : GenInitGlobalDI) (box : Box4) : Bool :=
  if !box.valid then false
  else
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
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
    -- Positivity of `b_+, b_-, ρ` for every `StandardizedLaw`:
    if SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero then true
    else
      -- Tighten `mlS` via `(1 + bmin^2) / (2 ru)` and `asl^2 / bsu`:
      let ml_rho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptDI002 bminS)))
        (DInterval.mulNat 2 (ptDI002 ruS))).lo
      let ml_a0 :=
        if SInt.ble SInt.zero asl0S then
          (DInterval.divPos (DInterval.sq (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
        else SInt.zero
      let ml_a1 :=
        if SInt.ble SInt.zero asl1S then
          (DInterval.divPos (DInterval.sq (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
        else SInt.zero
      let mlS := SInt.max (SInt.max ml0S ml_rho) (SInt.max ml_a0 ml_a1)
      if SInt.blt muS mlS then true
      else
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
          -- E2: `a_+^2 ≤ m * b_+`, `a_-^2 ≤ m * b_-`, `1 + β^2 ≤ 2 * m * ρ`,
          -- plus signwise cubic `a_+^3 ≤ pU * b_+^2` and `a_-^3 ≤ (1 - pL) * b_-^2`
          let e2_pos := SInt.ble SInt.zero asl0S && SInt.ble SInt.zero muS &&
            SInt.blt (DInterval.mul (ptDI002 muS) (ptDI002 bsu0S)).hi (DInterval.sq (ptDI002 asl0S)).lo
          let e2_neg := SInt.ble SInt.zero asl1S && SInt.ble SInt.zero muS &&
            SInt.blt (DInterval.mul (ptDI002 muS) (ptDI002 bsu1S)).hi (DInterval.sq (ptDI002 asl1S)).lo
          let e2_cs := SInt.ble SInt.zero muS &&
            SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptDI002 muS) (ptDI002 ruS))).hi
              (DInterval.add oneI (DInterval.sq (ptDI002 bminS))).lo
          let e2_cub_pos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptDI002 g.pU_hi) (DInterval.sq (ptDI002 bsu0S))).hi
              (DInterval.pow (ptDI002 asl0S) 3).lo
          let e2_cub_neg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptDI002 g.pL_lo)) (DInterval.sq (ptDI002 bsu1S))).hi
              (DInterval.pow (ptDI002 asl1S) 3).lo
          if e2_pos || e2_neg || e2_cs || e2_cub_pos || e2_cub_neg then true
          else
            -- E3: Hankel diagonal nonnegativity `0 ≤ DU0, DU1, denm0, denm1`
            let DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
            let DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
            let denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
            let denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
            if SInt.blt DU0I.hi SInt.zero || SInt.blt DU1I.hi SInt.zero ||
               SInt.blt denm0I.hi SInt.zero || SInt.blt denm1I.hi SInt.zero then true
            else
              -- E4: Probability bounds `pl ≤ p ≤ pu`
              let probBounds : Option (SInt × SInt) :=
                if SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                   SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                   RposI.posGuard && RnegI.posGuard && SInt.ble SInt.zero mlS then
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
                    -- E5c: Gram projection `Mc < rl^2 + dist^2 / (1 - bmin^2)` with asymmetric `RmaxI`
                    let RmaxI : DInterval := ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
                    let denR := DInterval.add RmaxI halfI
                    let e5_gram : Bool :=
                      if SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi &&
                         SInt.ble SInt.zero rlS && SInt.ble rlS ruS &&
                         denR.posGuard && SInt.blt (DInterval.sq (ptDI002 bminS)).hi oneI.lo then
                        let K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
                        let DL0_lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
                        let DL1_lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
                        let corr0S := (DInterval.divPos (DInterval.sq (ptDI002 DL0_lo)) (ptDI002 denm0I.hi)).lo
                        let corr1S := (DInterval.divPos (DInterval.sq (ptDI002 DL1_lo)) (ptDI002 denm1I.hi)).lo
                        let MradS := SInt.min (DInterval.mul RmaxI (ptDI002 ruS)).hi
                          (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptDI002 ruS) oneI))).hi
                        let diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
                        let Mc_hankS := (DInterval.sub
                          (DInterval.divNat
                            (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptDI002 ruS))
                              diffTermI) 2)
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
                    if e5_gram then true
                    else
                      -- E5d: Central-gap endpoint or `doutS < 0` contradiction under `d_in`
                      match g.dInS, probBounds with
                      | some dInS, some (plS, puS) =>
                        if SInt.blt SInt.zero plS && SInt.blt puS oneI.lo && SInt.blt SInt.zero mlS &&
                           SInt.ble SInt.zero rlS && SInt.ble rlS ruS &&
                           SInt.blt oneI.hi sigma10DI.lo then
                          match computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
                              bsl0S bsl1S rlS guS RposI RnegI dInS with
                          | some .empty => true
                          | _ => false
                        else false
                      | _, _ => false

/-! ## 4. Box Precomputation (Without Stage-Target Gates), `.leafEmptyD`, and `.leafOk` -/

/-- Shared precomputed enclosures on `box` used by both `.leafEmptyD` and `.leafOk`.
Does **not** gate on stage targets (`rawTargetS`, `dTarget`, `hTargetS`, `gapTargetS`,
`finalExports`) so `.leafEmptyD` can exclude leaves even when stage targets are not met. -/
structure GenBoxPrecomp where
  rlS : SInt
  ruS : SInt
  blS : SInt
  buS : SInt
  glS : SInt
  guS : SInt
  plS : SInt
  puS : SInt
  mlS : SInt
  muS : SInt
  asl0S : SInt
  asu0S : SInt
  asl1S : SInt
  asu1S : SInt
  bsl0S : SInt
  bsl1S : SInt
  RposI : DInterval
  RnegI : DInterval
  KF_S : SInt
  sF_S : SInt
  AconstS : SInt
  AstarS : SInt
  priceS : SInt
  centralPair : Option (SInt × SInt)
  ccapS : SInt
  glTermS : SInt
  qExtraS : SInt
  lin0S : SInt
  lin1S : SInt
  kLoS : SInt
  kHiS : SInt
  uloS : SInt
  uhiS : SInt
  minCPriceLo : SInt

/-- Stage-1 cell scalar and Hankel moment bundle for `precomputeGenBox4`. -/
structure GenBoxStage1 where
  rlS : SInt
  ruS : SInt
  blS : SInt
  buS : SInt
  glS : SInt
  guS : SInt
  plS : SInt
  puS : SInt
  mlS : SInt
  muS : SInt
  asl0S : SInt
  asu0S : SInt
  asl1S : SInt
  asu1S : SInt
  bsl0S : SInt
  bsu0S : SInt
  bsl1S : SInt
  bsu1S : SInt
  RposI : DInterval
  RnegI : DInterval
  RmaxI : DInterval
  c4u0S : SInt
  c4u1S : SInt
  McS : SInt
  etacS : SInt

/-- Stage-1 moment, probability, fourth-moment, and fifth-moment precomputation on `box`. -/
def precomputeGenBox4Stage1 (g : GenInitGlobalDI) (box : Box4) : Option GenBoxStage1 :=
  if !box.valid then none
  else
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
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
    if !(SInt.blt SInt.zero rlS && SInt.ble rlS ruS &&
         SInt.ble blS buS && SInt.ble glS guS &&
         SInt.blt SInt.zero ml0S && SInt.ble ml0S muS &&
         RposI.posGuard && RnegI.posGuard &&
         SInt.blt oneI.hi sigma10DI.lo && sqrt5DI.posGuard) then none
    else
      let RmaxI : DInterval := ⟨SInt.max RposI.lo RnegI.lo, SInt.max RposI.hi RnegI.hi⟩
      let denR := DInterval.add RmaxI halfI
      if !(denR.posGuard && SInt.ble oneI.lo RmaxI.lo) then none
      else
        let K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
        let num5 := DInterval.add
          (DInterval.add (DInterval.pow RmaxI 3) (DInterval.mulNat 2 (DInterval.sq RmaxI)))
          (DInterval.add (DInterval.mulNat 3 RmaxI) (DInterval.ofURat ⟨3, 2⟩))
        let K5I := DInterval.divPos num5 denR
        let asl0S := (DInterval.divNat (DInterval.add oneI (ptDI002 blS)) 2).lo
        let asu0S := (DInterval.divNat (DInterval.add oneI (ptDI002 buS)) 2).hi
        let asl1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 buS)) 2).lo
        let asu1S := (DInterval.divNat (DInterval.sub oneI (ptDI002 blS)) 2).hi
        let bsl0S := (DInterval.divNat (DInterval.add (ptDI002 rlS) (ptDI002 glS)) 2).lo
        let bsu0S := (DInterval.divNat (DInterval.add (ptDI002 ruS) (ptDI002 guS)) 2).hi
        let bsl1S := (DInterval.divNat (DInterval.sub (ptDI002 rlS) (ptDI002 guS)) 2).lo
        let bsu1S := (DInterval.divNat (DInterval.sub (ptDI002 ruS) (ptDI002 glS)) 2).hi
        if !(SInt.blt SInt.zero bsu0S && SInt.blt SInt.zero bsu1S) then none
        else
          let bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
          let ml_rho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptDI002 bminS)))
            (DInterval.mulNat 2 (ptDI002 ruS))).lo
          let ml_a0 :=
            if SInt.ble SInt.zero asl0S then
              (DInterval.divPos (DInterval.sq (ptDI002 asl0S)) (ptDI002 bsu0S)).lo
            else SInt.zero
          let ml_a1 :=
            if SInt.ble SInt.zero asl1S then
              (DInterval.divPos (DInterval.sq (ptDI002 asl1S)) (ptDI002 bsu1S)).lo
            else SInt.zero
          let mlS := SInt.max (SInt.max ml0S ml_rho) (SInt.max ml_a0 ml_a1)
          if SInt.blt muS mlS then none
          else
            let DU0I := DInterval.sub (DInterval.mul RposI (ptDI002 asu0S)) (ptDI002 bsl0S)
            let DU1I := DInterval.sub (DInterval.mul RnegI (ptDI002 asu1S)) (ptDI002 bsl1S)
            let denm0I := DInterval.sub (DInterval.mul RposI (ptDI002 muS)) (ptDI002 asl0S)
            let denm1I := DInterval.sub (DInterval.mul RnegI (ptDI002 muS)) (ptDI002 asl1S)
            if !(SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                 SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                 SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) then none
            else
              let pl_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu0S)).lo
              let num_hk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 mlS)) (ptDI002 asu0S)).lo
              let den_hk0 := DInterval.mul RposI (ptDI002 DU0I.hi)
              let ql_cs := (DInterval.divPos (DInterval.sq (ptDI002 mlS)) (ptDI002 asu1S)).lo
              let num_hk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 mlS)) (ptDI002 asu1S)).lo
              let den_hk1 := DInterval.mul RnegI (ptDI002 DU1I.hi)
              if !(den_hk0.posGuard && den_hk1.posGuard) then none
              else
                let pl_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) RposI)
                  (DInterval.divPos (DInterval.sq (ptDI002 num_hk0)) den_hk0)).lo
                let plS := SInt.max g.pL_lo (SInt.max pl_cs pl_hk)
                let ql_hk := (DInterval.add (DInterval.divPos (ptDI002 mlS) RnegI)
                  (DInterval.divPos (DInterval.sq (ptDI002 num_hk1)) den_hk1)).lo
                let qlS := SInt.max ql_cs ql_hk
                let puS := SInt.min g.pU_hi (DInterval.sub oneI (ptDI002 qlS)).hi
                if !(SInt.blt SInt.zero plS && SInt.blt puS oneI.lo && SInt.ble plS puS) then none
                else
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
                      (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptDI002 ruS))
                        diffTermI) 2)
                    (DInterval.add (ptDI002 corr0S) (ptDI002 corr1S))).hi
                  let McS := SInt.min MradS Mc_hankS
                  if !SInt.blt McS (DInterval.ofNat 3).lo then none
                  else
                    let corr5_0S := (DInterval.divPos
                      (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptDI002 bsl0S)) (ptDI002 c4u0S)).lo)))
                      (ptDI002 DU0I.hi)).lo
                    let corr5_1S := (DInterval.divPos
                      (DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptDI002 bsl1S)) (ptDI002 c4u1S)).lo)))
                      (ptDI002 DU1I.hi)).lo
                    let eta_radS := SInt.min (DInterval.mul RmaxI (ptDI002 MradS)).hi
                      (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptDI002 ruS) oneI))).hi
                    let eta_hankS := (DInterval.sub
                      (DInterval.add (DInterval.mul RposI (ptDI002 c4u0S)) (DInterval.mul RnegI (ptDI002 c4u1S)))
                      (DInterval.add (ptDI002 corr5_0S) (ptDI002 corr5_1S))).hi
                    let etacS := SInt.min eta_radS (SInt.min (DInterval.mul RmaxI (ptDI002 McS)).hi eta_hankS)
                    some {
                      rlS := rlS, ruS := ruS, blS := blS, buS := buS,
                      glS := glS, guS := guS, plS := plS, puS := puS,
                      mlS := mlS, muS := muS, asl0S := asl0S, asu0S := asu0S,
                      asl1S := asl1S, asu1S := asu1S, bsl0S := bsl0S, bsu0S := bsu0S,
                      bsl1S := bsl1S, bsu1S := bsu1S, RposI := RposI, RnegI := RnegI,
                      RmaxI := RmaxI, c4u0S := c4u0S, c4u1S := c4u1S, McS := McS, etacS := etacS
                    }

/-- Stage-2 paired Fourier remainder `(KF_S, sF_S)` computation on `RmaxI`. -/
def precomputeGenBox4Fourier (g : GenInitGlobalDI) (RmaxI : DInterval)
    (glS guS McS etacS : SInt) : Option (SInt × SInt) :=
  let oneI := DInterval.ofNat 1
  let halfI := DInterval.ofURat ⟨1, 2⟩
  let g_abs_loS := SInt.maxZero (SInt.max glS (SInt.negate guS))
  let g_abs_hiS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
  let RgDiffI := DInterval.sub RmaxI (ptDI002 g_abs_hiS)
  if !(SInt.blt (DInterval.sq (ptDI002 g_abs_hiS)).hi (DInterval.ofNat 2).lo &&
       SInt.blt (DInterval.mulNat 2 (ptDI002 g_abs_hiS)).hi RmaxI.lo &&
       SInt.ble g_abs_hiS (DInterval.ofURat ⟨37, 20⟩).lo &&
       RgDiffI.posGuard) then none
  else
    let A_lowI := DInterval.divNat
      (DInterval.sub (DInterval.ofNat 2) (DInterval.sq (ptDI002 g_abs_loS))) 24
    let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptDI002 McS))
    let tStarQuotI := DInterval.divPos tenSub2M (DInterval.mulNat 2 RgDiffI)
    let tStarI : DInterval := ⟨SInt.min g_abs_hiS tStarQuotI.lo, SInt.min g_abs_hiS tStarQuotI.hi⟩
    let Z_linI := DInterval.add (ptDI002 etacS) (DInterval.mulNat 10 (ptDI002 g_abs_hiS))
    let Z_quadI := DInterval.sub
      (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptDI002 McS) oneI))
        (DInterval.mul tenSub2M tStarI))
      (DInterval.mul RgDiffI (DInterval.sq tStarI))
    let Z_lowI := DInterval.divNat
      ⟨SInt.min Z_linI.lo Z_quadI.lo, SInt.min Z_linI.hi Z_quadI.hi⟩ 120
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
    if !SInt.ble SInt.zero sF_S then none
    else some (KF_S, sF_S)

/-- Stage-3 `(kLoS, kHiS, uloS, uhiS)` and unlicensed gap-charge bundle. -/
structure GenBoxKOmegaUnlic where
  kLoS : SInt
  kHiS : SInt
  uloS : SInt
  uhiS : SInt
  distS : SInt
  lossValI : DInterval
  gamPotI : DInterval
  bjS : SInt
  chargeUnlicS : SInt
  dlowerBaseS : SInt

def precomputeGenBox4KOmegaUnlic (RnegI : DInterval)
    (rlS ruS blS buS glS guS muS asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS : SInt) :
    GenBoxKOmegaUnlic :=
  let halfI := DInterval.ofURat ⟨1, 2⟩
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
  let uhiS := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI002 McS)) 3) halfI).hi
  let rb_loS := SInt.min (DInterval.mul (ptDI002 rlS) (ptDI002 blS)).lo
    (DInterval.mul (ptDI002 ruS) (ptDI002 blS)).lo
  let rb_hiS := SInt.max (DInterval.mul (ptDI002 rlS) (ptDI002 buS)).hi
    (DInterval.mul (ptDI002 ruS) (ptDI002 buS)).hi
  let distS := SInt.maxZero (SInt.max
    (DInterval.sub (ptDI002 glS) (ptDI002 rb_hiS)).lo
    (DInterval.sub (ptDI002 rb_loS) (ptDI002 guS)).lo)
  let lossValI := DInterval.divNat (DInterval.sq (ptDI002 distS)) 4
  let gamPotI := DInterval.divNat (DInterval.sq (DInterval.sub RnegI (ptDI002 rlS))) 8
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
  let dlowerBaseS := SInt.maxZero
    (DInterval.sub (DInterval.sub (DInterval.mul (ptDI002 sigma10DI.lo) (ptDI002 rlS)) (ptDI002 guS))
      (DInterval.mulNat 6 (ptDI002 muS))).lo
  { kLoS := kLoS, kHiS := kHiS, uloS := uloS, uhiS := uhiS, distS := distS,
    lossValI := lossValI, gamPotI := gamPotI, bjS := bjS,
    chargeUnlicS := chargeUnlicS, dlowerBaseS := dlowerBaseS }

/-- Stage-4 licensed central-gap refinement (`chargeS`, `dlowerS`, `centralPair`). -/
def precomputeGenBox4LicPack (dInOpt : Option SInt) (RposI RnegI lossValI : DInterval)
    (rlS ruS blS buS glS guS plS puS mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S
     chargeUnlicS dlowerBaseS : SInt) : Option (SInt × SInt × Option (SInt × SInt)) :=
  match dInOpt with
  | none => some (chargeUnlicS, dlowerBaseS, none)
  | some dInS =>
    match computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
        bsl0S bsl1S rlS guS RposI RnegI dInS with
    | none => some (chargeUnlicS, dlowerBaseS, none)
    | some .empty => none
    | some (.ok ep) =>
      let oneI := DInterval.ofNat 1
      let wpI := DInterval.sub (ptDI002 sigma10DI.lo) oneI
      let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
      if !(wpI.posGuard && wmI.posGuard &&
           SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
           SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) then
        some (chargeUnlicS, dlowerBaseS, none)
      else
        let dlowerNew := SInt.max dlowerBaseS ep.mqLoS
        let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS rlS).hi
          (centralGapGAtRDI ep.AuS ruS).hi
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
            (DInterval.add (DInterval.mul kpI (ptDI002 tpS))
              (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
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
        let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 blS) 2)
          (ptDI002 coeffCS)).lo
        some (chargeNewS, dlowerNew, some (AcentralS, priceCentralS))

/-- Excess-ceiling `ccap` helper inside `precomputeGenBox4Finish`. -/
def computeGenCcapDI (rawInOpt : Option DInterval) (cap_hi c0_lo dlowerS rlS : SInt) :
    Option SInt :=
  match rawInOpt with
  | none => some cap_hi
  | some rInI =>
    let oneI := DInterval.ofNat 1
    let num_eI := DInterval.sub (DInterval.divNat rInI 5)
      (DInterval.divNat
        (DInterval.mul
          (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
            (DInterval.sub oneI (DInterval.divNat rInI 2)))
          (ptDI002 dlowerS)) 6)
    if SInt.ble SInt.zero num_eI.hi then
      let ccap_e := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
        (DInterval.divPos (ptDI002 num_eI.hi) (ptDI002 rlS))).hi
      let ccapS := SInt.min cap_hi ccap_e
      if SInt.ble c0_lo ccapS then some ccapS else none
    else none

/-- Stage-5 `Aconst`, `Astar`, `ccap`, and linear-corner assembly into `GenBoxPrecomp`. -/
def precomputeGenBox4Finish (g : GenInitGlobalDI) (st1 : GenBoxStage1)
    (KF_S sF_S : SInt) (ko : GenBoxKOmegaUnlic)
    (chargeS dlowerS : SInt) (centralPair : Option (SInt × SInt)) : Option GenBoxPrecomp :=
  let oneI := DInterval.ofNat 1
  let AconstS := (DInterval.sub
    (DInterval.sub
      (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chargeS))
        (DInterval.divNat (DInterval.pow (ptDI002 st1.ruS) 3) 4))
      (DInterval.divNat (ptDI002 st1.rlS) 2))
    ko.lossValI).hi
  let convCondLo := (DInterval.mulNat 3
    (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 5)) (ptDI002 st1.rlS))).lo
  if !SInt.ble st1.guS convCondLo then none
  else
    let AstarS := sharedGapAstarHiSInt ko.gamPotI ko.lossValI
      st1.rlS st1.ruS st1.blS st1.buS st1.glS st1.guS sigma10DI.lo sigma10DI.hi
    let priceS := (DInterval.add (DInterval.divNat (ptDI002 st1.blS) 2)
      (DInterval.divNat (DInterval.sq (ptDI002 st1.rlS)) 8)).lo
    let phloS : SInt :=
      match g.rawInI with
      | none => SInt.zero
      | some rInI =>
        SInt.maxZero
          (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩)
            (DInterval.sub oneI (DInterval.divNat rInI 2))).lo
    match computeGenCcapDI g.rawInI g.cap_hi g.c0_lo dlowerS st1.rlS with
    | none => none
    | some ccapS =>
      let glTermS := SInt.min
        (DInterval.divNat (DInterval.mul (ptDI002 phloS) (ptDI002 st1.glS)) 2).lo
        (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI002 st1.glS)) 2).lo
      let lin0S := lin8MaxHiSInt g.c0_lo sF_S ko.kLoS ko.kHiS phloS ko.uloS ko.uhiS
      let lin1S := lin8MaxHiSInt ccapS sF_S ko.kLoS ko.kHiS phloS ko.uloS ko.uhiS
      let qExtraS : SInt :=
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
      let minCPriceLo := SInt.min
        (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 priceS)).lo
        (DInterval.mul (ptDI002 ccapS) (ptDI002 priceS)).lo
      some {
        rlS := st1.rlS, ruS := st1.ruS, blS := st1.blS, buS := st1.buS,
        glS := st1.glS, guS := st1.guS, plS := st1.plS, puS := st1.puS,
        mlS := st1.mlS, muS := st1.muS, asl0S := st1.asl0S, asu0S := st1.asu0S,
        asl1S := st1.asl1S, asu1S := st1.asu1S, bsl0S := st1.bsl0S, bsl1S := st1.bsl1S,
        RposI := st1.RposI, RnegI := st1.RnegI,
        KF_S := KF_S, sF_S := sF_S, AconstS := AconstS,
        AstarS := AstarS, priceS := priceS, centralPair := centralPair,
        ccapS := ccapS, glTermS := glTermS, qExtraS := qExtraS,
        lin0S := lin0S, lin1S := lin1S, kLoS := ko.kLoS, kHiS := ko.kHiS,
        uloS := ko.uloS, uhiS := ko.uhiS, minCPriceLo := minCPriceLo
      }

/-- Precomputes `GenBoxPrecomp` on `box` (`none` if guards fail or `computeGenGapEndpointsDI`
already proves emptiness). -/
def precomputeGenBox4 (g : GenInitGlobalDI) (box : Box4) : Option GenBoxPrecomp :=
  match precomputeGenBox4Stage1 g box with
  | none => none
  | some st1 =>
    match precomputeGenBox4Fourier g st1.RmaxI st1.glS st1.guS st1.McS st1.etacS with
    | none => none
    | some (KF_S, sF_S) =>
      let ko := precomputeGenBox4KOmegaUnlic st1.RnegI st1.rlS st1.ruS st1.blS st1.buS
        st1.glS st1.guS st1.muS st1.asu0S st1.asu1S st1.bsl0S st1.bsl1S st1.c4u0S st1.c4u1S st1.McS
      match precomputeGenBox4LicPack g.dInS st1.RposI st1.RnegI ko.lossValI
              st1.rlS st1.ruS st1.blS st1.buS st1.glS st1.guS st1.plS st1.puS st1.mlS st1.muS
              st1.asl0S st1.asu0S st1.asl1S st1.asu1S st1.bsl0S st1.bsu0S st1.bsl1S st1.bsu1S
              ko.chargeUnlicS ko.dlowerBaseS with
      | none => none
      | some (chargeS, dlowerS, centralPair) =>
        precomputeGenBox4Finish g st1 KF_S sF_S ko chargeS dlowerS centralPair

/-- Checks `supportGapDefect P ≤ dCellS` via either shared gap-price `(AstarS, priceS)` or
licensed central gap-price `(AcentralS, priceCentralS)`. -/
def checkGenPhasePasses (g : GenInitGlobalDI) (pre : GenBoxPrecomp)
    (cells_h : Nat) (dCellS : SInt) : Bool :=
  if checkPhaseMeshLoops pre.KF_S pre.sF_S pre.AstarS pre.priceS g.c0_lo pre.ccapS
       pre.rlS pre.ruS pre.glS sigma10DI.hi pre.kLoS pre.kHiS pre.uloS pre.uhiS
       dCellS pre.minCPriceLo cells_h 0 g.phiMesh then
    true
  else
    match pre.centralPair with
    | none => false
    | some (Ac, pc) =>
      let minCP := SInt.min (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 pc)).lo
        (DInterval.mul (ptDI002 pre.ccapS) (ptDI002 pc)).lo
      checkPhaseMeshLoops pre.KF_S pre.sF_S Ac pc g.c0_lo pre.ccapS
        pre.rlS pre.ruS pre.glS sigma10DI.hi pre.kLoS pre.kHiS pre.uloS pre.uhiS
        dCellS minCP cells_h 0 g.phiMesh

/-- Verifies a `.leafEmptyD` exclusion leaf (`|H| ≤ cells_h / 16`, `D ≤ d_cell`, and central-gap
endpoint/outer-defect contradiction at `min(d_in, d_cell)`). -/
def checkGenEmptyDBox4 (g : GenInitGlobalDI) (box : Box4) (cells_h : Nat) (d_cell : URat) : Bool :=
  if !(d_cell.valid && Nat.ble 1 cells_h && Nat.ble cells_h 49) then false
  else
    match precomputeGenBox4 g box with
    | none => false
    | some pre =>
      let hMeshCapS := (DInterval.ofURat ⟨cells_h, 16⟩).lo
      if !checkTwoCornerHCap pre.KF_S pre.AconstS g.c0_lo pre.ccapS
            pre.rlS pre.glTermS pre.qExtraS pre.lin0S pre.lin1S hMeshCapS then
        false
      else if !checkGenPhasePasses g pre cells_h (DInterval.ofURat d_cell).lo then
        false
      else
        let dCellHiS := (DInterval.ofURat d_cell).hi
        let dEffHiS :=
          match g.dInS with
          | none => dCellHiS
          | some dInS => SInt.min dInS dCellHiS
        match computeGenGapEndpointsDI pre.plS pre.puS pre.mlS pre.muS
            pre.asl0S pre.asu0S pre.asl1S pre.asu1S pre.bsl0S pre.bsl1S
            pre.rlS pre.guS pre.RposI pre.RnegI dEffHiS with
        | some .empty => true
        | _ => false

/-- Verifies a `.leafOk` active leaf against all stage targets and optional `finalExports`. -/
def checkGenActiveBox4 (g : GenInitGlobalDI) (box : Box4) (cells_h : Nat) (d_cell : URat) : Bool :=
  if g.forbidOk then false
  else if !(d_cell.valid && Nat.ble 1 cells_h && Nat.ble cells_h 49) then false
  else
    let dTgtOk : Bool :=
      match g.dTarget with
      | none => true
      | some dTgt => URat.leVal d_cell dTgt
    if !dTgtOk then false
    else
      match precomputeGenBox4 g box with
      | none => false
      | some pre =>
        -- 1. `raw_target`:
        let rawOk : Bool :=
          match g.rawTargetS with
          | none => true
          | some rawTgtS =>
            let q0I := DInterval.add (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 pre.rlS)) (ptDI002 pre.glTermS)
            let q1I := DInterval.add (DInterval.mul (ptDI002 pre.ccapS) (ptDI002 pre.rlS)) (ptDI002 pre.glTermS)
            if q0I.posGuard && q1I.posGuard then
              let val0Hi := (DInterval.add
                (DInterval.add (ptDI002 pre.KF_S) (DInterval.mul (ptDI002 g.c0_lo) (ptDI002 pre.AconstS)))
                (DInterval.divPos (DInterval.sq (ptDI002 pre.lin0S)) (DInterval.mulNat 4 q0I))).hi
              let val1Hi := (DInterval.add
                (DInterval.add (ptDI002 pre.KF_S) (DInterval.mul (ptDI002 pre.ccapS) (ptDI002 pre.AconstS)))
                (DInterval.divPos (DInterval.sq (ptDI002 pre.lin1S)) (DInterval.mulNat 4 q1I))).hi
              SInt.ble val0Hi rawTgtS && SInt.ble val1Hi rawTgtS
            else false
        if !rawOk then false
        else
          -- 2. `|H| ≤ cells_h / 16` and `H_target`:
          let hMeshCapS := (DInterval.ofURat ⟨cells_h, 16⟩).lo
          let hMeshOk := checkTwoCornerHCap pre.KF_S pre.AconstS g.c0_lo pre.ccapS
            pre.rlS pre.glTermS pre.qExtraS pre.lin0S pre.lin1S hMeshCapS
          let hTgtOk : Bool :=
            match g.hTargetS with
            | none => true
            | some hTgtS =>
              checkTwoCornerHCap pre.KF_S pre.AconstS g.c0_lo pre.ccapS
                pre.rlS pre.glTermS pre.qExtraS pre.lin0S pre.lin1S hTgtS
          if !(hMeshOk && hTgtOk) then false
          else if !checkGenPhasePasses g pre cells_h (DInterval.ofURat d_cell).lo then false
          else
            -- 3. `gap_target`:
            let gapOk : Bool :=
              match g.gapTargetS with
              | none => true
              | some (alTgtHiS, blTgtHiS) =>
                let dCellHiS := (DInterval.ofURat d_cell).hi
                let dEffHiS :=
                  match g.dInS with
                  | none => dCellHiS
                  | some dInS => SInt.min dInS dCellHiS
                match computeGenGapEndpointsDI pre.plS pre.puS pre.mlS pre.muS
                    pre.asl0S pre.asu0S pre.asl1S pre.asu1S pre.bsl0S pre.bsl1S
                    pre.rlS pre.guS pre.RposI pre.RnegI dEffHiS with
                | some (.ok ep) => SInt.ble alTgtHiS ep.Al0S && SInt.ble blTgtHiS ep.Bl0S
                | _ => false
            if !gapOk then false
            else
              -- 4. `finalExports`:
              match g.finalExports with
              | none => true
              | some exp =>
                let oneI := DInterval.ofNat 1
                let halfI := DInterval.ofURat ⟨1, 2⟩
                let qtrHiS := (DInterval.ofURat ⟨1, 4⟩).hi
                let varHiS : SInt :=
                  if SInt.ble pre.puS halfI.lo then
                    (DInterval.mul (ptDI002 pre.puS) (DInterval.sub oneI (ptDI002 pre.puS))).hi
                  else if SInt.ble halfI.hi pre.plS then
                    (DInterval.mul (ptDI002 pre.plS) (DInterval.sub oneI (ptDI002 pre.plS))).hi
                  else
                    qtrHiS
                let thOk := SInt.ble
                  (DInterval.mul (DInterval.sub oneI (DInterval.ofURat exp.thOut)) (ptDI002 varHiS)).hi
                  (DInterval.sq (ptDI002 pre.mlS)).lo
                URat.leVal exp.rlOut box.rl &&
                SRat.leVal exp.blOut box.bl &&
                SRat.leVal box.bu exp.buOut &&
                SInt.ble (DInterval.ofURat exp.mlOut).hi pre.mlS &&
                URat.leVal box.mu exp.muOut &&
                SRat.leVal box.gu exp.guOut &&
                thOk

/-- Structural recursion verifying a `GenInitTree4` over `box : Box4`. -/
def checkGenInitTree4 (g : GenInitGlobalDI) (box : Box4) (tree : GenInitTree4) : Bool :=
  match tree with
  | .leafEmpty => checkGenEmptyBox4 g box
  | .leafEmptyD cells_h d_cell => checkGenEmptyDBox4 g box cells_h d_cell
  | .leafOk cells_h d_cell => checkGenActiveBox4 g box cells_h d_cell
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      forceCountBool (checkGenInitTree4 g bL left) fun okL =>
        if okL then checkGenInitTree4 g bR right else false

/-- Top-level pure `Bool` verifier for a single `GenInitStageSpec`. -/
def checkGenInitStageSpec (spec : GenInitStageSpec) : Bool :=
  match buildGenInitGlobalDI spec with
  | none => false
  | some g => checkGenInitTree4 g spec.root spec.tree

/-! ## 5. Multi-Stage Chain Verifier & 8-Step Algebraic Resource Export -/

/-- Compact per-stage payload in a multi-stage conservation schedule sharing a common root/band. -/
structure GenInitStageItem where
  raw_target : Option URat
  d_target : Option URat
  H_target : Option URat
  gap_target : Option (URat × URat)
  final_exports : Option GenInitExports
  forbid_ok : Bool
  tree : GenInitTree4
deriving Repr, DecidableEq

/-- Exact minimum of two `URat` values when both are valid. -/
def minOptURat (a b : Option URat) : Option URat :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => if URat.leVal x y then some x else some y

/-- Chains `stages : List GenInitStageItem`, passing `minOptURat` of certified `(raw_target, d_target)`
forward from each stage to the next and returning the final stage's `(dEffOpt, H_target, gap_target,
final_exports, forbid_ok)` if every stage passes `checkGenInitStageSpec`. -/
def checkGenInitChainAux
    (pL pU R_pos R_neg c0 cap I_high_sq5 : URat)
    (negRays posRays : List (SRat × Nat)) (root : Box4)
    (rawIn dIn : Option URat) (stages : List GenInitStageItem) :
    Option (Option URat × Option URat × Option (URat × URat) × Option GenInitExports × Bool) :=
  match stages with
  | [] => none
  | [st] =>
    let spec : GenInitStageSpec := {
      pL := pL, pU := pU, R_pos := R_pos, R_neg := R_neg,
      c0 := c0, cap := cap, I_high_sq5 := I_high_sq5,
      negRays := negRays, posRays := posRays, root := root,
      raw_in := rawIn, d_in := dIn,
      raw_target := st.raw_target, d_target := st.d_target,
      H_target := st.H_target, gap_target := st.gap_target,
      final_exports := st.final_exports, forbid_ok := st.forbid_ok, tree := st.tree
    }
    if checkGenInitStageSpec spec then
      some (minOptURat dIn st.d_target, st.H_target, st.gap_target, st.final_exports, st.forbid_ok)
    else none
  | st :: rest =>
    let spec : GenInitStageSpec := {
      pL := pL, pU := pU, R_pos := R_pos, R_neg := R_neg,
      c0 := c0, cap := cap, I_high_sq5 := I_high_sq5,
      negRays := negRays, posRays := posRays, root := root,
      raw_in := rawIn, d_in := dIn,
      raw_target := st.raw_target, d_target := st.d_target,
      H_target := st.H_target, gap_target := st.gap_target,
      final_exports := st.final_exports, forbid_ok := false, tree := st.tree
    }
    if checkGenInitStageSpec spec then
      checkGenInitChainAux pL pU R_pos R_neg c0 cap I_high_sq5 negRays posRays root
        (minOptURat rawIn st.raw_target) (minOptURat dIn st.d_target) rest
    else none

/-- State of the iterative `DInterval` algebraic resource contraction (`WeightedResourceAcquisition`). -/
structure AlgResourceStepOut where
  AS : SInt
  BS : SInt
  thS : SInt
  binLoS : SInt
  resHiS : SInt
  gTrueLoS : SInt
  hTrueLoS : SInt
  lamGeomHiS : SInt

/-- Outcome of `algResourceLoopDI`: `.excluded` if binary defect exceeds `dCap`, `.ok st` otherwise. -/
inductive AlgResourceResult where
  | excluded : AlgResourceResult
  | ok (st : AlgResourceStepOut) : AlgResourceResult

/-- Six square-root interval enclosures inside one algebraic resource step. -/
structure AlgResourceSqrts where
  mlThI : DInterval
  abarNegI : DInterval
  abarPosI : DInterval
  sqOneMinThI : DInterval
  sqSPosI : DInterval
  hScaleHiI : DInterval

def algResourceSqrtsDI
    (oneMinThI pLI pUI oneSubPLI oneSubPUI : DInterval)
    (sNegS sPosS : SInt) : Option AlgResourceSqrts :=
  match DInterval.sqrtChecked (DInterval.mul oneMinThI (ptDI002 sNegS)) with
  | none => none
  | some mlThI =>
  match DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneMinThI pLI) oneSubPLI) with
  | none => none
  | some abarNegI =>
  match DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneMinThI oneSubPUI) pUI) with
  | none => none
  | some abarPosI =>
  match DInterval.sqrtChecked oneMinThI with
  | none => none
  | some sqOneMinThI =>
  match DInterval.sqrtChecked (ptDI002 sPosS) with
  | none => none
  | some sqSPosI =>
  match DInterval.sqrtChecked (DInterval.divPos (ptDI002 sPosS) oneMinThI) with
  | none => none
  | some hScaleHiI =>
    if !(SInt.blt SInt.zero mlThI.lo && SInt.blt SInt.zero sqSPosI.hi) then none
    else some {
      mlThI := mlThI, abarNegI := abarNegI, abarPosI := abarPosI,
      sqOneMinThI := sqOneMinThI, sqSPosI := sqSPosI, hScaleHiI := hScaleHiI
    }

/-- Geometry update `(ANewS, BNewS)` and binary-defect residual `(binLoS, resHiS)`. -/
structure AlgResourceGeomBin where
  ANewS : SInt
  BNewS : SInt
  binLoS : SInt
  resHiS : SInt

def algResourceGeomBinDI
    (oneMinThI : DInterval) (sq : AlgResourceSqrts)
    (distLoS gapFloorLoS dCapHiS ACurS BCurS : SInt) : Option AlgResourceGeomBin :=
  let gapCurLoS := SInt.max gapFloorLoS (DInterval.add (ptDI002 ACurS) (ptDI002 BCurS)).lo
  let denShiftI := DInterval.mulNat 6 (DInterval.mul (ptDI002 sq.mlThI.lo) (ptDI002 gapCurLoS))
  if !denShiftI.posGuard then none
  else
    let shiftHiS := (DInterval.divPos (ptDI002 dCapHiS) denShiftI).hi
    let ANewS := SInt.max ACurS (DInterval.sub (ptDI002 sq.abarNegI.lo) (ptDI002 shiftHiS)).lo
    let BNewS := SInt.max BCurS (DInterval.sub (ptDI002 sq.abarPosI.lo) (ptDI002 shiftHiS)).lo
    let cBinI := DInterval.add (DInterval.ofNat 6) (DInterval.mulNat 2 (ptDI002 sigma10DI.lo))
    let binLoS := (DInterval.mul
      (DInterval.divPos (DInterval.mul cBinI (DInterval.mul oneMinThI (ptDI002 sq.sqOneMinThI.lo)))
        (ptDI002 sq.sqSPosI.hi))
      (DInterval.sq (ptDI002 distLoS))).lo
    let resHiS := (DInterval.sub (ptDI002 dCapHiS) (ptDI002 binLoS)).hi
    some { ANewS := ANewS, BNewS := BNewS, binLoS := binLoS, resHiS := resHiS }

/-- Simultaneous `(gTrueLoS, hTrueLoS)` pricing and outward `lamGeomHiS` / `thNewS` contraction. -/
def algResourceOutContractDI
    (oneMinThI pLI oneSubPUI rNegI rPosI : DInterval)
    (hScaleHiS sNegS sPosS wMaxHiS thCurS : SInt)
    (gb : AlgResourceGeomBin) : Option AlgResourceStepOut :=
  let oneI := DInterval.ofNat 1
  let KLoS := SInt.min
    (DInterval.mulNat 3 (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) oneI) (ptDI002 gb.BNewS))).lo
    (DInterval.mulNat 3 (DInterval.mul (DInterval.add (ptDI002 sigma10DI.lo) (DInterval.ofNat 3)) (ptDI002 gb.ANewS))).lo
  let gTrueLoS := (DInterval.mulNat 6
    (DInterval.mul oneMinThI (DInterval.add (ptDI002 gb.ANewS) (ptDI002 gb.BNewS)))).lo
  let hTrueLoS := (DInterval.divPos (DInterval.mul (ptDI002 KLoS) oneMinThI)
    (DInterval.mulNat 5 (ptDI002 sPosS))).lo
  if !(SInt.blt SInt.zero gTrueLoS && SInt.blt SInt.zero hTrueLoS) then none
  else
    let o0HiS := (DInterval.sub (DInterval.mul (ptDI002 hScaleHiS) rNegI) pLI).hi
    let o1HiS := (DInterval.sub (DInterval.mul (ptDI002 hScaleHiS) rPosI) oneSubPUI).hi
    let oMaxHiS := SInt.maxZero (SInt.max o0HiS o1HiS)
    let cOutHiS := (DInterval.mulNat 5 (DInterval.mul (ptDI002 wMaxHiS) (ptDI002 oMaxHiS))).hi
    let denGeomI := DInterval.add (ptDI002 gTrueLoS)
      (DInterval.mul (ptDI002 cOutHiS) (ptDI002 hTrueLoS))
    if !denGeomI.posGuard then none
    else
      let lamGeomHiS := (DInterval.divPos
        (DInterval.mul (ptDI002 cOutHiS) (ptDI002 gb.resHiS)) denGeomI).hi
      let denThI := DInterval.add (DInterval.mulNat 5 (ptDI002 sNegS)) (ptDI002 lamGeomHiS)
      if !denThI.posGuard then none
      else
        let thCandHiS := (DInterval.divPos (ptDI002 lamGeomHiS) denThI).hi
        let thNewS := SInt.min thCurS thCandHiS
        some {
          AS := gb.ANewS, BS := gb.BNewS, thS := thNewS,
          binLoS := gb.binLoS, resHiS := gb.resHiS,
          gTrueLoS := gTrueLoS, hTrueLoS := hTrueLoS,
          lamGeomHiS := lamGeomHiS
        }

/-- Executes one exact `DInterval` iteration of `WeightedResourceAcquisition` (`geometry_updates`,
`exactBinaryCellDefect`, simultaneous `(gTrue, hTrue)` pricing, and outer geometric `lamGeom` / `θ`
contraction). -/
def algResourceStepDI
    (pLI pUI oneSubPLI oneSubPUI : DInterval)
    (rNegI rPosI : DInterval)
    (sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS : SInt)
    (ACurS BCurS thCurS : SInt) : Option AlgResourceResult :=
  let oneI := DInterval.ofNat 1
  let oneMinThI := DInterval.sub oneI (ptDI002 thCurS)
  if !(oneMinThI.posGuard && SInt.blt SInt.zero ACurS && SInt.blt SInt.zero BCurS &&
       SInt.blt SInt.zero sNegS && SInt.blt SInt.zero sPosS &&
       oneSubPLI.posGuard && pUI.posGuard) then none
  else
    match algResourceSqrtsDI oneMinThI pLI pUI oneSubPLI oneSubPUI sNegS sPosS with
    | none => none
    | some sq =>
      match algResourceGeomBinDI oneMinThI sq distLoS gapFloorLoS dCapHiS ACurS BCurS with
      | none => none
      | some gb =>
        if SInt.blt gb.resHiS SInt.zero then some .excluded
        else
          match algResourceOutContractDI oneMinThI pLI oneSubPUI rNegI rPosI
              sq.hScaleHiI.hi sNegS sPosS wMaxHiS thCurS gb with
          | none => none
          | some st => some (.ok st)

/-- Iterates `algResourceStepDI` `steps` times (`1 ≤ steps`). -/
def algResourceLoopDI
    (pLI pUI oneSubPLI oneSubPUI rNegI rPosI : DInterval)
    (sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS : SInt)
    (ACurS BCurS thCurS : SInt) (steps : Nat) : Option AlgResourceResult :=
  match steps with
  | 0 => none
  | 1 =>
    algResourceStepDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
      sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS
  | steps' + 2 =>
    match algResourceStepDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
            sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS ACurS BCurS thCurS with
    | none => none
    | some .excluded => some .excluded
    | some (.ok st) =>
      algResourceLoopDI pLI pUI oneSubPLI oneSubPUI rNegI rPosI
        sNegS sPosS distLoS gapFloorLoS dCapHiS wMaxHiS st.AS st.BS st.thS (steps' + 1)

/-- `DInterval` Bernoulli variance enclosure `(sNegS, sPosS)` on `[pL, pU]`. -/
def bernoulliVarBoundsDI (pL pU : URat) : SInt × SInt :=
  let oneI := DInterval.ofNat 1
  let qtr := DInterval.ofURat ⟨1, 4⟩
  let pLI := DInterval.ofURat pL
  let pUI := DInterval.ofURat pU
  let vLeft := DInterval.mul pLI (DInterval.sub oneI pLI)
  let vRight := DInterval.mul pUI (DInterval.sub oneI pUI)
  let sNegS := SInt.min vLeft.lo vRight.lo
  let sPosS :=
    if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtr.hi
    else SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)
  (sNegS, sPosS)

/-- Lower bound on `max(0, max(pL - p*, p* - pU))` via `sigma10DI`. -/
def algDistLoDI (pL pU : URat) : SInt :=
  let pstarI := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) sigma10DI) 2
  SInt.maxZero (SInt.max (DInterval.sub (DInterval.ofURat pL) pstarI).lo
    (DInterval.sub pstarI (DInterval.ofURat pU)).lo)

/-- Lower bound on `max((√10 - 1) ρ, √10 ρ - γ) - D`. -/
def algPriceLoCoreDI (dCapHiS rlLoS guHiS sigM1LoS sig10LoS : SInt) : SInt :=
  (DInterval.sub
    (ptDI002 (SInt.max (DInterval.mul (ptDI002 sigM1LoS) (ptDI002 rlLoS)).lo
      (DInterval.sub (DInterval.mul (ptDI002 sig10LoS) (ptDI002 rlLoS)) (ptDI002 guHiS)).lo))
    (ptDI002 dCapHiS)).lo

def algSq2LoDI (priceLoS muHiS : SInt) : SInt :=
  if SInt.blt SInt.zero priceLoS then
    (DInterval.divPos (DInterval.mulNat 2 (ptDI002 priceLoS))
      (DInterval.mulNat 3 (ptDI002 muHiS))).lo
  else SInt.zero

def algFinishSqrtMaxZeroDI (maxSqS : SInt) : Option SInt :=
  match DInterval.sqrtChecked (ptDI002 maxSqS) with
  | none => none
  | some gapFloorI => some (SInt.maxZero gapFloorI.lo)

def algGapFloorCoreDI (dCapHiS rlLoS muHiS guHiS : SInt) (sig10I : DInterval) : Option SInt :=
  let sigM1I := DInterval.sub sig10I (DInterval.ofNat 1)
  if !(sigM1I.posGuard && SInt.blt SInt.zero muHiS) then none
  else
    let sq1LoS := SInt.maxZero
      (DInterval.sub (DInterval.mulNat 2 (ptDI002 rlLoS))
        (DInterval.divPos (DInterval.mulNat 2 (ptDI002 dCapHiS)) sigM1I)).lo
    let priceLoS := algPriceLoCoreDI dCapHiS rlLoS guHiS sigM1I.lo sig10I.lo
    let sq2LoS := algSq2LoDI priceLoS muHiS
    algFinishSqrtMaxZeroDI (SInt.max sq1LoS sq2LoS)

/-- Certified lower bound on `-gc.left + gc.right` from `(dOut, exp)`. -/
def algGapFloorDI (dOut : URat) (exp : GenInitExports) : Option SInt :=
  algGapFloorCoreDI (DInterval.ofURat dOut).hi (DInterval.ofURat exp.rlOut).lo
    (DInterval.ofURat exp.muOut).hi (DInterval.ofSRat exp.guOut).hi sigma10DI

/-- Runs the shared setup + `steps`-step algebraic resource contraction from `(pL, pU, rhoHi, rNeg, rPos,
dOut, A_in, B_in, exp)`. -/
def runAlgebraicResourceDI
    (pL pU rhoHi rNeg rPos dOut A_in B_in : URat) (exp : GenInitExports)
    (steps : Nat) : Option AlgResourceResult :=
  if !(pL.pos && pU.valid && URat.leVal pL pU && URat.leVal pU ⟨99, 100⟩ &&
       rhoHi.pos && rNeg.pos && rPos.pos && dOut.valid && A_in.pos && B_in.pos &&
       exp.valid && Nat.ble 1 steps) then
    none
  else
    match algGapFloorDI dOut exp with
    | none => none
    | some gapFloorLoS =>
      if !SInt.blt (DInterval.ofURat exp.thOut).hi (DInterval.ofNat 1).lo then none
      else
        let oneI := DInterval.ofNat 1
        let pLI := DInterval.ofURat pL
        let pUI := DInterval.ofURat pU
        let oneSubPLI := DInterval.sub oneI pLI
        let oneSubPUI := DInterval.sub oneI pUI
        let vb := bernoulliVarBoundsDI pL pU
        algResourceLoopDI pLI pUI oneSubPLI oneSubPUI
          (DInterval.ofURat rNeg) (DInterval.ofURat rPos)
          vb.1 vb.2 (algDistLoDI pL pU) gapFloorLoS (DInterval.ofURat dOut).hi
          (SInt.max pUI.hi oneSubPLI.hi) (DInterval.ofURat A_in).lo (DInterval.ofURat B_in).lo
          (DInterval.ofURat exp.thOut).hi steps

/-- Certifies direct algebraic exclusion (`res_s < 0`) after at most `steps` iterations. -/
def checkAlgebraicResourceExclude
    (pL pU rhoHi rNeg rPos dOut A_in B_in : URat) (exp : GenInitExports)
    (steps : Nat) : Bool :=
  match runAlgebraicResourceDI pL pU rhoHi rNeg rPos dOut A_in B_in exp steps with
  | some .excluded => true
  | _ => false

/-- Certifies all 13 fields of `General5CountHyp countSpec P H` from the `INITIAL` exports and
`steps` iterations of `WeightedResourceAcquisition`. -/
def checkAlgebraicResourceToCount
    (pL pU rhoHi rNeg rPos dOut hOut A_in B_in : URat) (exp : GenInitExports)
    (steps : Nat) (countSpec : General5CountSpec) : Bool :=
  if !(countSpec.valid && hOut.valid &&
       countSpec.rootBox.pL == pL && countSpec.rootBox.pU == pU &&
       URat.leVal countSpec.rhoLo exp.rlOut && URat.leVal rhoHi countSpec.rhoHi &&
       URat.leVal rNeg countSpec.rNeg && URat.leVal rPos countSpec.rPos &&
       URat.leVal countSpec.mLo exp.mlOut && URat.leVal exp.muOut countSpec.mHi &&
       SRat.leVal exp.guOut countSpec.gammaHi &&
       URat.leVal hOut countSpec.hMax && URat.leVal dOut countSpec.dCap) then
    false
  else
    match runAlgebraicResourceDI pL pU rhoHi rNeg rPos dOut A_in B_in exp steps with
    | some (.ok st) =>
      SInt.ble (DInterval.ofURat countSpec.gapA).hi st.AS &&
      SInt.ble (DInterval.ofURat countSpec.gapB).hi st.BS &&
      SInt.ble st.lamGeomHiS (DInterval.ofURat countSpec.lamTight).lo &&
      SInt.ble (DInterval.ofURat countSpec.bCharge).hi st.binLoS &&
      SInt.ble (DInterval.ofURat countSpec.gCharge).hi st.gTrueLoS &&
      SInt.ble (DInterval.ofURat countSpec.hCharge).hi st.hTrueLoS &&
      SInt.ble st.resHiS
        (DInterval.mul (ptDI002 st.gTrueLoS) (DInterval.ofURat countSpec.rootBox.a0U)).lo &&
      SInt.ble st.resHiS
        (DInterval.mul (ptDI002 st.hTrueLoS) (DInterval.ofURat countSpec.rootBox.lamU)).lo
    | _ => false

/-- Verifies `countSpec.rootBox` covers all nearest counts `k ∈ {0, ..., 5}` (`-1/2 < z < 11/2`),
variance shares `α ∈ [0, 1]`, phases `u ∈ [-1/2, 1/2]`, noise budgets `λ ∈ [0, lamTight]`, and
inward displacements `a₀ ∈ [0, a0U]`. -/
def checkGeneral5RootEntry (spec : General5CountSpec) : Bool :=
  if !spec.valid then false
  else
    let rb := spec.rootBox
    if !(rb.lamL == ⟨0, 1⟩ && URat.leVal spec.lamTight rb.lamU &&
         rb.alL == ⟨0, 1⟩ && rb.alU == ⟨1, 1⟩ &&
         rb.uL == ⟨true, 1, 2⟩ && rb.uU == ⟨false, 1, 2⟩ &&
         rb.a0L == ⟨0, 1⟩) then
      false
    else
      let pLI := DInterval.ofURat rb.pL
      let pUI := DInterval.ofURat rb.pU
      let sPosS := (bernoulliVarBoundsDI rb.pL rb.pU).2
      let mLoI := DInterval.ofURat spec.mLo
      if !mLoI.posGuard then false
      else
        let hhAbsHiI := DInterval.mul (DInterval.divPos (ptDI002 sPosS) mLoI)
          (DInterval.ofURat spec.hMax)
        let zLoS := (DInterval.sub (DInterval.mulNat 5 pLI) (ptDI002 hhAbsHiI.hi)).lo
        let zHiS := (DInterval.add (DInterval.mulNat 5 pUI) (ptDI002 hhAbsHiI.hi)).hi
        SInt.blt (DInterval.ofSRat ⟨true, 1, 2⟩).hi zLoS &&
        SInt.blt zHiS (DInterval.ofURat ⟨11, 2⟩).lo

/-! ## 6. Unified Pure-`Bool` Panel & Chain Bundle Checkers -/

/-- Exact `URat` negative-radius selector from acquired `blOut : SRat` (mirroring `selectRayURatNeg`). -/
def selectGenRayURatNeg (rays : List (SRat × Nat)) (blOut : SRat) (fb : URat) : URat :=
  match rays with
  | [] => fb
  | (bLo, R40) :: rest =>
    let rad : URat := ⟨R40, 40⟩
    if SRat.leVal bLo blOut && URat.ltVal rad fb then rad
    else selectGenRayURatNeg rest blOut fb

/-- Exact `URat` positive-radius selector from acquired `buOut : SRat` (mirroring `selectRayURatPos`). -/
def selectGenRayURatPos (rays : List (SRat × Nat)) (buOut : SRat) (fb : URat) : URat :=
  match rays with
  | [] => fb
  | (bHi, R40) :: rest =>
    let rad : URat := ⟨R40, 40⟩
    if SRat.leVal buOut bHi && URat.ltVal rad fb then rad
    else selectGenRayURatPos rest buOut fb

/-- Quartic SOS helper (mirroring `checkQuarticRhoSOS`). -/
def checkGenQuarticRhoSOS (pSideI rlI a0I : DInterval) : Bool :=
  let oneI := DInterval.ofNat 1
  let KI := DInterval.mul pSideI (DInterval.sq rlI)
  let c2I :=
    DInterval.add
      (DInterval.sub (DInterval.mulNat 8 (DInterval.sq a0I)) (DInterval.mulNat 8 a0I))
      (DInterval.ofNat 4)
  let c1I :=
    DInterval.sub
      (DInterval.sub
        (DInterval.add
          (DInterval.sub (DInterval.mulNat 16 (DInterval.pow a0I 3))
            (DInterval.mulNat 24 (DInterval.sq a0I)))
          (DInterval.mulNat 16 a0I))
        (DInterval.ofNat 4))
      KI
  let c0I :=
    DInterval.sub
      (DInterval.sq (DInterval.add (DInterval.sq a0I) (DInterval.sq (DInterval.sub oneI a0I))))
      (DInterval.mul KI a0I)
  SInt.blt (DInterval.sq c1I).hi (DInterval.mulNat 4 (DInterval.mul c2I c0I)).lo

/-- Universal `Bool` root-box verifier (mirroring `checkMomentRootBox` so certificate data files
need only import `FiveGeneralInitialDefs`). -/
def checkGenMomentRootBox (pL pU rhoMin rhoHi a0 bpLo bnLo : URat) (box : Box4) : Bool :=
  pL.valid && pU.valid && URat.leVal pL pU && URat.leVal pU ⟨1, 1⟩ &&
  rhoMin.valid && rhoHi.valid && URat.leVal rhoMin rhoHi &&
  a0.valid && bpLo.valid && bnLo.valid && box.valid &&
  URat.leVal rhoHi box.ru &&
  (let oneI := DInterval.ofNat 1
   let pL_I := DInterval.ofURat pL
   let pU_I := DInterval.ofURat pU
   let qU_I := DInterval.sub oneI pL_I
   let rHi_I := DInterval.ofURat rhoHi
   let rl_I := DInterval.ofURat box.rl
   let a0_I := DInterval.ofURat a0
   let bl_I := DInterval.ofSRat box.bl
   let bu_I := DInterval.ofSRat box.bu
   let gl_I := DInterval.ofSRat box.gl
   let gu_I := DInterval.ofSRat box.gu
   let ml_I := DInterval.ofURat box.ml
   let mu_I := DInterval.ofURat box.mu
   let bp_I := DInterval.ofURat bpLo
   let bn_I := DInterval.ofURat bnLo
   let rhoLoOk :=
     URat.leVal box.rl rhoMin ||
     checkGenQuarticRhoSOS pU_I rl_I a0_I ||
     checkGenQuarticRhoSOS qU_I rl_I a0_I
   let Cpos_I := DInterval.mulNat 2 (DInterval.mul pU_I (DInterval.sq rHi_I))
   let Gpos_I :=
     DInterval.sub (DInterval.sq (DInterval.add oneI (DInterval.sq bl_I)))
       (DInterval.mul Cpos_I (DInterval.add oneI bl_I))
   let Dpos_I := DInterval.mulNat 4 (DInterval.mul bl_I (DInterval.add oneI (DInterval.sq bl_I)))
   let betaLoOk := SInt.blt SInt.zero Gpos_I.lo && SInt.ble Dpos_I.hi Cpos_I.lo
   let Cneg_I := DInterval.mulNat 2 (DInterval.mul qU_I (DInterval.sq rHi_I))
   let Gneg_I :=
     DInterval.sub (DInterval.sq (DInterval.add oneI (DInterval.sq bu_I)))
       (DInterval.mul Cneg_I (DInterval.sub oneI bu_I))
   let Dneg_I :=
     DInterval.neg (DInterval.mulNat 4 (DInterval.mul bu_I (DInterval.add oneI (DInterval.sq bu_I))))
   let betaHiOk := SInt.blt SInt.zero Gneg_I.lo && SInt.ble Dneg_I.hi Cneg_I.lo
   let bminS := SInt.maxZero (SInt.max bl_I.lo (SInt.negate bu_I.hi))
   let mLoOk :=
     SInt.ble (DInterval.mulNat 2 (DInterval.mul rHi_I ml_I)).hi
       (DInterval.add oneI (DInterval.sq ⟨bminS, bminS⟩)).lo
   let mHiOk :=
     SInt.ble (DInterval.ofURat ⟨1, 4⟩).hi (DInterval.sq mu_I).lo ||
     (URat.leVal pU ⟨1, 2⟩ &&
       SInt.ble (DInterval.mul pU_I (DInterval.sub oneI pU_I)).hi (DInterval.sq mu_I).lo) ||
     (URat.leVal ⟨1, 2⟩ pL &&
       SInt.ble (DInterval.mul pL_I qU_I).hi (DInterval.sq mu_I).lo)
   let aL_I := DInterval.divNat (DInterval.add oneI bl_I) 2
   let anL_I := DInterval.divNat (DInterval.sub oneI bu_I) 2
   let bpOk :=
     SInt.ble SInt.zero aL_I.lo &&
     SInt.ble (DInterval.mul pU_I (DInterval.sq bp_I)).hi (DInterval.pow aL_I 3).lo
   let bnOk :=
     SInt.ble SInt.zero anL_I.lo &&
     SInt.ble (DInterval.mul qU_I (DInterval.sq bn_I)).hi (DInterval.pow anL_I 3).lo
   let gLoOk :=
     SInt.ble gl_I.hi (DInterval.neg rHi_I).lo ||
     SInt.ble gl_I.hi (DInterval.sub (DInterval.mulNat 2 bp_I) rHi_I).lo
   let gHiOk :=
     SInt.ble rHi_I.hi gu_I.lo ||
     SInt.ble (DInterval.sub rHi_I (DInterval.mulNat 2 bn_I)).hi gu_I.lo
   rhoLoOk && betaLoOk && betaHiOk && mLoOk && mHiOk && bpOk && bnOk && gLoOk && gHiOk)

/-- Terminal resolution of a general `n = 5` panel after its `INITIAL` stage chain. -/
inductive GenPanelTerminal where
  | initExcluded : GenPanelTerminal
  | algExcluded (steps : Nat) : GenPanelTerminal
  | countForest (steps : Nat) (countSpec : General5CountSpec)
      (roots : List (Nat × GenCountTree)) : GenPanelTerminal
deriving Repr, DecidableEq

/-- Complete pure-data certificate bundle for a single `n = 5` probability panel `[pL, pU]`. -/
structure GenPanelBundle where
  pL : URat
  pU : URat
  rootA0 : URat
  rootBpLo : URat
  rootBnLo : URat
  rootBox : Box4
  stages : List GenInitStageItem
  terminal : GenPanelTerminal
deriving Repr, DecidableEq

/-- End-to-end pure `Bool` verifier for a single `GenPanelBundle`. -/
def checkGenPanelBundle
    (rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 : URat)
    (negRays posRays : List (SRat × Nat)) (scoreFloor : URat)
    (b : GenPanelBundle) : Bool :=
  if !checkGenMomentRootBox b.pL b.pU rhoMin rhoHi b.rootA0 b.rootBpLo b.rootBnLo b.rootBox then
    false
  else
    match checkGenInitChainAux b.pL b.pU R_pos R_neg c0 cap I_high_sq5
            negRays posRays b.rootBox none none b.stages with
    | none => false
    | some (dEffOpt, hOutOpt, gapOutOpt, expOpt, forbidOk) =>
      match b.terminal with
      | .initExcluded => forbidOk
      | .algExcluded steps =>
        match dEffOpt, gapOutOpt, expOpt with
        | some dOut, some (A_in, B_in), some exp =>
          let rNeg := selectGenRayURatNeg negRays exp.blOut R_neg
          let rPos := selectGenRayURatPos posRays exp.buOut R_pos
          checkAlgebraicResourceExclude b.pL b.pU rhoHi rNeg rPos dOut A_in B_in exp steps
        | _, _, _ => false
      | .countForest steps countSpec roots =>
        if !(scoreFloor.valid && URat.leVal countSpec.scoreCap scoreFloor) then false
        else
          match dEffOpt, hOutOpt, gapOutOpt, expOpt with
          | some dOut, some hOut, some (A_in, B_in), some exp =>
            let rNeg := selectGenRayURatNeg negRays exp.blOut R_neg
            let rPos := selectGenRayURatPos posRays exp.buOut R_pos
            checkAlgebraicResourceToCount b.pL b.pU rhoHi rNeg rPos dOut hOut
              A_in B_in exp steps countSpec &&
            checkGeneral5RootEntry countSpec &&
            checkGeneral5Forest countSpec roots
          | _, _, _, _ => false

/-- End-to-end pure `Bool` verifier for a contiguous chain of `GenPanelBundle`s covering `[pStart, pEnd]`. -/
def checkGenPanelChain
    (rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 : URat)
    (negRays posRays : List (SRat × Nat)) (scoreFloor : URat)
    (pStart pEnd : URat) (panels : List GenPanelBundle) : Bool :=
  match panels with
  | [] => false
  | [b] =>
    pStart == b.pL && b.pU == pEnd &&
    checkGenPanelBundle rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 negRays posRays scoreFloor b
  | b :: rest =>
    pStart == b.pL &&
    forceCountBool
      (checkGenPanelBundle rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 negRays posRays scoreFloor b)
      fun ok =>
        if ok then
          checkGenPanelChain rhoMin rhoHi R_pos R_neg c0 cap I_high_sq5 negRays posRays scoreFloor
            b.pU pEnd rest
        else false

end BerryEsseen
