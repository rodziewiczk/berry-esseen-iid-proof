module

public import BerryEsseen.Certificates.CompactAcq10To11Defs

/-!
# Direct Panel-Conditioned `Box4` & Exact Resource-Plane Verifiers (`DirectPanel10To11Defs`)

Provides compact, executable `DInterval` certificate definitions tailored to `n ∈ {10, 11}`:

1. **Band ray-list validator (`checkNegPosRayLists1011`)**: verifies `negRays` and `posRays` once
   per band against `checkSignedSupportRayNegWithTable` / `Pos` so `evalBox4RichDI` can refine
   `(R_neg, R_pos)` cellwise via `selectGenCellRnegDI` / `selectGenCellRposDI`.
2. **16-subinterval negative-gap primitive cap (`evalNegGapPot16DI`)**: encloses
   `max_{v ∈ [rl, Rmax]} max(K_{Rmax, rl}(v) / v^2, 0)` via `negGapPrimitive_div_sq_le_subinterval`.
3. **Panel-conditioned local-contraction `Box4` evaluator (`evalBox4RichDI`, `evalBox4IterDI`,
   `checkRichEmptyTree`, `checkRichExportTree`)**: runs `boxIters` local `(raw, D)` contractions
   inside each `Box4` leaf on `[pL, pU]`, using tight linear/square `m`-caps, Hankel `γ`-caps,
   signed `(J, J_outer)` product bounds, central-gap `Ω` enclosures, and signed `(hMinus, hPlus)`
   phase roots with `dlower` defect credit.
4. **Exact scalar geometry & simultaneous count-resource plane (`DirectPanelCert1011`,
   `checkDirectPanelEntry1011`, `checkDirectPanelCover1011Discharged`)**: contracts `(θ, A, B)` via
   `residual_defect_budget_of_central_gap`, `geometry_updates_of_residual_defect`, and harmonic
   noise coupling, either excluding the panel (`dBoxHi < bFloor`) or discharging `FiniteCountHyp`
   across covering `FiniteCountSpec`s (including quartered panels with shared closed endpoints).

Complete real soundness is proved in `BerryEsseen.Certificates.DirectPanel10To11Certs`.
-/

@[expose] public section

namespace BerryEsseen
namespace FiniteAcq

open Floor40CentralCoarse Floor47CellEngine

/-- Validates cellwise negative and positive support-ray lists `(bThr, R40)` against `tbl` at band
upper third-moment `ruBand`. -/
def checkNegPosRayLists1011 (tbl : List (Nat × SInt × SInt)) (cRay ruBand S e q : URat)
    (negRays posRays : List (SRat × Nat)) : Bool :=
  cRay.pos && ruBand.pos && S.valid && e.valid && q.valid &&
  (negRays.all fun (bLo, r40) =>
    bLo.valid &&
    checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat ruBand) S e q
      (DInterval.neg (DInterval.ofSRat bLo)) r40) &&
  (posRays.all fun (bHi, r40) =>
    bHi.valid &&
    checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat ruBand) S e q
      (DInterval.ofSRat bHi) r40)

/-- `DInterval` enclosure of `centralGapP1 a b = b^3 / 3 + a * b^2 / 2 - a^3 / 6`. -/
def centralGapP1OnIntervalsDI (aI bI : DInterval) : DInterval :=
  DInterval.sub
    (DInterval.add (DInterval.divNat (DInterval.pow bI 3) 3)
      (DInterval.divNat (DInterval.mul aI (DInterval.sq bI)) 2))
    (DInterval.divNat (DInterval.pow aI 3) 6)

/-- Upper `SInt` bound on `x * y` across `x ∈ [aL, aU]`, `y ∈ [bL, bU]`. -/
def rectProductUpperSInt (aL aU bL bU : SInt) : SInt :=
  let p00 := (DInterval.mul (ptFA aL) (ptFA bL)).hi
  let p01 := (DInterval.mul (ptFA aL) (ptFA bU)).hi
  let p10 := (DInterval.mul (ptFA aU) (ptFA bL)).hi
  let p11 := (DInterval.mul (ptFA aU) (ptFA bU)).hi
  SInt.max (SInt.max p00 p01) (SInt.max p10 p11)

/-- Recursive 16-subinterval loop bounding `max_{v ∈ [v0, RmaxHi]} max(K_{RmaxHi, rlS}(v) / v^2, 0)`. -/
def evalNegGapPot16Aux (Rpt rPt span vStarI r3Term rrHalf rPlusR : DInterval)
    (RmaxHi : SInt) (step rem : Nat) (v0 acc : SInt) : Option SInt :=
  match rem with
  | 0 => some acc
  | rem' + 1 =>
    let denV0 := DInterval.mulNat 12 (DInterval.sq (ptFA v0))
    if !denV0.posGuard then none
    else
      let nextStep := Nat.add step 1
      let v1 : SInt :=
        if Nat.beq rem' 0 then RmaxHi
        else SInt.min RmaxHi
          (SInt.max v0 (DInterval.add rPt (DInterval.divNat (DInterval.mulNat nextStep span) 16)).lo)
      let vcI : DInterval :=
        ⟨SInt.min (SInt.max vStarI.lo v0) v1, SInt.min (SInt.max vStarI.hi v0) v1⟩
      let quadI := DInterval.sub
        (DInterval.sub (DInterval.divNat (DInterval.mul rPlusR vcI) 3)
          (DInterval.divNat (DInterval.sq vcI) 4))
        rrHalf
      let recI := DInterval.divPos r3Term denV0
      let subHi := SInt.maxZero (DInterval.add quadI recI).hi
      evalNegGapPot16Aux Rpt rPt span vStarI r3Term rrHalf rPlusR RmaxHi
        nextStep rem' v1 (SInt.max acc subHi)

/-- Certified `SInt` upper bound on `max_{v ∈ [rlS, RmaxHi]} max(negGapPrimitive RmaxHi rlS v / v^2, 0)`
(`0 < rlS`). Returns `0` when `RmaxHi < rlS`. -/
def evalNegGapPot16DI (RmaxHi rlS : SInt) : Option SInt :=
  if !SInt.blt SInt.zero rlS then none
  else if SInt.blt RmaxHi rlS then some SInt.zero
  else
    let Rpt := ptFA RmaxHi
    let rPt := ptFA rlS
    let span := DInterval.sub Rpt rPt
    let vStarI := DInterval.divNat (DInterval.mulNat 2 (DInterval.add Rpt rPt)) 3
    let r3Term := DInterval.mul (DInterval.pow rPt 3) (DInterval.sub (DInterval.mulNat 2 Rpt) rPt)
    let rrHalf := DInterval.divNat (DInterval.mul Rpt rPt) 2
    let rPlusR := DInterval.add Rpt rPt
    evalNegGapPot16Aux Rpt rPt span vStarI r3Term rrHalf rPlusR RmaxHi 0 16 rlS SInt.zero

/-- `SInt` phase-quadratic tuple `(a, fPlus, fMinus, qBudget)` emitted by a `Box4` corner. -/
structure BoxQuadSInt where
  a : SInt
  fPlus : SInt
  fMinus : SInt
  qBudget : SInt
deriving Repr, DecidableEq

/-- Rich leaf output of `evalBox4RichDI`. -/
structure RichBoxInfo where
  rawHi : SInt
  dHi : SInt
  rlS : SInt
  ruS : SInt
  blS : SInt
  buS : SInt
  mlS : SInt
  Al0S : SInt
  Bl0S : SInt
  hmHiS : SInt
  hpHiS : SInt
  q0 : BoxQuadSInt
  qs : BoxQuadSInt
  q1 : BoxQuadSInt

/-- Outcome of `evalBox4RichDI` / `evalBox4IterDI`. -/
inductive RichBoxEvalResult where
  | empty : RichBoxEvalResult
  | ok (info : RichBoxInfo) : RichBoxEvalResult
  | fail : RichBoxEvalResult

/-- Evaluates one `c`-corner `cI` on a `Box4` leaf, producing `(valC, budC, qCorner, hmHi, hpHi)`. -/
def evalOneQuadCorner1011 (N : Nat) (KI : DInterval)
    (c40974Hi phloS rlS glTermS qExtraS dlowerS : SInt)
    (kLoS kHiS uloS uhiS AS kfS sfS : SInt)
    (cI : DInterval) : Option (SInt × SInt × BoxQuadSInt × SInt × SInt) :=
  let twoFifthsI := DInterval.ofURat ⟨2, 5⟩
  let linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
  let linTot := SInt.add linHi sfS
  let ckHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA kHiS)).hi
    (DInterval.mul (ptFA cI.hi) (ptFA kHiS)).hi
  let puHi := SInt.max (DInterval.mul (ptFA phloS) (ptFA uhiS)).hi
    (DInterval.mul twoFifthsI (ptFA uhiS)).hi
  let fPlusS := SInt.add (SInt.add ckHi puHi) sfS
  let nckHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA (SInt.negate kLoS))).hi
    (DInterval.mul (ptFA cI.hi) (ptFA (SInt.negate kLoS))).hi
  let npuHi := SInt.max (DInterval.mul (ptFA phloS) (ptFA (SInt.negate uloS))).hi
    (DInterval.mul twoFifthsI (ptFA (SInt.negate uloS))).hi
  let fMinusS := SInt.add (SInt.add nckHi npuHi) sfS
  let qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
  let qbLo := SInt.add qLo qExtraS
  let gOk : Bool := SInt.blt SInt.zero qLo && SInt.blt SInt.zero qbLo
  cond gOk
    (let cAHi := SInt.max (DInterval.mul (ptFA cI.lo) (ptFA AS)).hi
       (DInterval.mul (ptFA cI.hi) (ptFA AS)).hi
     let chLo := SInt.max KI.lo
       (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
     let chTermLo := (DInterval.mul (ptFA chLo) (ptFA rlS)).lo
     let constHi := SInt.add kfS cAHi
     let aQuadHi := SInt.sub constHi chTermLo
     let dFloorTermLo :=
       (DInterval.mul (DInterval.ofURat ⟨Nat.mul 997 N, 15000⟩) (ptFA dlowerS)).lo
     let aPhaseHi := SInt.sub aQuadHi dFloorTermLo
     let valC := SInt.add constHi
       (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qLo))).hi
     let budC := SInt.add aQuadHi
       (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qbLo))).hi
     let discM := DInterval.add (DInterval.sq (ptFA (SInt.maxZero fMinusS)))
       (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))
     let discP := DInterval.add (DInterval.sq (ptFA (SInt.maxZero fPlusS)))
       (DInterval.mulNat 4 (DInterval.mul (ptFA qbLo) (ptFA (SInt.maxZero aPhaseHi))))
     Option.bind (DInterval.sqrtChecked discM) fun sqM =>
     Option.bind (DInterval.sqrtChecked discP) fun sqP =>
       let hmHi := (DInterval.divPos
         (DInterval.add (ptFA (SInt.maxZero fMinusS)) (ptFA sqM.hi))
         (DInterval.mulNat 2 (ptFA qbLo))).hi
       let hpHi := (DInterval.divPos
         (DInterval.add (ptFA (SInt.maxZero fPlusS)) (ptFA sqP.hi))
         (DInterval.mulNat 2 (ptFA qbLo))).hi
       some (valC, budC, ⟨aQuadHi, fPlusS, fMinusS, qbLo⟩, hmHi, hpHi))
    none

/-- Evaluates 2 or 3 `c`-corners `(c0Lo, splitI, ccapS)` on `[c0Lo, ccapS]`. -/
def evalAllQuadCorners1011 (N : Nat) (KI splitI : DInterval)
    (c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS dlowerS : SInt)
    (kLoS kHiS uloS uhiS AS kfS sfS : SInt) :
    Option (SInt × SInt × BoxQuadSInt × BoxQuadSInt × BoxQuadSInt × SInt × SInt) :=
  Option.bind (evalOneQuadCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS dlowerS
      kLoS kHiS uloS uhiS AS kfS sfS (ptFA c0Lo)) fun (v0, b0, qc0, hm0, hp0) =>
  Option.bind (evalOneQuadCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS dlowerS
      kLoS kHiS uloS uhiS AS kfS sfS (ptFA ccapS)) fun (v1, b1, qc1, hm1, hp1) =>
    if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
      Option.bind (evalOneQuadCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS dlowerS
          kLoS kHiS uloS uhiS AS kfS sfS splitI) fun (vs, bs, qcs, hms, hps) =>
        some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs,
          qc0, qcs, qc1, SInt.max (SInt.max hm0 hm1) hms, SInt.max (SInt.max hp0 hp1) hps)
    else
      some (SInt.max v0 v1, SInt.max b0 b1,
        qc0, qc1, qc1, SInt.max hm0 hm1, SInt.max hp0 hp1)

/-- Intermediate pre-Fourier state carried from `evalRichPreDI` to `evalRichPostDI`. -/
structure RichBoxPre where
  RnegI : DInterval
  RposI : DInterval
  RmaxI : DInterval
  rlS : SInt
  ruS : SInt
  blS : SInt
  buS : SInt
  glS : SInt
  guS : SInt
  mlS : SInt
  muS : SInt
  bsu0S : SInt
  bsu1S : SInt
  plS : SInt
  puS : SInt
  m4LoS : SInt
  McS : SInt
  etacS : SInt
  ko0 : GenBoxKOmegaUnlic
  chUnlicEff : SInt
  gapEpOpt : Option GenGapEndpoints

/-- Outcome of `evalRichPreDI`. -/
inductive RichPreResult where
  | empty : RichPreResult
  | active (pre : RichBoxPre) : RichPreResult
  | fail : RichPreResult

def evalMuSqCapDI (denB : DInterval) (mu0S : SInt) : SInt :=
  match DInterval.sqrtChecked denB with
  | some sqB => (DInterval.divNat (ptFA sqB.hi) 2).hi
  | none => mu0S

def evalE5dDI (dInOpt : Option SInt) (dlowerBaseS : SInt) : Bool :=
  match dInOpt with
  | some dInS => SInt.blt dInS dlowerBaseS
  | none => false

def evalChUnlicEffDI (rmaxHi rlS ruS glS muS chargeUnlicS : SInt) : SInt :=
  match evalNegGapPot16DI rmaxHi rlS with
  | none => chargeUnlicS
  | some gamTightS =>
    let JhS := SInt.min
      (DInterval.add (ptDI002 ruS) (DInterval.mulNat 2 (ptDI002 muS))).hi
      (DInterval.divNat
        (DInterval.sub
          (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi))
            (ptDI002 ruS))
          (ptDI002 glS)) 3).hi
    let chT := (DInterval.add
      (DInterval.divNat
        (DInterval.mulNat 3
          (DInterval.mul (ptFA gamTightS)
            (DInterval.sub (ptDI002 ruS) (ptDI002 glS)))) 2)
      (DInterval.divNat
        (DInterval.mulNat 3
          (DInterval.mul (DInterval.sq (ptDI002 ruS)) (ptDI002 JhS))) 8)).hi
    SInt.min chargeUnlicS chT

def evalGapEpResDI (plS puS mlS muS asl0S asu0S asl1S asu1S bsl0S bsl1S rlS guS : SInt)
    (RposI RnegI : DInterval) (dInOpt : Option SInt) : Option GenGapEpResult :=
  match dInOpt with
  | none => none
  | some dInS =>
    computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsl1S rlS guS RposI RnegI dInS

def evalGapEpOptDI (gapEpRes : Option GenGapEpResult) : Option GenGapEndpoints :=
  match gapEpRes with
  | some (.ok ep) => some ep
  | _ => none

/-- First half of `evalBox4RichDI`: cellwise ray selection, moment/Hankel tightening,
`M4`/`M5` caps, 16-bin negative-gap potential, and central-gap endpoint extraction. -/
def evalRichPreDI (N : Nat) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat))
    (pL_lo pU_hi muPanelCap c0Lo : SInt)
    (dInOpt : Option SInt) (box : Box4) : RichPreResult :=
  let oneI := DInterval.ofNat 1
  let halfI := DInterval.ofURat ⟨1, 2⟩
  if !(Nat.ble 5 N && box.valid && RfbI.posGuard &&
       KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble oneI.lo RfbI.lo &&
       SInt.ble SInt.zero pL_lo && SInt.ble pL_lo pU_hi && SInt.ble pU_hi oneI.hi) then .fail
  else
    let rlS := (DInterval.ofURat box.rl).lo
    let ruS := (DInterval.ofURat box.ru).hi
    let blS := (DInterval.ofSRat box.bl).lo
    let buS := (DInterval.ofSRat box.bu).hi
    let gl0S := (DInterval.ofSRat box.gl).lo
    let gu0S := (DInterval.ofSRat box.gu).hi
    let ml0S := (DInterval.ofURat box.ml).lo
    let muBoxS := (DInterval.ofURat box.mu).hi
    if !(SInt.ble oneI.lo rlS && SInt.ble rlS ruS && SInt.ble blS buS &&
         SInt.ble gl0S gu0S && SInt.blt SInt.zero ml0S && SInt.ble ml0S muBoxS) then .fail
    else
      let RnegI := selectGenCellRnegDI negRays blS RfbI
      let RposI := selectGenCellRposDI posRays buS RfbI
      let RmaxI : DInterval := ⟨SInt.max RnegI.lo RposI.lo, SInt.max RnegI.hi RposI.hi⟩
      if !(RnegI.posGuard && RposI.posGuard && RmaxI.posGuard && SInt.ble oneI.lo RmaxI.lo) then .fail
      else
        let bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
        let denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
        let denR := DInterval.add RmaxI halfI
        if !denB.posGuard then .fail
        else if !denR.posGuard then .fail
        else
          let mu0S := SInt.min muBoxS muPanelCap
          let muSqCapS : SInt := evalMuSqCapDI denB mu0S
          let linMuAt (aU : URat) : SInt :=
            let aI := DInterval.ofURat aU
            let numI := DInterval.add
              (DInterval.add (DInterval.sub RmaxI (ptFA rlS)) (DInterval.mulNat 2 aI))
              (DInterval.mul RmaxI (DInterval.sq aI))
            let denI := DInterval.mulNat 2
              (DInterval.mul aI (DInterval.add (DInterval.mulNat 2 RmaxI) aI))
            if denI.posGuard then (DInterval.divPos numI denI).hi else mu0S
          let muS := SInt.min mu0S (SInt.min muSqCapS (SInt.min (linMuAt ⟨9, 10⟩) (linMuAt ⟨1, 1⟩)))
          if SInt.blt muS ml0S || !SInt.blt SInt.zero muS then .empty
          else
            let asl0S := (DInterval.divNat (DInterval.add oneI (ptFA blS)) 2).lo
            let asu0S := (DInterval.divNat (DInterval.add oneI (ptFA buS)) 2).hi
            let asl1S := (DInterval.divNat (DInterval.sub oneI (ptFA buS)) 2).lo
            let asu1S := (DInterval.divNat (DInterval.sub oneI (ptFA blS)) 2).hi
            let glHankS :=
              if SInt.ble SInt.zero asl0S then
                (DInterval.sub
                  (DInterval.divPos (DInterval.mulNat 2 (DInterval.sq (ptFA asl0S))) (ptFA muS))
                  (ptFA ruS)).lo
              else gl0S
            let guHankS :=
              if SInt.ble SInt.zero asl1S then
                (DInterval.sub (ptFA ruS)
                  (DInterval.divPos (DInterval.mulNat 2 (DInterval.sq (ptFA asl1S))) (ptFA muS))).hi
              else gu0S
            let glS := SInt.max gl0S glHankS
            let guS := SInt.min gu0S guHankS
            if SInt.blt guS glS then .empty
            else
              let bsl0S := (DInterval.divNat (DInterval.add (ptFA rlS) (ptFA glS)) 2).lo
              let bsu0S := (DInterval.divNat (DInterval.add (ptFA ruS) (ptFA guS)) 2).hi
              let bsl1S := (DInterval.divNat (DInterval.sub (ptFA rlS) (ptFA guS)) 2).lo
              let bsu1S := (DInterval.divNat (DInterval.sub (ptFA ruS) (ptFA glS)) 2).hi
              if SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero then .empty
              else
                let mlRho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptFA bminS)))
                  (DInterval.mulNat 2 (ptFA ruS))).lo
                let mlA0 := if SInt.ble SInt.zero asl0S then
                  (DInterval.divPos (DInterval.sq (ptFA asl0S)) (ptFA bsu0S)).lo else SInt.zero
                let mlA1 := if SInt.ble SInt.zero asl1S then
                  (DInterval.divPos (DInterval.sq (ptFA asl1S)) (ptFA bsu1S)).lo else SInt.zero
                let mlS := SInt.max (SInt.max ml0S mlRho) (SInt.max mlA0 mlA1)
                if SInt.blt muS mlS then .empty
                else
                  let m2Lo := (DInterval.sq (ptFA mlS)).lo
                  let ePanel :=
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
                  if ePanel then .empty
                  else
                    let DU0I := DInterval.sub (DInterval.mul RposI (ptFA asu0S)) (ptFA bsl0S)
                    let DU1I := DInterval.sub (DInterval.mul RnegI (ptFA asu1S)) (ptFA bsl1S)
                    let denm0I := DInterval.sub (DInterval.mul RposI (ptFA muS)) (ptFA asl0S)
                    let denm1I := DInterval.sub (DInterval.mul RnegI (ptFA muS)) (ptFA asl1S)
                    if SInt.blt DU0I.hi SInt.zero || SInt.blt DU1I.hi SInt.zero ||
                       SInt.blt denm0I.hi SInt.zero || SInt.blt denm1I.hi SInt.zero then .empty
                    else if !(SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                              SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                              SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) then .fail
                    else
                      let denHk0 := DInterval.mul RposI (ptFA DU0I.hi)
                      let denHk1 := DInterval.mul RnegI (ptFA DU1I.hi)
                      if !(denHk0.posGuard && denHk1.posGuard) then .fail
                      else
                        let plCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu0S)).lo
                        let numHk0 := SInt.maxZero
                          (DInterval.sub (DInterval.mul RposI (ptFA mlS)) (ptFA asu0S)).lo
                        let plHk := (DInterval.add (DInterval.divPos (ptFA mlS) RposI)
                          (DInterval.divPos (DInterval.sq (ptFA numHk0)) denHk0)).lo
                        let plS := SInt.max pL_lo (SInt.max plCs plHk)
                        let qlCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu1S)).lo
                        let numHk1 := SInt.maxZero
                          (DInterval.sub (DInterval.mul RnegI (ptFA mlS)) (ptFA asu1S)).lo
                        let qlHk := (DInterval.add (DInterval.divPos (ptFA mlS) RnegI)
                          (DInterval.divPos (DInterval.sq (ptFA numHk1)) denHk1)).lo
                        let puS := SInt.min pU_hi
                          (DInterval.sub oneI (ptFA (SInt.max qlCs qlHk))).hi
                        if SInt.blt puS plS then .empty
                        else if !(SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) then .fail
                        else
                          let K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
                          let num5 := DInterval.add
                            (DInterval.add (DInterval.pow RmaxI 3) (DInterval.mulNat 2 (DInterval.sq RmaxI)))
                            (DInterval.add (DInterval.mulNat 3 RmaxI) (DInterval.ofURat ⟨3, 2⟩))
                          let K5I := DInterval.divPos num5 denR
                          let DL0Lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA asl0S)) (ptFA bsu0S)).lo
                          let DL1Lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA asl1S)) (ptFA bsu1S)).lo
                          let corr0S := (DInterval.divPos (DInterval.sq (ptFA DL0Lo)) (ptFA denm0I.hi)).lo
                          let corr1S := (DInterval.divPos (DInterval.sq (ptFA DL1Lo)) (ptFA denm1I.hi)).lo
                          let c4u0S := (DInterval.sub (DInterval.mul RposI (ptFA bsu0S)) (ptFA corr0S)).hi
                          let c4u1S := (DInterval.sub (DInterval.mul RnegI (ptFA bsu1S)) (ptFA corr1S)).hi
                          if SInt.blt c4u0S SInt.zero || SInt.blt c4u1S SInt.zero then .empty
                          else
                            let MradS := SInt.min (DInterval.mul RmaxI (ptFA ruS)).hi
                              (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptFA ruS) oneI))).hi
                            let diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
                            let McHankS := (DInterval.sub
                              (DInterval.divNat
                                (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptFA ruS)) diffTermI) 2)
                              (DInterval.add (ptFA corr0S) (ptFA corr1S))).hi
                            let McS := SInt.min MradS McHankS
                            let rbLoS := SInt.min (DInterval.mul (ptFA rlS) (ptFA blS)).lo
                              (DInterval.mul (ptFA ruS) (ptFA blS)).lo
                            let rbHiS := SInt.max (DInterval.mul (ptFA rlS) (ptFA buS)).hi
                              (DInterval.mul (ptFA ruS) (ptFA buS)).hi
                            let distS := SInt.maxZero (SInt.max
                              (DInterval.sub (ptFA glS) (ptFA rbHiS)).lo
                              (DInterval.sub (ptFA rbLoS) (ptFA guS)).lo)
                            let gramLoS := (DInterval.add (DInterval.sq (ptFA rlS))
                              (DInterval.divPos (DInterval.sq (ptFA distS)) denB)).lo
                            let gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
                            let pearLoS := (DInterval.add oneI (DInterval.sq (ptFA gammaLS))).lo
                            let m4LoS := SInt.max gramLoS pearLoS
                            if SInt.blt McS oneI.lo || SInt.blt McS m4LoS then .empty
                            else
                              let corr5_0S := (DInterval.divPos
                                (DInterval.sq (ptFA (SInt.maxZero
                                  (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo)))
                                (ptFA DU0I.hi)).lo
                              let corr5_1S := (DInterval.divPos
                                (DInterval.sq (ptFA (SInt.maxZero
                                  (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo)))
                                (ptFA DU1I.hi)).lo
                              let etaRadS := SInt.min (DInterval.mul RmaxI (ptFA MradS)).hi
                                (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptFA ruS) oneI))).hi
                              let etaHankS := (DInterval.sub
                                (DInterval.add (DInterval.mul RposI (ptFA c4u0S)) (DInterval.mul RnegI (ptFA c4u1S)))
                                (DInterval.add (ptFA corr5_0S) (ptFA corr5_1S))).hi
                              let etacS := SInt.min etaRadS (SInt.min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS)
                              if SInt.blt etacS oneI.lo then .empty
                              else
                                let ko0 := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
                                  asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
                                if SInt.blt ko0.kHiS ko0.kLoS || SInt.blt ko0.uhiS ko0.uloS then .empty
                                else
                                  let e5d := evalE5dDI dInOpt ko0.dlowerBaseS
                                  if e5d then .empty
                                  else
                                    let chUnlicEff : SInt :=
                                      evalChUnlicEffDI RmaxI.hi rlS ruS glS muS ko0.chargeUnlicS
                                    let gapEpRes : Option GenGapEpResult :=
                                      evalGapEpResDI plS puS mlS muS asl0S asu0S asl1S asu1S
                                        bsl0S bsl1S rlS guS RposI RnegI dInOpt
                                    match gapEpRes with
                                    | some .empty => .empty
                                    | _ =>
                                      let gapEpOpt : Option GenGapEndpoints := evalGapEpOptDI gapEpRes
                                      .active {
                                        RnegI := RnegI, RposI := RposI, RmaxI := RmaxI,
                                        rlS := rlS, ruS := ruS, blS := blS, buS := buS,
                                        glS := glS, guS := guS, mlS := mlS, muS := muS,
                                        bsu0S := bsu0S, bsu1S := bsu1S, plS := plS, puS := puS,
                                        m4LoS := m4LoS, McS := McS, etacS := etacS,
                                        ko0 := ko0, chUnlicEff := chUnlicEff, gapEpOpt := gapEpOpt
                                      }

def evalRichLic6DI (wpI wmI : DInterval) (aUnlicFrom : SInt → SInt → SInt)
    (pre : RichBoxPre) (dInOpt : Option SInt) :
    SInt × SInt × SInt × SInt × SInt × SInt :=
  match pre.gapEpOpt, dInOpt with
  | some ep, some dInS =>
    if wpI.posGuard && wmI.posGuard &&
       SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
       SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
      let dlowerNew := SInt.max pre.ko0.dlowerBaseS ep.mqLoS
      let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS pre.rlS).hi
        (centralGapGAtRDI ep.AuS pre.ruS).hi
      let centralI := DInterval.mulNat 3
        (DInterval.mul (ptDI002 pre.muS) (ptDI002 gMaxHi))
      let kpI := DInterval.sq (ptDI002
        (SInt.maxZero (DInterval.sub (ptDI002 pre.ruS) (ptDI002 ep.Bl0S)).hi))
      let kmI := DInterval.sq (DInterval.sub pre.RnegI (ptDI002 pre.rlS))
      let tpS := SInt.min
        (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu0S)
          (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
        (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
      let tmS := SInt.min
        (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu1S)
          (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
        (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
      let coeffCS := (DInterval.divNat
        (DInterval.mulNat 3 (ptDI002
          (SInt.max (DInterval.divPos kpI wpI).hi
            (DInterval.divPos kmI wmI).hi))) 8).hi
      let outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
      let outer2S := (DInterval.divNat
        (DInterval.mulNat 3
          (DInterval.add (DInterval.mul kpI (ptDI002 tpS))
            (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
      let chNew := SInt.min pre.chUnlicEff
        (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi
      let wLoS := (DInterval.add
        (DInterval.divNat
          (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo))
            (ptDI002 pre.rlS)) 2)
        (ptDI002 pre.glS)).lo
      let wHiS := (DInterval.add
        (DInterval.divNat
          (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi))
            (ptDI002 pre.ruS)) 2)
        (ptDI002 pre.guS)).hi
      let leadHiS := (DInterval.mul ⟨pre.blS, pre.buS⟩ ⟨wLoS, wHiS⟩).hi
      let AcentralS := (DInterval.sub
        (DInterval.sub
          (DInterval.add
            (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
              (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
            (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
          (DInterval.divNat (ptDI002 pre.rlS) 2))
        pre.ko0.lossValI).hi
      let priceCentralS := (DInterval.sub
        (DInterval.divNat (ptDI002 pre.blS) 2) (ptDI002 coeffCS)).lo
      let dForPrice :=
        if SInt.ble SInt.zero priceCentralS then dlowerNew else dInS
      let AcEffS := (DInterval.sub (ptDI002 AcentralS)
        (DInterval.mul (ptDI002 priceCentralS) (ptDI002 dForPrice))).hi
      let jLoS := SInt.maxZero (DInterval.divNat
        (DInterval.sub
          (DInterval.sub
            (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptFA sigma10DI.lo))
              (ptFA pre.rlS))
            (ptFA pre.guS))
          (ptFA dInS)) 3).lo
      let jHiS := SInt.min
        (DInterval.add (ptFA pre.ruS) (DInterval.mulNat 2 (ptFA pre.muS))).hi
        (DInterval.divNat
          (DInterval.sub
            (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptFA sigma10DI.hi))
              (ptFA pre.ruS))
            (ptFA pre.glS)) 3).hi
      let bjSignedS :=
        (DInterval.divNat (DInterval.mulNat 3 (ptFA
          (rectProductUpperSInt pre.blS pre.buS
            (DInterval.add (ptFA jLoS) (ptFA pre.glS)).lo
            (DInterval.add (ptFA jHiS) (ptFA pre.guS)).hi))) 2).hi
      let pclRawS := SInt.min
        (centralGapP1OnIntervalsDI (ptFA ep.Al0S) (ptFA ep.Bl0S)).lo
        (centralGapP1OnIntervalsDI (ptFA ep.AuS) (ptFA ep.Bl0S)).lo
      let aClipS := SInt.min (SInt.max ep.BuS ep.Al0S) ep.AuS
      let pchRawS := (centralGapP1OnIntervalsDI (ptFA aClipS) (ptFA ep.BuS)).hi
      let pclS :=
        if SInt.ble SInt.zero pclRawS then
          (DInterval.mul (ptFA pre.mlS) (ptFA pclRawS)).lo
        else (DInterval.mul (ptFA pre.muS) (ptFA pclRawS)).lo
      let pchHiS := SInt.maxZero
        (DInterval.mul (ptFA pre.muS) (ptFA pchRawS)).hi
      let uloCandS := (DInterval.add
        (DInterval.sub (ptFA pclS)
          (DInterval.divNat (DInterval.mul pre.RmaxI (ptFA tmS)) 2))
        (DInterval.divNat
          (DInterval.sub (ptFA pre.m4LoS) (DInterval.ofNat 3)) 6)).lo
      let uhiCandS := (DInterval.add
        (DInterval.add (ptFA pchHiS)
          (DInterval.divNat (DInterval.mul pre.RmaxI (ptFA tpS)) 2))
        (DInterval.divNat
          (DInterval.sub (ptFA pre.McS) (DInterval.ofNat 3)) 6)).hi
      (dlowerNew, SInt.min (aUnlicFrom bjSignedS chNew) AcEffS,
       ep.Al0S, ep.Bl0S,
       SInt.max pre.ko0.uloS uloCandS, SInt.min pre.ko0.uhiS uhiCandS)
    else
      (pre.ko0.dlowerBaseS, aUnlicFrom pre.ko0.bjS pre.chUnlicEff,
       SInt.zero, SInt.zero, pre.ko0.uloS, pre.ko0.uhiS)
  | _, _ =>
    (pre.ko0.dlowerBaseS, aUnlicFrom pre.ko0.bjS pre.chUnlicEff,
     SInt.zero, SInt.zero, pre.ko0.uloS, pre.ko0.uhiS)

def evalRichCcapDI (N : Nat) (oneI : DInterval) (capHi rlS dlowerS : SInt)
    (rawInOpt : Option DInterval) : Option (SInt × SInt) :=
  match rawInOpt with
  | none => some (SInt.zero, capHi)
  | some rawInI =>
    let oneSub := DInterval.sub oneI
      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
    if !oneSub.nonnegGuard then none
    else
      let phloS :=
        (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
      let numE := DInterval.sub (DInterval.divNat rawInI N)
        (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
      if SInt.blt numE.hi SInt.zero then
        some (phloS, SInt.negate oneI.hi)
      else
        let ccapE := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
          (DInterval.divPos (ptFA numE.hi) (ptFA rlS))).hi
        some (phloS, SInt.min capHi ccapE)

def evalRichQExtraDI (N : Nat) (oneI : DInterval) (rlS : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) : Option SInt :=
  match rawInOpt, dInOpt with
  | some rawInI, some dInS =>
    let oneSub := DInterval.sub oneI
      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
    let ceTerm := DInterval.sub
      (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA rlS))
      (DInterval.divNat (ptFA dInS) 15)
    if oneSub.posGuard && ceTerm.posGuard then
      some (DInterval.divNat
        (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo
    else none
  | _, _ => some SInt.zero

/-- Second half of `evalBox4RichDI`: paired Fourier cap, central-gap constant & `Ω` pricing,
`ccap`/`qExtra` refinement, and 2/3-corner phase-quadratic & signed-root evaluation. -/
def evalRichPostDI (N : Nat) (hcHi : SInt) (KI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (pre : RichBoxPre) : RichBoxEvalResult :=
  let oneI := DInterval.ofNat 1
  if !(Nat.ble 5 N && SInt.ble SInt.zero hcHi) then .fail
  else
    match pairedLowWithHighCapDI N pre.RmaxI pre.McS pre.etacS pre.glS pre.guS hcHi with
    | none => .fail
    | some (pfKf, pfSf) =>
      let wpI := DInterval.sub (ptDI002 sigma10DI.lo) oneI
      let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
      let aUnlicFrom (bjEffS chS : SInt) : SInt :=
        (DInterval.sub
          (DInterval.sub
            (DInterval.add (DInterval.add (ptDI002 bjEffS) (ptDI002 chS))
              (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
            (DInterval.divNat (ptDI002 pre.rlS) 2))
          pre.ko0.lossValI).hi
      let (dlowerS, AS, Al0S, Bl0S, uloEffS, uhiEffS) :=
        evalRichLic6DI wpI wmI aUnlicFrom pre dInOpt
      if SInt.blt uhiEffS uloEffS then .empty
      else
        let ccapRes : Option (SInt × SInt) :=
          evalRichCcapDI N oneI capHi pre.rlS dlowerS rawInOpt
        match ccapRes with
        | none => .fail
        | some (phloS, ccapS) =>
          if SInt.blt ccapS c0Lo then .empty
          else
            let qExtraOpt : Option SInt :=
              evalRichQExtraDI N oneI pre.rlS rawInOpt dInOpt
            match qExtraOpt with
            | none => .fail
            | some qExtraS =>
              let c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
              let splitI := DInterval.add (ptFA c40974Hi)
                (DInterval.divNat (ptFA KI.lo) N)
              let glTermS := SInt.min
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA pre.glS)) 2).lo
                (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA pre.glS)) 2).lo
              match evalAllQuadCorners1011 N KI splitI c40974Hi c0Lo ccapS
                  phloS pre.rlS glTermS qExtraS dlowerS
                  pre.ko0.kLoS pre.ko0.kHiS uloEffS uhiEffS AS pfKf pfSf with
              | none => .fail
              | some (peakVal, peakBud, qc0, qcs, qc1, hmMax, hpMax) =>
                let rMaxAllowLo := (DInterval.divNat (DInterval.mulNat (Nat.mul 2 N) oneI) 5).lo
                if !SInt.ble peakVal rMaxAllowLo then .fail
                else if SInt.blt peakBud SInt.zero then .empty
                else
                  let dCellHi := (DInterval.mul
                    (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩)
                    (ptFA peakBud)).hi
                  .ok {
                    rawHi := peakVal, dHi := dCellHi,
                    rlS := pre.rlS, ruS := pre.ruS, blS := pre.blS, buS := pre.buS,
                    mlS := pre.mlS, Al0S := Al0S, Bl0S := Bl0S,
                    hmHiS := hmMax, hpHiS := hpMax,
                    q0 := qc0, qs := qcs, q1 := qc1
                  }

/-- Single-pass panel-conditioned `Box4` cell evaluator at floor `N ≥ 5`. -/
def evalBox4RichDI (N : Nat) (hcHi : SInt) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat))
    (pL_lo pU_hi muPanelCap c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (box : Box4) : RichBoxEvalResult :=
  match evalRichPreDI N KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo dInOpt box with
  | .empty => .empty
  | .fail => .fail
  | .active pre => evalRichPostDI N hcHi KI c0Lo capHi rawInOpt dInOpt pre

/-- Recursive `rem`-iteration local `(raw, D)` contraction loop inside a single `Box4` leaf. -/
def evalBox4IterLoopDI (rem : Nat) (N : Nat) (hcHi : SInt) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat))
    (pL_lo pU_hi muPanelCap c0Lo capHi : SInt)
    (rOpt : Option DInterval) (dOpt : Option SInt) (lastOpt : Option RichBoxInfo)
    (box : Box4) : RichBoxEvalResult :=
  match rem with
  | 0 =>
    match lastOpt with
    | some inf => .ok inf
    | none => .fail
  | rem' + 1 =>
    let rGuardOk : Bool :=
      match rOpt with
      | none => true
      | some rI => SInt.ble rI.hi (DInterval.divNat (DInterval.mulNat (Nat.mul 2 N) (DInterval.ofNat 1)) 5).lo
    if !rGuardOk then .fail
    else
      match evalBox4RichDI N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
          rOpt dOpt box with
      | .empty => .empty
      | .fail => .fail
      | .ok inf =>
        let nextR := match rOpt with
          | none => inf.rawHi
          | some rI => SInt.min rI.hi inf.rawHi
        let nextD := match dOpt with
          | none => inf.dHi
          | some dS => SInt.min dS inf.dHi
        let nextInf := { inf with rawHi := nextR, dHi := nextD }
        evalBox4IterLoopDI rem' N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
          (some (ptFA nextR)) (some nextD) (some nextInf) box

/-- Runs `iters ≥ 1` local contractions on `box`. -/
def evalBox4IterDI (iters : Nat) (N : Nat) (hcHi : SInt) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat))
    (pL_lo pU_hi muPanelCap c0Lo capHi : SInt) (box : Box4) : RichBoxEvalResult :=
  if Nat.beq iters 0 then .fail
  else evalBox4IterLoopDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi
    none none none box

/-- Checks whether `qL : BoxQuadSInt` is componentwise dominated by at least one `qS ∈ boxQuads`. -/
def checkBoxQuadCovered (qL : BoxQuadSInt) (boxQuads : List FiniteQuadSpec) : Bool :=
  boxQuads.any fun qS =>
    qS.valid &&
    SInt.ble qL.a (DInterval.ofSRat qS.a).lo &&
    SInt.ble qL.fPlus (DInterval.ofSRat qS.fPlus).lo &&
    SInt.ble qL.fMinus (DInterval.ofSRat qS.fMinus).lo &&
    SInt.ble (DInterval.ofURat qS.qBudget).hi qL.qBudget

/-- Exported summary of a panel-conditioned `Box4` tree. -/
structure DirectPanelExports1011 where
  dBoxHi : URat
  alInit : URat
  blInit : URat
  mlInit : URat
  rlOut : URat
  ruOut : URat
  bOutLo : SRat
  bOutHi : SRat
  hMinusOut : URat
  hPlusOut : URat
  boxQuads : List FiniteQuadSpec
deriving Repr, DecidableEq

def DirectPanelExports1011.valid (e : DirectPanelExports1011) : Bool :=
  e.dBoxHi.valid && e.alInit.pos && e.blInit.pos && e.mlInit.pos &&
  e.rlOut.pos && e.ruOut.pos && URat.leVal ⟨1, 1⟩ e.rlOut && URat.leVal e.rlOut e.ruOut &&
  e.bOutLo.valid && e.bOutHi.valid && SRat.leVal e.bOutLo e.bOutHi &&
  e.hMinusOut.valid && e.hPlusOut.valid &&
  !e.boxQuads.isEmpty && allBoolList FiniteQuadSpec.valid e.boxQuads

/-- Checks a panel `FiniteInitTree4` in which every leaf is `.leafEmpty`. -/
def checkRichEmptyTree (iters N : Nat) (hcHi : SInt) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat)) (pL_lo pU_hi muPanelCap c0Lo capHi : SInt)
    (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4IterDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box with
    | .empty => true
    | _ => false
  | .leafOk => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi bL left &&
      checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi bR right

/-- Checks that every `.leafOk` leaf of `tree` satisfies `exp : DirectPanelExports1011`. -/
def checkRichExportTree (iters N : Nat) (hcHi : SInt) (KI RfbI : DInterval)
    (negRays posRays : List (SRat × Nat)) (pL_lo pU_hi muPanelCap c0Lo capHi : SInt)
    (exp : DirectPanelExports1011) (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4IterDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalBox4IterDI iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box with
    | .empty => true
    | .fail => false
    | .ok info =>
      SInt.ble info.dHi (DInterval.ofURat exp.dBoxHi).lo &&
      SInt.ble (DInterval.ofURat exp.alInit).hi info.Al0S &&
      SInt.ble (DInterval.ofURat exp.blInit).hi info.Bl0S &&
      SInt.ble (DInterval.ofURat exp.mlInit).hi info.mlS &&
      SInt.ble (DInterval.ofURat exp.rlOut).hi info.rlS &&
      SInt.ble info.ruS (DInterval.ofURat exp.ruOut).lo &&
      SInt.ble (DInterval.ofSRat exp.bOutLo).hi info.blS &&
      SInt.ble info.buS (DInterval.ofSRat exp.bOutHi).lo &&
      SInt.ble info.hmHiS (DInterval.ofURat exp.hMinusOut).lo &&
      SInt.ble info.hpHiS (DInterval.ofURat exp.hPlusOut).lo &&
      checkBoxQuadCovered info.q0 exp.boxQuads &&
      checkBoxQuadCovered info.qs exp.boxQuads &&
      checkBoxQuadCovered info.q1 exp.boxQuads
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkRichExportTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp bL left &&
      checkRichExportTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp bR right

theorem checkRichEmptyTree_split {iters N : Nat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)} {pL_lo pU_hi muPanelCap c0Lo capHi : SInt}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hL : checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi bL left = true)
    (hR : checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi bR right = true) :
    checkRichEmptyTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi box
      (.split axis mid left right) = true := by
  simp [checkRichEmptyTree, hsp, hL, hR]

theorem checkRichExportTree_split {iters N : Nat} {hcHi : SInt} {KI RfbI : DInterval}
    {negRays posRays : List (SRat × Nat)} {pL_lo pU_hi muPanelCap c0Lo capHi : SInt}
    {exp : DirectPanelExports1011}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hL : checkRichExportTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp bL left = true)
    (hR : checkRichExportTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp bR right = true) :
    checkRichExportTree iters N hcHi KI RfbI negRays posRays pL_lo pU_hi muPanelCap c0Lo capHi exp box
      (.split axis mid left right) = true := by
  simp [checkRichExportTree, hsp, hL, hR]

/-- Final scalar resource bundle certified by `runDirectGeom1011` on `[pL, pU]`. -/
structure DirectSurvivor1011 where
  pL : URat
  pU : URat
  dBoxHi : URat
  alS : SInt
  blS : SInt
  rNegU : URat
  rPosU : URat
  out0S : SInt
  out1S : SInt
  hMinusOut : URat
  hPlusOut : URat
  bFloorS : SInt
  gChLoS : SInt
  hChLoS : SInt
  d0HiS : SInt
  lamPlHiS : SInt
  thFinalS : SInt
  bLoS : SInt
  bHiS : SInt
  rlOut : URat
  ruOut : URat
  boxQuads : List FiniteQuadSpec

/-- Outcome of `runDirectGeom1011`. -/
inductive DirectGeomResult1011 where
  | excluded : DirectGeomResult1011
  | survived (surv : DirectSurvivor1011) : DirectGeomResult1011
  | fail : DirectGeomResult1011

def stepDirectRayNeg1011 (tbl : List (Nat × SInt × SInt)) (cRay ruOut S e q : URat)
    (bLoS : SInt) (rNegU : URat) (rNeg40Opt : Option Nat) : URat :=
  match rNeg40Opt with
  | none => rNegU
  | some r40 =>
    if URat.leVal ⟨r40, 40⟩ rNegU &&
       checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat ruOut)
         S e q (ptFA (SInt.negate bLoS)) r40 then
      ⟨r40, 40⟩
    else rNegU

def stepDirectRayPos1011 (tbl : List (Nat × SInt × SInt)) (cRay ruOut S e q : URat)
    (bHiS : SInt) (rPosU : URat) (rPos40Opt : Option Nat) : URat :=
  match rPos40Opt with
  | none => rPosU
  | some r40 =>
    if URat.leVal ⟨r40, 40⟩ rPosU &&
       checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat ruOut)
         S e q (ptFA bHiS) r40 then
      ⟨r40, 40⟩
    else rPosU

/-- Recursive `rem`-round scalar `(θ, A, B, rNeg, rPos)` contraction & resource-plane evaluator. -/
def runDirectGeomLoop1011 (rem n : Nat) (tbl : List (Nat × SInt × SInt))
    (cRay S e q : URat) (pL pU : URat) (exp : DirectPanelExports1011)
    (rNeg40Opt rPos40Opt : Option Nat)
    (plI puI vLoI vHiI sqVHi : DInterval) (distS dHiS bBoxLoS bBoxHiS : SInt)
    (thS alS blS : SInt) (rNegU rPosU : URat)
    (lastOpt : Option DirectSurvivor1011) : DirectGeomResult1011 :=
  match rem with
  | 0 =>
    match lastOpt with
    | some s => .survived s
    | none => .fail
  | rem' + 1 =>
    let oneI := DInterval.ofNat 1
    let oneSubTh := DInterval.sub oneI (ptFA thS)
    if !(SInt.ble SInt.zero thS && oneSubTh.posGuard &&
         SInt.blt SInt.zero alS && SInt.blt SInt.zero blS) then .fail
    else
      match DInterval.sqrtChecked oneSubTh with
      | none => .fail
      | some sq1mTh =>
        let rootLoS := (DInterval.mul oneSubTh (ptFA sq1mTh.lo)).lo
        let bFac := DInterval.divPos
          (DInterval.mul (DInterval.add (DInterval.ofNat 6) (DInterval.mulNat 2 (ptFA sigma10DI.lo)))
            (ptFA rootLoS))
          (ptFA sqVHi.hi)
        let bFloorS := (DInterval.mul bFac (DInterval.sq (ptFA distS))).lo
        if SInt.blt dHiS bFloorS then .excluded
        else
          let rIS := SInt.maxZero (DInterval.sub (ptFA dHiS) (ptFA bFloorS)).hi
          let coeff1LoS := SInt.min
            (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) oneI)) (ptFA blS)).lo
            (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) (DInterval.ofNat 3))) (ptFA alS)).lo
          if !SInt.blt SInt.zero coeff1LoS then .fail
          else
            let th1S := SInt.min thS (DInterval.divPos (ptFA rIS) (ptFA coeff1LoS)).hi
            let oneSubTh1 := DInterval.sub oneI (ptFA th1S)
            let oneSubPl := DInterval.sub oneI plI
            let oneSubPu := DInterval.sub oneI puI
            if !(oneSubTh1.posGuard && oneSubPl.posGuard && puI.posGuard) then .fail
            else
              match DInterval.sqrtChecked (DInterval.mul oneSubTh1 vLoI),
                    DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneSubTh1 plI) oneSubPl),
                    DInterval.sqrtChecked (DInterval.divPos (DInterval.mul oneSubTh1 oneSubPu) puI) with
              | some sqMl, some sqNegM, some sqPosM =>
                let denShift := DInterval.mulNat 6
                  (DInterval.mul (ptFA sqMl.lo) (DInterval.add (ptFA alS) (ptFA blS)))
                if !denShift.posGuard then .fail
                else
                  let shiftHiS := (DInterval.divPos (ptFA rIS) denShift).hi
                  let alNextS := SInt.max alS (DInterval.sub (ptFA sqNegM.lo) (ptFA shiftHiS)).lo
                  let blNextS := SInt.max blS (DInterval.sub (ptFA sqPosM.lo) (ptFA shiftHiS)).lo
                  let coeff2LoS := SInt.min
                    (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) oneI)) (ptFA blNextS)).lo
                    (DInterval.mul (DInterval.mulNat 3 (DInterval.add (ptFA sigma10DI.lo) (DInterval.ofNat 3))) (ptFA alNextS)).lo
                  if !SInt.blt SInt.zero coeff2LoS then .fail
                  else
                    let th2S := SInt.min th1S (DInterval.divPos (ptFA rIS) (ptFA coeff2LoS)).hi
                    let oneSubTh2 := DInterval.sub oneI (ptFA th2S)
                    if !oneSubTh2.posGuard then .fail
                    else
                      -- Tight `β` bounds from `signedSecondMoment_ge` / `le`:
                      -- `1 - 2*pU - 2*(1 - pU)*th2 ≤ β ≤ 1 - 2*pL + 2*pL*th2`
                      let bLoThS := (DInterval.sub
                        (DInterval.sub oneI (DInterval.mulNat 2 puI))
                        (DInterval.mul (DInterval.mulNat 2 oneSubPu) (ptFA th2S))).lo
                      let bHiThS := (DInterval.add
                        (DInterval.sub oneI (DInterval.mulNat 2 plI))
                        (DInterval.mul (DInterval.mulNat 2 plI) (ptFA th2S))).hi
                      let bLoS := SInt.max bBoxLoS bLoThS
                      let bHiS := SInt.min bBoxHiS bHiThS
                      if SInt.blt bHiS bLoS then .excluded
                      else
                      let rNegNextU : URat :=
                        stepDirectRayNeg1011 tbl cRay exp.ruOut S e q bLoS rNegU rNeg40Opt
                      let rPosNextU : URat :=
                        stepDirectRayPos1011 tbl cRay exp.ruOut S e q bHiS rPosU rPos40Opt
                      let gChLoS := (DInterval.mulNat 6
                        (DInterval.mul oneSubTh2 (DInterval.add (ptFA alNextS) (ptFA blNextS)))).lo
                      let nVHi := DInterval.mulNat n vHiI
                      if !(SInt.blt SInt.zero gChLoS && nVHi.posGuard) then .fail
                      else
                        let hChLoS := (DInterval.divPos (DInterval.mul (ptFA coeff2LoS) oneSubTh2) nVHi).lo
                        if !SInt.blt SInt.zero hChLoS then .fail
                        else
                          let d0HiS := (DInterval.divPos (ptFA rIS) (ptFA gChLoS)).hi
                          let lamPlHiS := (DInterval.divPos (ptFA rIS) (ptFA hChLoS)).hi
                          match DInterval.sqrtChecked (DInterval.divPos oneSubTh2 vHiI) with
                          | none => .fail
                          | some sqGap =>
                            if !SInt.blt SInt.zero sqGap.lo then .fail
                            else
                              let out0HiS := (DInterval.sub
                                (DInterval.divPos (DInterval.ofURat rNegNextU) (ptFA sqGap.lo)) plI).hi
                              let out1HiS := (DInterval.sub
                                (DInterval.divPos (DInterval.ofURat rPosNextU) (ptFA sqGap.lo)) oneSubPu).hi
                              if !(SInt.blt SInt.zero out0HiS && SInt.blt SInt.zero out1HiS) then .fail
                              else
                                let maxPqHi := SInt.max puI.hi oneSubPl.hi
                                let mStripHiS := (DInterval.mul
                                  (ptFA (SInt.max out0HiS out1HiS)) (ptFA maxPqHi)).hi
                                let lamHmHiS : SInt :=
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
                                let nVLo := DInterval.mulNat n vLoI
                                let denThHm := DInterval.add nVLo (ptFA lamHmHiS)
                                let thNextS : SInt :=
                                  if denThHm.posGuard && SInt.ble SInt.zero lamHmHiS then
                                    SInt.min th2S (DInterval.divPos (ptFA lamHmHiS) denThHm).hi
                                  else th2S
                                let surv : DirectSurvivor1011 := {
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
                                runDirectGeomLoop1011 rem' n tbl cRay S e q pL pU exp
                                  rNeg40Opt rPos40Opt plI puI vLoI vHiI sqVHi
                                  distS dHiS bBoxLoS bBoxHiS thNextS alNextS blNextS
                                  rNegNextU rPosNextU (some surv)
              | _, _, _ => .fail

/-- Initializes `(vLoI, vHiI, distS, th0S)` on `[pL, pU]` and runs `geomRounds` rounds. -/
def runDirectGeom1011 (geomRounds n : Nat) (tbl : List (Nat × SInt × SInt))
    (cRay S e q rFb : URat) (pL pU : URat) (exp : DirectPanelExports1011)
    (rNeg40Opt rPos40Opt : Option Nat) : DirectGeomResult1011 :=
  let oneI := DInterval.ofNat 1
  let qtrI := DInterval.ofURat ⟨1, 4⟩
  if !(Nat.ble 1 geomRounds && Nat.ble 5 n && pL.pos && pU.pos &&
       URat.ltVal pL pU && URat.ltVal pU ⟨1, 1⟩ && exp.valid && rFb.pos) then .fail
  else
    let plI := DInterval.ofURat pL
    let puI := DInterval.ofURat pU
    let vLeft := DInterval.mul plI (DInterval.sub oneI plI)
    let vRight := DInterval.mul puI (DInterval.sub oneI puI)
    let vLoI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vHiI : DInterval :=
      if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtrI
      else ⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩
    if !(vLoI.posGuard && vHiI.posGuard) then .fail
    else
      match DInterval.sqrtCheckedPos vHiI with
      | none => .fail
      | some sqVHi =>
        let pstarLo := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) (ptFA sigma10DI.hi)) 2
        let pstarHi := DInterval.divNat (DInterval.sub (DInterval.ofNat 4) (ptFA sigma10DI.lo)) 2
        let distS := SInt.maxZero (SInt.max
          (DInterval.sub pstarLo puI).lo
          (DInterval.sub plI pstarHi).lo)
        let th0Raw := (DInterval.sub oneI
          (DInterval.divPos (DInterval.sq (DInterval.ofURat exp.mlInit)) vHiI)).hi
        let th0S := SInt.maxZero th0Raw
        let dHiS := (DInterval.ofURat exp.dBoxHi).hi
        let alInitS := (DInterval.ofURat exp.alInit).lo
        let blInitS := (DInterval.ofURat exp.blInit).lo
        let bBoxLoS := (DInterval.ofSRat exp.bOutLo).lo
        let bBoxHiS := (DInterval.ofSRat exp.bOutHi).hi
        runDirectGeomLoop1011 geomRounds n tbl cRay S e q pL pU exp rNeg40Opt rPos40Opt
          plI puI vLoI vHiI sqVHi distS dHiS bBoxLoS bBoxHiS th0S alInitS blInitS rFb rFb none

/-- Direct panel certificate on `[pL, pU]` for `n ∈ {10, 11}`. -/
inductive DirectPanelCert1011 where
  | emptyTree (boxIters : Nat) (tree : FiniteInitTree4)
  | panel (boxIters geomRounds : Nat) (exp : DirectPanelExports1011)
      (rNeg40Opt rPos40Opt : Option Nat) (excludeByBinary : Bool) (tree : FiniteInitTree4)
deriving Repr, DecidableEq

/-- Single entry in a contiguous probability-panel cover of `[pStart, pEnd]`. -/
structure DirectPanelEntry1011 where
  pL : URat
  pU : URat
  cert : DirectPanelCert1011
deriving Repr, DecidableEq

/-- Band configuration shared across all panels of a band (`B0` or `BN`) at sample size `n`. -/
structure DirectBandConfig1011 where
  n : Nat
  K : URat
  rFb : URat
  cap : URat
  hcap : URat
  cRay : URat
  S : URat
  e : URat
  q : URat
  root : Box4
  negRays : List (SRat × Nat)
  posRays : List (SRat × Nat)
deriving Repr, DecidableEq

/-- Validates `cfg : DirectBandConfig1011` and its cellwise support-ray lists against `tbl`. -/
def checkDirectBandConfig1011 (tbl : List (Nat × SInt × SInt)) (cfg : DirectBandConfig1011) : Bool :=
  Nat.ble 5 cfg.n && cfg.K.valid && cfg.rFb.pos && URat.leVal ⟨1, 1⟩ cfg.rFb &&
  cfg.cap.pos && cfg.hcap.pos && cfg.root.valid &&
  checkNegPosRayLists1011 tbl cfg.cRay cfg.root.ru cfg.S cfg.e cfg.q cfg.negRays cfg.posRays

/-- Computes the `m ≤ √(max_{p ∈ [pL, pU]} p(1 - p))` panel mean upper bound `SInt`. -/
def panelMuCapSInt (pL pU : URat) : Option SInt :=
  let oneI := DInterval.ofNat 1
  let qtrI := DInterval.ofURat ⟨1, 4⟩
  let plI := DInterval.ofURat pL
  let puI := DInterval.ofURat pU
  let vLeft := DInterval.mul plI (DInterval.sub oneI plI)
  let vRight := DInterval.mul puI (DInterval.sub oneI puI)
  let vHiI : DInterval :=
    if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtrI
    else ⟨SInt.min qtrI.hi (SInt.max vLeft.lo vRight.lo),
          SInt.min qtrI.hi (SInt.max vLeft.hi vRight.hi)⟩
  match DInterval.sqrtChecked vHiI with
  | some sq => some sq.hi
  | none => none

/-- Evaluates `en : DirectPanelEntry1011` under `cfg`, returning `some none` if excluded or
`some (some surv)` if surviving to count verification. -/
def evalDirectPanelEntry1011 (tbl : List (Nat × SInt × SInt)) (cfg : DirectBandConfig1011)
    (en : DirectPanelEntry1011) : Option (Option DirectSurvivor1011) :=
  if !(en.pL.pos && en.pU.pos && URat.ltVal en.pL en.pU && URat.ltVal en.pU ⟨1, 1⟩) then none
  else
    match panelMuCapSInt en.pL en.pU with
    | none => none
    | some muPanelCap =>
      let hcHi := (DInterval.ofURat cfg.hcap).hi
      let KI := DInterval.ofURat cfg.K
      let RfbI := DInterval.ofURat cfg.rFb
      let pL_lo := (DInterval.ofURat en.pL).lo
      let pU_hi := (DInterval.ofURat en.pU).hi
      let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI cfg.n)).lo
      let capHi := (DInterval.ofURat cfg.cap).hi
      match en.cert with
      | .emptyTree boxIters tree =>
        if checkRichEmptyTree boxIters cfg.n hcHi KI RfbI cfg.negRays cfg.posRays
            pL_lo pU_hi muPanelCap c0Lo capHi cfg.root tree then
          some none
        else none
      | .panel boxIters geomRounds exp rNeg40Opt rPos40Opt excludeByBinary tree =>
        if !(exp.valid &&
             checkRichExportTree boxIters cfg.n hcHi KI RfbI cfg.negRays cfg.posRays
               pL_lo pU_hi muPanelCap c0Lo capHi exp cfg.root tree) then
          none
        else
          match runDirectGeom1011 geomRounds cfg.n tbl cfg.cRay cfg.S cfg.e cfg.q cfg.rFb
              en.pL en.pU exp rNeg40Opt rPos40Opt with
          | .fail => none
          | .excluded => some none
          | .survived surv =>
            if excludeByBinary then none else some (some surv)

/-- Checks that `surv : DirectSurvivor1011` implies `FiniteCountHyp sp P H` on `(p, ρ) ∈ sp`. -/
def checkDirectSurvivorMatchesSpec1011 (n : Nat) (rootBl rootBu : SRat) (surv : DirectSurvivor1011)
    (sp : FiniteCountSpec) : Bool :=
  let quadOk : Bool :=
    match sp.quads with
    | [] => true
    | _ =>
      !surv.boxQuads.isEmpty &&
      surv.boxQuads.all fun qOut =>
        sp.quads.any fun qS =>
          decide (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
              (sratToRat qOut.fPlus - sratToRat qS.fPlus)
              (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hPlusOut) ≤ 0 ∧
            maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
              (sratToRat qOut.fMinus - sratToRat qS.fMinus)
              (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat surv.hMinusOut) ≤ 0)
  let thetaOk : Bool :=
    match sp.thetaHiOpt with
    | none => true
    | some th => SInt.ble surv.thFinalS (DInterval.ofURat th).lo
  let betaOk : Bool :=
    match sp.betaOpt with
    | none => true
    | some (bl, bh) =>
      (decide (sratToRat bl ≤ sratToRat rootBl) || SInt.ble (DInterval.ofSRat bl).hi surv.bLoS) &&
      (decide (sratToRat rootBu ≤ sratToRat bh) || SInt.ble surv.bHiS (DInterval.ofSRat bh).lo)
  sp.valid && Nat.beq sp.n n && quadOk && thetaOk && betaOk &&
  sp.gapA.pos && sp.gapB.pos &&
  SInt.ble (DInterval.ofURat sp.gapA).hi surv.alS &&
  SInt.ble (DInterval.ofURat sp.gapB).hi surv.blS &&
  URat.leVal surv.rNegU sp.rNeg &&
  URat.leVal surv.rPosU sp.rPos &&
  SInt.ble surv.out0S (DInterval.ofURat sp.outer0).lo &&
  SInt.ble surv.out1S (DInterval.ofURat sp.outer1).lo &&
  URat.leVal surv.hMinusOut sp.hMinus &&
  URat.leVal surv.hPlusOut sp.hPlus &&
  URat.leVal surv.dBoxHi sp.dCap &&
  SInt.ble (DInterval.ofURat sp.bCharge).hi surv.bFloorS &&
  SInt.ble (DInterval.ofURat sp.gCharge).hi surv.gChLoS &&
  SInt.ble (DInterval.ofURat sp.hCharge).hi surv.hChLoS &&
  SInt.ble surv.d0HiS (DInterval.ofURat sp.d0).lo &&
  SInt.ble surv.lamPlHiS (DInterval.ofURat sp.lamMax).lo

/-- Checks that `en : DirectPanelEntry1011` is valid and completely discharged by exclusion or by
`verifiedSpecs` (including quartered sub-panels with shared closed endpoints). -/
def checkDirectPanelEntry1011Discharged (tbl : List (Nat × SInt × SInt))
    (cfg : DirectBandConfig1011) (verifiedSpecs : List FiniteCountSpec)
    (en : DirectPanelEntry1011) : Bool :=
  match evalDirectPanelEntry1011 tbl cfg en with
  | none => false
  | some none => true
  | some (some surv) =>
    let candSpecs := verifiedSpecs.filter fun sp =>
      !(URat.ltVal sp.pU en.pL || URat.ltVal en.pU sp.pL) &&
      checkDirectSurvivorMatchesSpec1011 cfg.n cfg.root.bl cfg.root.bu surv sp
    specsCoverRect1011Aux 6 (uratToRat en.pL) (uratToRat en.pU)
      (max (uratToRat cfg.root.rl) (uratToRat surv.rlOut))
      (min (uratToRat cfg.root.ru) (uratToRat surv.ruOut)) candSpecs

/-- Contiguous closed-interval cover check across `[curPu, pEnd]` for `DirectPanelEntry1011`. -/
def directEntriesCoverAux (curPu pEnd : URat) : List DirectPanelEntry1011 → Bool
  | [] => URat.leVal pEnd curPu
  | en :: rest =>
    URat.leVal en.pL curPu && URat.leVal curPu en.pL &&
    directEntriesCoverAux en.pU pEnd rest

/-- Complete verifier certifying that `entries` forms a contiguous closed cover of `[pStart, pEnd]`
under `cfg` and discharges every panel via exclusion or `verifiedSpecs`. -/
def checkDirectPanelCover1011Discharged (tbl : List (Nat × SInt × SInt))
    (cfg : DirectBandConfig1011) (pStart pEnd : URat)
    (entries : List DirectPanelEntry1011) (verifiedSpecs : List FiniteCountSpec) : Bool :=
  checkDirectBandConfig1011 tbl cfg &&
  pStart.pos && pEnd.pos && URat.leVal pStart pEnd &&
  match entries with
  | [] => false
  | first :: rest =>
    URat.leVal first.pL pStart &&
    directEntriesCoverAux first.pU pEnd rest &&
    entries.all (checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs)

end FiniteAcq
end BerryEsseen
