module

public import BerryEsseen.Certificates.FiniteAcqInitFast
import all BerryEsseen.Probability.Floor47CellEngine
import all BerryEsseen.Probability.Floor40CentralCoarse
import all BerryEsseen.Analysis.Floor40CentralTransfer
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Certificates.FiniteAcqDefs
import all BerryEsseen.Certificates.FiniteAcqInitCerts
import all BerryEsseen.Certificates.FiniteAcqResourceCerts

/-!
# `15 ≤ n ≤ 19` Acquisition & Count-Handoff Extensions (`FiniteAcq15To19Ext`)

Extends `FiniteAcq` (`FiniteAcqDefs`, `FiniteAcqInitCerts`, `FiniteAcqResourceCerts`) for the five
finite base-band induction steps `15 ≤ n ≤ 19` without modifying the `20 ≤ n ≤ 39` checker modules:

1. **Per-panel `Box4` signed-third-moment and threshold exports (`PanelExtraExport15To19`,
   `checkExtraExportTree15To19`, `checkInitExtraExports15To19`)**:
   certifies `thirdSignedMoment P ∈ [glLo, guHi]` and `|H| ≤ hHi` across each active leaf of
   `ch.finalStage.tree` via a root-free two-corner concave quadratic check on `[c0Lo, ccapS]`.
2. **Unrestricted positive support radius `0 < c.R` (`sqrtValidAtPos`)**:
   replaces the `2 ≤ c.R` guard of `sqrtValidAt` by `0 < c.R` so panels whose support contracts
   below `2` (down to `8 / 5` on `15 ≤ n ≤ 19`) remain certified.
3. **Unpenalized `P0` + `base` exit resource pricing & dual `.toCount` handoff modes
   (`PanelStep15To19`, `QuickExclude15To19`, `PanelOutcome15To19`, `checkSharpPanelCoverDischarged15To19`)**:
   uses `st.P0 + iPrice * dAct + base * totalCondVariance P ≤ supportGapDefect P` (from
   `supportGapDefect_ge_joint_and_simultaneous` + `cell_P0_le_defect_pos` without `- (3/2) * reserve`),
   supports symmetric `gBl` tightening of `bl` on `1 / 2 ≤ pl`, and handles both 4-corner paired
   quadratic handoffs (`.toCountPaired`) and constant scalar-defect handoffs (`.toCountScalar`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

open Floor47CellEngine Floor40CentralCoarse Floor40LeftResources

/-! ## 1. `Box4` Extra Panel Exports `(glLo, guHi, hHi)` & Root-Free `|H| ≤ hHi` Verifier -/

/-- Per-panel extra export from `Box4` certifying `thirdAbsoluteMoment P ∈ [rlLo, ruHi]`,
`signedSecondMoment P ∈ [blLo, buHi]`, `thirdSignedMoment P ∈ [glLo, guHi]`, and `|H| ≤ hHi`. -/
structure PanelExtraExport15To19 where
  rlLo : URat
  ruHi : URat
  blLo : SRat
  buHi : SRat
  glLo : SRat
  guHi : SRat
  hHi : URat
deriving DecidableEq, Repr

@[inline] def PanelExtraExport15To19.valid (ex : PanelExtraExport15To19) : Bool :=
  ex.rlLo.pos && ex.ruHi.pos && URat.leVal ex.rlLo ex.ruHi &&
  ex.blLo.valid && ex.buHi.valid && SRat.leVal ex.blLo ex.buHi &&
  ex.glLo.valid && ex.guHi.valid && ex.hHi.valid && SRat.leVal ex.glLo ex.guHi

def lookupPanelExtraExport15To19 (j : Nat) :
    List (Nat × PanelExtraExport15To19) → Option PanelExtraExport15To19
  | [] => none
  | (k, ex) :: rest => if Nat.beq k j then some ex else lookupPanelExtraExport15To19 j rest

/-- Evaluates the two-corner concave quadratic check certifying `|H| ≤ hLo.toReal` at `(c0Lo, ccapS)`:
at each endpoint `cS ∈ {c0Lo, ccapS}`, checks `0 < qbLo`, `linTot ≤ 2 * qbLo * hLo`, and
`kfHi + cAHi + linTot * hLo - qbLo * hLo^2 < 0`. -/
def checkTwoCornerHHiSInt (kfHi slopeHi AS c0Lo ccapS phloS rlS glTermS qExtraS
    klS kuS uloS uhiS hLo : SInt) : Bool :=
  let checkCorner (cS : SInt) : Bool :=
    let cI := ptFA cS
    let linTot := SInt.add (linCornerMaxSInt cI klS kuS phloS uloS uhiS) slopeHi
    let qLo := (DInterval.add (DInterval.mul cI (ptFA rlS)) (ptFA glTermS)).lo
    let qbLo := SInt.add qLo qExtraS
    let cAHi := (DInterval.mul cI (ptFA AS)).hi
    let twoQbHLo := (DInterval.mulNat 2 (DInterval.mul (ptFA qbLo) (ptFA hLo))).lo
    let valHi := SInt.sub
      (SInt.add (SInt.add kfHi cAHi) (DInterval.mul (ptFA linTot) (ptFA hLo)).hi)
      (DInterval.mul (ptFA qbLo) (DInterval.sq (ptFA hLo))).lo
    SInt.blt SInt.zero qbLo &&
    SInt.ble linTot twoQbHLo &&
    SInt.blt valHi SInt.zero
  SInt.ble SInt.zero hLo && checkCorner c0Lo && checkCorner ccapS

def checkLeafExtraExportsAux (cur rem : Nat) (box : Box4)
    (plS puS kfHi slopeHi : SInt) (pfOpt : Option (SInt × SInt))
    (AS c0Lo ccapS phloS rlS glTermS qExtraS klS kuS uloS uhiS : SInt)
    (extraExports : List (Nat × PanelExtraExport15To19)) : Bool :=
  let pLoS := (DInterval.ofURat ⟨cur, 100⟩).lo
  let pHiS := (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi
  let disjoint := SInt.blt puS pLoS || SInt.blt pHiS plS
  let okHere : Bool :=
    if disjoint then true
    else
      match lookupPanelExtraExport15To19 cur extraExports with
      | none => false
      | some ex =>
        let hLo := (DInterval.ofURat ex.hHi).lo
        URat.leVal ex.rlLo box.rl &&
        URat.leVal box.ru ex.ruHi &&
        SRat.leVal ex.blLo box.bl &&
        SRat.leVal box.bu ex.buHi &&
        SRat.leVal ex.glLo box.gl &&
        SRat.leVal box.gu ex.guHi &&
        (checkTwoCornerHHiSInt kfHi slopeHi AS c0Lo ccapS phloS rlS glTermS qExtraS
           klS kuS uloS uhiS hLo ||
         match pfOpt with
         | none => false
         | some (pfKf, pfSf) =>
           checkTwoCornerHHiSInt pfKf pfSf AS c0Lo ccapS phloS rlS glTermS qExtraS
             klS kuS uloS uhiS hLo)
  okHere &&
    match rem with
    | 0 => true
    | rem' + 1 =>
      checkLeafExtraExportsAux (Nat.add cur 1) rem' box
        plS puS kfHi slopeHi pfOpt AS c0Lo ccapS phloS rlS glTermS qExtraS
        klS kuS uloS uhiS extraExports

/-- Root `signedSecondMoment` box check allowing either `[-1, 1]` or a symmetric `[-bMax, bMax]`
certified by `ru^2 * (1 - bMax^2) < (1 + bMax^2)^2` (`0 < bMax < 1`). -/
def checkBetaRootBounds15To19 (ru : URat) (bl bu : SRat) : Bool :=
  (SRat.leVal bl ⟨true, 1, 1⟩ && SRat.leVal ⟨false, 1, 1⟩ bu) ||
  (bl.neg && !bu.neg &&
   Nat.beq bl.num bu.num && Nat.beq bl.den bu.den &&
   Nat.blt 0 bu.num && Nat.blt bu.num bu.den &&
   let bN2 := Nat.mul bu.num bu.num
   let bD2 := Nat.mul bu.den bu.den
   let rN2 := Nat.mul ru.num ru.num
   let rD2 := Nat.mul ru.den ru.den
   let sumBD := Nat.add bD2 bN2
   Nat.blt (Nat.mul (Nat.mul rN2 bD2) (Nat.sub bD2 bN2))
     (Nat.mul rD2 (Nat.mul sumBD sumBD)))

/-- Validates that `b : Box4` covers the moment simplex for every standardized law with
`thirdAbsoluteMoment P ∈ [b.rl, b.ru]`, supporting symmetric `|β| ≤ bMax` root bounds. -/
def checkMomentRootBox15To19 (b : Box4) : Bool :=
  b.valid && URat.leVal ⟨1, 1⟩ b.rl && b.ml.pos &&
  checkBetaRootBounds15To19 b.ru b.bl b.bu &&
  SRat.leVal b.gl ⟨true, b.ru.num, b.ru.den⟩ && SRat.leVal ⟨false, b.ru.num, b.ru.den⟩ b.gu &&
  Nat.ble (Nat.mul 2 (Nat.mul b.ml.num b.ru.num)) (Nat.mul b.ml.den b.ru.den) &&
  URat.leVal ⟨1, 2⟩ b.mu

/-- Outward `DInterval` enclosure of `centralGapP1 a b = b^3 / 3 + a * b^2 / 2 - a^3 / 6`. -/
def centralGapP1DI (aS bS : SInt) : DInterval :=
  let aI := ptFA aS
  let bI := ptFA bS
  let t1 := DInterval.divNat (DInterval.pow bI 3) 3
  let t2 := DInterval.divNat (DInterval.mul aI (DInterval.sq bI)) 2
  let t3 := DInterval.divNat (DInterval.pow aI 3) 6
  DInterval.sub (DInterval.add t1 t2) t3

/-- Tightens the unlicensed `(ko.uloS, ko.uhiS)` enclosure of `supportGapOmega P` using a licensed
central-gap enclosure `ep` together with outer `J₁` barriers and Hankel/Gram fourth-moment lower bounds. -/
def evalLicOmega15To19 (RmaxI : DInterval)
    (rlS bminS mlS muS asu0S asu1S bsl0S bsu0S bsl1S bsu1S McS : SInt)
    (ko : GenBoxKOmegaUnlic) (gapEpOpt : Option GenGapEndpoints) : SInt × SInt :=
  let oneI := DInterval.ofNat 1
  let wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
  let wmI := DInterval.add (ptFA sigma10DI.lo) oneI
  match gapEpOpt with
  | some ep =>
    if wpI.posGuard && wmI.posGuard && RmaxI.posGuard &&
       SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
       SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
      let p1LoS := SInt.min (centralGapP1DI ep.Al0S ep.Bl0S).lo
        (centralGapP1DI ep.AuS ep.Bl0S).lo
      let pclLoS := SInt.min (DInterval.mul (ptFA mlS) (ptFA p1LoS)).lo
        (DInterval.mul (ptFA muS) (ptFA p1LoS)).lo
      let aClipS := SInt.min (SInt.max ep.BuS ep.Al0S) ep.AuS
      let p1HiS := (centralGapP1DI aClipS ep.BuS).hi
      let pchHiS := SInt.max (DInterval.mul (ptFA mlS) (ptFA p1HiS)).hi
        (DInterval.mul (ptFA muS) (ptFA p1HiS)).hi
      let tpS := SInt.min
        (SInt.maxZero (DInterval.sub (ptFA bsu0S)
          (DInterval.mul (ptFA mlS) (DInterval.sq (ptFA ep.Bl0S)))).hi)
        (DInterval.divPos (ptFA ep.doutS) wpI).hi
      let tmS := SInt.min
        (SInt.maxZero (DInterval.sub (ptFA bsu1S)
          (DInterval.mul (ptFA mlS) (DInterval.sq (ptFA ep.Al0S)))).hi)
        (DInterval.divPos (ptFA ep.doutS) wmI).hi
      let j1OutLoMagS := (DInterval.divNat (DInterval.mul RmaxI (ptFA tmS)) 2).hi
      let j1OutHiS := (DInterval.divNat (DInterval.mul RmaxI (ptFA tpS)) 2).hi
      let c4lo0S := if SInt.ble SInt.zero bsl0S then
        (DInterval.divPos (DInterval.sq (ptFA bsl0S)) (ptFA asu0S)).lo else SInt.zero
      let c4lo1S := if SInt.ble SInt.zero bsl1S then
        (DInterval.divPos (DInterval.sq (ptFA bsl1S)) (ptFA asu1S)).lo else SInt.zero
      let denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
      let m4GramS := if denB.posGuard then
        (DInterval.add (DInterval.sq (ptFA rlS))
          (DInterval.divPos (DInterval.sq (ptFA ko.distS)) denB)).lo
      else (DInterval.sq (ptFA rlS)).lo
      let m4lS := SInt.max m4GramS (DInterval.add (ptFA c4lo0S) (ptFA c4lo1S)).lo
      let uloCandS := (DInterval.add
        (DInterval.sub (ptFA pclLoS) (ptFA j1OutLoMagS))
        (DInterval.divNat (DInterval.sub (ptFA m4lS) (DInterval.ofNat 3)) 6)).lo
      let uhiCandS := (DInterval.add
        (DInterval.add (ptFA pchHiS) (ptFA j1OutHiS))
        (DInterval.divNat (DInterval.sub (ptFA McS) (DInterval.ofNat 3)) 6)).hi
      (SInt.max ko.uloS uloCandS, SInt.min ko.uhiS uhiCandS)
    else (ko.uloS, ko.uhiS)
  | none => (ko.uloS, ko.uhiS)

def evalGapEpRes15To19 (plS puS mlS muS asl0S asu0S asl1S asu1S
    bsl0S bsl1S rlS guS : SInt) (RposI RnegI : DInterval)
    (dInOpt : Option SInt) : Option GenGapEpResult :=
  match dInOpt with
  | none => none
  | some dInS =>
    computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsl1S rlS guS RposI RnegI dInS

def evalGapEpOpt15To19 (r : Option GenGapEpResult) : Option GenGapEndpoints :=
  match r with
  | some (.ok ep) => some ep
  | _ => none

def evalHcHi15To19 (N : Nat) (McS evLo hcUniv : SInt)
    (gapEpOpt : Option GenGapEndpoints) (hcCapSOpt : Option SInt) : SInt :=
  capSIntOpt
    (match gapEpOpt with
     | some ep =>
       let dGapLo := SInt.add ep.Al0S ep.Bl0S
       if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
          SInt.blt SInt.zero evLo && SInt.blt SInt.zero dGapLo then
         let mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
         match highBestDI false N (ptFA McS) (ptFA evLo) (ptFA dGapLo)
             (ptFA mevHi) windowPoolURats with
         | some hcGap => SInt.min hcUniv hcGap
         | none => hcUniv
       else hcUniv
     | none => hcUniv)
    hcCapSOpt

def evalPfOpt15To19 (N : Nat) (RmaxI : DInterval) (McS etacS glS guS evLo : SInt)
    (gapEpOpt : Option GenGapEndpoints) (hcCapSOpt : Option SInt) : Option (SInt × SInt) :=
  match gapEpOpt with
  | some ep =>
    let dPairLo := SInt.add ep.Al0S ep.Bl0S
    if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
       SInt.blt SInt.zero evLo && SInt.blt SInt.zero dPairLo then
      pairedFourierDIWithHCap N RmaxI McS etacS glS guS evLo dPairLo hcCapSOpt
    else none
  | none => none

def evalLicPair15To19 (RnegI : DInterval)
    (rlS ruS blS buS glS guS mlS muS bsu0S bsu1S : SInt)
    (ko : GenBoxKOmegaUnlic) (aUnlicFrom : SInt → SInt)
    (gapEpOpt : Option GenGapEndpoints) (dInOpt : Option SInt) : SInt × SInt :=
  let oneI := DInterval.ofNat 1
  let wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
  match gapEpOpt, dInOpt with
  | some ep, some dInS =>
    let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
    if wpI.posGuard && wmI.posGuard &&
       SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
       SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
      let dlowerNew := SInt.max ko.dlowerBaseS ep.mqLoS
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
      let chNew := SInt.min ko.chargeUnlicS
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
        ko.lossValI).hi
      let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 blS) 2) (ptDI002 coeffCS)).lo
      let dForPrice := if SInt.ble SInt.zero priceCentralS then dlowerNew else dInS
      let AcEffS := (DInterval.sub (ptDI002 AcentralS)
        (DInterval.mul (ptDI002 priceCentralS) (ptDI002 dForPrice))).hi
      (dlowerNew, SInt.min (aUnlicFrom chNew) AcEffS)
    else
      (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS)
  | _, _ =>
    (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS)

def evalCcapRes15To19 (N : Nat) (capHi dlowerS rlS : SInt)
    (rawInOpt : Option DInterval) : Option (SInt × SInt) :=
  let oneI := DInterval.ofNat 1
  match rawInOpt with
  | none => some (SInt.zero, capHi)
  | some rawInI =>
    let oneSub := DInterval.sub oneI
      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
    if !oneSub.nonnegGuard then none
    else
      let phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
      let numE := DInterval.sub (DInterval.divNat rawInI N)
        (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
      if SInt.blt numE.hi SInt.zero then some (phloS, SInt.negate oneI.hi)
      else
        let ccapE := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
          (DInterval.divPos (ptFA numE.hi) (ptFA rlS))).hi
        some (phloS, SInt.min capHi ccapE)

def evalQExtraOpt15To19 (N : Nat) (rlS : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) : Option SInt :=
  let oneI := DInterval.ofNat 1
  match rawInOpt, dInOpt with
  | some rawInI, some dInS =>
    let oneSub := DInterval.sub oneI
      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
    let ceTerm := DInterval.sub
      (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA rlS))
      (DInterval.divNat (ptFA dInS) 15)
    if oneSub.posGuard && ceTerm.posGuard then
      some (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo
    else none
  | _, _ => some SInt.zero

structure Box4Core15To19 where
  info0 : FiniteBoxInfo
  rlS : SInt
  plS : SInt
  puS : SInt
  kfHi : SInt
  slopeHi : SInt
  pfOpt : Option (SInt × SInt)
  AS : SInt
  phloS : SInt
  ccapS : SInt
  qExtraS : SInt
  glTermS : SInt
  kLoS : SInt
  kHiS : SInt
  uloS : SInt
  uhiS : SInt

inductive Box4CoreRes15To19 where
  | fail : Box4CoreRes15To19
  | empty : Box4CoreRes15To19
  | ok : Box4Core15To19 → Box4CoreRes15To19

def evalBox4AfterGap15To19 (N : Nat) (RnegI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt) (info0 : FiniteBoxInfo)
    (rlS ruS plS puS McS etacS blS buS glS guS mlS muS bminS
     asu0S asu1S bsl0S bsu0S bsl1S bsu1S c4u0S c4u1S : SInt)
    (gapEpOpt : Option GenGapEndpoints) : Box4CoreRes15To19 :=
  let oneI := DInterval.ofNat 1
  let ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
    asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
  let (uloLicS, uhiLicS) := evalLicOmega15To19 RmaxI
    rlS bminS mlS muS asu0S asu1S bsl0S bsu0S bsl1S bsu1S McS ko gapEpOpt
  if SInt.blt uhiLicS uloLicS then .empty
  else
    match DInterval.sqrtChecked (DInterval.sub (ptFA McS) oneI),
          DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | some sqMcM1, some sqrtNI =>
      let gAbsHiS := SInt.min ruS
        (SInt.min (SInt.max (SInt.absVal glS) (SInt.absVal guS)) sqMcM1.hi)
      match sixthDI N RmaxI (ptFA McS) (ptFA gAbsHiS) (ptFA etacS) with
      | none => .fail
      | some (l0Hi, lhHi, l2Hi) =>
        let denUniv := DInterval.add (DInterval.mulNat 2 (ptFA McS)) (DInterval.ofNat 6)
        if !denUniv.posGuard then .fail
        else
          let aUnivI := DInterval.divPos (DInterval.ofURat ⟨1681, 625⟩) denUniv
          if !aUnivI.posGuard then .fail
          else
            let mUnivI := DInterval.divPos (DInterval.ofNat 2) aUnivI
            match highBestDI false N (ptFA McS) (ptFA aUnivI.lo)
                (DInterval.ofURat ⟨3, 5⟩) (ptFA mUnivI.hi) windowPoolURats with
            | none => .fail
            | some hcUniv =>
              let vPl := (DInterval.mul (ptFA plS) (DInterval.sub oneI (ptFA plS))).lo
              let vPu := (DInterval.mul (ptFA puS) (DInterval.sub oneI (ptFA puS))).lo
              let evLo := (DInterval.mulNat 2 (ptFA (SInt.min vPl vPu))).lo
              let hcHi := evalHcHi15To19 N McS evLo hcUniv gapEpOpt hcCapSOpt
              let kfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩)
                (DInterval.add (ptFA (SInt.add l0Hi hcHi))
                  (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
              let slopeHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩) (ptFA lhHi)).hi
              let pfOpt := evalPfOpt15To19 N RmaxI McS etacS glS guS evLo gapEpOpt hcCapSOpt
              let aUnlicFrom (chS : SInt) : SInt :=
                (DInterval.sub
                  (DInterval.sub
                    (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chS))
                      (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                    (DInterval.divNat (ptDI002 rlS) 2))
                  ko.lossValI).hi
              let (dlowerS, AS) := evalLicPair15To19 RnegI
                rlS ruS blS buS glS guS mlS muS bsu0S bsu1S ko aUnlicFrom gapEpOpt dInOpt
              match evalCcapRes15To19 N capHi dlowerS rlS rawInOpt with
              | none => .fail
              | some (phloS, ccapS) =>
                if SInt.blt ccapS c0Lo then .empty
                else
                  match evalQExtraOpt15To19 N rlS rawInOpt dInOpt with
                  | none => .fail
                  | some qExtraS =>
                    let glTermS := SInt.min
                      (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA glS)) 2).lo
                      (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA glS)) 2).lo
                    .ok {
                      info0 := info0, rlS := rlS, plS := plS, puS := puS,
                      kfHi := kfHi, slopeHi := slopeHi, pfOpt := pfOpt,
                      AS := AS, phloS := phloS, ccapS := ccapS,
                      qExtraS := qExtraS, glTermS := glTermS,
                      kLoS := ko.kLoS, kHiS := ko.kHiS, uloS := uloLicS, uhiS := uhiLicS
                    }
    | _, _ => .fail

def evalBox4Core15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt) (box : Box4) :
    Box4CoreRes15To19 :=
  match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
  | .empty => .empty
  | .fail => .fail
  | .ok info =>
    if !(Nat.ble 5 N && box.valid && RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
         SInt.blt SInt.zero c0Lo) then .fail
    else
      let oneI := DInterval.ofNat 1
      let rlS := info.rlS
      let ruS := info.ruS
      let plS := info.plS
      let puS := info.puS
      let McS := info.McS
      let etacS := info.etacS
      let blS := (DInterval.ofSRat box.bl).lo
      let buS := (DInterval.ofSRat box.bu).hi
      let glS := (DInterval.ofSRat box.gl).lo
      let guS := (DInterval.ofSRat box.gu).hi
      let ml0S := (DInterval.ofURat box.ml).lo
      let muS := (DInterval.ofURat box.mu).hi
      if !(SInt.ble oneI.lo rlS && SInt.blt SInt.zero ml0S &&
           SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) then .fail
      else
        let asl0S := (DInterval.divNat (DInterval.add oneI (ptFA blS)) 2).lo
        let asu0S := (DInterval.divNat (DInterval.add oneI (ptFA buS)) 2).hi
        let asl1S := (DInterval.divNat (DInterval.sub oneI (ptFA buS)) 2).lo
        let asu1S := (DInterval.divNat (DInterval.sub oneI (ptFA blS)) 2).hi
        let bsl0S := (DInterval.divNat (DInterval.add (ptFA rlS) (ptFA glS)) 2).lo
        let bsu0S := (DInterval.divNat (DInterval.add (ptFA ruS) (ptFA guS)) 2).hi
        let bsl1S := (DInterval.divNat (DInterval.sub (ptFA rlS) (ptFA guS)) 2).lo
        let bsu1S := (DInterval.divNat (DInterval.sub (ptFA ruS) (ptFA glS)) 2).hi
        let bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
        if SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero ||
           !(SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S) then .fail
        else
          let mlRho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptFA bminS)))
            (DInterval.mulNat 2 (ptFA ruS))).lo
          let mlA0 := if SInt.ble SInt.zero asl0S then
            (DInterval.divPos (DInterval.sq (ptFA asl0S)) (ptFA bsu0S)).lo else SInt.zero
          let mlA1 := if SInt.ble SInt.zero asl1S then
            (DInterval.divPos (DInterval.sq (ptFA asl1S)) (ptFA bsu1S)).lo else SInt.zero
          let mlS := SInt.max (SInt.max ml0S mlRho) (SInt.max mlA0 mlA1)
          let c4u0S := (DInterval.mul RposI (ptFA bsu0S)).hi
          let c4u1S := (DInterval.mul RnegI (ptFA bsu1S)).hi
          let gapEpRes := evalGapEpRes15To19 plS puS mlS muS asl0S asu0S asl1S asu1S
            bsl0S bsl1S rlS guS RposI RnegI dInOpt
          match gapEpRes with
          | some .empty => .empty
          | _ =>
            evalBox4AfterGap15To19 N RnegI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt info
              rlS ruS plS puS McS etacS blS buS glS guS mlS muS bminS
              asu0S asu1S bsl0S bsu0S bsl1S bsu1S c4u0S c4u1S (evalGapEpOpt15To19 gapEpRes)

def evalBoxOneCorner15To19 (N : Nat) (KI : DInterval) (c40974Hi phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS aS kfS sfS : SInt) (cI : DInterval) : Option (SInt × SInt) :=
  let linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
  let linTot := SInt.add linHi sfS
  let qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
  let qbLo := SInt.add qLo qExtraS
  if !(SInt.blt SInt.zero qLo && SInt.blt SInt.zero qbLo) then none
  else
    let cAHi := SInt.max
      (DInterval.mul (ptFA cI.lo) (ptFA aS)).hi
      (DInterval.mul (ptFA cI.hi) (ptFA aS)).hi
    let chLo := SInt.max KI.lo
      (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
    let chTermLo := (DInterval.mul (ptFA chLo) (ptFA rlS)).lo
    let valC := SInt.add (SInt.add kfS cAHi)
      (DInterval.divPos (DInterval.sq (ptFA linTot))
        (DInterval.mulNat 4 (ptFA qLo))).hi
    let budC := SInt.sub
      (SInt.add (SInt.add kfS cAHi)
        (DInterval.divPos (DInterval.sq (ptFA linTot))
          (DInterval.mulNat 4 (ptFA qbLo))).hi)
      chTermLo
    some (valC, budC)

def evalBoxAllCorners15To19 (N : Nat) (KI splitI : DInterval)
    (c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS aS kfS sfS : SInt) : Option (SInt × SInt) :=
  let oneC := evalBoxOneCorner15To19 N KI c40974Hi phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS aS kfS sfS
  match oneC (ptFA c0Lo), oneC (ptFA ccapS) with
  | some (v0, b0), some (v1, b1) =>
    if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
      match oneC splitI with
      | some (vs, bs) =>
        some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
      | none => none
    else
      some (SInt.max v0 v1, SInt.max b0 b1)
  | _, _ => none

/-- Evaluates a `Box4` cell at floor `N ≥ 5` with licensed `(ulo, uhi)` tightening (`evalLicOmega15To19`)
and `hcCapSOpt` for `15 ≤ n ≤ 19`. -/
def evalBox4DI15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt) (box : Box4) :
    FiniteBoxEvalResult :=
  if !KI.nonnegGuard then .fail
  else
    match evalBox4Core15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => .empty
    | .fail => .fail
    | .ok core =>
      let c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
      let splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
      let evalAll (kfS sfS : SInt) : Option (SInt × SInt) :=
        evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo core.ccapS core.phloS core.rlS
          core.glTermS core.qExtraS core.kLoS core.kHiS core.uloS core.uhiS
          core.AS kfS sfS
      match evalAll core.kfHi core.slopeHi with
      | none => .fail
      | some (pvBase, pbBase) =>
        let (peakVal, peakBud) :=
          match core.pfOpt with
          | none => (pvBase, pbBase)
          | some (pfKf, pfSf) =>
            match evalAll pfKf pfSf with
            | some (pvP, pbP) => (SInt.min pvBase pvP, SInt.min pbBase pbP)
            | none => (pvBase, pbBase)
        let licBoundLo := (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA core.rlS))).lo
        if SInt.blt peakBud SInt.zero && SInt.blt peakVal licBoundLo then .empty
        else
          let dCellHi := (DInterval.mul (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩) (ptFA peakBud)).hi
          .ok { core.info0 with rawHi := peakVal, dHi := dCellHi }

/-- Evaluates the extra `(glLo, guHi, hHi)` check on a `.leafOk` `Box4` cell using `evalBox4Core15To19`. -/
def evalBox4ExtraLeaf15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt)
    (extraExports : List (Nat × PanelExtraExport15To19)) (box : Box4) : Bool :=
  match evalBox4Core15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
  | .empty => true
  | .fail => false
  | .ok core =>
    checkLeafExtraExportsAux 0 99 box
      core.plS core.puS core.kfHi core.slopeHi core.pfOpt core.AS c0Lo core.ccapS
      core.phloS core.rlS core.glTermS core.qExtraS
      core.kLoS core.kHiS core.uloS core.uhiS extraExports

/-- Recursively verifies an intermediate `FiniteInitTree4` using `evalBox4DI15To19`. -/
def checkInitTree15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .ok info => SInt.ble info.rawHi rawTargetS && SInt.ble info.dHi dTargetS
    | _ => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS bL left &&
      checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS bR right

theorem checkInitTree15To19_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {box bL bR : Box4} {axis : Nat} {mid : SRat}
    {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS bL left = true)
    (hr : checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS bR right = true) :
    checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS box (.split axis mid left right) = true := by
  rw [checkInitTree15To19, hsp]; dsimp only; rw [Bool.and_eq_true]; exact ⟨hl, hr⟩

/-- Recursively verifies the final export `FiniteInitTree4` using `evalBox4DI15To19`. -/
def checkInitExportTree15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (panelExports : List (Nat × PanelBoxExport))
    (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .ok info =>
      SInt.ble info.rawHi rawTargetS &&
      SInt.ble info.dHi dTargetS &&
      checkLeafAgainstPanelExportsAux 0 99 info panelExports
    | _ => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports bL left &&
      checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports bR right

theorem checkInitExportTree15To19_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {panelExports : List (Nat × PanelBoxExport)}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports bL left = true)
    (hr : checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports bR right = true) :
    checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports box (.split axis mid left right) = true := by
  rw [checkInitExportTree15To19, hsp]; dsimp only; rw [Bool.and_eq_true]; exact ⟨hl, hr⟩

/-- Validates a single `FiniteInitStageSpec` using `checkInitTree15To19`. -/
def checkInitStage15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (hcCapSOpt : Option SInt) (root : Box4) (curRaw curD : Option URat)
    (st : FiniteInitStageSpec) : Option (Option URat × Option URat) :=
  if !(st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) then none
  else
    match stageOkRawIn st.rawIn curRaw N, stageOkDIn st.dIn curD with
    | some rawInOpt, some dInOpt =>
      if checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
          (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo root st.tree then
        some (stageNextRaw curRaw st.rawTarget, stageNextD curD st.dTarget)
      else none
    | _, _ => none

theorem checkInitStage15To19_of_tree {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4}
    {curRaw curD nextRaw nextD : Option URat}
    {st : FiniteInitStageSpec} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (htgt : (st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) = true)
    (hrawIn : stageOkRawIn st.rawIn curRaw N = some rawInOpt)
    (hdIn : stageOkDIn st.dIn curD = some dInOpt)
    (htree : checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo root st.tree = true)
    (hnextR : stageNextRaw curRaw st.rawTarget = nextRaw)
    (hnextD : stageNextD curD st.dTarget = nextD) :
    checkInitStage15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (nextRaw, nextD) := by
  unfold checkInitStage15To19
  simp only [htgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrawIn, hdIn, htree, hnextR, hnextD]

def checkInitStageList15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (hcCapSOpt : Option SInt) (root : Box4) (curRaw curD : Option URat) :
    List FiniteInitStageSpec → Option (Option URat × Option URat)
  | [] => some (curRaw, curD)
  | st :: rest =>
    match checkInitStage15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st with
    | none => none
    | some (nextRaw, nextD) =>
      checkInitStageList15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root nextRaw nextD rest

theorem checkInitStageList15To19_nil {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4} {curRaw curD : Option URat} :
    checkInitStageList15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD [] =
      some (curRaw, curD) :=
  rfl

theorem checkInitStageList15To19_cons {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4}
    {curRaw curD midRaw midD finRaw finD : Option URat}
    {st : FiniteInitStageSpec} {rest : List FiniteInitStageSpec}
    (hst : checkInitStage15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (midRaw, midD))
    (hrest : checkInitStageList15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root midRaw midD rest =
      some (finRaw, finD)) :
    checkInitStageList15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD (st :: rest) =
      some (finRaw, finD) := by
  simp only [checkInitStageList15To19, hst, hrest]

def initChainHeaderOk15To19 (ch : FiniteInitChainSpec) (hcCapOpt : Option URat) : Bool :=
  (match hcCapOpt with | none => true | some u => u.pos) &&
  Nat.ble 5 ch.N && ch.K.valid && ch.rNeg.pos && ch.rPos.pos && ch.cap.pos &&
  URat.leVal ⟨1, 1⟩ ch.rNeg && URat.leVal ⟨1, 1⟩ ch.rPos &&
  checkMomentRootBox15To19 ch.root &&
  ch.panelExports.all (fun (j, e) => Nat.blt j 100 && e.valid)

/-- Top-level verifier for a `15 ≤ n ≤ 19` `FiniteInitChainSpec` with `checkMomentRootBox15To19`
and `evalBox4DI15To19`. -/
def checkInitChain15To19 (ch : FiniteInitChainSpec) (hcCapOpt : Option URat) : Bool :=
  initChainHeaderOk15To19 ch hcCapOpt &&
  (let KI := DInterval.ofURat ch.K
   let RnegI := DInterval.ofURat ch.rNeg
   let RposI := DInterval.ofURat ch.rPos
   let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
   let RmaxI := DInterval.ofURat RmaxUR
   let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
   let capHi := (DInterval.ofURat ch.cap).hi
   let hcCapSOpt := hcCapSOptOf hcCapOpt
   match checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
   | none => false
   | some (curRaw, curD) =>
     let st := ch.finalStage
     if !(st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget ch.N) then false
     else
       match stageOkRawIn st.rawIn curRaw ch.N, stageOkDIn st.dIn curD with
       | some rawInOpt, some dInOpt =>
         checkInitExportTree15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
           (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo
           ch.panelExports ch.root st.tree
       | _, _ => false)

theorem checkInitChain15To19_of_parts {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt} {hcCapSOpt : Option SInt}
    {curRaw curD : Option URat} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (hhdr : initChainHeaderOk15To19 ch hcCapOpt = true)
    (hKI : KI = DInterval.ofURat ch.K)
    (hRn : RnegI = DInterval.ofURat ch.rNeg)
    (hRp : RposI = DInterval.ofURat ch.rPos)
    (hRm : RmaxI = DInterval.ofURat (if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos))
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo)
    (hcap : capHi = (DInterval.ofURat ch.cap).hi)
    (hhcS : hcCapSOpt = hcCapSOptOf hcCapOpt)
    (hlist : checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root
      none none ch.stages = some (curRaw, curD))
    (hftgt : (ch.finalStage.rawTarget.valid && ch.finalStage.dTarget.valid &&
      uratFiveLeTwoN ch.finalStage.rawTarget ch.N) = true)
    (hfraw : stageOkRawIn ch.finalStage.rawIn curRaw ch.N = some rawInOpt)
    (hfd : stageOkDIn ch.finalStage.dIn curD = some dInOpt)
    (hftree : checkInitExportTree15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      (DInterval.ofURat ch.finalStage.rawTarget).lo (DInterval.ofURat ch.finalStage.dTarget).lo
      ch.panelExports ch.root ch.finalStage.tree = true) :
    checkInitChain15To19 ch hcCapOpt = true := by
  subst hKI hRn hRp hRm hc0 hcap hhcS
  unfold checkInitChain15To19
  change (initChainHeaderOk15To19 ch hcCapOpt &&
    match checkInitStageList15To19 ch.N _ _ _ _ _ _ _ ch.root none none ch.stages with
    | none => false
    | some (cRaw, cD) =>
      if !(ch.finalStage.rawTarget.valid && ch.finalStage.dTarget.valid &&
           uratFiveLeTwoN ch.finalStage.rawTarget ch.N) then false
      else match stageOkRawIn ch.finalStage.rawIn cRaw ch.N,
                 stageOkDIn ch.finalStage.dIn cD with
        | some rOpt, some dOpt =>
          checkInitExportTree15To19 ch.N _ _ _ _ _ _ rOpt dOpt _
            (DInterval.ofURat ch.finalStage.rawTarget).lo
            (DInterval.ofURat ch.finalStage.dTarget).lo
            ch.panelExports ch.root ch.finalStage.tree
        | _, _ => false) = true
  simp only [hhdr, Bool.true_and, hlist, hftgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hfraw, hfd, hftree]

/-- Recursively verifies `extraExports` across `ch.finalStage.tree` (to be paired with
`checkInitChain15To19 ch hcCapOpt = true`, which already discharges `.leafEmpty`). -/
def checkExtraExportTree15To19 (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt hcCapSOpt : Option SInt)
    (extraExports : List (Nat × PanelExtraExport15To19))
    (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty => true
  | .leafOk =>
    evalBox4ExtraLeaf15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt extraExports box
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        extraExports bL left &&
      checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        extraExports bR right

theorem checkExtraExportTree15To19_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {extraExports : List (Nat × PanelExtraExport15To19)}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      extraExports bL left = true)
    (hr : checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      extraExports bR right = true) :
    checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      extraExports box (.split axis mid left right) = true := by
  rw [checkExtraExportTree15To19, hsp]
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨hl, hr⟩

/-- Top-level verifier for `extraExports` on `ch : FiniteInitChainSpec`. -/
def checkInitExtraExports15To19 (ch : FiniteInitChainSpec) (hcCapOpt : Option URat)
    (extraExports : List (Nat × PanelExtraExport15To19)) : Bool :=
  extraExports.all (fun (j, ex) => Nat.blt j 100 && ex.valid) &&
  (let KI := DInterval.ofURat ch.K
   let RnegI := DInterval.ofURat ch.rNeg
   let RposI := DInterval.ofURat ch.rPos
   let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
   let RmaxI := DInterval.ofURat RmaxUR
   let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
   let capHi := (DInterval.ofURat ch.cap).hi
   let hcCapSOpt := hcCapSOptOf hcCapOpt
   match checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
   | none => false
   | some (curRaw, curD) =>
     let st := ch.finalStage
     match stageOkRawIn st.rawIn curRaw ch.N, stageOkDIn st.dIn curD with
     | some rawInOpt, some dInOpt =>
       checkExtraExportTree15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
         extraExports ch.root st.tree
     | _, _ => false)

theorem checkInitExtraExports15To19_of_parts {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    {extraExports : List (Nat × PanelExtraExport15To19)}
    {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt} {hcCapSOpt : Option SInt}
    {curRaw curD : Option URat} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (hexV : extraExports.all (fun (j, ex) => Nat.blt j 100 && ex.valid) = true)
    (hKI : KI = DInterval.ofURat ch.K)
    (hRn : RnegI = DInterval.ofURat ch.rNeg)
    (hRp : RposI = DInterval.ofURat ch.rPos)
    (hRm : RmaxI = DInterval.ofURat (if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos))
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo)
    (hcap : capHi = (DInterval.ofURat ch.cap).hi)
    (hhcS : hcCapSOpt = hcCapSOptOf hcCapOpt)
    (hlist : checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root
      none none ch.stages = some (curRaw, curD))
    (hfraw : stageOkRawIn ch.finalStage.rawIn curRaw ch.N = some rawInOpt)
    (hfd : stageOkDIn ch.finalStage.dIn curD = some dInOpt)
    (hftree : checkExtraExportTree15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      extraExports ch.root ch.finalStage.tree = true) :
    checkInitExtraExports15To19 ch hcCapOpt extraExports = true := by
  subst hKI hRn hRp hRm hc0 hcap hhcS
  unfold checkInitExtraExports15To19
  change (extraExports.all (fun (j, ex) => Nat.blt j 100 && ex.valid) &&
    match checkInitStageList15To19 ch.N _ _ _ _ _ _ _ ch.root none none ch.stages with
    | none => false
    | some (cRaw, cD) =>
      match stageOkRawIn ch.finalStage.rawIn cRaw ch.N, stageOkDIn ch.finalStage.dIn cD with
      | some rOpt, some dOpt =>
        checkExtraExportTree15To19 ch.N _ _ _ _ _ _ rOpt dOpt _
          extraExports ch.root ch.finalStage.tree
      | _, _ => false) = true
  simp only [hexV, Bool.true_and, hlist, hfraw, hfd, hftree]

private theorem checkTwoCornerHHiSInt_sound
    {P : ProbabilityMeasure ℝ} {n : ℕ} {H : ℝ}
    {kfHi slopeHi AS c0Lo ccapS phloS rlS glTermS qExtraS klS kuS uloS uhiS hLo : SInt}
    (hc0_nn : 0 ≤ c0Lo.toReal)
    (hc_mem : optimalConstant n ∈ Icc c0Lo.toReal ccapS.toReal)
    (hphlo_nn : 0 ≤ phloS.toReal)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc klS.toReal kuS.toReal)
    (hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal)
    (_hsF_nn : 0 ≤ slopeHi.toReal)
    (hF_rem : |fourierRemainderE P n H| ≤ kfHi.toReal + slopeHi.toReal * |H|)
    (hA_const : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ AS.toReal)
    (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hgl_term : glTermS.toReal ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hrem_nonneg : 0 ≤ conservationRemainder P n H (optimalConstant n) - qExtraS.toReal * H ^ 2)
    (hchk : checkTwoCornerHHiSInt kfHi slopeHi AS c0Lo ccapS phloS rlS glTermS qExtraS
      klS kuS uloS uhiS hLo = true) :
    |H| ≤ hLo.toReal := by
  unfold checkTwoCornerHHiSInt at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hhLo_nn_b, ⟨hqb0_b, hlin0_b⟩, hval0_b⟩, ⟨hqb1_b, hlin1_b⟩, hval1_b⟩ := hchk
  have _hh0_nn : 0 ≤ hLo.toReal := by
    have h := (SInt.ble_iff_toReal_le _ _).mp hhLo_nn_b; rwa [SInt.toReal_zero] at h
  set c := optimalConstant n
  set cL := c0Lo.toReal
  set cR := ccapS.toReal
  have hex_θ : ∃ θ : ℝ, 0 ≤ θ ∧ 0 ≤ 1 - θ ∧ c = (1 - θ) * cL + θ * cR := by
    by_cases h_eq : cL = cR
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      have : c = cL := le_antisymm (hc_mem.2.trans_eq h_eq.symm) hc_mem.1
      linarith
    · have hlt : cL < cR := lt_of_le_of_ne (hc_mem.1.trans hc_mem.2) h_eq
      refine ⟨(c - cL) / (cR - cL),
        div_nonneg (sub_nonneg.mpr hc_mem.1) (sub_pos.mpr hlt).le, ?_, ?_⟩
      · have : (c - cL) / (cR - cL) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hc_mem.2 cL)
        linarith
      · field_simp [(sub_pos.mpr hlt).ne']; ring
  obtain ⟨θ, hθ0, h1mθ0, hc_θ⟩ := hex_θ
  have hc_nn : 0 ≤ c := hc0_nn.trans hc_mem.1
  have hcR_nn : 0 ≤ cR := hc_nn.trans hc_mem.2
  set lin0S := SInt.add (linCornerMaxSInt (ptFA c0Lo) klS kuS phloS uloS uhiS) slopeHi
  set lin1S := SInt.add (linCornerMaxSInt (ptFA ccapS) klS kuS phloS uloS uhiS) slopeHi
  set qLo0S := (DInterval.add (DInterval.mul (ptFA c0Lo) (ptFA rlS)) (ptFA glTermS)).lo
  set qLo1S := (DInterval.add (DInterval.mul (ptFA ccapS) (ptFA rlS)) (ptFA glTermS)).lo
  set qb0S := SInt.add qLo0S qExtraS
  set qb1S := SInt.add qLo1S qExtraS
  set cA0S := (DInterval.mul (ptFA c0Lo) (ptFA AS)).hi
  set cA1S := (DInterval.mul (ptFA ccapS) (ptFA AS)).hi
  have hqb0_pos : 0 < qb0S.toReal := by
    have h := (SInt.blt_iff_toReal_lt _ _).mp hqb0_b; rwa [SInt.toReal_zero] at h
  have hqb1_pos : 0 < qb1S.toReal := by
    have h := (SInt.blt_iff_toReal_lt _ _).mp hqb1_b; rwa [SInt.toReal_zero] at h
  have hqb0_le : qb0S.toReal ≤ cL * rlS.toReal + glTermS.toReal + qExtraS.toReal := by
    dsimp [qb0S, qLo0S]; rw [SInt.toReal_add]
    have hm := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem c0Lo) (ptFA_mem rlS)) (ptFA_mem glTermS)).1
    linarith only [hm]
  have hqb1_le : qb1S.toReal ≤ cR * rlS.toReal + glTermS.toReal + qExtraS.toReal := by
    dsimp [qb1S, qLo1S]; rw [SInt.toReal_add]
    have hm := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem ccapS) (ptFA_mem rlS)) (ptFA_mem glTermS)).1
    linarith only [hm]
  have hcA0_ge : cL * AS.toReal ≤ cA0S.toReal :=
    (DInterval.mem_mul (ptFA_mem c0Lo) (ptFA_mem AS)).2
  have hcA1_ge : cR * AS.toReal ≤ cA1S.toReal :=
    (DInterval.mem_mul (ptFA_mem ccapS) (ptFA_mem AS)).2
  have hlin0_slope : lin0S.toReal ≤ 2 * qb0S.toReal * hLo.toReal := by
    have h1 := (SInt.ble_iff_toReal_le _ _).mp hlin0_b
    have h2 := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem qb0S) (ptFA_mem hLo))).1
    push_cast at h2; linarith only [h1, h2]
  have hlin1_slope : lin1S.toReal ≤ 2 * qb1S.toReal * hLo.toReal := by
    have h1 := (SInt.ble_iff_toReal_le _ _).mp hlin1_b
    have h2 := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem qb1S) (ptFA_mem hLo))).1
    push_cast at h2; linarith only [h1, h2]
  have hval0_neg : kfHi.toReal + cA0S.toReal + lin0S.toReal * hLo.toReal -
      qb0S.toReal * hLo.toReal ^ 2 < 0 := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hval0_b
    rw [SInt.toReal_zero, SInt.toReal_sub, SInt.toReal_add, SInt.toReal_add] at hlt
    have hm1 := (DInterval.mem_mul (ptFA_mem lin0S) (ptFA_mem hLo)).2
    have hm2 := (DInterval.mem_mul (ptFA_mem qb0S) (DInterval.mem_sq (ptFA_mem hLo))).1
    linarith only [hlt, hm1, hm2]
  have hval1_neg : kfHi.toReal + cA1S.toReal + lin1S.toReal * hLo.toReal -
      qb1S.toReal * hLo.toReal ^ 2 < 0 := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hval1_b
    rw [SInt.toReal_zero, SInt.toReal_sub, SInt.toReal_add, SInt.toReal_add] at hlt
    have hm1 := (DInterval.mem_mul (ptFA_mem lin1S) (ptFA_mem hLo)).2
    have hm2 := (DInterval.mem_mul (ptFA_mem qb1S) (DInterval.mem_sq (ptFA_mem hLo))).1
    linarith only [hlt, hm1, hm2]
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  set lin_θ : ℝ := (1 - θ) * lin0S.toReal + θ * lin1S.toReal
  set qb_θ : ℝ := (1 - θ) * qb0S.toReal + θ * qb1S.toReal
  set cA_θ : ℝ := (1 - θ) * cA0S.toReal + θ * cA1S.toReal
  have hlin_c : |c * k1Moment P + φ * supportGapOmega P| + slopeHi.toReal ≤ lin_θ := by
    have hc_corners : ∀ kk ∈ ({klS.toReal, kuS.toReal} : Set ℝ),
        ∀ ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({uloS.toReal, uhiS.toReal} : Set ℝ), |c * kk + ph * uv| ≤ lin_θ - slopeHi.toReal := by
      intro kk hkk ph hph uv huv
      have hb0 := linCornerMaxSInt_sound hc0_nn (ptFA_mem c0Lo) hphlo_nn kk hkk ph hph uv huv
      have hb1 := linCornerMaxSInt_sound hcR_nn (ptFA_mem ccapS) hphlo_nn kk hkk ph hph uv huv
      have hid : c * kk + ph * uv = (1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv) := by
        rw [hc_θ]; ring
      calc |c * kk + ph * uv|
          = |(1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv)| := by rw [hid]
        _ ≤ |(1 - θ) * (cL * kk + ph * uv)| + |θ * (cR * kk + ph * uv)| := abs_add_le _ _
        _ = (1 - θ) * |cL * kk + ph * uv| + θ * |cR * kk + ph * uv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mθ0, abs_of_nonneg hθ0]
        _ ≤ lin_θ - slopeHi.toReal := by
            dsimp [lin_θ, lin0S, lin1S]
            rw [SInt.toReal_add, SInt.toReal_add]
            nlinarith only [hb0, hb1, hθ0, h1mθ0]
    have habs := abs_linear_term_le_eight_corners hc_nn hphlo_nn hk1_mem hφ_mem hu_mem hc_corners
    linarith only [habs]
  have hqb_θ_pos : 0 < qb_θ := by
    dsimp [qb_θ]
    by_cases hθz : θ = 0
    · subst hθz; linarith only [hqb0_pos]
    · have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      positivity
  have hqb_θ_le : qb_θ ≤ c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 + qExtraS.toReal := by
    have h1 : qb_θ ≤ c * rlS.toReal + glTermS.toReal + qExtraS.toReal := by
      have hid : (1 - θ) * (cL * rlS.toReal + glTermS.toReal + qExtraS.toReal) +
          θ * (cR * rlS.toReal + glTermS.toReal + qExtraS.toReal) =
          c * rlS.toReal + glTermS.toReal + qExtraS.toReal := by rw [hc_θ]; ring
      dsimp [qb_θ]
      nlinarith only [hqb0_le, hqb1_le, hθ0, h1mθ0, hid]
    have hcρ : c * rlS.toReal ≤ c * thirdAbsoluteMoment P := mul_le_mul_of_nonneg_left hρ_lo hc_nn
    linarith only [h1, hcρ, hgl_term]
  have hcA_θ_ge : c * (3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤ cA_θ := by
    have h1 : c * (3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤ c * AS.toReal :=
      mul_le_mul_of_nonneg_left hA_const hc_nn
    have hid : c * AS.toReal = (1 - θ) * (cL * AS.toReal) + θ * (cR * AS.toReal) := by rw [hc_θ]; ring
    dsimp [cA_θ]
    nlinarith only [h1, hid, hcA0_ge, hcA1_ge, hθ0, h1mθ0]
  have hrem_quad : conservationRemainder P n H c - qExtraS.toReal * H ^ 2 ≤
      kfHi.toReal + cA_θ + lin_θ * |H| - qb_θ * |H| ^ 2 := by
    unfold conservationRemainder
    have hH_lin : H * (c * k1Moment P + φ * supportGapOmega P) ≤
        |H| * |c * k1Moment P + φ * supportGapOmega P| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hH2 : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
    have hcurv : (qb_θ - qExtraS.toReal) * H ^ 2 ≤
        H ^ 2 * (c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) := by
      nlinarith only [hqb_θ_le, sq_nonneg H]
    have hfE : fourierRemainderE P n H ≤ kfHi.toReal + slopeHi.toReal * |H| := (le_abs_self _).trans hF_rem
    have hlin_H : (|c * k1Moment P + φ * supportGapOmega P| + slopeHi.toReal) * |H| ≤ lin_θ * |H| :=
      mul_le_mul_of_nonneg_right hlin_c (abs_nonneg H)
    rw [← hH2]
    linarith only [hH_lin, hcurv, hcA_θ_ge, hfE, hlin_H,
      show |H| * |c * k1Moment P + φ * supportGapOmega P| + slopeHi.toReal * |H| =
        (|c * k1Moment P + φ * supportGapOmega P| + slopeHi.toReal) * |H| by ring]
  have hval_θ_neg : kfHi.toReal + cA_θ + lin_θ * hLo.toReal - qb_θ * hLo.toReal ^ 2 < 0 := by
    have hid : kfHi.toReal + cA_θ + lin_θ * hLo.toReal - qb_θ * hLo.toReal ^ 2 =
        (1 - θ) * (kfHi.toReal + cA0S.toReal + lin0S.toReal * hLo.toReal - qb0S.toReal * hLo.toReal ^ 2) +
        θ * (kfHi.toReal + cA1S.toReal + lin1S.toReal * hLo.toReal - qb1S.toReal * hLo.toReal ^ 2) := by
      dsimp [cA_θ, lin_θ, qb_θ]; ring
    rw [hid]
    by_cases hθz : θ = 0
    · subst hθz; linarith only [hval0_neg]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      have ht1 : (1 - θ) * (kfHi.toReal + cA0S.toReal + lin0S.toReal * hLo.toReal - qb0S.toReal * hLo.toReal ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1mθ0 hval0_neg.le
      have ht2 : θ * (kfHi.toReal + cA1S.toReal + lin1S.toReal * hLo.toReal - qb1S.toReal * hLo.toReal ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hθ_pos hval1_neg
      linarith only [ht1, ht2]
  have hlin_θ_slope : lin_θ ≤ 2 * qb_θ * hLo.toReal := by
    dsimp [lin_θ, qb_θ]; nlinarith only [hlin0_slope, hlin1_slope, hθ0, h1mθ0]
  by_contra hgt
  have hH_gt : hLo.toReal < |H| := not_le.mp hgt
  have hdec : (kfHi.toReal + cA_θ + lin_θ * hLo.toReal - qb_θ * hLo.toReal ^ 2) -
      (kfHi.toReal + cA_θ + lin_θ * |H| - qb_θ * |H| ^ 2) =
      (|H| - hLo.toReal) * (qb_θ * (|H| + hLo.toReal) - lin_θ) := by ring
  have hfac_nn : 0 ≤ qb_θ * (|H| + hLo.toReal) - lin_θ := by
    nlinarith only [hqb_θ_pos, hH_gt, hlin_θ_slope]
  have hprod_nn := mul_nonneg (sub_nonneg.mpr hH_gt.le) hfac_nn
  linarith only [hrem_nonneg, hrem_quad, hval_θ_neg, hdec, hprod_nn]

private theorem lookupPanelExtraExport15To19_valid {j : Nat}
    {extraExports : List (Nat × PanelExtraExport15To19)} {ex : PanelExtraExport15To19}
    (hall : extraExports.all (fun (k, e) => Nat.blt k 100 && e.valid) = true)
    (hlk : lookupPanelExtraExport15To19 j extraExports = some ex) :
    ex.valid = true := by
  induction extraExports with
  | nil => cases hlk
  | cons hd rest ih =>
    rcases hd with ⟨k, e⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold lookupPanelExtraExport15To19 at hlk
    by_cases hbeq : Nat.beq k j = true
    · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact hall.1.2
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact ih hall.2 hlk

private theorem checkLeafExtraExportsAux_sound :
    ∀ (rem cur : Nat) {box : Box4}
      {plS puS kfHi slopeHi : SInt} {pfOpt : Option (SInt × SInt)}
      {AS c0Lo ccapS phloS rlS glTermS qExtraS klS kuS uloS uhiS : SInt}
      {extraExports : List (Nat × PanelExtraExport15To19)} {j : Nat} {p : ℝ},
      cur ≤ j → j ≤ cur + rem →
      p ∈ Icc plS.toReal puS.toReal →
      p ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      box.valid = true →
      extraExports.all (fun (k, e) => Nat.blt k 100 && e.valid) = true →
      checkLeafExtraExportsAux cur rem box plS puS kfHi slopeHi pfOpt AS c0Lo ccapS
        phloS rlS glTermS qExtraS klS kuS uloS uhiS extraExports = true →
      ∃ ex : PanelExtraExport15To19,
        lookupPanelExtraExport15To19 j extraExports = some ex ∧
        ex.valid = true ∧
        ex.rlLo.toReal ≤ box.rl.toReal ∧
        box.ru.toReal ≤ ex.ruHi.toReal ∧
        ex.blLo.toReal ≤ box.bl.toReal ∧
        box.bu.toReal ≤ ex.buHi.toReal ∧
        ex.glLo.toReal ≤ box.gl.toReal ∧
        box.gu.toReal ≤ ex.guHi.toReal ∧
        (checkTwoCornerHHiSInt kfHi slopeHi AS c0Lo ccapS phloS rlS glTermS qExtraS
           klS kuS uloS uhiS (DInterval.ofURat ex.hHi).lo ||
         match pfOpt with
         | none => false
         | some (pfKf, pfSf) =>
           checkTwoCornerHHiSInt pfKf pfSf AS c0Lo ccapS phloS rlS glTermS qExtraS
             klS kuS uloS uhiS (DInterval.ofURat ex.hHi).lo) = true
  | 0, cur, box, plS, puS, kfHi, slopeHi, pfOpt, AS, c0Lo, ccapS, phloS, rlS, glTermS, qExtraS,
      klS, kuS, uloS, uhiS, extraExports, j, p, hlo, hhi, hp_i, hp_j, hbv, hall, hchk => by
      have hj_eq : j = cur := by omega
      subst hj_eq
      unfold checkLeafExtraExportsAux at hchk
      rw [Bool.and_eq_true] at hchk
      have hhere := hchk.1
      set pLoS := (DInterval.ofURat ⟨j, 100⟩).lo
      set pHiS := (DInterval.ofURat ⟨Nat.add j 1, 100⟩).hi
      have hpLo_le : pLoS.toReal ≤ (j : ℝ) / 100 := by
        simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨j, 100⟩) rfl).1
      have hpHi_ge : ((j + 1 : ℕ) : ℝ) / 100 ≤ pHiS.toReal := by
        simpa [URat.toReal, Nat.add_eq] using (DInterval.mem_ofURat (q := ⟨Nat.add j 1, 100⟩) rfl).2
      have hnot_disj : (SInt.blt puS pLoS || SInt.blt pHiS plS) = false := by
        rw [Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr fun h1 =>
            by linarith only [(SInt.blt_iff_toReal_lt _ _).mp h1, hp_i.2, hp_j.1, hpLo_le],
          Bool.eq_false_iff.mpr fun h2 =>
            by linarith only [(SInt.blt_iff_toReal_lt _ _).mp h2, hp_i.1, hp_j.2, hpHi_ge]⟩
      rw [hnot_disj] at hhere
      simp only [Bool.false_eq_true, ↓reduceIte] at hhere
      cases hlk : lookupPanelExtraExport15To19 j extraExports with
      | none => rw [hlk] at hhere; cases hhere
      | some ex =>
        rw [hlk] at hhere
        dsimp only at hhere
        simp only [Bool.and_eq_true] at hhere
        rcases hhere with ⟨⟨⟨⟨⟨⟨hrl_c, hru_c⟩, hbl_c⟩, hbu_c⟩, hgl_c⟩, hgu_c⟩, hh_c⟩
        have hexV := lookupPanelExtraExport15To19_valid hall hlk
        have hexVu := hexV
        simp only [PanelExtraExport15To19.valid, Bool.and_eq_true] at hexVu
        rcases hexVu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hex_rl, hex_ru⟩, _⟩, hex_bl⟩, hex_bu⟩, _⟩, hex_gl⟩, hex_gu⟩, _⟩, _⟩
        have hbvu := hbv; unfold Box4.valid at hbvu; simp only [Bool.and_eq_true] at hbvu
        rcases hbvu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_rl, hb_ru⟩, hb_bl⟩, hb_bu⟩, hb_gl⟩, hb_gu⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        exact ⟨ex, rfl, hexV,
          URat.toReal_le_of_leVal (URat.valid_of_pos hex_rl) hb_rl hrl_c,
          URat.toReal_le_of_leVal hb_ru (URat.valid_of_pos hex_ru) hru_c,
          SRat.toReal_le_of_leVal hex_bl hb_bl hbl_c,
          SRat.toReal_le_of_leVal hb_bu hex_bu hbu_c,
          SRat.toReal_le_of_leVal hex_gl hb_gl hgl_c,
          SRat.toReal_le_of_leVal hb_gu hex_gu hgu_c,
          hh_c⟩
  | rem' + 1, cur, box, plS, puS, kfHi, slopeHi, pfOpt, AS, c0Lo, ccapS, phloS, rlS, glTermS, qExtraS,
      klS, kuS, uloS, uhiS, extraExports, j, p, hlo, hhi, hp_i, hp_j, hbv, hall, hchk => by
      unfold checkLeafExtraExportsAux at hchk
      rw [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · set pLoS := (DInterval.ofURat ⟨cur, 100⟩).lo
        set pHiS := (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi
        have hpLo_le : pLoS.toReal ≤ (cur : ℝ) / 100 := by
          simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨cur, 100⟩) rfl).1
        have hpHi_ge : ((cur + 1 : ℕ) : ℝ) / 100 ≤ pHiS.toReal := by
          simpa [URat.toReal, Nat.add_eq] using (DInterval.mem_ofURat (q := ⟨Nat.add cur 1, 100⟩) rfl).2
        have hnot_disj : (SInt.blt puS pLoS || SInt.blt pHiS plS) = false := by
          rw [Bool.or_eq_false_iff]
          exact ⟨Bool.eq_false_iff.mpr fun h1 =>
              by linarith only [(SInt.blt_iff_toReal_lt _ _).mp h1, hp_i.2, hp_j.1, hpLo_le],
            Bool.eq_false_iff.mpr fun h2 =>
              by linarith only [(SInt.blt_iff_toReal_lt _ _).mp h2, hp_i.1, hp_j.2, hpHi_ge]⟩
        have hhere := hchk.1
        rw [hnot_disj] at hhere
        simp only [Bool.false_eq_true, ↓reduceIte] at hhere
        cases hlk : lookupPanelExtraExport15To19 cur extraExports with
        | none => rw [hlk] at hhere; cases hhere
        | some ex =>
          rw [hlk] at hhere
          dsimp only at hhere
          simp only [Bool.and_eq_true] at hhere
          rcases hhere with ⟨⟨⟨⟨⟨⟨hrl_c, hru_c⟩, hbl_c⟩, hbu_c⟩, hgl_c⟩, hgu_c⟩, hh_c⟩
          have hexV := lookupPanelExtraExport15To19_valid hall hlk
          have hexVu := hexV
          simp only [PanelExtraExport15To19.valid, Bool.and_eq_true] at hexVu
          rcases hexVu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hex_rl, hex_ru⟩, _⟩, hex_bl⟩, hex_bu⟩, _⟩, hex_gl⟩, hex_gu⟩, _⟩, _⟩
          have hbvu := hbv; unfold Box4.valid at hbvu; simp only [Bool.and_eq_true] at hbvu
          rcases hbvu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_rl, hb_ru⟩, hb_bl⟩, hb_bu⟩, hb_gl⟩, hb_gu⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          exact ⟨ex, rfl, hexV,
            URat.toReal_le_of_leVal (URat.valid_of_pos hex_rl) hb_rl hrl_c,
            URat.toReal_le_of_leVal hb_ru (URat.valid_of_pos hex_ru) hru_c,
            SRat.toReal_le_of_leVal hex_bl hb_bl hbl_c,
            SRat.toReal_le_of_leVal hb_bu hex_bu hbu_c,
            SRat.toReal_le_of_leVal hex_gl hb_gl hgl_c,
            SRat.toReal_le_of_leVal hb_gu hex_gu hgu_c,
            hh_c⟩
      · exact checkLeafExtraExportsAux_sound rem' (Nat.add cur 1)
          (by simp [Nat.add_eq]; omega) (by simp [Nat.add_eq]; omega)
          hp_i hp_j hbv hall hchk.2

private theorem checkBetaRootBounds15To19_sound {ru : URat} {bl bu : SRat}
    (hru_v : ru.valid = true) (hbl_v : bl.valid = true) (hbu_v : bu.valid = true)
    (hb : checkBetaRootBounds15To19 ru bl bu = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ_hi : thirdAbsoluteMoment P ≤ ru.toReal) :
    signedSecondMoment P ∈ Icc bl.toReal bu.toReal := by
  unfold checkBetaRootBounds15To19 at hb
  rw [Bool.or_eq_true] at hb
  rcases hb with hfull | hsym
  · rw [Bool.and_eq_true] at hfull
    have hβ_abs := hP.abs_signedSecondMoment_lt_one.le
    obtain ⟨hβ1, hβ2⟩ := abs_le.mp hβ_abs
    have hl := SRat.toReal_le_of_leVal hbl_v (by decide) hfull.1
    have hu := SRat.toReal_le_of_leVal (by decide) hbu_v hfull.2
    unfold SRat.toReal at hl hu; norm_num at hl hu
    exact ⟨hl.trans hβ1, hβ2.trans hu⟩
  · dsimp only at hsym
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsym
    rcases hsym with ⟨⟨⟨⟨⟨⟨hbl_neg, hbu_pos⟩, hnum_eq_b⟩, hden_eq_b⟩, hbu_num_pos_b⟩, hbu_lt_den_b⟩, hineq_b⟩
    have hnum_eq : bl.num = bu.num := Nat.eq_of_beq_eq_true hnum_eq_b
    have hden_eq : bl.den = bu.den := Nat.eq_of_beq_eq_true hden_eq_b
    have hbu_num_pos : 0 < bu.num := Nat.le_of_ble_eq_true hbu_num_pos_b
    have hbu_lt_den : bu.num < bu.den := Nat.le_of_ble_eq_true hbu_lt_den_b
    have hineq_nat := Nat.le_of_ble_eq_true hineq_b
    have hrD_pos : (0 : ℝ) < (ru.den : ℝ) := ru.den_pos_of_valid hru_v
    have hbD_pos : (0 : ℝ) < (bu.den : ℝ) := by exact_mod_cast (by omega : 0 < bu.den)
    have hbN_pos : (0 : ℝ) < (bu.num : ℝ) := by exact_mod_cast hbu_num_pos
    have hbN_lt_bD : (bu.num : ℝ) < (bu.den : ℝ) := by exact_mod_cast hbu_lt_den
    set b : ℝ := (bu.num : ℝ) / (bu.den : ℝ)
    have hb_pos : 0 < b := div_pos hbN_pos hbD_pos
    have hb_lt1 : b < 1 := (div_lt_one hbD_pos).mpr hbN_lt_bD
    have hsq_le : Nat.mul bu.num bu.num ≤ Nat.mul bu.den bu.den := by
      simp only [Nat.mul_eq]; exact Nat.mul_le_mul hbu_lt_den.le hbu_lt_den.le
    have hineq_R : ((ru.num : ℝ) ^ 2 * (bu.den : ℝ) ^ 2) * ((bu.den : ℝ) ^ 2 - (bu.num : ℝ) ^ 2) <
        (ru.den : ℝ) ^ 2 * ((bu.den : ℝ) ^ 2 + (bu.num : ℝ) ^ 2) ^ 2 := by
      have hcast : ((Nat.mul (Nat.mul (Nat.mul ru.num ru.num) (Nat.mul bu.den bu.den))
          (Nat.sub (Nat.mul bu.den bu.den) (Nat.mul bu.num bu.num)) : ℕ) : ℝ) <
          ((Nat.mul (Nat.mul ru.den ru.den)
            (Nat.mul (Nat.add (Nat.mul bu.den bu.den) (Nat.mul bu.num bu.num))
              (Nat.add (Nat.mul bu.den bu.den) (Nat.mul bu.num bu.num))) : ℕ) : ℝ) := by
        exact_mod_cast hineq_nat
      simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hcast hsq_le
      rw [Nat.cast_mul, Nat.cast_sub hsq_le] at hcast
      push_cast at hcast
      convert hcast using 1 <;> ring
    have hgap : ru.toReal ^ 2 * (1 - b ^ 2) < (1 + b ^ 2) ^ 2 := by
      unfold URat.toReal
      dsimp [b]
      have hden_pos : 0 < (ru.den : ℝ) ^ 2 * (bu.den : ℝ) ^ 4 := by positivity
      rw [show ((ru.num : ℝ) / (ru.den : ℝ)) ^ 2 * (1 - ((bu.num : ℝ) / (bu.den : ℝ)) ^ 2) =
          (((ru.num : ℝ) ^ 2 * (bu.den : ℝ) ^ 2) * ((bu.den : ℝ) ^ 2 - (bu.num : ℝ) ^ 2)) /
            ((ru.den : ℝ) ^ 2 * (bu.den : ℝ) ^ 4) by field_simp [hrD_pos.ne', hbD_pos.ne']]
      rw [show (1 + ((bu.num : ℝ) / (bu.den : ℝ)) ^ 2) ^ 2 =
          ((ru.den : ℝ) ^ 2 * ((bu.den : ℝ) ^ 2 + (bu.num : ℝ) ^ 2) ^ 2) /
            ((ru.den : ℝ) ^ 2 * (bu.den : ℝ) ^ 4) by field_simp [hrD_pos.ne', hbD_pos.ne']]
      exact div_lt_div_of_pos_right hineq_R hden_pos
    have habs := hP.abs_signedSecondMoment_lt_of_rho_le hρ_hi ⟨hb_pos.le, hb_lt1⟩ hgap
    obtain ⟨hl_b, hu_b⟩ := abs_lt.mp habs
    have hbl_eq : bl.toReal = -b := by
      unfold SRat.toReal; simp [hbl_neg, hnum_eq, hden_eq, b]
    have hbu_eq : bu.toReal = b := by
      unfold SRat.toReal; simp [hbu_pos, b]
    rw [hbl_eq, hbu_eq]
    exact ⟨hl_b.le, hu_b.le⟩

theorem checkMomentRootBox15To19_sound {b : Box4} (hb : checkMomentRootBox15To19 b = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Icc b.rl.toReal b.ru.toReal) :
    b.valid = true ∧
      b.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) := by
  unfold checkMomentRootBox15To19 at hb
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨hbv, hrl1⟩, hml_pos⟩, hbeta⟩, hgl⟩, hgu⟩, hml_nat⟩, hmu_le⟩
  have hbv_u := hbv; unfold Box4.valid at hbv_u
  simp only [Bool.and_eq_true] at hbv_u
  rcases hbv_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
    hrl_ru⟩, _⟩, hgl_gu⟩, hml_mu⟩
  have hβ := checkBetaRootBounds15To19_sound hru_v hbl_v hbu_v hbeta hP hρ.2
  let bFull : Box4 := { b with bl := ⟨true, 1, 1⟩, bu := ⟨false, 1, 1⟩ }
  have hbFull : checkMomentRootBox bFull = true := by
    unfold checkMomentRootBox Box4.valid
    dsimp only [bFull]
    have h11_t : (⟨true, 1, 1⟩ : SRat).valid = true := by decide
    have h11_f : (⟨false, 1, 1⟩ : SRat).valid = true := by decide
    have h11_le : SRat.leVal ⟨true, 1, 1⟩ ⟨false, 1, 1⟩ = true := by decide
    have h11_self_t : SRat.leVal ⟨true, 1, 1⟩ ⟨true, 1, 1⟩ = true := by decide
    have h11_self_f : SRat.leVal ⟨false, 1, 1⟩ ⟨false, 1, 1⟩ = true := by decide
    simp only [hrl_v, hru_v, h11_t, h11_f, hgl_v, hgu_v, hml_v, hmu_v, hrl_ru, h11_le, hgl_gu,
      hml_mu, hrl1, hml_pos, h11_self_t, h11_self_f, hgl, hgu, hml_nat, hmu_le, Bool.and_self]
  obtain ⟨_, _, _, hγ, hm⟩ := checkMomentRootBox_sound hbFull hP hρ
  exact ⟨hbv, hρ, hβ, hγ, hm⟩

private theorem centralGapP1DI_mem (aS bS : SInt) :
    (centralGapP1DI aS bS).mem (centralGapP1 aS.toReal bS.toReal) := by
  unfold centralGapP1DI
  have ht1 := DInterval.mem_divNat (DInterval.mem_pow (ptFA_mem bS) 3) (by decide : 1 ≤ 3)
  have ht2 := DInterval.mem_divNat
    (DInterval.mem_mul (ptFA_mem aS) (DInterval.mem_sq (ptFA_mem bS))) (by decide : 1 ≤ 2)
  have ht3 := DInterval.mem_divNat (DInterval.mem_pow (ptFA_mem aS) 3) (by decide : 1 ≤ 6)
  have hm := DInterval.mem_sub (DInterval.mem_add ht1 ht2) ht3
  push_cast at hm
  simpa only [centralGapP1] using hm

set_option maxHeartbeats 800000 in
private theorem evalLicOmega15To19_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rNegTrue rPosTrue : ℝ} {RmaxI : DInterval}
    {rlS ruS bminS mlS muS asl0S asu0S asl1S asu1S bsl0S bsu0S bsl1S bsu1S McS : SInt}
    {ko : GenBoxKOmegaUnlic} {gapEpOpt : Option GenGapEndpoints}
    (hrNeg_pos : 0 < rNegTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (hrl_pos : 0 < rlS.toReal)
    (hasu0_pos : 0 < asu0S.toReal) (hasu1_pos : 0 < asu1S.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal)
    (hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2)
    (hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal)
    (ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal)
    (ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal)
    (hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal)
    (hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal)
    (hM4_Mc : fourthMoment P ≤ McS.toReal)
    (hu_unlic : supportGapOmega P ∈ Icc ko.uloS.toReal ko.uhiS.toReal)
    (hko_d0 : 0 ≤ ko.distS.toReal)
    (hko_d : ko.distS.toReal ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|)
    (hgapOpt : GapEpOptSound P gapEpOpt) :
    let (uloLicS, uhiLicS) := evalLicOmega15To19 RmaxI
      rlS bminS mlS muS asu0S asu1S bsl0S bsu0S bsl1S bsu1S McS ko gapEpOpt
    supportGapOmega P ∈ Icc uloLicS.toReal uhiLicS.toReal := by
  unfold evalLicOmega15To19
  cases hgo : gapEpOpt with
  | none => exact hu_unlic
  | some ep =>
    rw [hgo] at hgapOpt
    dsimp -zeta -zetaDelta only
    set oneI := DInterval.ofNat 1
    set wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
    set wmI := DInterval.add (ptFA sigma10DI.lo) oneI
    by_cases hcond : (wpI.posGuard && wmI.posGuard && RmaxI.posGuard &&
        SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
        SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      dsimp -zetaDelta only
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hwp_pg, hwm_pg⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      obtain ⟨gc, hgL, hgR, hAl0_nn, hAl0_le, hAu_ge, hBl0_nn, hBl0_le, hBu_ge,
        _, _, _, _, hdout_ge⟩ := hgapOpt
      obtain ⟨hTp_nn, hTn_nn, _, _, _, hraw_charge⟩ :=
        hP.central_gap_raw_outer_and_barriers gc hgL hgR hsupp hm.2 hrl_pos.le hρ
      obtain ⟨hTp_sub, hTn_sub, _⟩ :=
        hraw_charge ep.Al0S.toReal ep.Bl0S.toReal ep.AuS.toReal hAl0_nn hAl0_le hBl0_nn hBl0_le hAu_ge
      have hsig_mem := mem_sigma10DI
      have hsig_lo1 := sigma10DI_lo_gt_one
      have hwp_mem : wpI.mem (sigma10DI.lo.toReal - 1) :=
        DInterval.mem_sub (ptFA_mem sigma10DI.lo) mem_one_natG
      have hwm_mem : wmI.mem (sigma10DI.lo.toReal + 1) :=
        DInterval.mem_add (ptFA_mem sigma10DI.lo) mem_one_natG
      set R := max rNegTrue rPosTrue
      have hR_pos : 0 < R := hrNeg_pos.trans_le (le_max_left _ _)
      have hA0 : 0 ≤ -gc.left := (neg_pos.mpr hgL).le
      have hgap_meas : (P : Measure ℝ) (Ioo (-(-gc.left)) gc.right) = 0 := by
        simpa only [neg_neg] using gc.measure_gap
      let G := boundedSupportGaps P
      let F := G.restrict {i | i ≠ gc}
      let s_pos : Set {i | i ≠ gc} := {i | gc.right ≤ F.u i}
      have hsplit_sum : G.J1 = G.charge1 gc + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
        split_gap_sum G.charge1 (G.summable_charge1 hP h4) gc s_pos
      have hpos_i : ∀ i : s_pos, gc.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ R :=
        fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hsupp_sym i.val.val).2⟩
      have hneg_i : ∀ i : ↥(s_posᶜ), -R ≤ (F.restrict s_posᶜ).u i ∧
          (F.restrict s_posᶜ).v i ≤ -(-gc.left) := by
        intro i
        refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hsupp_sym i.val.val).1, ?_⟩
        rw [neg_neg]
        rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
        · exact hh
        · exact False.elim (i.property hh)
      obtain ⟨⟨hout_lo, hout_hi⟩, _, _⟩ :=
        hP.countable_outer_gapJ1_and_completed_square_bounds hA0 hgR.le hgap_meas hsupp_sym
          (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i
      have hcent_eq : G.charge1 gc = halfAbsMean P * centralGapP1 (-gc.left) gc.right := by
        simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
          (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).1
      set p1LoS := SInt.min (centralGapP1DI ep.Al0S ep.Bl0S).lo (centralGapP1DI ep.AuS ep.Bl0S).lo
      set pclLoS := SInt.min (DInterval.mul (ptFA mlS) (ptFA p1LoS)).lo
        (DInterval.mul (ptFA muS) (ptFA p1LoS)).lo
      set aClipS := SInt.min (SInt.max ep.BuS ep.Al0S) ep.AuS
      set p1HiS := (centralGapP1DI aClipS ep.BuS).hi
      set pchHiS := SInt.max (DInterval.mul (ptFA mlS) (ptFA p1HiS)).hi
        (DInterval.mul (ptFA muS) (ptFA p1HiS)).hi
      have hp1_lo : p1LoS.toReal ≤ centralGapP1 (-gc.left) gc.right := by
        dsimp [p1LoS]; rw [SInt.toReal_min]
        exact (min_le_min (centralGapP1DI_mem ep.Al0S ep.Bl0S).1
          (centralGapP1DI_mem ep.AuS ep.Bl0S).1).trans
          (centralGapP1_ge_rect_min hAl0_nn hBl0_nn ⟨hAl0_le, hAu_ge⟩ ⟨hBl0_le, hBu_ge⟩)
      have hp1_hi : centralGapP1 (-gc.left) gc.right ≤ p1HiS.toReal := by
        have hclip_eq : aClipS.toReal = min (max ep.BuS.toReal ep.Al0S.toReal) ep.AuS.toReal := by
          dsimp [aClipS]; rw [SInt.toReal_min, SInt.toReal_max]
        have h1 := centralGapP1_le_clipped_max hAl0_nn hBl0_nn ⟨hAl0_le, hAu_ge⟩ ⟨hBl0_le, hBu_ge⟩
        rw [← hclip_eq] at h1
        exact h1.trans (centralGapP1DI_mem aClipS ep.BuS).2
      have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
      have hpcl_le : pclLoS.toReal ≤ G.charge1 gc := by
        rw [hcent_eq]; dsimp [pclLoS]; rw [SInt.toReal_min]
        rcases le_total 0 p1LoS.toReal with hp0 | hp0
        · exact (min_le_left _ _).trans ((DInterval.mem_mul (ptFA_mem mlS) (ptFA_mem p1LoS)).1.trans
            (mul_le_mul hm.1 hp1_lo hp0 hm_nn))
        · exact (min_le_right _ _).trans ((DInterval.mem_mul (ptFA_mem muS) (ptFA_mem p1LoS)).1.trans
            ((mul_le_mul_of_nonpos_right hm.2 hp0).trans (mul_le_mul_of_nonneg_left hp1_lo hm_nn)))
      have hpch_ge : G.charge1 gc ≤ pchHiS.toReal := by
        rw [hcent_eq]; dsimp [pchHiS]; rw [SInt.toReal_max]
        have hstep : halfAbsMean P * centralGapP1 (-gc.left) gc.right ≤ halfAbsMean P * p1HiS.toReal :=
          mul_le_mul_of_nonneg_left hp1_hi hm_nn
        rcases le_total 0 p1HiS.toReal with hp0 | hp0
        · exact hstep.trans ((mul_le_mul_of_nonneg_right hm.2 hp0).trans
            ((DInterval.mem_mul (ptFA_mem muS) (ptFA_mem p1HiS)).2.trans (le_max_right _ _)))
        · exact hstep.trans ((mul_le_mul_of_nonpos_right hm.1 hp0).trans
            ((DInterval.mem_mul (ptFA_mem mlS) (ptFA_mem p1HiS)).2.trans (le_max_left _ _)))
      set tpS := SInt.min
        (SInt.maxZero (DInterval.sub (ptFA bsu0S)
          (DInterval.mul (ptFA mlS) (DInterval.sq (ptFA ep.Bl0S)))).hi)
        (DInterval.divPos (ptFA ep.doutS) wpI).hi
      set tmS := SInt.min
        (SInt.maxZero (DInterval.sub (ptFA bsu1S)
          (DInterval.mul (ptFA mlS) (DInterval.sq (ptFA ep.Al0S)))).hi)
        (DInterval.divPos (ptFA ep.doutS) wmI).hi
      have htp_ge : centralTPos P gc.right ≤ tpS.toReal := by
        dsimp [tpS]; rw [SInt.toReal_min]
        refine le_min ?_ ?_
        · rw [SInt.toReal_maxZero]; refine le_trans ?_ (le_max_right 0 _)
          have hm_sub := (DInterval.mem_sub (ptFA_mem bsu0S)
            (DInterval.mem_mul (ptFA_mem mlS) (DInterval.mem_sq (ptFA_mem ep.Bl0S)))).2
          have hml_b : mlS.toReal * ep.Bl0S.toReal ^ 2 ≤ halfAbsMean P * ep.Bl0S.toReal ^ 2 :=
            mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)
          linarith only [hTp_sub, hb0.2, hml_b, hm_sub]
        · have hd := (DInterval.mem_divPos hwp_pg (ptFA_mem ep.doutS) hwp_mem).2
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
          have hm_sub := (DInterval.mem_sub (ptFA_mem bsu1S)
            (DInterval.mem_mul (ptFA_mem mlS) (DInterval.mem_sq (ptFA_mem ep.Al0S)))).2
          have hml_a : mlS.toReal * ep.Al0S.toReal ^ 2 ≤ halfAbsMean P * ep.Al0S.toReal ^ 2 :=
            mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)
          linarith only [hTn_sub, hb1.2, hml_a, hm_sub]
        · have hd := (DInterval.mem_divPos hwm_pg (ptFA_mem ep.doutS) hwm_mem).2
          have h1 : centralTNeg P (-gc.left) ≤ ep.doutS.toReal / (sigma10DI.lo.toReal + 1) := by
            rw [le_div_iff₀ (by linarith)]
            have h2 : (sigma10DI.lo.toReal + 1) * centralTNeg P (-gc.left) ≤
                (Real.sqrt 10 + 1) * centralTNeg P (-gc.left) :=
              mul_le_mul_of_nonneg_right (by linarith [hsig_mem.1]) hTn_nn
            have h3 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P gc.right :=
              mul_nonneg (by linarith [hsig_lo1, hsig_mem.1]) hTp_nn
            linarith only [hdout_ge, h2, h3]
          exact h1.trans hd
      set j1OutLoMagS := (DInterval.divNat (DInterval.mul RmaxI (ptFA tmS)) 2).hi
      set j1OutHiS := (DInterval.divNat (DInterval.mul RmaxI (ptFA tpS)) 2).hi
      have hj1_out_lo : -j1OutLoMagS.toReal ≤ (F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1 := by
        have hm_o := (DInterval.mem_divNat (DInterval.mem_mul hRmax_mem (ptFA_mem tmS))
          (by decide : 1 ≤ 2)).2
        push_cast at hm_o
        have hmul : R * centralTNeg P (-gc.left) ≤ R * tmS.toReal :=
          mul_le_mul_of_nonneg_left htm_ge hR_pos.le
        linarith only [hout_lo, hm_o, hmul]
      have hj1_out_hi : (F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1 ≤ j1OutHiS.toReal := by
        have hm_o := (DInterval.mem_divNat (DInterval.mem_mul hRmax_mem (ptFA_mem tpS))
          (by decide : 1 ≤ 2)).2
        push_cast at hm_o
        have hmul : R * centralTPos P gc.right ≤ R * tpS.toReal :=
          mul_le_mul_of_nonneg_left htp_ge hR_pos.le
        linarith only [hout_hi, hm_o, hmul]
      set c4lo0S := if SInt.ble SInt.zero bsl0S then
        (DInterval.divPos (DInterval.sq (ptFA bsl0S)) (ptFA asu0S)).lo else SInt.zero
      set c4lo1S := if SInt.ble SInt.zero bsl1S then
        (DInterval.divPos (DInterval.sq (ptFA bsl1S)) (ptFA asu1S)).lo else SInt.zero
      set denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
      set m4GramS := if denB.posGuard then
        (DInterval.add (DInterval.sq (ptFA rlS))
          (DInterval.divPos (DInterval.sq (ptFA ko.distS)) denB)).lo
      else (DInterval.sq (ptFA rlS)).lo
      set m4lS := SInt.max m4GramS (DInterval.add (ptFA c4lo0S) (ptFA c4lo1S)).lo
      have hm4l_le : m4lS.toReal ≤ fourthMoment P := by
        dsimp [m4lS]; rw [SInt.toReal_max]
        refine max_le ?_ ?_
        · dsimp [m4GramS]
          have hρ2_le : rlS.toReal ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
            pow_le_pow_left₀ hrl_pos.le hρ.1 2
          split_ifs with hdenB_pg
          · have hgram := hP.fourthMoment_ge_gram_projection h4
            have hdenB_mem := DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))
            have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptFA_mem rlS))
              (DInterval.mem_divPos hdenB_pg (DInterval.mem_sq (ptFA_mem ko.distS)) hdenB_mem)).1
            have h1mb_pos : 0 < 1 - signedSecondMoment P ^ 2 := by
              have habs := hP.abs_signedSecondMoment_lt_one
              nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
            have h1mb_le : 1 - signedSecondMoment P ^ 2 ≤ 1 - bminS.toReal ^ 2 := by
              linarith only [hbmin_sq]
            have hdsq : ko.distS.toReal ^ 2 ≤
                (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 := by
              have h1 := pow_le_pow_left₀ hko_d0 hko_d 2
              rwa [sq_abs] at h1
            have hquot_le : ko.distS.toReal ^ 2 / (1 - bminS.toReal ^ 2) ≤
                (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 /
                  (1 - signedSecondMoment P ^ 2) :=
              (div_le_div_of_nonneg_left (sq_nonneg _) h1mb_pos h1mb_le).trans
                (div_le_div_of_nonneg_right hdsq h1mb_pos.le)
            linarith only [hgram, hgram_lo, hquot_le, hρ2_le]
          · have hr_sq := (DInterval.mem_sq (ptFA_mem rlS)).1
            linarith only [hr_sq, hρ2_le, hP.fourthMoment_sub_rho_sq_nonneg h4]
        · have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
            filter_upwards [hsupp] with x hx _; exact hx.2
          have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
            filter_upwards [hsupp] with x hx _; linarith only [hx.1]
          have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
          have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
          have hasu0_pg : (ptFA asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
          have hasu1_pg : (ptFA asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
          have hc4lo0_le : c4lo0S.toReal ≤ posFourthMoment P := by
            dsimp [c4lo0S]; cases hbsl0 : SInt.ble SInt.zero bsl0S
            · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
              exact integral_nonneg fun _ => by positivity
            · simp only [↓reduceIte]
              exact (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptFA_mem bsl0S))
                (ptFA_mem asu0S)).1.trans (hhk0.2.2.2.1 (sint_ble_zeroG hbsl0) hasu0_pos)
          have hc4lo1_le : c4lo1S.toReal ≤ negFourthMoment P := by
            dsimp [c4lo1S]; cases hbsl1 : SInt.ble SInt.zero bsl1S
            · simp only [Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
              exact integral_nonneg fun _ => by positivity
            · simp only [↓reduceIte]
              exact (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptFA_mem bsl1S))
                (ptFA_mem asu1S)).1.trans (hhk1.2.2.2.1 (sint_ble_zeroG hbsl1) hasu1_pos)
          have hadd_di := (DInterval.mem_add (ptFA_mem c4lo0S) (ptFA_mem c4lo1S)).1
          have hsum4 := (posFourthMoment_add_negFourthMoment h4).symm
          linarith only [hadd_di, hc4lo0_le, hc4lo1_le, hsum4]
      have hO_eq : supportGapOmega P = supportGapJ1 P + (fourthMoment P - 3) / 6 := rfl
      have hJ1_eq : supportGapJ1 P = G.J1 := rfl
      set uloCandS := (DInterval.add
        (DInterval.sub (ptFA pclLoS) (ptFA j1OutLoMagS))
        (DInterval.divNat (DInterval.sub (ptFA m4lS) (DInterval.ofNat 3)) 6)).lo
      set uhiCandS := (DInterval.add
        (DInterval.add (ptFA pchHiS) (ptFA j1OutHiS))
        (DInterval.divNat (DInterval.sub (ptFA McS) (DInterval.ofNat 3)) 6)).hi
      have hulo_cand : uloCandS.toReal ≤ supportGapOmega P := by
        have hdi := (DInterval.mem_add
          (DInterval.mem_sub (ptFA_mem pclLoS) (ptFA_mem j1OutLoMagS))
          (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem m4lS) mem_three_natG)
            (by decide : 1 ≤ 6))).1
        push_cast at hdi
        rw [hO_eq, hJ1_eq, hsplit_sum]
        linarith only [hdi, hpcl_le, hj1_out_lo, hm4l_le]
      have huhi_cand : supportGapOmega P ≤ uhiCandS.toReal := by
        have hdi := (DInterval.mem_add
          (DInterval.mem_add (ptFA_mem pchHiS) (ptFA_mem j1OutHiS))
          (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem McS) mem_three_natG)
            (by decide : 1 ≤ 6))).2
        push_cast at hdi
        rw [hO_eq, hJ1_eq, hsplit_sum]
        linarith only [hdi, hpch_ge, hj1_out_hi, hM4_Mc]
      rw [SInt.toReal_max, SInt.toReal_min]
      exact ⟨max_le hu_unlic.1 hulo_cand, le_min hu_unlic.2 huhi_cand⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      exact hu_unlic

private theorem step_guard_core15To19 {c : Bool} {k : Box4CoreRes15To19} {Q : Box4Core15To19 → Prop}
    (h : c = true → match k with | .fail => True | .empty => False | .ok core => Q core) :
    match (if !c then Box4CoreRes15To19.fail else k) with
    | .fail => True | .empty => False | .ok core => Q core := by
  cases hc : c
  · simp
  · simpa [hc] using h hc

private theorem step_fail_if_core15To19 {c : Bool} {k : Box4CoreRes15To19} {Q : Box4Core15To19 → Prop}
    (h : c = false → match k with | .fail => True | .empty => False | .ok core => Q core) :
    match (if c then Box4CoreRes15To19.fail else k) with
    | .fail => True | .empty => False | .ok core => Q core := by
  cases hc : c
  · simpa [hc] using h hc
  · simp

private theorem step_emp_if_core15To19 {c : Bool} {k : Box4CoreRes15To19} {Q : Box4Core15To19 → Prop}
    (hemp : c = true → False)
    (h : c = false → match k with | .fail => True | .empty => False | .ok core => Q core) :
    match (if c then Box4CoreRes15To19.empty else k) with
    | .fail => True | .empty => False | .ok core => Q core := by
  cases hc : c
  · simpa [hc] using h hc
  · exact False.elim (hemp hc)

set_option maxHeartbeats 1600000 in
private theorem evalBox4Core15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt} {box : Box4}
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4Core15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .fail => True
    | .empty => False
    | .ok core =>
      5 ≤ N ∧ 0 < c0Lo.toReal ∧ 0 < core.rlS.toReal ∧
      box.valid = true ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Icc core.plS.toReal core.puS.toReal ∧
      core.info0.plS = core.plS ∧ core.info0.puS = core.puS ∧
      thirdAbsoluteMoment P ∈ Icc core.rlS.toReal core.info0.ruS.toReal ∧
      core.info0.rlS = core.rlS ∧
      fourthMoment P ≤ core.info0.McS.toReal ∧
      fifthAbsoluteMoment P ≤ core.info0.etacS.toReal ∧
      (0 < core.info0.Al0S.toReal ∨ 0 < core.info0.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          core.info0.Al0S.toReal ≤ -g.left ∧ core.info0.Bl0S.toReal ≤ g.right) ∧
      0 ≤ core.phloS.toReal ∧
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc core.phloS.toReal (2 / 5) ∧
      optimalConstant n ≤ core.ccapS.toReal ∧
      k1Moment P ∈ Icc core.kLoS.toReal core.kHiS.toReal ∧
      supportGapOmega P ∈ Icc core.uloS.toReal core.uhiS.toReal ∧
      3 * signedSecondMoment P * supportGapJ P / 2 +
          3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
        core.AS.toReal ∧
      core.glTermS.toReal ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 ∧
      0 ≤ core.slopeHi.toReal ∧
      |fourierRemainderE P n H| ≤ core.kfHi.toReal + core.slopeHi.toReal * |H| ∧
      (match core.pfOpt with
        | none => True
        | some (pfKf, pfSf) =>
          0 ≤ pfSf.toReal ∧ |fourierRemainderE P n H| ≤ pfKf.toReal + pfSf.toReal * |H|) ∧
      (conservationRemainder P n H (optimalConstant n) <
          (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P →
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
          (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
          conservationRemainder P n H (optimalConstant n) - core.qExtraS.toReal * H ^ 2) := by
  unfold evalBox4Core15To19
  have hev := evalFiniteBox4DIWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
    hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
  cases hres : evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
  | empty => rw [hres] at hev; exact hev
  | fail => trivial
  | ok info =>
    rw [hres] at hev
    dsimp only
    obtain ⟨_, _, hpb, hρ, hM4_Mc, hM5_etac, hgap_i0⟩ := hev
    refine step_guard_core15To19 fun hg0 => ?_
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨hN5_b, hbox_v⟩, hRn_pg⟩, hRp_pg⟩, _⟩, hc0_pos_b⟩
    have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
    have hn_pos : 0 < n := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hc0_pos : 0 < c0Lo.toReal := sint_blt_zeroG hc0_pos_b
    have hrNeg_pos : 0 < rNegTrue := (DInterval.posGuard_iff RnegI).mp hRn_pg |>.trans_le hRneg_mem.1
    have hrPos_pos : 0 < rPosTrue := (DInterval.posGuard_iff RposI).mp hRp_pg |>.trans_le hRpos_mem.1
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
      hsupp.mono fun _ hx => abs_le.mpr
        ⟨by linarith only [hx.1, le_max_left rNegTrue rPosTrue],
         hx.2.trans (le_max_right rNegTrue rPosTrue)⟩
    have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    have hbv_u := hbox_v; unfold Box4.valid at hbv_u
    simp only [Bool.and_eq_true] at hbv_u
    rcases hbv_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
      _⟩, _⟩, _⟩, _⟩
    set oneI := DInterval.ofNat 1
    set rlS := info.rlS
    set ruS := info.ruS
    set plS := info.plS
    set puS := info.puS
    set McS := info.McS
    set etacS := info.etacS
    set blS := (DInterval.ofSRat box.bl).lo
    set buS := (DInterval.ofSRat box.bu).hi
    set glS := (DInterval.ofSRat box.gl).lo
    set guS := (DInterval.ofSRat box.gu).hi
    set ml0S := (DInterval.ofURat box.ml).lo
    set muS := (DInterval.ofURat box.mu).hi
    have hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal :=
      ⟨(DInterval.mem_ofSRat hbl_v).1.trans hmem.2.1.1,
       hmem.2.1.2.trans (DInterval.mem_ofSRat hbu_v).2⟩
    have hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal :=
      ⟨(DInterval.mem_ofSRat hgl_v).1.trans hmem.2.2.1.1,
       hmem.2.2.1.2.trans (DInterval.mem_ofSRat hgu_v).2⟩
    have hm0 : halfAbsMean P ∈ Icc ml0S.toReal muS.toReal :=
      ⟨(DInterval.mem_ofURat hml_v).1.trans hmem.2.2.2.1,
       hmem.2.2.2.2.trans (DInterval.mem_ofURat hmu_v).2⟩
    refine step_guard_core15To19 fun hg1 => ?_
    simp only [Bool.and_eq_true] at hg1
    rcases hg1 with ⟨⟨⟨hrl1_b, hml0_pos_b⟩, hpl_pos_b⟩, hpu_lt1_b⟩
    have hrl1 : 1 ≤ rlS.toReal := by
      have hble := (SInt.ble_iff_toReal_le _ _).mp hrl1_b
      rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at hble
    have hrl_pos : 0 < rlS.toReal := by linarith
    have hpl_pos : 0 < plS.toReal := sint_blt_zeroG hpl_pos_b
    have hpu_lt1 : puS.toReal < 1 := ((SInt.blt_iff_toReal_lt _ _).mp hpu_lt1_b).trans_le mem_one_natG.1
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
    refine step_fail_if_core15To19 fun hbsu_guard => ?_
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hbsu_guard
    obtain ⟨_, hasu0_b, hasu1_b⟩ := hbsu_guard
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
      exact lt_of_lt_of_le (sint_blt_zeroG hml0_pos_b) ((le_max_left _ _).trans (le_max_left _ _))
    set c4u0S := (DInterval.mul RposI (ptFA bsu0S)).hi
    set c4u1S := (DInterval.mul RnegI (ptFA bsu1S)).hi
    have hc4u0 : posFourthMoment P ≤ c4u0S.toReal := by
      have hp4_triv : posFourthMoment P ≤ rPosTrue * posThirdMoment P := by
        unfold posFourthMoment posThirdMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h4.integrableOn (hP.integrable_abs_cube.integrableOn.const_mul _) ?_
        exact (ae_restrict_iff' measurableSet_Ioi).mpr (hsupp.mono fun x hx hx0 => by
          dsimp only
          rw [abs_of_pos hx0, show x ^ 4 = x * x ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right hx.2 (pow_nonneg (le_of_lt hx0) 3))
      exact (hp4_triv.trans (mul_le_mul_of_nonneg_left hb0.2 hrPos_pos.le)).trans
        (DInterval.mem_mul hRpos_mem (ptFA_mem bsu0S)).2
    have hc4u1 : negFourthMoment P ≤ c4u1S.toReal := by
      have hn4_triv : negFourthMoment P ≤ rNegTrue * negThirdMoment P := by
        unfold negFourthMoment negThirdMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h4.integrableOn (hP.integrable_abs_cube.integrableOn.const_mul _) ?_
        exact (ae_restrict_iff' measurableSet_Iio).mpr (hsupp.mono fun x hx hx0 => by
          dsimp only
          rw [abs_of_neg hx0, show x ^ 4 = (-x) * (-x) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hx.1])
            (pow_nonneg (by have hlt : x < 0 := hx0; linarith only [hlt]) 3))
      exact (hn4_triv.trans (mul_le_mul_of_nonneg_left hb1.2 hrNeg_pos.le)).trans
        (DInterval.mem_mul hRneg_mem (ptFA_mem bsu1S)).2
    have hd_in_unw : DInUnwSound P dInOpt := by
      cases dInOpt with
      | none => trivial
      | some dInS =>
        have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
          mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
        exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
    set gapEpRes := evalGapEpRes15To19 plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsl1S rlS guS RposI RnegI dInOpt
    have hgapEp_sound : GapEpResSound P gapEpRes := by
      dsimp only [gapEpRes]; unfold evalGapEpRes15To19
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
          cases res <;> exact hcs
    have hgapRes_ne : gapEpRes ≠ some GenGapEpResult.empty := by
      intro hemp; rw [hemp] at hgapEp_sound; exact hgapEp_sound
    set gapEpOpt := evalGapEpOpt15To19 gapEpRes
    have hgapOpt_sound : GapEpOptSound P gapEpOpt := by
      dsimp only [gapEpOpt]; unfold evalGapEpOpt15To19
      rcases hgapRes : gapEpRes with _ | (_ | ep)
      · trivial
      · exact False.elim (hgapRes_ne hgapRes)
      · rw [hgapRes] at hgapEp_sound; exact hgapEp_sound
    suffices hafter : match evalBox4AfterGap15To19 N RnegI RmaxI c0Lo capHi rawInOpt dInOpt
        hcCapSOpt info rlS ruS plS puS McS etacS blS buS glS guS mlS muS bminS
        asu0S asu1S bsl0S bsu0S bsl1S bsu1S c4u0S c4u1S gapEpOpt with
      | .fail => True | .empty => False | .ok core => _ by
      rcases hgr : gapEpRes with _ | (_ | _)
      · exact hafter
      · exact False.elim (hgapRes_ne hgr)
      · exact hafter
    unfold evalBox4AfterGap15To19
    set ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
      asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
    obtain ⟨hk1_mem, hu_unlic, hko_d0, hko_d, hko_lv, _, hko_bj, hko_ch, hko_dl0, hko_dl⟩ :=
      precomputeGenBox4KOmegaUnlic_sound hP hRneg_mem hsupp h4 hrl_pos
        (sint_blt_zeroG hasu0_b) (sint_blt_zeroG hasu1_b)
        hρ hβ hγ hm.2 ⟨mlS.toReal, hm.1⟩ ha0 ha1 hb0 hb1 hc4u0 hc4u1 hM4_Mc
    have hu_mem : supportGapOmega P ∈ Icc
        (evalLicOmega15To19 RmaxI rlS bminS mlS muS asu0S asu1S bsl0S bsu0S bsl1S bsu1S McS ko gapEpOpt).1.toReal
        (evalLicOmega15To19 RmaxI rlS bminS mlS muS asu0S asu1S bsl0S bsu0S bsl1S bsu1S McS ko gapEpOpt).2.toReal :=
      evalLicOmega15To19_sound hP hrNeg_pos hRmax_mem hsupp hsupp_sym h4 hrl_pos
        (sint_blt_zeroG hasu0_b) (sint_blt_zeroG hasu1_b) hρ hbmin_sq hm ha0 ha1 hb0 hb1
        hM4_Mc hu_unlic hko_d0 hko_d hgapOpt_sound
    dsimp only
    refine step_emp_if_core15To19
      (fun hu_emp => by linarith only [(SInt.blt_iff_toReal_lt _ _).mp hu_emp, hu_mem.1, hu_mem.2])
      fun _ => ?_
    cases hsqMc : DInterval.sqrtChecked (DInterval.sub (ptFA McS) oneI) with
    | none => trivial
    | some sqMcM1 =>
    cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | none => trivial
    | some sqrtNI =>
      dsimp only
      set gAbsHiS := SInt.min ruS
        (SInt.min (SInt.max (SInt.absVal glS) (SInt.absVal guS)) sqMcM1.hi)
      have hsqMc_mem := DInterval.mem_sqrtChecked hsqMc
        (DInterval.mem_sub (ptFA_mem McS) mem_one_natG)
      have hgAbs_ge : |thirdSignedMoment P| ≤ gAbsHiS.toReal := by
        dsimp [gAbsHiS]; rw [SInt.toReal_min, SInt.toReal_min]
        refine le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hρ.2)
          (le_min ?_ ((hP.abs_thirdSignedMoment_le_sqrt_sub_one h4 hM4_Mc).2.trans hsqMc_mem.2))
        rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_le_abs glS.toReal, hγ.1, le_max_left |glS.toReal| |guS.toReal|]
        · linarith [le_abs_self guS.toReal, hγ.2, le_max_right |glS.toReal| |guS.toReal|]
      cases h6 : sixthDI N RmaxI (ptFA McS) (ptFA gAbsHiS) (ptFA etacS) with
      | none => trivial
      | some lTriple =>
        rcases lTriple with ⟨l0Hi, lhHi, l2Hi⟩
        dsimp only
        set denUniv := DInterval.add (DInterval.mulNat 2 (ptFA McS)) (DInterval.ofNat 6)
        refine step_guard_core15To19 fun hdenU => ?_
        set aUnivI := DInterval.divPos (DInterval.ofURat ⟨1681, 625⟩) denUniv
        refine step_guard_core15To19 fun haU => ?_
        set mUnivI := DInterval.divPos (DInterval.ofNat 2) aUnivI
        cases hhcU : highBestDI false N (ptFA McS) (ptFA aUnivI.lo)
            (DInterval.ofURat ⟨3, 5⟩) (ptFA mUnivI.hi) windowPoolURats with
        | none => trivial
        | some hcUniv =>
          dsimp only
          obtain ⟨hN2, hg37, _, hlh_nn, _,
            A_v, Z_v, M6_v, c0_v, c1_v, a0_v, b0_v,
            hA_v, hZ_v, hM6_v, hc0_v, hc1_v, ha0_pos, ha0_v,
            hb0_pos, hb0_v, hl0_v, hlh_v, hl2_v⟩ :=
            sixthDI_sound hP hsupp_sym hM4_Mc hgAbs_ge hM5_etac
              hRmax_mem (ptFA_mem McS) (ptFA_mem gAbsHiS) (ptFA_mem etacS) h6
          set vPl := (DInterval.mul (ptFA plS) (DInterval.sub oneI (ptFA plS))).lo
          set vPu := (DInterval.mul (ptFA puS) (DInterval.sub oneI (ptFA puS))).lo
          set evLo := (DInterval.mulNat 2 (ptFA (SInt.min vPl vPu))).lo
          have hevLo_le : evLo.toReal ≤
              2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) := by
            set pAct := (P : Measure ℝ).real (Ioi 0)
            have hvPl : vPl.toReal ≤ plS.toReal * (1 - plS.toReal) :=
              (DInterval.mem_mul (ptFA_mem plS) (DInterval.mem_sub mem_one_natG (ptFA_mem plS))).1
            have hvPu : vPu.toReal ≤ puS.toReal * (1 - puS.toReal) :=
              (DInterval.mem_mul (ptFA_mem puS) (DInterval.mem_sub mem_one_natG (ptFA_mem puS))).1
            have hconc : min (plS.toReal * (1 - plS.toReal))
                (puS.toReal * (1 - puS.toReal)) ≤ pAct * (1 - pAct) := by
              by_cases hsum1 : plS.toReal + puS.toReal ≤ 1
              · refine (min_le_left _ _).trans ?_
                have hid_p : pAct * (1 - pAct) - plS.toReal * (1 - plS.toReal) =
                    (pAct - plS.toReal) * (1 - pAct - plS.toReal) := by ring
                have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.1)
                  (by linarith only [hpb.2, hsum1] : 0 ≤ 1 - pAct - plS.toReal)
                linarith only [hid_p, hnn_p]
              · refine (min_le_right _ _).trans ?_
                have hid_p : pAct * (1 - pAct) - puS.toReal * (1 - puS.toReal) =
                    (puS.toReal - pAct) * (pAct + puS.toReal - 1) := by ring
                have hgt : 1 < plS.toReal + puS.toReal := not_le.mp hsum1
                have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.2)
                  (by linarith only [hpb.1, hgt] : 0 ≤ pAct + puS.toReal - 1)
                linarith only [hid_p, hnn_p]
            have hm2 := (DInterval.mem_mulNat 2 (ptFA_mem (SInt.min vPl vPu))).1
            push_cast at hm2; rw [SInt.toReal_min] at hm2
            have hmin := (min_le_min hvPl hvPu).trans hconc
            linarith only [hm2, hmin]
          set hcHi := evalHcHi15To19 N McS evLo hcUniv gapEpOpt hcCapSOpt
          have hhcU_bound : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
              hcUniv.toReal ∧ 0 ≤ hcUniv.toReal := by
            have h1681 : (DInterval.ofURat ⟨1681, 625⟩).mem ((2 - (3 / 5 : ℝ) ^ 2) ^ 2) := by
              have hm0 := DInterval.mem_ofURat (q := ⟨1681, 625⟩) (by decide)
              simpa [URat.toReal, show (1681 : ℝ) / 625 = (2 - (3 / 5 : ℝ) ^ 2) ^ 2 by norm_num] using hm0
            have hdenU_mem : denUniv.mem (2 * McS.toReal + 6) := by
              simpa [denUniv] using DInterval.mem_add
                (DInterval.mem_mulNat 2 (ptFA_mem McS)) (DInterval.mem_ofNat 6)
            have haU_mem : aUnivI.mem (separatedPairMassLower McS.toReal (3 / 5)) :=
              DInterval.mem_divPos hdenU h1681 hdenU_mem
            have hmU_mem : mUnivI.mem (2 / separatedPairMassLower McS.toReal (3 / 5)) :=
              DInterval.mem_divPos haU mem_two_natG haU_mem
            have h35_mem : (DInterval.ofURat ⟨3, 5⟩).mem (3 / 5 : ℝ) := by
              simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 5⟩) (by decide)
            obtain ⟨_, _, vU, _, hvU_le, _, _, ha_p, _, _, hr0, hr14,
              hg1_u, hg3_u, hg5_u, hg6_u, hg1_opt_u, href_u⟩ :=
              highBestDI_sound (ptFA_mem McS) (ptFA_mem aUnivI.lo) h35_mem (ptFA_mem mUnivI.hi) hhcU
            have hd2 : (3 / 5 : ℝ) ^ 2 < 2 := by norm_num
            have hmass_u := haU_mem.1.trans (hP.separatedPairEvent_mass_lower h4 hM4_Mc hd2)
            have hmE_u := (hP.pairCondSqDist_separatedPairEvent_le h4 hM4_Mc hd2).trans hmU_mem.2
            rcases href_u with ⟨hg4_u, hv0, hv_ref⟩ | ⟨_, hv0, hv_bas⟩
            · exact ⟨(hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM4_Mc
                (measurableSet_separatedPairEvent (3 / 5)) ha_p hmass_u
                (by norm_num) (ae_separation_separatedPairEvent P (3 / 5))
                hr0 hr14 hmE_u hNn_real hg1_u hg3_u hg5_u hg6_u
                hg1_opt_u hg4_u).trans (hv_ref.trans hvU_le), hv0.trans hvU_le⟩
            · exact ⟨(hP.sqrt_mul_fourierHighIntegral_le_basic_floor h4 hM4_Mc
                (measurableSet_separatedPairEvent (3 / 5)) ha_p hmass_u
                (by norm_num) (ae_separation_separatedPairEvent P (3 / 5))
                hr0 hr14 hmE_u hNn_real hg1_u hg3_u hg5_u hg6_u).trans
                (hv_bas.trans hvU_le), hv0.trans hvU_le⟩
          have hhc_bound : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
              hcHi.toReal ∧ 0 ≤ hcHi.toReal := by
            dsimp only [hcHi]; unfold evalHcHi15To19
            refine capSIntOpt_high_sound ?_ hhc_cap
            cases hgo : gapEpOpt with
            | none => exact hhcU_bound.1
            | some ep =>
              rw [hgo] at hgapOpt_sound
              obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
              dsimp only
              split_ifs with hgc_cond
              · simp only [Bool.and_eq_true] at hgc_cond
                rcases hgc_cond with ⟨⟨⟨_, _⟩, hev_pos_b⟩, _⟩
                set mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
                cases hhcG : highBestDI false N (ptFA McS) (ptFA evLo)
                    (ptFA (SInt.add ep.Al0S ep.Bl0S)) (ptFA mevHi) windowPoolURats with
                | none => exact hhcU_bound.1
                | some hcGap =>
                  rw [SInt.toReal_min]
                  have hev_pos := sint_blt_zeroG hev_pos_b
                  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using gc.measure_gap)
                  have h0_atom := no_zero_atom_of_central_gap (neg_pos.mpr hgcL) hgcR hgap_ae
                  obtain ⟨hmass_o, _, hcond_o⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0_atom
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
                  obtain ⟨_, _, vG, _, hvG_le, _, _, _, hd_p, _, hr0, hr14,
                    hg1_g, hg3_g, hg5_g, hg6_g, hg1_opt_g, href_g⟩ :=
                    highBestDI_sound (ptFA_mem McS) (ptFA_mem evLo)
                      (ptFA_mem (SInt.add ep.Al0S ep.Bl0S)) (ptFA_mem mevHi) hhcG
                  rcases href_g with ⟨hg4_g, _, hv_ref⟩ | ⟨_, _, hv_bas⟩
                  · exact le_min hhcU_bound.1
                      ((hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM4_Mc
                        measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                        hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g
                        hg1_opt_g hg4_g).trans (hv_ref.trans hvG_le))
                  · exact le_min hhcU_bound.1
                      ((hP.sqrt_mul_fourierHighIntegral_le_basic_floor h4 hM4_Mc
                        measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                        hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g).trans
                        (hv_bas.trans hvG_le))
              · exact hhcU_bound.1
          obtain ⟨hsqN_mem, hsqN_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
          have hsqN_lo_pos := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
          set kfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩)
            (DInterval.add (ptFA (SInt.add l0Hi hcHi))
              (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
          set slopeHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩) (ptFA lhHi)).hi
          have h1625_mem : (DInterval.ofURat ⟨16, 25⟩).mem (16 / 25 : ℝ) := by
            simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨16, 25⟩) (by decide)
          have hsl_nn : 0 ≤ slopeHi.toReal :=
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 25) hlh_nn).trans
              (DInterval.mem_mul h1625_mem (ptFA_mem lhHi)).2
          have hf_base : |fourierRemainderE P n H| ≤ kfHi.toReal + slopeHi.toReal * |H| := by
            have h6_int := integrable_sixth_of_ae_abs_le hsupp_sym
            have hlow := hP.fourierLowIntegral_le_uniform_triangle h6_int
              hN2 hNn_real H hA_v hZ_v hM4_Mc hM6_v hgAbs_ge hg37
              hc0_v hc1_v ha0_pos ha0_v hb0_pos hb0_v
            have hlin_cap := fourier_remainder_linear_cap
              (hP.abs_fourierRemainderE_le_of_low_high hn_pos H hlow hhc_bound.1)
              two_div_pi_lt_sixteen_div_twenty_five.le hNR_pos hNn_real
              (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_v hc1_v
                ((abs_nonneg _).trans hZ_v) ((abs_nonneg _).trans hA_v) ((abs_nonneg _).trans hgAbs_ge))
              hhc_bound.2
              (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
                gAbsHiS.toReal ha0_pos hb0_pos)
              (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_v
                ((abs_nonneg _).trans hA_v) gAbsHiS.toReal)
            have hkf_di := (DInterval.mem_mul h1625_mem
              (DInterval.mem_add (ptFA_mem (SInt.add l0Hi hcHi))
                (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA sqrtNI.lo)).mpr hsqN_lo_pos)
                  (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
            rw [SInt.toReal_add] at hkf_di
            have hsl_di := (DInterval.mem_mul h1625_mem (ptFA_mem lhHi)).2
            have hl2_div : pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v /
                Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
              (div_le_div_of_nonneg_left
                (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
                  gAbsHiS.toReal ha0_pos hb0_pos)
                hsqN_lo_pos hsqN_mem.1).trans
                (div_le_div_of_nonneg_right hl2_v hsqN_lo_pos.le)
            have hkf_step : (16 / 25 : ℝ) *
                (triangleLowL0 c0_v c1_v Z_v A_v gAbsHiS.toReal + hcHi.toReal +
                  pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v / Real.sqrt (N : ℝ)) ≤
                kfHi.toReal :=
              (mul_le_mul_of_nonneg_left (by linarith only [hl0_v, hl2_div])
                (by norm_num : (0 : ℝ) ≤ 16 / 25)).trans hkf_di
            have hsl_step := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hlh_v (by norm_num)).trans hsl_di) (abs_nonneg H)
            linarith only [hlin_cap, hkf_step, hsl_step]
          set pfOpt := evalPfOpt15To19 N RmaxI McS etacS glS guS evLo gapEpOpt hcCapSOpt
          have hpf_sound : match pfOpt with
              | none => True
              | some (pfKf, pfSf) =>
                0 ≤ pfSf.toReal ∧ |fourierRemainderE P n H| ≤ pfKf.toReal + pfSf.toReal * |H| := by
            dsimp only [pfOpt]; unfold evalPfOpt15To19
            cases hgo : gapEpOpt with
            | none => trivial
            | some ep =>
              rw [hgo] at hgapOpt_sound
              obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
              dsimp only
              split_ifs with hpf_cond
              · cases hpf_eq : pairedFourierDIWithHCap N RmaxI McS etacS glS guS evLo
                    (SInt.add ep.Al0S ep.Bl0S) hcCapSOpt with
                | none => trivial
                | some pfPair =>
                  rcases pfPair with ⟨pfKf, pfSf⟩
                  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp
                      (by simpa only [neg_neg] using gc.measure_gap)
                  have hd_sum : (SInt.add ep.Al0S ep.Bl0S).toReal ≤ -gc.left + gc.right := by
                    rw [SInt.toReal_add]; linarith only [hAl_le, hBl_le]
                  have hs := pairedFourierDIWithHCap_sound hP hNn H hRmax_mem hsupp_sym
                    (neg_pos.mpr hgcL) hgcR hgap_ae hM4_Mc hM5_etac hγ
                    hevLo_le hd_sum hhc_cap hpf_eq
                  exact ⟨hs.2.1, hs.2.2⟩
              · trivial
          set wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
          set aUnlicFrom := fun (chS : SInt) =>
            (DInterval.sub
              (DInterval.sub
                (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chS))
                  (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                (DInterval.divNat (ptDI002 rlS) 2))
              ko.lossValI).hi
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
                  (DInterval.mem_add (ptDI_memG ko.bjS) (ptDI_memG chS))
                  (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG ruS) 3) (by decide : 1 ≤ 4)))
                (DInterval.mem_divNat (ptDI_memG rlS) (by decide : 1 ≤ 2)))
              hko_lv).2
            push_cast at hdi
            exact hcA.trans hdi
          set licPair := evalLicPair15To19 RnegI
            rlS ruS blS buS glS guS mlS muS bsu0S bsu1S ko aUnlicFrom gapEpOpt dInOpt
          have hlic_sound :
              0 ≤ licPair.1.toReal ∧ licPair.1.toReal ≤ supportGapDefect P ∧
              3 * signedSecondMoment P * supportGapJ P / 2 +
                  3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
                licPair.2.toReal := by
            dsimp only [licPair]; unfold evalLicPair15To19
            cases hgo : gapEpOpt with
            | none =>
              exact ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch⟩
            | some ep =>
              cases hdOpt : dInOpt with
              | none =>
                exact ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch⟩
              | some dInS =>
                rw [hgo] at hgapOpt_sound; rw [hdOpt] at hd_in_unw
                dsimp -zeta -zetaDelta only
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
                      hrl_pos hρ hβ hγ hml_pos hm hb0.2 hb1.2 hko_d0 hko_d
                      hko_lv hko_ch hko_dl0 hko_dl hgapOpt_sound hwp_pg hwm_pg
                  refine ⟨hdl_nn, hdl_le, ?_⟩
                  rw [SInt.toReal_min]
                  refine le_min (haUnlic_sound _ hch_new) (hAc_bound.trans ?_)
                  have hstep : ∀ (Ac pC : SInt),
                      Ac.toReal - pC.toReal * supportGapDefect P ≤
                        (DInterval.sub (ptDI002 Ac)
                          (DInterval.mul (ptDI002 pC)
                            (ptDI002 (if SInt.ble SInt.zero pC then
                              SInt.max ko.dlowerBaseS ep.mqLoS else dInS)))).hi.toReal := by
                    intro Ac pC
                    set dP := if SInt.ble SInt.zero pC then SInt.max ko.dlowerBaseS ep.mqLoS else dInS
                    have hmul : pC.toReal * dP.toReal ≤ pC.toReal * supportGapDefect P := by
                      dsimp [dP]; split_ifs with hp_nn
                      · exact mul_le_mul_of_nonneg_left hdl_le (sint_ble_zeroG hp_nn)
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
                  exact ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch⟩
          rcases hlic_eq : licPair with ⟨dlowerS, AS⟩
          rw [hlic_eq] at hlic_sound
          rcases hlic_sound with ⟨hdlower_nn, hdlower_le, hAS_bound⟩
          dsimp only at hdlower_nn hdlower_le hAS_bound ⊢
          set ccapRes := evalCcapRes15To19 N capHi dlowerS rlS rawInOpt
          have hccap_sound : match ccapRes with
              | none => True
              | some (phloS, ccapS) =>
                0 ≤ phloS.toReal ∧
                gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5) ∧
                optimalConstant n ≤ ccapS.toReal := by
            have hφ_hi : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ≤ 2 / 5 := by
              rw [gaussianPDFReal_normalized_threshold n hn_pos H]
              exact (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 0)
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans certConstPhi0_upper.le
            dsimp only [ccapRes]; unfold evalCcapRes15To19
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
                have hn_lt := (SInt.blt_iff_toReal_lt _ _).mp hnum_neg
                rw [SInt.toReal_zero] at hn_lt
                linarith only [hn_lt, hnum_ge, hexcl.1]
              · simp only [Bool.not_eq_true', Bool.not_eq_false] at hone_neg
                have hone_nn := sint_ble_zeroG hone_neg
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
                dsimp only; rw [SInt.toReal_min]
                refine ⟨hph_nn, ⟨hφ_lo, hφ_hi⟩, le_min hc_hi ?_⟩
                have hccap_di := (DInterval.mem_add mem_40974_uratG
                  (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA rlS)).mpr hrl_pos)
                    (ptFA_mem numE.hi) (ptFA_mem rlS))).2
                have hdiv_le := div_le_div_of_nonneg_right hnum_ge hrl_pos.le
                linarith only [hexcl.2, hdiv_le, hccap_di]
          cases hccap : ccapRes with
          | none => trivial
          | some ccPair =>
            rcases ccPair with ⟨phloS, ccapS⟩
            rw [hccap] at hccap_sound
            rcases hccap_sound with ⟨hphlo_nn, hφ_mem, hc_le_ccap⟩
            dsimp only
            refine step_emp_if_core15To19
              (fun hccap_emp => by linarith only [(SInt.blt_iff_toReal_lt _ _).mp hccap_emp, hc_lo, hc_le_ccap])
              fun _ => ?_
            set qExtraOpt := evalQExtraOpt15To19 N rlS rawInOpt dInOpt
            have hqExtra_sound : ∀ qExtraS : SInt, qExtraOpt = some qExtraS →
                conservationRemainder P n H (optimalConstant n) <
                  (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P →
                (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
                  (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
                  conservationRemainder P n H (optimalConstant n) - qExtraS.toReal * H ^ 2 := by
              intro qExtraS hqe_eq hfirst
              dsimp only [qExtraOpt] at hqe_eq; unfold evalQExtraOpt15To19 at hqe_eq
              cases hrOpt : rawInOpt with
              | none =>
                rw [hrOpt, Option.some.injEq] at hqe_eq; subst hqe_eq
                rw [SInt.toReal_zero, zero_mul, sub_zero]
                have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
                have hkap := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le) hP.supportGapDefect_nonneg
                have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                  positivity [hP.contactGapL_nonneg n H]
                linarith only [hpp, hkap, hL_nn]
              | some rawInI =>
                cases hdOpt : dInOpt with
                | none =>
                  rw [hrOpt, hdOpt, Option.some.injEq] at hqe_eq; subst hqe_eq
                  rw [SInt.toReal_zero, zero_mul, sub_zero]
                  have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
                  have hkap := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le) hP.supportGapDefect_nonneg
                  have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                    positivity [hP.contactGapL_nonneg n H]
                  linarith only [hpp, hkap, hL_nn]
                | some dInS =>
                  rw [hrOpt, hdOpt] at hqe_eq
                  rw [hrOpt] at hraw_in; rw [hdOpt] at hd_in
                  obtain ⟨rIn, hrIn_mem, hrIn_25, hr_le⟩ := hraw_in
                  dsimp only at hqe_eq
                  split_ifs at hqe_eq with hqe_pg
                  · rw [Option.some.injEq] at hqe_eq; subst hqe_eq
                    rw [Bool.and_eq_true] at hqe_pg
                    set oneSub := DInterval.sub oneI
                      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                    set ceTerm := DInterval.sub
                      (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA rlS))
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
                        (DInterval.mem_mul h4095 (ptFA_mem rlS))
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
                      have hmul := mul_le_mul hone_mem.1 hce_le hce_pos.le (hone_pos.le.trans hone_mem.1)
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
            cases hqe : qExtraOpt with
            | none => trivial
            | some qExtraS =>
              dsimp only
              set glTermS := SInt.min
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA glS)) 2).lo
                (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA glS)) 2).lo
              have hgl_term : glTermS.toReal ≤
                  thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 := by
                set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
                have hφ_nn : 0 ≤ φ := gaussianPDFReal_nonneg 0 1 _
                have h25_mem : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
                  simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
                have h1 := (DInterval.mem_divNat (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem glS))
                  (by decide : 1 ≤ 2)).1
                have h2 := (DInterval.mem_divNat (DInterval.mem_mul h25_mem (ptFA_mem glS))
                  (by decide : 1 ≤ 2)).1
                push_cast at h1 h2
                dsimp [glTermS]; rw [SInt.toReal_min]
                have hmin_gl : min (phloS.toReal * glS.toReal / 2) ((2 / 5 : ℝ) * glS.toReal / 2) ≤
                    glS.toReal * φ / 2 := by
                  by_cases hgl0 : 0 ≤ glS.toReal
                  · exact (min_le_left _ _).trans (by nlinarith only [hφ_mem.1, hgl0])
                  · exact (min_le_right _ _).trans (by nlinarith only [hφ_mem.2, hgl0])
                exact (min_le_min h1 h2).trans (hmin_gl.trans (by nlinarith only [hγ.1, hφ_nn]))
              exact ⟨hN5, hc0_pos, hrl_pos, hbox_v,
                hpb, rfl, rfl, hρ, rfl, hM4_Mc, hM5_etac, hgap_i0,
                hphlo_nn, hφ_mem, hc_le_ccap, hk1_mem, hu_mem, hAS_bound,
                hgl_term, hsl_nn, hf_base, hpf_sound, hqExtra_sound qExtraS hqe⟩

private theorem posGuard_mulNat_pt15To19 {k : Nat} (hk : 1 ≤ k) {s : SInt} (hs : 0 < s.toReal) :
    (DInterval.mulNat k (ptFA s)).posGuard = true := by
  rw [DInterval.posGuard_iff]
  have hn : s.neg = false := by
    cases hsn : s.neg
    · rfl
    · unfold SInt.toReal SInt.toInt at hs
      rw [hsn] at hs; simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hs
      have : (0 : ℝ) ≤ (s.mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
      linarith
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

private theorem conservation_budget_two_corner_bound15To19
    {P : ProbabilityMeasure ℝ} {n : ℕ} {H c cL cR : ℝ}
    {KF sF A_const rl gl_term q_extra kLo kHi phlo ulo uhi lin0 lin1 : ℝ}
    {α_ch β_ch bud_cap : ℝ}
    (hcL_nn : 0 ≤ cL) (hc_mem : c ∈ Icc cL cR)
    (hphlo_nn : 0 ≤ phlo)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phlo (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLo kHi)
    (hu_mem : supportGapOmega P ∈ Icc ulo uhi)
    (_hsF_nn : 0 ≤ sF)
    (hF_rem : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hA_const : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ A_const)
    (hρ_lo : rl ≤ thirdAbsoluteMoment P)
    (hgl_term : gl_term ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hlin0 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |cL * kk + ph * uv| + sF ≤ lin0)
    (hlin1 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |cR * kk + ph * uv| + sF ≤ lin1)
    (hqb0 : 0 < cL * rl + gl_term + q_extra)
    (hqb1 : 0 < cR * rl + gl_term + q_extra)
    (hbud0 : KF + cL * A_const + lin0 ^ 2 / (4 * (cL * rl + gl_term + q_extra)) -
      (α_ch + β_ch * cL) ≤ bud_cap)
    (hbud1 : KF + cR * A_const + lin1 ^ 2 / (4 * (cR * rl + gl_term + q_extra)) -
      (α_ch + β_ch * cR) ≤ bud_cap) :
    conservationRemainder P n H c - q_extra * H ^ 2 - (α_ch + β_ch * c) ≤ bud_cap := by
  have hex_θ : ∃ θ : ℝ, 0 ≤ θ ∧ 0 ≤ 1 - θ ∧ c = (1 - θ) * cL + θ * cR := by
    by_cases h_eq : cL = cR
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      have : c = cL := le_antisymm (hc_mem.2.trans_eq h_eq.symm) hc_mem.1
      linarith
    · have hlt : cL < cR := lt_of_le_of_ne (hc_mem.1.trans hc_mem.2) h_eq
      refine ⟨(c - cL) / (cR - cL),
        div_nonneg (sub_nonneg.mpr hc_mem.1) (sub_pos.mpr hlt).le, ?_, ?_⟩
      · have : (c - cL) / (cR - cL) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hc_mem.2 cL)
        linarith
      · field_simp [(sub_pos.mpr hlt).ne']; ring
  obtain ⟨θ, hθ0, h1mθ0, hc_θ⟩ := hex_θ
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hc_nn : 0 ≤ c := hcL_nn.trans hc_mem.1
  set lin_θ : ℝ := (1 - θ) * lin0 + θ * lin1
  have hlin_c : |c * k1Moment P + φ * supportGapOmega P| + sF ≤ lin_θ := by
    have hc_corners : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({ulo, uhi} : Set ℝ), |c * kk + ph * uv| ≤ lin_θ - sF := by
      intro kk hkk ph hph uv huv
      have h0 := hlin0 kk hkk ph hph uv huv
      have h1 := hlin1 kk hkk ph hph uv huv
      have hid : c * kk + ph * uv =
          (1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv) := by
        rw [hc_θ]; ring
      calc |c * kk + ph * uv|
          = |(1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv)| := by rw [hid]
        _ ≤ |(1 - θ) * (cL * kk + ph * uv)| + |θ * (cR * kk + ph * uv)| := abs_add_le _ _
        _ = (1 - θ) * |cL * kk + ph * uv| + θ * |cR * kk + ph * uv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mθ0, abs_of_nonneg hθ0]
        _ ≤ lin_θ - sF := by
            have hsF_eq : (1 - θ) * sF + θ * sF = sF := by ring
            dsimp [lin_θ]; nlinarith only [h0, h1, hθ0, h1mθ0, hsF_eq]
    have habs := abs_linear_term_le_eight_corners hc_nn hphlo_nn hk1_mem hφ_mem hu_mem hc_corners
    linarith only [habs]
  set qb0 := cL * rl + gl_term + q_extra
  set qb1 := cR * rl + gl_term + q_extra
  set qb_θ := c * rl + gl_term + q_extra
  have hqb_eq : qb_θ = (1 - θ) * qb0 + θ * qb1 := by dsimp [qb_θ, qb0, qb1]; rw [hc_θ]; ring
  have hqb_pos : 0 < qb_θ := by
    rw [hqb_eq]
    by_cases hθ_z : θ = 0
    · subst hθ_z; linarith only [hqb0]
    · have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_z)
      positivity
  have hrem_quad : conservationRemainder P n H c - q_extra * H ^ 2 ≤
      KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2 := by
    unfold conservationRemainder
    have hH_lin : H * (c * k1Moment P + φ * supportGapOmega P) ≤
        |H| * |c * k1Moment P + φ * supportGapOmega P| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hH2 : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
    have hcurv : (c * rl + gl_term) * H ^ 2 ≤
        H ^ 2 * (c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) := by
      have hcρ : c * rl ≤ c * thirdAbsoluteMoment P := mul_le_mul_of_nonneg_left hρ_lo hc_nn
      have h1 : c * rl + gl_term ≤ c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 := by
        linarith only [hcρ, hgl_term]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg H)
      linarith only [hm, mul_comm (c * rl + gl_term) (H ^ 2)]
    have hcA : c * (3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤
        c * A_const := mul_le_mul_of_nonneg_left hA_const hc_nn
    have hfE : fourierRemainderE P n H ≤ KF + sF * |H| := (le_abs_self _).trans hF_rem
    have hlin_H : (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| ≤ lin_θ * |H| :=
      mul_le_mul_of_nonneg_right hlin_c (abs_nonneg H)
    dsimp [qb_θ]
    rw [← hH2]
    linarith only [hH_lin, hcurv, hcA, hfE, hlin_H,
      show |H| * |c * k1Moment P + φ * supportGapOmega P| + sF * |H| =
        (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| by ring]
  have hpeak : KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2 ≤
      KF + c * A_const + lin_θ ^ 2 / (4 * qb_θ) := by
    have hid : KF + c * A_const + lin_θ ^ 2 / (4 * qb_θ) -
        (KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2) =
        qb_θ * (|H| - lin_θ / (2 * qb_θ)) ^ 2 := by
      field_simp [hqb_pos.ne']; ring
    have hsq_nn := mul_nonneg hqb_pos.le (sq_nonneg (|H| - lin_θ / (2 * qb_θ)))
    linarith only [hid, hsq_nn]
  have hcs_quad : lin_θ ^ 2 / (4 * qb_θ) ≤
      (1 - θ) * (lin0 ^ 2 / (4 * qb0)) + θ * (lin1 ^ 2 / (4 * qb1)) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * qb_θ)]
    have hmul : ((1 - θ) * (lin0 ^ 2 / (4 * qb0)) + θ * (lin1 ^ 2 / (4 * qb1))) * (4 * qb_θ) -
        lin_θ ^ 2 =
        θ * (1 - θ) * (lin0 * qb1 - lin1 * qb0) ^ 2 / (qb0 * qb1) := by
      dsimp [lin_θ]; rw [hqb_eq]
      field_simp [hqb0.ne', hqb1.ne']
      ring
    have hnn : 0 ≤ θ * (1 - θ) * (lin0 * qb1 - lin1 * qb0) ^ 2 / (qb0 * qb1) := by positivity
    linarith only [hmul, hnn]
  have haff_eq : KF + c * A_const - (α_ch + β_ch * c) =
      (1 - θ) * (KF + cL * A_const - (α_ch + β_ch * cL)) +
        θ * (KF + cR * A_const - (α_ch + β_ch * cR)) := by
    rw [hc_θ]; ring
  have hm0 := mul_le_mul_of_nonneg_left hbud0 h1mθ0
  have hm1 := mul_le_mul_of_nonneg_left hbud1 hθ0
  linarith only [hrem_quad, hpeak, hcs_quad, haff_eq, hm0, hm1,
    show (1 - θ) * bud_cap + θ * bud_cap = bud_cap by ring]

private theorem evalBoxAllCorners15To19_sound
    {P : ProbabilityMeasure ℝ} {N n : Nat} {H : ℝ}
    {KI : DInterval} {c0Lo ccapS phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS pv pb : SInt}
    (hN25 : 5 ≤ N) (hNn : N ≤ n)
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
    (hevA : evalBoxAllCorners15To19 N KI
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
  let evalOneCorner := evalBoxOneCorner15To19 N KI c40974Hi phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS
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
    dsimp only [evalOneCorner, evalBoxOneCorner15To19] at he1
    obtain ⟨hq_ok, he1⟩ := guard_none_eq_some he1
    rw [Bool.and_eq_true] at hq_ok
    injection he1 with hp_eq
    rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    set linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
    set linTot := SInt.add linHi sfS
    set qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
    set qbLo := SInt.add qLo qExtraS
    have hqLo_pos := sint_blt_zeroG hq_ok.1
    have hqbLo_pos := sint_blt_zeroG hq_ok.2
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
    have h4q_pg := posGuard_mulNat_pt15To19 (by decide : 1 ≤ 4) hqLo_pos
    have h4qb_pg := posGuard_mulNat_pt15To19 (by decide : 1 ≤ 4) hqbLo_pos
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
  change evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS
    kLoS kHiS uloS uhiS AS kfS sfS = some (pv, pb) at hevA
  unfold evalBoxAllCorners15To19 at hevA
  change (match evalOneCorner (ptFA c0Lo), evalOneCorner (ptFA ccapS) with
          | some (v0, b0), some (v1, b1) =>
            if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
              match evalOneCorner splitI with
              | some (vs, bs) =>
                some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
              | none => none
            else
              some (SInt.max v0 v1, SInt.max b0 b1)
          | _, _ => none) = some (pv, pb) at hevA
  cases he0 : evalOneCorner (ptFA c0Lo) with
  | none => rw [he0] at hevA; cases hevA
  | some vb0 =>
  cases he1 : evalOneCorner (ptFA ccapS) with
  | none => rw [he0, he1] at hevA; cases hevA
  | some vb1 =>
    rcases vb0 with ⟨v0, b0⟩; rcases vb1 with ⟨v1, b1⟩
    rw [he0, he1] at hevA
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
      cases hes : evalOneCorner splitI with
      | none => rw [hes] at hevA; cases hevA
      | some vbs =>
        rcases vbs with ⟨vs, bs⟩
        rw [hes] at hevA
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
            exact (conservation_budget_two_corner_bound15To19 hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
              hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
              hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
              (hb0_ok.trans (le_max_left _ _))
              (hb1_ok.trans (le_max_right _ _))).trans (le_max_left _ _)
          · have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
            have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
            have hbs_ok := hps.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c_split)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hsplit_mem.1⟩
            exact conservation_budget_two_corner_bound15To19 hc0_pos.le ⟨hc_lo, hC_le_sp⟩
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
            exact (conservation_budget_two_corner_bound15To19 hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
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
            exact conservation_budget_two_corner_bound15To19 hcsplit_pos ⟨hsp_le_C, hc_le_ccap⟩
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
        exact conservation_budget_two_corner_bound15To19 hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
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
        exact conservation_budget_two_corner_bound15To19 hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
          (hb0_ok.trans (le_max_left _ _))
          (hb1_ok.trans (le_max_right _ _))

theorem evalBox4DI15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt} {box : Box4}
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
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
  unfold evalBox4DI15To19
  by_cases hK_nng : KI.nonnegGuard = true
  · simp only [hK_nng, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hK_lo_nn : 0 ≤ KI.lo.toReal := sint_ble_zeroG hK_nng
    have hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant) :=
      hK_mem.1.trans hK_exc
    have hcore := evalBox4Core15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
      hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
    cases hres : evalBox4Core15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | empty => rw [hres] at hcore; exact hcore
    | fail => trivial
    | ok core =>
      rw [hres] at hcore
      obtain ⟨hN5, hc0_pos, hrl_pos, _, hpb, hpl_eq, hpu_eq,
        hρ, hrl_eq, hM4_Mc, hM5_etac, hgap_i0, hphlo_nn, hφ_mem, hc_le_ccap,
        hk1_mem, hu_mem, hAS_bound, hgl_term, hsl_nn, hf_base, hpf_sound, hqExtra_s⟩ := hcore
      have hn_pos : 0 < n := by omega
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
      have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
      dsimp only
      set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
      set splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
      let evalAll (kfS sfS : SInt) : Option (SInt × SInt) :=
        evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo core.ccapS core.phloS core.rlS
          core.glTermS core.qExtraS core.kLoS core.kHiS core.uloS core.uhiS
          core.AS kfS sfS
      have hevalAll_sound : ∀ kfS sfS pv pb : SInt,
          0 ≤ sfS.toReal →
          |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H| →
          evalAll kfS sfS = some (pv, pb) →
          conservationRemainder P n H (optimalConstant n) ≤ pv.toReal ∧
          ∃ α_ch β_ch : ℝ,
            α_ch + β_ch * optimalConstant n ≤
              (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
            conservationRemainder P n H (optimalConstant n) -
              core.qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ pb.toReal :=
        fun kfS sfS pv pb hsf hf hev =>
          evalBoxAllCorners15To19_sound hN5 hNn hc_ce hc0_pos hc_lo hc_le_ccap hK_lo_nn hK_lo_exc
            hrl_pos hρ.1 hphlo_nn hφ_mem hk1_mem hu_mem hAS_bound hgl_term hsf hf hev
      cases hevBase : evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo core.ccapS core.phloS
          core.rlS core.glTermS core.qExtraS core.kLoS core.kHiS core.uloS core.uhiS
          core.AS core.kfHi core.slopeHi with
      | none => trivial
      | some pvpbBase =>
        rcases pvpbBase with ⟨pvBase, pbBase⟩
        dsimp only
        obtain ⟨hraw_base, hbud_base⟩ :=
          hevalAll_sound core.kfHi core.slopeHi pvBase pbBase hsl_nn hf_base hevBase
        set pvpbFinal : SInt × SInt :=
          match core.pfOpt with
          | none => (pvBase, pbBase)
          | some (pfKf, pfSf) =>
            match evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo core.ccapS core.phloS
                core.rlS core.glTermS core.qExtraS core.kLoS core.kHiS core.uloS core.uhiS
                core.AS pfKf pfSf with
            | some (pvP, pbP) => (SInt.min pvBase pvP, SInt.min pbBase pbP)
            | none => (pvBase, pbBase)
        have hfinal_sound :
            conservationRemainder P n H (optimalConstant n) ≤ pvpbFinal.1.toReal ∧
            ∃ α_ch β_ch : ℝ,
              α_ch + β_ch * optimalConstant n ≤
                (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
              conservationRemainder P n H (optimalConstant n) -
                core.qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤
                pvpbFinal.2.toReal := by
          dsimp only [pvpbFinal]
          cases hpfo : core.pfOpt with
          | none => dsimp only; exact ⟨hraw_base, hbud_base⟩
          | some pfPair =>
            rcases pfPair with ⟨pfKf, pfSf⟩
            dsimp only
            rw [hpfo] at hpf_sound
            cases hevP : evalBoxAllCorners15To19 N KI splitI c40974Hi c0Lo core.ccapS core.phloS
                core.rlS core.glTermS core.qExtraS core.kLoS core.kHiS core.uloS core.uhiS
                core.AS pfKf pfSf with
            | none => dsimp only; exact ⟨hraw_base, hbud_base⟩
            | some pvpbP =>
              rcases pvpbP with ⟨pvP, pbP⟩
              dsimp only
              obtain ⟨hraw_P, hbud_P⟩ :=
                hevalAll_sound pfKf pfSf pvP pbP hpf_sound.1 hpf_sound.2 hevP
              rw [SInt.toReal_min, SInt.toReal_min]
              refine ⟨le_min hraw_base hraw_P, ?_⟩
              rcases le_total pbBase.toReal pbP.toReal with hle | hge
              · rw [min_eq_left hle]; exact hbud_base
              · rw [min_eq_right hge]; exact hbud_P
        set peakVal := pvpbFinal.1
        set peakBud := pvpbFinal.2
        obtain ⟨hraw_peak, α_ch, β_ch, hch_le_exc, hbud_peak⟩ := hfinal_sound
        set licBoundLo := (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA core.rlS))).lo
        by_cases hemp_bud : (SInt.blt peakBud SInt.zero && SInt.blt peakVal licBoundLo) = true
        · simp only [hemp_bud, ↓reduceIte]
          rw [Bool.and_eq_true] at hemp_bud
          have hpb_neg := sint_blt_negG hemp_bud.1
          have hpv_lt := (SInt.blt_iff_toReal_lt _ _).mp hemp_bud.2
          have hlic_le : licBoundLo.toReal ≤
              (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
            have hm := (DInterval.mem_mulNat N
              (DInterval.mem_mul (ptFA_mem c0Lo) (ptFA_mem core.rlS))).1
            have h1 : c0Lo.toReal * core.rlS.toReal ≤
                optimalConstant n * thirdAbsoluteMoment P :=
              mul_le_mul hc_lo hρ.1 hrl_pos.le (hc0_pos.le.trans hc_lo)
            have h2 := mul_le_mul hNn_real h1 (mul_nonneg hc0_pos.le hrl_pos.le) hnR_pos.le
            linarith only [hm, h2]
          have hfirst : conservationRemainder P n H (optimalConstant n) <
              (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P :=
            (hraw_peak.trans_lt hpv_lt).trans_le hlic_le
          have hbud_ge := hqExtra_s hfirst
          have hD_term_nn : 0 ≤ (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
            positivity [hP.supportGapDefect_nonneg]
          linarith only [hpb_neg, hbud_peak, hch_le_exc, hbud_ge, hD_term_nn]
        · simp only [hemp_bud, Bool.false_eq_true, ↓reduceIte]
          rw [hpl_eq, hpu_eq, hrl_eq]
          refine ⟨hraw_peak, ?_, hpb, hρ, hM4_Mc, hM5_etac, hgap_i0⟩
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
              linarith only [mul_le_mul_of_nonneg_left hcρ hnR_pos.le]
            linarith only [hraw_peak, hraw_25, h1, h2, h3]
          have hbud_ge := hqExtra_s hfirst
          have h997_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ peakBud.toReal := by
            linarith only [hbud_ge, hch_le_exc, hbud_peak]
          have hfac_mem : (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩).mem
              (15000 / (997 * (N : ℝ))) := by
            have hm := DInterval.mem_ofURat (q := ⟨15000, Nat.mul 997 N⟩)
              (by dsimp [URat.valid, Nat.mul]; exact Nat.ble_eq_true_of_le (by omega))
            unfold URat.toReal at hm
            simp only [Nat.mul_eq] at hm; push_cast at hm; exact hm
          have hd_di := (DInterval.mem_mul hfac_mem (ptFA_mem peakBud)).2
          have hND_le : (n : ℝ) * supportGapDefect P ≤
              (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) := by
            have hid : (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) =
                (15000 / 997 : ℝ) * peakBud.toReal := by
              field_simp [hNR_pos.ne']
            rw [hid]; linarith only [h997_le]
          exact hND_le.trans (mul_le_mul_of_nonneg_left hd_di hNR_pos.le)
  · simp only [hK_nng, Bool.not_false, ↓reduceIte]

private theorem checkInitTree15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS box tr = true →
      conservationRemainder P n H (optimalConstant n) ≤ rawTargetS.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dTargetS.toReal
  | .leafEmpty, box, hmem, htr => by
      unfold checkInitTree15To19 at htr
      have hev := evalBox4DI15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkInitTree15To19 at htr
      have hev := evalBox4DI15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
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
      unfold checkInitTree15To19 at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkInitTree15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 left hmL htr.1
        · exact checkInitTree15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 right hmR htr.2

private theorem checkInitExportTree15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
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
      unfold checkInitExportTree15To19 at htr
      have hev := evalBox4DI15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkInitExportTree15To19 at htr
      have hev := evalBox4DI15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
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
      unfold checkInitExportTree15To19 at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkInitExportTree15To19_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 left hmL htr.1
        · exact checkInitExportTree15To19_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 right hmR htr.2

private theorem checkInitStage15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {hcCapSOpt : Option SInt} {root : Box4} {curRaw curD nextRaw nextD : Option URat}
    {st : FiniteInitStageSpec}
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
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hcur : StageCurSound N n P H curRaw curD)
    (hst : checkInitStage15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (nextRaw, nextD)) :
    StageCurSound N n P H nextRaw nextD := by
  unfold checkInitStage15To19 at hst
  obtain ⟨htgt_ok, hst⟩ := guard_none_eq_some hst
  simp only [Bool.and_eq_true] at htgt_ok
  rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
  have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
  have hraw_eq : stageOkRawIn st.rawIn curRaw N = evalOkRawIn st.rawIn curRaw N := rfl
  have hd_eq : stageOkDIn st.dIn curD = evalOkDIn st.dIn curD := rfl
  rw [hraw_eq, hd_eq] at hst
  rcases hokR : evalOkRawIn st.rawIn curRaw N with _ | rawInOpt
  · rw [hokR] at hst; cases hst
  rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
  · rw [hokR, hokD] at hst; cases hst
  rw [hokR, hokD] at hst
  have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
  have hdIn_ok := evalOkDIn_sound hcur.2 hokD
  obtain ⟨htr_ok, hst3⟩ := guard_pos_eq_some hst
  have hp_eq := Option.some.inj hst3
  rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
  obtain ⟨hr_out, hd_out⟩ := checkInitTree15To19_sound hP hNn hatt hc_ce hK_mem hK_exc
    hc_lo hc_hi hRneg_mem hRpos_mem hRmax_mem hsupp
    hrawIn_ok hdIn_ok hhc_cap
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
      dsimp only [stageNextRaw]; split_ifs with hle
      · exact hcurR
      · exact ⟨hrT_v, hrT_25, hr_tgt⟩
  · cases hcD : curD with
    | none => exact ⟨hdT_v, hd_tgt⟩
    | some dC =>
      have hcurD := hcur.2; rw [hcD] at hcurD
      dsimp only [stageNextD]; split_ifs with hle
      · exact hcurD
      · exact ⟨hdT_v, hd_tgt⟩

private theorem checkInitStageList15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {hcCapSOpt : Option SInt} {root : Box4}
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
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    ∀ (stages : List FiniteInitStageSpec) {curRaw curD outRaw outD : Option URat},
      StageCurSound N n P H curRaw curD →
      checkInitStageList15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD stages =
        some (outRaw, outD) →
      StageCurSound N n P H outRaw outD
  | [], _, _, _, _, hcur, h => by
      simp only [checkInitStageList15To19, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hcur
  | st :: rest, curRaw, curD, outRaw, outD, hcur, h => by
      unfold checkInitStageList15To19 at h
      cases hst : checkInitStage15To19 N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rcases nxt with ⟨nextRaw, nextD⟩
        rw [hst] at h
        have hnxt := checkInitStage15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc_cap hroot hcur hst
        exact checkInitStageList15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc_cap hroot rest hnxt h

/-- **Complete real soundness of `checkInitChain15To19 ch hcCapOpt = true`.** -/
theorem checkInitChain15To19_sound {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    (hch : checkInitChain15To19 ch hcCapOpt = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal) :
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
  unfold checkInitChain15To19 initChainHeaderOk15To19 at hch
  rw [Bool.and_eq_true] at hch
  obtain ⟨hhdr, hbody⟩ := hch
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc_pos_b, hN25_b⟩, hK_v⟩, hrN_p⟩, hrP_p⟩, hcap_p⟩, _⟩, _⟩, hroot_b⟩, hall_exp⟩
  have hN25 : 5 ≤ ch.N := Nat.le_of_ble_eq_true hN25_b
  have hhcS_sound : HcCapSSound P n (hcCapSOptOf hcCapOpt) :=
    hcCapSSound_of_hcCapSound hhc_pos_b hhc_cap
  have hrN_v := URat.valid_of_pos hrN_p
  have hrP_v := URat.valid_of_pos hrP_p
  have hcap_v := URat.valid_of_pos hcap_p
  let KI := DInterval.ofURat ch.K
  let RnegI := DInterval.ofURat ch.rNeg
  let RposI := DInterval.ofURat ch.rPos
  let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
  let RmaxI := DInterval.ofURat RmaxUR
  let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
  let capHi := (DInterval.ofURat ch.cap).hi
  let hcCapSOpt := hcCapSOptOf hcCapOpt
  have hK_mem : KI.mem ch.K.toReal := DInterval.mem_ofURat hK_v
  have hRneg_mem : RnegI.mem ch.rNeg.toReal := DInterval.mem_ofURat hrN_v
  have hRpos_mem : RposI.mem ch.rPos.toReal := DInterval.mem_ofURat hrP_v
  have hRmax_mem : RmaxI.mem (max ch.rNeg.toReal ch.rPos.toReal) := by
    dsimp [RmaxI, RmaxUR]; split_ifs with hle
    · rw [max_eq_left (URat.toReal_le_of_leVal hrP_v hrN_v hle)]; exact hRneg_mem
    · have hge : ch.rNeg.toReal ≤ ch.rPos.toReal := by
        by_contra hgt
        exact hle ((urat_leVal_iff_toReal_le hrP_v hrN_v).mpr (not_le.mp hgt).le)
      rw [max_eq_right hge]; exact hRpos_mem
  have hc0_le : c0Lo.toReal ≤ optimalConstant n := by
    have h4097 : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
    have hdi := (DInterval.mem_add h4097 (DInterval.mem_divNat hK_mem (by omega : 1 ≤ ch.N))).1
    linarith only [hdi, certConstCE_lower, hc_lo_K]
  have hcap_ge : optimalConstant n ≤ capHi.toReal :=
    hc_cap.trans (DInterval.mem_ofURat hcap_v).2
  obtain ⟨_, hroot_mem⟩ := checkMomentRootBox15To19_sound hroot_b hP hρ_root
  have hbody := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
    (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim hbody)))))))
  cases hlist : checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
  | none => rw [hlist] at hbody; cases hbody
  | some curPair =>
    rcases curPair with ⟨curRaw, curD⟩
    rw [hlist] at hbody
    have hcur := checkInitStageList15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc0_le hcap_ge
      hRneg_mem hRpos_mem hRmax_mem hsupp hhcS_sound hroot_mem ch.stages ⟨trivial, trivial⟩ hlist
    let st := ch.finalStage
    have hbody := letFun_eq_elim hbody
    obtain ⟨htgt_ok, hbody⟩ := guard_false_eq_true hbody
    simp only [Bool.and_eq_true] at htgt_ok
    rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
    have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
    have hraw_eq : stageOkRawIn st.rawIn curRaw ch.N = evalOkRawIn st.rawIn curRaw ch.N := rfl
    have hd_eq : stageOkDIn st.dIn curD = evalOkDIn st.dIn curD := rfl
    rw [hraw_eq, hd_eq] at hbody
    rcases hokR : evalOkRawIn st.rawIn curRaw ch.N with _ | rawInOpt
    · rw [hokR] at hbody; cases hbody
    rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
    · rw [hokR, hokD] at hbody; cases hbody
    rw [hokR, hokD] at hbody
    have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
    have hdIn_ok := evalOkDIn_sound hcur.2 hokD
    obtain ⟨hr_out, hd_out, hpanels⟩ := checkInitExportTree15To19_sound hall_exp hP hNn hatt hc_ce
      hK_mem hK_exc hc0_le hcap_ge hRneg_mem hRpos_mem hRmax_mem hsupp
      hrawIn_ok hdIn_ok hhcS_sound
      ((DInterval.mem_ofURat hrT_v).1.trans hrT_25) st.tree hroot_mem hbody
    exact ⟨hrT_v, hdT_v, hrT_25,
      hr_out.trans (DInterval.mem_ofURat hrT_v).1,
      hd_out.trans (mul_le_mul_of_nonneg_left (DInterval.mem_ofURat hdT_v).1 (Nat.cast_nonneg ch.N)),
      hpanels⟩

private theorem evalBox4ExtraLeaf15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {extraExports : List (Nat × PanelExtraExport15To19)} {box : Box4}
    (hall_ex : extraExports.all (fun (k, e) => Nat.blt k 100 && e.valid) = true)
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hfirst : conservationRemainder P n H (optimalConstant n) <
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hchk : evalBox4ExtraLeaf15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      extraExports box = true) :
    ∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ ex : PanelExtraExport15To19,
        lookupPanelExtraExport15To19 j extraExports = some ex ∧
        ex.valid = true ∧
        thirdAbsoluteMoment P ∈ Icc ex.rlLo.toReal ex.ruHi.toReal ∧
        signedSecondMoment P ∈ Icc ex.blLo.toReal ex.buHi.toReal ∧
        thirdSignedMoment P ∈ Icc ex.glLo.toReal ex.guHi.toReal ∧
        |H| ≤ ex.hHi.toReal := by
  unfold evalBox4ExtraLeaf15To19 at hchk
  have hcore := evalBox4Core15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
    hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
  cases hres : evalBox4Core15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
  | empty => rw [hres] at hcore; exact False.elim hcore
  | fail => rw [hres] at hchk; cases hchk
  | ok core =>
    rw [hres] at hcore hchk
    obtain ⟨hN5, hc0_pos, _, hbox_v, hpb, _, _,
      hρ, _, _, _, _, hphlo_nn, hφ_mem, hc_le_ccap,
      hk1_mem, hu_mem, hAS_bound, hgl_term, hsl_nn, hf_base, hpf_sound, hqExtra_s⟩ := hcore
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrem_nn : 0 ≤ conservationRemainder P n H (optimalConstant n) - core.qExtraS.toReal * H ^ 2 := by
      have h1 : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
        mul_nonneg (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce)) hP.thirdAbsoluteMoment_pos.le
      have h2 : 0 ≤ (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
        positivity [hP.supportGapDefect_nonneg]
      linarith only [h1, h2, hqExtra_s hfirst]
    intro j hj100 hp_j
    obtain ⟨ex, hlk, hexV, hrl_ex, hru_ex, hbl_ex, hbu_ex, hgl_ex, hgu_ex, hh_chk⟩ :=
      checkLeafExtraExportsAux_sound 99 0 (Nat.zero_le j) (by omega) hpb hp_j
        hbox_v hall_ex hchk
    have hhV : ex.hHi.valid = true := by
      simp only [PanelExtraExport15To19.valid, Bool.and_eq_true] at hexV
      exact hexV.1.2
    rw [Bool.or_eq_true] at hh_chk
    have hH_le_lo : |H| ≤ (DInterval.ofURat ex.hHi).lo.toReal := by
      rcases hh_chk with hbase | hpf
      · exact checkTwoCornerHHiSInt_sound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsl_nn hf_base hAS_bound hρ.1 hgl_term hrem_nn hbase
      · cases hpfo : core.pfOpt with
        | none => rw [hpfo] at hpf; cases hpf
        | some pfPair =>
          rcases pfPair with ⟨pfKf, pfSf⟩
          rw [hpfo] at hpf hpf_sound
          exact checkTwoCornerHHiSInt_sound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
            hphlo_nn hφ_mem hk1_mem hu_mem hpf_sound.1 hpf_sound.2 hAS_bound hρ.1 hgl_term
            hrem_nn hpf
    exact ⟨ex, hlk, hexV,
      ⟨hrl_ex.trans hmem.1.1, hmem.1.2.trans hru_ex⟩,
      ⟨hbl_ex.trans hmem.2.1.1, hmem.2.1.2.trans hbu_ex⟩,
      ⟨hgl_ex.trans hmem.2.2.1.1, hmem.2.2.1.2.trans hgu_ex⟩,
      hH_le_lo.trans (DInterval.mem_ofURat hhV).1⟩

private theorem checkExtraExportTree15To19_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt}
    {panelExports : List (Nat × PanelBoxExport)}
    {extraExports : List (Nat × PanelExtraExport15To19)}
    (hall_ex : extraExports.all (fun (k, e) => Nat.blt k 100 && e.valid) = true)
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
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hfirst : conservationRemainder P n H (optimalConstant n) <
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkInitExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports box tr = true →
      checkExtraExportTree15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        extraExports box tr = true →
      ∀ j : ℕ, j < 100 →
        (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
        ∃ ex : PanelExtraExport15To19,
          lookupPanelExtraExport15To19 j extraExports = some ex ∧
          ex.valid = true ∧
          thirdAbsoluteMoment P ∈ Icc ex.rlLo.toReal ex.ruHi.toReal ∧
          signedSecondMoment P ∈ Icc ex.blLo.toReal ex.buHi.toReal ∧
          thirdSignedMoment P ∈ Icc ex.glLo.toReal ex.guHi.toReal ∧
          |H| ≤ ex.hHi.toReal
  | .leafEmpty, box, hmem, htr0, _ => by
      unfold checkInitExportTree15To19 at htr0
      have hev := evalBox4DI15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalBox4DI15To19 N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box <;>
        simp [hres] at htr0 hev
  | .leafOk, box, hmem, _, htr =>
      evalBox4ExtraLeaf15To19_sound hall_ex hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hfirst hmem htr
  | .split axis mid left right, box, hmem, htr0, htr => by
      unfold checkInitExportTree15To19 at htr0
      unfold checkExtraExportTree15To19 at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr0
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr0 htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkExtraExportTree15To19_sound hall_ex hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hfirst left hmL htr0.1 htr.1
        · exact checkExtraExportTree15To19_sound hall_ex hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hfirst right hmR htr0.2 htr.2

/-- Soundness of `checkInitExtraExports15To19` when paired with `checkInitChain15To19`. -/
theorem checkInitExtraExports15To19_sound
    {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    {extraExports : List (Nat × PanelExtraExport15To19)}
    (hch : checkInitChain15To19 ch hcCapOpt = true)
    (hex : checkInitExtraExports15To19 ch hcCapOpt extraExports = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal) :
    ∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ ex : PanelExtraExport15To19,
        lookupPanelExtraExport15To19 j extraExports = some ex ∧
        ex.valid = true ∧
        thirdAbsoluteMoment P ∈ Icc ex.rlLo.toReal ex.ruHi.toReal ∧
        signedSecondMoment P ∈ Icc ex.blLo.toReal ex.buHi.toReal ∧
        thirdSignedMoment P ∈ Icc ex.glLo.toReal ex.guHi.toReal ∧
        |H| ≤ ex.hHi.toReal := by
  obtain ⟨_, _, hrT_25, hr_out, _, _⟩ := checkInitChain15To19_sound hch hP hNn hatt hc_ce
    hc_lo_K hK_exc hc_cap hhc_cap hρ_root hsupp
  unfold checkInitChain15To19 initChainHeaderOk15To19 at hch
  rw [Bool.and_eq_true] at hch
  obtain ⟨hhdr, hbody⟩ := hch
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc_pos_b, hN5_b⟩, hK_v⟩, hrN_p⟩, hrP_p⟩, hcap_p⟩, _⟩, _⟩, hroot_b⟩, _⟩
  have hN5 : 5 ≤ ch.N := Nat.le_of_ble_eq_true hN5_b
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hNn_real : (ch.N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hfirst : conservationRemainder P n H (optimalConstant n) <
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
    have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
    have h1 : (2 / 5 : ℝ) * (ch.N : ℝ) ≤ (2 / 5 : ℝ) * (n : ℝ) := by linarith only [hNn_real]
    have h2 : (2 / 5 : ℝ) * (n : ℝ) < (n : ℝ) * esseenConstant := by nlinarith only [hnR_pos, hce_gt]
    have h3 : (n : ℝ) * esseenConstant ≤ (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
      have hcρ : esseenConstant ≤ optimalConstant n * thirdAbsoluteMoment P := by
        have hes_nn : 0 ≤ esseenConstant := by linarith only [hce_gt]
        nlinarith only [hc_ce, hP.thirdAbsoluteMoment_ge_one, hes_nn]
      linarith only [mul_le_mul_of_nonneg_left hcρ hnR_pos.le]
    linarith only [hr_out, hrT_25, h1, h2, h3]
  have hhcS_sound : HcCapSSound P n (hcCapSOptOf hcCapOpt) :=
    hcCapSSound_of_hcCapSound hhc_pos_b hhc_cap
  have hrN_v := URat.valid_of_pos hrN_p
  have hrP_v := URat.valid_of_pos hrP_p
  have hcap_v := URat.valid_of_pos hcap_p
  let KI := DInterval.ofURat ch.K
  let RnegI := DInterval.ofURat ch.rNeg
  let RposI := DInterval.ofURat ch.rPos
  let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
  let RmaxI := DInterval.ofURat RmaxUR
  let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
  let capHi := (DInterval.ofURat ch.cap).hi
  let hcCapSOpt := hcCapSOptOf hcCapOpt
  have hK_mem : KI.mem ch.K.toReal := DInterval.mem_ofURat hK_v
  have hRneg_mem : RnegI.mem ch.rNeg.toReal := DInterval.mem_ofURat hrN_v
  have hRpos_mem : RposI.mem ch.rPos.toReal := DInterval.mem_ofURat hrP_v
  have hRmax_mem : RmaxI.mem (max ch.rNeg.toReal ch.rPos.toReal) := by
    dsimp [RmaxI, RmaxUR]; split_ifs with hle
    · rw [max_eq_left (URat.toReal_le_of_leVal hrP_v hrN_v hle)]; exact hRneg_mem
    · have hge : ch.rNeg.toReal ≤ ch.rPos.toReal := by
        by_contra hgt
        exact hle ((urat_leVal_iff_toReal_le hrP_v hrN_v).mpr (not_le.mp hgt).le)
      rw [max_eq_right hge]; exact hRpos_mem
  have hc0_le : c0Lo.toReal ≤ optimalConstant n := by
    have h4097 : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
    have hdi := (DInterval.mem_add h4097 (DInterval.mem_divNat hK_mem (by omega : 1 ≤ ch.N))).1
    linarith only [hdi, certConstCE_lower, hc_lo_K]
  have hcap_ge : optimalConstant n ≤ capHi.toReal :=
    hc_cap.trans (DInterval.mem_ofURat hcap_v).2
  obtain ⟨_, hroot_mem⟩ := checkMomentRootBox15To19_sound hroot_b hP hρ_root
  unfold checkInitExtraExports15To19 at hex
  rw [Bool.and_eq_true] at hex
  obtain ⟨hall_ex, hex_body⟩ := hex
  have hbody := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
    (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim hbody)))))))
  have hex_body := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
    (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim hex_body)))))))
  cases hlist : checkInitStageList15To19 ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
  | none => rw [hlist] at hbody; cases hbody
  | some curPair =>
    rcases curPair with ⟨curRaw, curD⟩
    rw [hlist] at hbody hex_body
    have hcur := checkInitStageList15To19_sound hP hNn hatt hc_ce hK_mem hK_exc hc0_le hcap_ge
      hRneg_mem hRpos_mem hRmax_mem hsupp hhcS_sound hroot_mem ch.stages ⟨trivial, trivial⟩ hlist
    let st := ch.finalStage
    have hbody := letFun_eq_elim hbody
    obtain ⟨_, hbody⟩ := guard_false_eq_true hbody
    have hex_body := letFun_eq_elim hex_body
    have hraw_eq : stageOkRawIn st.rawIn curRaw ch.N = evalOkRawIn st.rawIn curRaw ch.N := rfl
    have hd_eq : stageOkDIn st.dIn curD = evalOkDIn st.dIn curD := rfl
    rw [hraw_eq, hd_eq] at hbody hex_body
    rcases hokR : evalOkRawIn st.rawIn curRaw ch.N with _ | rawInOpt
    · rw [hokR] at hbody; cases hbody
    rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
    · rw [hokR, hokD] at hbody; cases hbody
    rw [hokR, hokD] at hbody hex_body
    have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
    have hdIn_ok := evalOkDIn_sound hcur.2 hokD
    exact checkExtraExportTree15To19_sound hall_ex hP hNn hatt hc_ce hK_mem hK_exc hc0_le hcap_ge
      hRneg_mem hRpos_mem hRmax_mem hsupp hrawIn_ok hdIn_ok hhcS_sound hfirst
      st.tree hroot_mem hbody hex_body

/-! ## 2. Unrestricted Positive Support Radius `0 < c.R` (`sqrtValidAtPos`) -/

/-- General positive-radius validity check `0 < c.R` for `CentralSqrtCert` against `c : Floor47Cell`,
lifting the `2 ≤ c.R` guard of `sqrtValidAt` while retaining all `L3, L4, L5` pricing inequalities
at the actual cell radius `c.R`. -/
def sqrtValidAtPos (c : Floor47Cell) (s : CentralSqrtCert) : Bool :=
  decide (0 < c.R) && sqrtValidAt { c with R := max c.R 2 } s &&
  (let vStar := max 1 (max s.vPos s.vNeg)
   let rB_pl := (1 - 2 * s.sLo) / s.sLo_lo
   let skewB := (1 - 2 * c.pl) / s.sLo_lo
   let L3 := c.R + 2 * vStar
   let L4 := c.R ^ 2 + 2 * c.R * vStar + 3 * vStar ^ 2
   let L5 := c.R ^ 3 + 2 * c.R ^ 2 * vStar + 3 * c.R * vStar ^ 2 + 4 * vStar ^ 3
   decide ((3 / 2 : ℚ) * rB_pl ≤ L3 ∧
     (c.pu ≤ 1 / 2 → (3 / 2 : ℚ) * skewB ≤ L3) ∧
     2 * (1 / s.sLo - 3) ≤ L4 ∧
     2 * ((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo)) ≤ L5))

private theorem gap_endpoints_and_charge_at_pos {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos c s = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    (hAg : (c.al : ℝ) ≤ -g.left) (hBg : (c.bl : ℝ) ≤ g.right) :
    -g.left ≤ (s.vNeg : ℝ) ∧ g.right ≤ (s.vPos : ℝ) ∧
    (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ ((momentCellAt c s).dout : ℝ) := by
  unfold sqrtValidAtPos at hs
  simp only [Bool.and_eq_true] at hs
  exact gap_endpoints_and_charge_at (c := { c with R := max c.R 2 }) hP hs.1.2 hp hD hθ_act g hgL hgR hAg hBg

private theorem cell_P0_le_defect_pos {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos c s = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right) :
    let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
      (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
    (((6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi * dist ^ 2 : ℚ) : ℝ) ≤
      supportGapDefect P := by
  unfold sqrtValidAtPos at hs
  simp only [Bool.and_eq_true] at hs
  exact cell_P0_le_defect (c := { c with R := max c.R 2 }) hP hs.1.2 hp hθ_act g hgL hgR

theorem momentCellAt_encloses_pos {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos c s = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right) :
    MomentEnclosesAt (momentCellAt c s) P := by
  have hs_saved := hs
  unfold sqrtValidAtPos at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hR_pos, hs2⟩, hL3r, hL3g, hL4m, hL5e⟩ := hs
  simp only [sqrtValidAt, decide_eq_true_eq] at hs2
  obtain ⟨hsLo_eq, hsHi_eq, _, hpl0, hplu, hpu1, hsplit, _, hθ0, hθ13, hal0, hbl0, _,
    hsLo0, hsLo_sq, hsHi0, hsHi_sq, hvPos0, hvPos_sq, hvNeg0, hvNeg_sq,
    hm0, hm_sq, _, _, _, _, _, _⟩ := hs2
  let p := (P (Ioi 0) : ℝ)
  have hR0 : (0 : ℝ) ≤ c.R := by exact_mod_cast hR_pos.le
  have hplR : (0 : ℝ) < c.pl := by exact_mod_cast hpl0
  have hpluR : (c.pl : ℝ) ≤ c.pu := by exact_mod_cast hplu
  have hpu1R : (c.pu : ℝ) < 1 := by exact_mod_cast hpu1
  have hθ0R : 0 ≤ (c.theta : ℝ) := by exact_mod_cast hθ0
  have hθ23R : (c.theta : ℝ) ≤ 2 / 3 :=
    (by simpa using (Rat.cast_le (K := ℝ)).2 hθ13 : (c.theta : ℝ) ≤ 1 / 3).trans (by norm_num)
  have hθ1R : (c.theta : ℝ) ≤ 1 := hθ23R.trans (by norm_num)
  have hθ_nn := totalCondVariance_nonneg P
  have hs_le_real := rightExclusion_mul_one_sub_bounds hp
  have hs_le : (s.sLo : ℝ) ≤ p * (1 - p) ∧ p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h1 : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]
        norm_num
    rw [h1, h2]; exact hs_le_real
  have hsLo_pos : 0 < (s.sLo : ℝ) := by
    have h1 : 0 < (c.pl : ℝ) * (1 - (c.pl : ℝ)) := mul_pos hplR (by linarith only [hpluR, hpu1R])
    have h2 : 0 < (c.pu : ℝ) * (1 - (c.pu : ℝ)) := mul_pos (hplR.trans_le hpluR) (sub_pos.mpr hpu1R)
    have hmin : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    rw [hmin]; exact lt_min h1 h2
  have hsLo_le14 : (s.sLo : ℝ) ≤ 1 / 4 := hs_le.1.trans (by nlinarith only [sq_nonneg (p - 1 / 2)])
  have hsHi_le14 : (s.sHi : ℝ) ≤ 1 / 4 := by
    have h1 : (c.pl : ℝ) * (1 - (c.pl : ℝ)) ≤ 1 / 4 := by nlinarith only [sq_nonneg ((c.pl : ℝ) - 1 / 2)]
    have h2 : (c.pu : ℝ) * (1 - (c.pu : ℝ)) ≤ 1 / 4 := by nlinarith only [sq_nonneg ((c.pu : ℝ) - 1 / 2)]
    have h3 : (if c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu then (1 / 4 : ℝ) else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
    have hmax : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]; split_ifs <;> norm_num
    rw [hmax]; exact max_le h1 (max_le h2 h3)
  have hsqrtLo_ge : (s.sLo_lo : ℝ) ≤ Real.sqrt (s.sLo : ℝ) :=
    (Real.le_sqrt (by exact_mod_cast hsLo0.le) hsLo_pos.le).2 (by exact_mod_cast hsLo_sq)
  have hsqrtHi_le : Real.sqrt (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hsHi0.le)).2 (by exact_mod_cast hsHi_sq)
  have hrB := rhoB_mem_Icc_of_s_bounds hsLo_pos hs_le hsHi_le14
    (by exact_mod_cast hsLo0) hsqrtLo_ge hsqrtHi_le
  have hrB_p_ge : (((1 - 2 * s.sHi) / s.sHi_hi : ℚ) : ℝ) ≤ rhoB p := by push_cast; exact hrB.1
  have hrB_p_le : rhoB p ≤ (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by push_cast; exact hrB.2
  have hsLo_le_pl : (s.sLo : ℝ) ≤ (c.pl : ℝ) * (1 - (c.pl : ℝ)) := by rw [hsLo_eq]; push_cast; exact min_le_left _ _
  have hsLo_le_pu : (s.sLo : ℝ) ≤ (c.pu : ℝ) * (1 - (c.pu : ℝ)) := by rw [hsLo_eq]; push_cast; exact min_le_right _ _
  have hsHi_ge_pl : (c.pl : ℝ) * (1 - (c.pl : ℝ)) ≤ (s.sHi : ℝ) := by
    rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]; exact le_max_left _ _
  have hsHi_ge_pu : (c.pu : ℝ) * (1 - (c.pu : ℝ)) ≤ (s.sHi : ℝ) := by
    rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  have hr_gap := hP.thirdAbsoluteMoment_ge_of_centralGap (A := c.al) (B := c.bl)
    (hgap_ae.mono fun x hx hx0 => hx.elim (fun h => by linarith only [h, hgL, hx0]) (fun h => hBg.trans h))
    (hgap_ae.mono fun x hx hx0 => hx.elim (fun h => by linarith only [h, hAg]) (fun h => by linarith only [h, hgR, hx0]))
  have hpow_ge := one_sub_three_halves_mul_le_rpow ⟨hθ_nn, hP.totalCondVariance_lt_one.le⟩
  have hrho_min : ((momentCellAt c s).rmin : ℝ) ≤ thirdAbsoluteMoment P := by
    have hm_eq : (momentCellAt c s).rmin = max 1 ((1 - 2 * s.sHi) / s.sHi_hi -
        max 0 ((3 / 2) * ((1 - 2 * s.sLo) / s.sLo_lo) - 3 * min c.al c.bl) * c.theta) := rfl
    rw [hm_eq]; push_cast only [Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
      Rat.cast_one, Rat.cast_ofNat]
    refine max_le hP.thirdAbsoluteMoment_ge_one ?_
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hplR.trans_le hp.1, hp.2.trans_lt hpu1R⟩
    have h1mp := mul_le_mul_of_nonneg_right hpow_ge (rhoB_pos_of_mem_Ioo hp_ioo).le
    have hcof_le : (3 / 2 : ℝ) * rhoB p - 3 * min (c.al : ℝ) c.bl ≤
        max 0 ((3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) - 3 * min (c.al : ℝ) c.bl) :=
      le_max_of_le_right (by linarith only [hrB_p_le])
    have hmul_th := mul_le_mul_of_nonneg_right hcof_le hθ_nn
    have hmul_th2 := mul_le_mul_of_nonneg_left hθ_act
      (le_max_left (0 : ℝ) ((3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) - 3 * min (c.al : ℝ) c.bl))
    push_cast at hmul_th hmul_th2 hrB_p_ge ⊢
    linarith only [hr_gap, h1mp, hrB_p_ge, hmul_th, hmul_th2]
  have hvPos_r : Real.sqrt ((1 - (c.pl : ℝ)) / c.pl) ≤ (s.vPos : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvPos0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvPos_sq; push_cast at this ⊢; exact this)
  have hvNeg_r : Real.sqrt ((c.pu : ℝ) / (1 - c.pu)) ≤ (s.vNeg : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvNeg0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvNeg_sq; push_cast at this ⊢; exact this)
  let vStarQ : ℚ := max 1 (max s.vPos s.vNeg)
  have hvStar_ae : ∀ x : ℝ, |signMean P x| ≤ (vStarQ : ℝ) := by
    intro x
    have hm := hP.abs_signMean_le_cellStar hplR hpu1R hp x
    have hv1 : Real.sqrt ((1 - (c.pl : ℝ)) / c.pl) ≤ (vStarQ : ℝ) := by
      dsimp only [vStarQ]; push_cast; exact hvPos_r.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hv2 : Real.sqrt ((c.pu : ℝ) / (1 - c.pu)) ≤ (vStarQ : ℝ) := by
      dsimp only [vStarQ]; push_cast; exact hvNeg_r.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact hm.trans (max_le hv1 hv2)
  have hL3_eq : conditionalPricingCeiling 3 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R + 2 * vStarQ : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]
  have hL4_eq : conditionalPricingCeiling 4 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R ^ 2 + 2 * c.R * vStarQ + 3 * vStarQ ^ 2 : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]; ring
  have hL5_eq : conditionalPricingCeiling 5 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R ^ 3 + 2 * c.R ^ 2 * vStarQ + 3 * c.R * vStarQ ^ 2 + 4 * vStarQ ^ 3 : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]; ring
  have hRho_ub : thirdAbsoluteMoment P ≤ ((momentCellAt c s).Rho : ℝ) := by
    have hRho_eq : (momentCellAt c s).Rho =
        (1 - 2 * s.sLo) / s.sLo_lo +
          ((c.R + 2 * vStarQ) - (3 / 2 - c.theta / 2) * ((1 - 2 * s.sLo) / s.sLo_lo)) * c.theta := rfl
    rw [hRho_eq]
    have h3 := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 3) (by norm_num)
      hR0 hS hvStar_ae (isSignClassConst_const 1) (by norm_num) (by norm_num)
    simp only [one_mul] at h3
    rw [integral_sub hP.integrable_abs_cube (integrable_signMean_pow P 3),
      hP.integral_abs_signMean_cube, hL3_eq] at h3
    have ha0 : (0 : ℝ) ≤ (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by
      push_cast; exact div_nonneg (by linarith only [hsLo_le14]) (by exact_mod_cast hsLo0.le)
    have htr := moment_transfer_upper hθ_nn hθ_act hθ1R ha0 hrB_p_le (le_of_abs_le h3)
    have hpos_sens : 0 ≤ ((c.R + 2 * vStarQ : ℚ) : ℝ) -
        (3 / 2 - (c.theta : ℝ) / 2) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by
      have hL3r_R : (3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) ≤
          ((c.R + 2 * vStarQ : ℚ) : ℝ) := by simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL3r
      nlinarith only [hL3r_R, hθ0R, ha0]
    have hmono := mul_le_mul_of_nonneg_left hθ_act hpos_sens
    push_cast at htr hmono ⊢
    exact htr.trans (by linarith only [hmono])
  have hRmin1 : (1 : ℝ) ≤ ((momentCellAt c s).rmin : ℝ) := by
    have h1 : (momentCellAt c s).rmin = max 1 _ := rfl
    rw [h1, Rat.cast_max, Rat.cast_one]; exact le_max_left _ _
  have hbeta : signedSecondMoment P ∈ Icc ((momentCellAt c s).betaLo : ℝ)
      ((momentCellAt c s).betaHi : ℝ) := by
    have hbLo_eq : (momentCellAt c s).betaLo = 1 - 2 * c.pu - 2 * (1 - c.pl) * c.theta := rfl
    have hbHi_eq : (momentCellAt c s).betaHi = 1 - 2 * c.pl + 2 * c.pu * c.theta := rfl
    rw [hbLo_eq, hbHi_eq]
    have hp0 : 0 ≤ p := hplR.le.trans hp.1
    have hp1 : p ≤ 1 := hp.2.trans hpu1R.le
    have hlu := mul_le_mul_of_nonneg_right (sub_le_sub_left hp.1 1) hθ0R
    have hll := mul_le_mul_of_nonneg_right hp.2 hθ0R
    have z1 := mul_le_mul_of_nonneg_left hθ_act (sub_nonneg.mpr hp1)
    have z2 := mul_le_mul_of_nonneg_left hθ_act hp0
    push_cast
    exact ⟨by linarith only [hP.signedSecondMoment_ge, z1, hlu, hp.2],
      by linarith only [hP.signedSecondMoment_le, z2, hll, hp.1]⟩
  have hhalfAbs : halfAbsMean P ∈ Icc ((momentCellAt c s).ml : ℝ)
      ((momentCellAt c s).mu : ℝ) := by
    have hml_eq : (momentCellAt c s).ml = s.mLo := rfl
    have hmu_eq : (momentCellAt c s).mu = s.sHi_hi := rfl
    rw [hml_eq, hmu_eq]
    have hps_pos : 0 < p * (1 - p) := mul_pos (hplR.trans_le hp.1) (sub_pos.mpr (hp.2.trans_lt hpu1R))
    have em := (eq_div_iff hps_pos.ne').mp hP.one_sub_totalCondVariance_eq_halfAbsMean_sq_div
    change (1 - totalCondVariance P) * (p * (1 - p)) = halfAbsMean P ^ 2 at em
    have hml_le : (s.mLo : ℝ) ≤ halfAbsMean P := by
      apply (sq_le_sq₀ (by exact_mod_cast hm0) hP.halfAbsMean_pos.le).1
      have hmsq : (s.mLo : ℝ) ^ 2 ≤ (1 - (c.theta : ℝ)) * (s.sLo : ℝ) := by exact_mod_cast hm_sq
      have hm1 := mul_le_mul (sub_le_sub_left hθ_act 1) hs_le.1 hsLo_pos.le
        (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
      nlinarith only [em, hmsq, hm1]
    have hmu_ge : halfAbsMean P ≤ (s.sHi_hi : ℝ) := by
      apply (sq_le_sq₀ hP.halfAbsMean_pos.le (by exact_mod_cast hsHi0.le)).1
      have hssq : (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) ^ 2 := by exact_mod_cast hsHi_sq
      have h1m_le1 : 1 - totalCondVariance P ≤ 1 := by linarith only [hθ_nn]
      nlinarith only [em, h1m_le1, hs_le.2, hssq, hps_pos]
    exact ⟨hml_le, hmu_ge⟩
  have hgamma : thirdSignedMoment P ∈ Icc ((momentCellAt c s).gl : ℝ)
      ((momentCellAt c s).gu : ℝ) := by
    have hgl_def : (((316 / 100 : ℚ) * (momentCellAt c s).rmin - 3 - c.D : ℚ) : ℝ) ≤
        thirdSignedMoment P := by
      have hdef : supportGapDefect P =
          (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
      have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
        hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
      have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
        (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
      have hrho_mul := mul_le_mul hsq10 hrho_min (by linarith only [hRmin1]) (Real.sqrt_nonneg _)
      push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
    have hgl_cond : (((if c.pu ≤ 1 / 2
        then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi) - (c.R + 2 * s.vNeg) * c.theta
        else ((1 - 2 * c.pu) / s.sLo_lo) - (c.R + 2 * s.vNeg) * c.theta : ℚ) : ℝ)) ≤
        thirdSignedMoment P := by
      by_cases hpu_half : c.pu ≤ 1 / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
        have hpu_halfR : (c.pu : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 hpu_half
        have hh := hP.thirdSignedMoment_ge_cellLower hp.2 hpu_halfR hR0 hS hθ_act hθ1R
        have hpow_le : 1 - (3 / 2 : ℝ) * c.theta ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) :=
          one_sub_three_halves_mul_le_rpow ⟨hθ0R, hθ1R⟩
        have h1m2pu : 0 ≤ 1 - 2 * (c.pu : ℝ) := by linarith only [hpu_halfR]
        have hpu_var_pos : 0 < (c.pu : ℝ) * (1 - (c.pu : ℝ)) :=
          mul_pos (hplR.trans_le hpluR) (sub_pos.mpr hpu1R)
        have hsqrtPu_le : Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) ≤ (s.sHi_hi : ℝ) :=
          (Real.sqrt_le_sqrt hsHi_ge_pu).trans hsqrtHi_le
        have hdiv_le : (1 - 2 * (c.pu : ℝ)) / (s.sHi_hi : ℝ) ≤
            (1 - 2 * (c.pu : ℝ)) / Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) :=
          div_le_div_of_nonneg_left h1m2pu (Real.sqrt_pos.mpr hpu_var_pos) hsqrtPu_le
        have hdiv_nn : 0 ≤ (1 - 2 * (c.pu : ℝ)) / (s.sHi_hi : ℝ) :=
          div_nonneg h1m2pu (by exact_mod_cast hsHi0.le)
        have hmain := mul_le_mul hpow_le hdiv_le hdiv_nn (Real.rpow_nonneg (sub_nonneg.mpr hθ1R) _)
        have hcost : ((c.R : ℝ) + 2 * Real.sqrt ((c.pu : ℝ) / (1 - c.pu))) * (c.theta : ℝ) ≤
            ((c.R : ℝ) + 2 * (s.vNeg : ℝ)) * c.theta :=
          mul_le_mul_of_nonneg_right (by linarith only [hvNeg_r]) hθ0R
        push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
        linarith only [hh, hmain, hcost]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
        have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
        have hpl_halfR : 1 / 2 ≤ (c.pl : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hpl_half
        have hsLo_pu : (s.sLo_lo : ℝ) ≤ Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) :=
          hsqrtLo_ge.trans (Real.sqrt_le_sqrt hsLo_le_pu)
        have hh := hP.thirdSignedMoment_ge_cellLower_of_ge_half hpl_halfR hp.1 hp.2 hpu1R
          hR0 hS hθ_act hθ1R (by exact_mod_cast hsLo0) hsLo_pu hvNeg_r
        push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
        exact hh
    have hgu_rho : thirdSignedMoment P ≤ ((momentCellAt c s).Rho : ℝ) :=
      (le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hRho_ub)
    have hgu_skew : thirdSignedMoment P ≤ (((if c.pu ≤ 1 / 2
        then let skewB := (1 - 2 * c.pl) / s.sLo_lo
          skewB + (c.R + 2 * vStarQ - (3 / 2 - c.theta / 2) * skewB) * c.theta
        else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi) +
          (c.R + 2 * s.vPos) * c.theta : ℚ) : ℝ)) := by
      by_cases hpu_half : c.pu ≤ 1 / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
        have hpu_halfR : (c.pu : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 hpu_half
        have hsLo_pl : (s.sLo_lo : ℝ) ≤ Real.sqrt ((c.pl : ℝ) * (1 - (c.pl : ℝ))) :=
          hsqrtLo_ge.trans (Real.sqrt_le_sqrt hsLo_le_pl)
        have hmonoR : (3 / 2 : ℝ) * ((1 - 2 * (c.pl : ℝ)) / (s.sLo_lo : ℝ)) ≤
            (c.R : ℝ) + 2 * (vStarQ : ℝ) := by
          have hm := (Rat.cast_le (K := ℝ)).2 (hL3g hpu_half)
          dsimp only [vStarQ]; push_cast at hm ⊢; exact hm
        have hh := hP.thirdSignedMoment_le_cellUpper_of_le_half hplR hp.1 hp.2 hpu_halfR
          hR0 hS hvStar_ae hθ_act hθ1R (by exact_mod_cast hsLo0) hsLo_pl hmonoR
        dsimp only at hh
        push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        exact hh
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
        have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
        have hpl_halfR : 1 / 2 ≤ (c.pl : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hpl_half
        have hsHi_pl : Real.sqrt ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ≤ (s.sHi_hi : ℝ) :=
          (Real.sqrt_le_sqrt hsHi_ge_pl).trans hsqrtHi_le
        have hh := hP.thirdSignedMoment_le_cellUpper_of_ge_half hpl_halfR hp.1 hp.2 hpu1R
          hR0 hS hθ_act hθ23R (by exact_mod_cast hsHi0) hsHi_pl hvPos_r
        push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        exact hh
    have hgl : ((momentCellAt c s).gl : ℝ) ≤ thirdSignedMoment P := by
      have hgl_eq : (momentCellAt c s).gl = max _ _ := rfl
      rw [hgl_eq, Rat.cast_max]; exact max_le hgl_cond hgl_def
    have hgu : thirdSignedMoment P ≤ ((momentCellAt c s).gu : ℝ) := by
      have hgu_eq : (momentCellAt c s).gu = min _ _ := rfl
      rw [hgu_eq, Rat.cast_min]; exact le_min hgu_rho hgu_skew
    exact ⟨hgl, hgu⟩
  have habs_gamma : |thirdSignedMoment P| ≤ ((momentCellAt c s).g : ℝ) := by
    have hg_eq : (momentCellAt c s).g = max (-(momentCellAt c s).gl) (momentCellAt c s).gu := rfl
    rw [hg_eq, Rat.cast_max, Rat.cast_neg]
    exact abs_le.mpr
      ⟨by linarith only [hgamma.1, le_max_left (-((momentCellAt c s).gl : ℝ)) ((momentCellAt c s).gu : ℝ)],
       hgamma.2.trans (le_max_right _ _)⟩
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  have hM : fourthMoment P ≤ ((momentCellAt c s).M : ℝ) := by
    have hM_eq : (momentCellAt c s).M =
        min ((1 - c.theta) ^ 2 * (1 / s.sLo - 3) +
            (c.R ^ 2 + 2 * c.R * vStarQ + 3 * vStarQ ^ 2) * c.theta)
          (min (c.R * (momentCellAt c s).Rho)
            (1 + ((c.R + 1) ^ 2 / (c.R + 1 / 2)) * ((momentCellAt c s).Rho - 1))) := rfl
    rw [hM_eq, Rat.cast_min]
    refine le_min ?_ ?_
    · have hm4 : m4Binary (p * (1 - p)) ≤ ((1 / s.sLo - 3 : ℚ) : ℝ) := by
        unfold m4Binary; push_cast
        exact sub_le_sub_right (one_div_le_one_div_of_le hsLo_pos hs_le.1) 3
      have hceil4 : 2 * ((1 / s.sLo - 3 : ℚ) : ℝ) ≤
          conditionalPricingCeiling 4 (vStarQ : ℝ) (c.R : ℝ) := by
        rw [hL4_eq]; simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL4m
      have hcu := hP.fourthMoment_le_cellUpper hR0 hS hvStar_ae hm4 hceil4 hθ_act
      rw [hL4_eq] at hcu; push_cast at hcu ⊢; exact hcu
    · have hrad := hP.fourthMoment_le_compensatedRadialM4 hS hRho_ub
      unfold compensatedRadialM4 at hrad
      push_cast; exact hrad
  have heta : fifthAbsoluteMoment P ≤ ((momentCellAt c s).eta : ℝ) := by
    have heta_eq : (momentCellAt c s).eta =
        min ((1 - c.theta) ^ 2 * ((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo)) +
            (c.R ^ 3 + 2 * c.R ^ 2 * vStarQ + 3 * c.R * vStarQ ^ 2 + 4 * vStarQ ^ 3) * c.theta)
          (min (c.R * (momentCellAt c s).M)
            (min (c.R * min (c.R * (momentCellAt c s).Rho)
                (1 + ((c.R + 1) ^ 2 / (c.R + 1 / 2)) * ((momentCellAt c s).Rho - 1)))
              (1 + ((c.R ^ 3 + 2 * c.R ^ 2 + 3 * c.R + 3 / 2) / (c.R + 1 / 2)) *
                ((momentCellAt c s).Rho - 1)))) := rfl
    rw [heta_eq, Rat.cast_min, Rat.cast_min]
    refine le_min ?_ (le_min ?_ ?_)
    · have hs_mem : p * (1 - p) ∈ Ioc (0 : ℝ) (1 / 4) :=
        ⟨hsLo_pos.trans_le hs_le.1, hs_le.2.trans hsHi_le14⟩
      have hsLo_mem : (s.sLo : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hsLo_pos, hsLo_le14⟩
      have he5_anti := strictAntiOn_e5Binary.antitoneOn hsLo_mem hs_mem hs_le.1
      have he5_lo : e5Binary (s.sLo : ℝ) ≤
          (((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo) : ℚ) : ℝ) := by
        unfold e5Binary; rw [rpow_three_halves_eq_mul_sqrt hsLo_pos.le]; push_cast
        exact div_le_div_of_nonneg_left (by nlinarith only [hsLo_pos, hsLo_le14])
          (mul_pos hsLo_pos (by exact_mod_cast hsLo0))
          (mul_le_mul_of_nonneg_left hsqrtLo_ge hsLo_pos.le)
      have hceil5 : 2 * (((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo) : ℚ) : ℝ) ≤
          conditionalPricingCeiling 5 (vStarQ : ℝ) (c.R : ℝ) := by
        rw [hL5_eq]; simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL5e
      have hcu := hP.fifthAbsoluteMoment_le_cellUpper hR0 hS hvStar_ae
        (he5_anti.trans he5_lo) hceil5 hθ_act
      rw [hL5_eq] at hcu; push_cast at hcu ⊢; exact hcu
    · have h5_le_4 : fifthAbsoluteMoment P ≤ (c.R : ℝ) * fourthMoment P := by
        unfold fifthAbsoluteMoment fourthMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h5 (h4.const_mul _) ?_
        filter_upwards [hS] with x hx
        have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
          rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
        rw [hx5]; exact mul_le_mul_of_nonneg_right hx (by positivity)
      push_cast; exact h5_le_4.trans (mul_le_mul_of_nonneg_left hM hR0)
    · have hrad := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hS hRho_ub
      unfold compensatedRadialM5 compensatedRadialM4 at hrad
      push_cast; exact hrad
  obtain ⟨hA_le, hB_le, hdout_le⟩ :=
    gap_endpoints_and_charge_at_pos hP hs_saved hp hD hθ_act g hgL hgR hAg hBg
  have homega : supportGapOmega P ∈ Icc ((momentCellAt c s).ulo : ℝ)
      ((momentCellAt c s).uhi : ℝ) := by
    have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
    let gammaLQ : ℚ := max 0 (max (momentCellAt c s).gl (-(momentCellAt c s).gu))
    have h4_ge_gl : 1 + (gammaLQ : ℝ) ^ 2 ≤ fourthMoment P := by
      have h1g := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
      have hγL_abs : (gammaLQ : ℝ) ≤ |thirdSignedMoment P| := by
        dsimp only [gammaLQ]; push_cast
        refine max_le (abs_nonneg _) (max_le ?_ ?_)
        · exact hgamma.1.trans (le_abs_self _)
        · exact (neg_le_neg hgamma.2).trans (neg_le_abs _)
      have hγL_nn : 0 ≤ (gammaLQ : ℝ) := by dsimp only [gammaLQ]; push_cast; exact le_max_left _ _
      have hsq : (gammaLQ : ℝ) ^ 2 ≤ thirdSignedMoment P ^ 2 := by
        rw [← sq_abs (thirdSignedMoment P)]
        exact (sq_le_sq₀ hγL_nn (abs_nonneg _)).2 hγL_abs
      linarith only [h1g, hsq]
    have h4_ge_rmin : ((momentCellAt c s).rmin : ℝ) ^ 2 ≤ fourthMoment P := by
      have hsq : ((momentCellAt c s).rmin : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
        (sq_le_sq₀ (by linarith only [hRmin1]) hP.thirdAbsoluteMoment_pos.le).2 hrho_min
      linarith only [hsq, hP.fourthMoment_sub_rho_sq_nonneg h4]
    have hm4_lo : ((max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) ≤
        fourthMoment P := by push_cast; exact max_le h4_ge_rmin h4_ge_gl
    let G := boundedSupportGaps P
    let F := G.restrict {i | i ≠ g}
    let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
    have hsplit_sum : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
      split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
    have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
      fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
    have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
        (F.restrict s_posᶜ).v i ≤ g.left := by
      intro i
      refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
      rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
      · exact hh
      · exact False.elim (i.property hh)
    have hout_charge := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
      (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
    dsimp only at hout_charge
    have hcent_eq : G.charge1 g = halfAbsMean P * centralGapP1 (-g.left) g.right := by
      simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
        (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).1
    have hAg_mem : -g.left ∈ Icc (c.al : ℝ) (s.vNeg : ℝ) := ⟨hAg, hA_le⟩
    have hBg_mem : g.right ∈ Icc (c.bl : ℝ) (s.vPos : ℝ) := ⟨hBg, hB_le⟩
    have halR : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
    have hblR : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
    have hP1_lo := centralGapP1_ge_rect_min halR hblR hAg_mem hBg_mem
    have hP1_hi := centralGapP1_le_clipped_max halR hblR hAg_mem hBg_mem
    let p1 (A B : ℚ) : ℚ := B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6
    have hp1_eq : ∀ A B : ℚ, ((p1 A B : ℚ) : ℝ) = centralGapP1 (A : ℝ) (B : ℝ) := by
      intro A B; dsimp only [p1]; unfold centralGapP1; push_cast; ring
    let j1_c_loQ : ℚ := min (p1 c.al c.bl) (p1 s.vNeg c.bl)
    let j1_c_hiQ : ℚ := p1 (min (max s.vPos c.al) s.vNeg) s.vPos
    have hj1c_lo : (j1_c_loQ : ℝ) ≤ centralGapP1 (-g.left) g.right := by
      dsimp only [j1_c_loQ]; rw [Rat.cast_min, hp1_eq, hp1_eq]; exact hP1_lo
    have hj1c_hi : centralGapP1 (-g.left) g.right ≤ (j1_c_hiQ : ℝ) := by
      dsimp only [j1_c_hiQ]
      have : ((min (max s.vPos c.al) s.vNeg : ℚ) : ℝ) = min (max (s.vPos : ℝ) c.al) s.vNeg := by
        push_cast only [Rat.cast_min, Rat.cast_max]
      rw [hp1_eq, this]; exact hP1_hi
    have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
    have hml_eq : ((momentCellAt c s).ml : ℝ) = s.mLo := rfl
    have hmu_eq : ((momentCellAt c s).mu : ℝ) = s.sHi_hi := rfl
    have hcent_lo : min ((s.mLo : ℝ) * j1_c_loQ) ((s.sHi_hi : ℝ) * j1_c_loQ) ≤ G.charge1 g := by
      rw [hcent_eq]
      rcases le_total 0 (j1_c_loQ : ℝ) with hc0 | hc0
      · exact (min_le_left _ _).trans (mul_le_mul (by rw [← hml_eq]; exact hhalfAbs.1) hj1c_lo hc0 hm_nn)
      · exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_right (by rw [← hmu_eq]; exact hhalfAbs.2) hc0).trans
            (mul_le_mul_of_nonneg_left hj1c_lo hm_nn))
    have hcent_hi : G.charge1 g ≤ max 0 ((s.sHi_hi : ℝ) * j1_c_hiQ) := by
      rw [hcent_eq]
      rcases le_total 0 (centralGapP1 (-g.left) g.right) with hp10 | hp10
      · exact (mul_le_mul (by rw [← hmu_eq]; exact hhalfAbs.2) hj1c_hi hp10
          (by exact_mod_cast hsHi0.le)).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hm_nn hp10).trans (le_max_left _ _)
    have hJ1_def : supportGapJ1 P = G.J1 := rfl
    have hJ1_bd := hP.supportGapJ1_bounds h4
    have hJ1_lo : ((max (-(momentCellAt c s).M / 6)
        (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
          min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
            (3162277660 / 1000000000 + 1))) : ℚ) : ℝ) ≤ supportGapJ1 P := by
      push_cast only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_neg, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
      refine max_le (by linarith only [hJ1_bd.1, hM]) ?_
      rw [hJ1_def, hsplit_sum, hml_eq, hmu_eq]
      have hmin_lo : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          (((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 + 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * ((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 + 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      linarith only [hcent_lo, hout_charge.1.1, hmin_lo]
    have hJ1_hi : supportGapJ1 P ≤ ((min ((momentCellAt c s).M / 2)
        (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
          min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
            (3162277660 / 1000000000 - 1))) : ℚ) : ℝ) := by
      push_cast only [Rat.cast_min, Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
        Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      refine le_min (by linarith only [hJ1_bd.2, hM]) ?_
      rw [hJ1_def, hsplit_sum, hmu_eq]
      have hmin_hi : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          (((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 - 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * ((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 - 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      linarith only [hcent_hi, hout_charge.1.2, hmin_hi]
    have hO_eq : supportGapOmega P = supportGapJ1 P + (fourthMoment P - 3) / 6 := rfl
    have hulo_eq : (momentCellAt c s).ulo =
        max (-(momentCellAt c s).M / 6)
          (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 + 1))) +
        (max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) - 3) / 6 := rfl
    have huhi_eq : (momentCellAt c s).uhi =
        min ((momentCellAt c s).M / 2)
          (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 - 1))) +
        ((momentCellAt c s).M - 3) / 6 := rfl
    have hulo_R : ((momentCellAt c s).ulo : ℝ) =
        ((max (-(momentCellAt c s).M / 6)
          (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 + 1))) : ℚ) : ℝ) +
        (((max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) - 3) / 6 := by
      rw [hulo_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
    have huhi_R : ((momentCellAt c s).uhi : ℝ) =
        ((min ((momentCellAt c s).M / 2)
          (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 - 1))) : ℚ) : ℝ) +
        (((momentCellAt c s).M : ℝ) - 3) / 6 := by
      rw [huhi_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
    rw [hO_eq, hulo_R, huhi_R]
    exact ⟨by linarith only [hJ1_lo, hm4_lo], by linarith only [hJ1_hi, hM]⟩
  exact
    { rho := ⟨hrho_min, hRho_ub⟩
      beta := hbeta
      fourth := hM
      gamma := hgamma
      abs_gamma := habs_gamma
      fifth := heta
      omega := homega
      halfAbs := hhalfAbs
      gap := ⟨g, hgL, hgR, hA_le, hB_le, hdout_le⟩ }

private theorem k1Moment_enclosure_at_pos {c : Floor47Cell} {s : CentralSqrtCert} {gapLo kNegCap kPosCap : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos c s = true)
    (hgLo : 0 < gapLo ∧ gapLo ^ 2 * s.sHi ≤ 1 - c.theta)
    (hkCaps : kNegExactAtQ c s gapLo (momentCellAt c s) ≤ kNegCap ∧
      kPosExactAtQ c s gapLo (momentCellAt c s) ≤ kPosCap)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hth : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right)
    (hm : MomentEnclosesAt (momentCellAt c s) P) :
    -(kNegCap : ℝ) ≤ k1Moment P ∧ k1Moment P ≤ (kPosCap : ℝ) := by
  unfold sqrtValidAtPos at hs
  simp only [Bool.and_eq_true] at hs
  have hs2 := hs.1.2
  simp only [sqrtValidAt, decide_eq_true_eq] at hs2
  obtain ⟨hsLo_eq, hsHi_eq, _, hpl0, hplu, hpu1, hsplit, _, hθ0, hθ13, hal0, hbl0, _,
    hsLo0, hsLo_sq, hsHi0, hsHi_sq_q, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hs2
  let p : ℝ := (P (Ioi 0) : ℝ)
  let d : ℝ := Mixture.signGap P
  have hplR : (0 : ℝ) < c.pl := by exact_mod_cast hpl0
  have hpu1R : (c.pu : ℝ) < 1 := by exact_mod_cast hpu1
  have hps_le := rightExclusion_mul_one_sub_bounds hp
  have hsLo_le_ps : (s.sLo : ℝ) ≤ p * (1 - p) := by
    have h1 : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    rw [h1]; exact hps_le.1
  have hsHi_ge_ps : p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ)))
        (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
          (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]; norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]; norm_num
    rw [h2]; exact hps_le.2
  have eq := hP.one_sub_totalCondVariance_eq
  change 1 - totalCondVariance P = d ^ 2 * p * (1 - p) at eq
  have d0 : 0 < d := Mixture.signGap_pos hP
  have hp_var_pos : 0 < p * (1 - p) := mul_pos (hplR.trans_le hp.1) (sub_pos.mpr (hp.2.trans_lt hpu1R))
  have hdL_le : (gapLo : ℝ) ≤ d := by
    have hprice : (gapLo : ℝ) ^ 2 * (s.sHi : ℝ) ≤ 1 - (c.theta : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).2 hgLo.2
    apply (sq_le_sq₀ (by exact_mod_cast hgLo.1.le) d0.le).1
    apply le_of_mul_le_mul_right (a := p * (1 - p)) _ hp_var_pos
    have h1 := mul_le_mul_of_nonneg_left hsHi_ge_ps (sq_nonneg (gapLo : ℝ))
    nlinarith only [hprice, h1, hth, eq]
  have hsLoR_pos : 0 < (s.sLo_lo : ℝ) := by exact_mod_cast hsLo0
  have hdU_le : d ≤ 1 / (s.sLo_lo : ℝ) := by
    have hsq : (s.sLo_lo : ℝ) ^ 2 ≤ (s.sLo : ℝ) := by exact_mod_cast hsLo_sq
    have hinv : 1 ≤ (1 / (s.sLo_lo : ℝ)) ^ 2 * (p * (1 - p)) := by
      rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hsLoR_pos)]
      exact hsq.trans hsLo_le_ps
    apply (sq_le_sq₀ d0.le (by positivity)).1
    apply le_of_mul_le_mul_right (a := p * (1 - p)) _ hp_var_pos
    nlinarith only [hinv, totalCondVariance_nonneg P, eq]
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  let aL : ℚ := gapLo * c.pl
  let aU : ℚ := (1 / s.sLo_lo) * c.pu
  let bL : ℚ := gapLo * (1 - c.pu)
  let bU : ℚ := (1 / s.sLo_lo) * (1 - c.pl)
  have hmeanPos : |Mixture.signCenter P + Mixture.signGap P| ∈ Icc (bL : ℝ) (bU : ℝ) := by
    have e : Mixture.signCenter P + Mixture.signGap P = d * (1 - p) := by rw [hc_eq]; ring
    rw [e, abs_of_nonneg (mul_nonneg d0.le (sub_nonneg.mpr (hp.2.trans hpu1R.le)))]
    dsimp only [bL, bU]; push_cast
    exact ⟨mul_le_mul hdL_le (sub_le_sub_left hp.2 1) (sub_nonneg.mpr hpu1R.le) d0.le,
      mul_le_mul hdU_le (sub_le_sub_left hp.1 1) (sub_nonneg.mpr (hp.2.trans hpu1R.le)) (d0.le.trans hdU_le)⟩
  have hmeanNeg : |Mixture.signCenter P| ∈ Icc (aL : ℝ) (aU : ℝ) := by
    rw [hc_eq, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg d0.le (hplR.trans_le hp.1).le)]
    dsimp only [aL, aU]; push_cast
    exact ⟨mul_le_mul hdL_le hp.1 hplR.le d0.le,
      mul_le_mul hdU_le hp.2 (hplR.trans_le hp.1).le (d0.le.trans hdU_le)⟩
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ g.left ∨ g.right ≤ x := by
    have hg : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa using g.measure_gap
    simpa only [neg_neg] using measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hg
  have hplus : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → |x| ∈ Icc (c.bl : ℝ) (c.R : ℝ) := by
    filter_upwards [hS, hgap_ae] with x hu hg hx
    rcases hg with hl | hr
    · exfalso; linarith only [hx, hgL, hl]
    · exact ⟨hBg.trans (hr.trans (le_abs_self x)), hu⟩
  have hminus : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 → |x| ∈ Icc (c.al : ℝ) (c.R : ℝ) := by
    filter_upwards [hS, hgap_ae] with x hu hg hx
    rcases hg with hl | hr
    · rw [abs_of_nonpos hx]; exact ⟨by linarith only [hAg, hl], by linarith only [abs_of_nonpos hx, hu]⟩
    · exfalso; linarith only [hx, hgR, hr]
  let γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
  have hθ0_real := totalCondVariance_nonneg P
  have hθ13R : (c.theta : ℝ) ≤ 1 / 3 := by
    have h13 : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
    rw [← h13]; exact Rat.cast_le.mpr hθ13
  have hθ1 : (c.theta : ℝ) ≤ 1 := hθ13R.trans (by norm_num)
  have hθ0' : 0 ≤ (c.theta : ℝ) := by exact_mod_cast hθ0
  have hbL0 : 0 ≤ (bL : ℝ) := by
    dsimp only [bL]; push_cast; exact mul_nonneg (by exact_mod_cast hgLo.1.le) (sub_nonneg.mpr hpu1R.le)
  have haL0 : 0 ≤ (aL : ℝ) := by
    dsimp only [aL]; push_cast; exact mul_nonneg (by exact_mod_cast hgLo.1.le) hplR.le
  have hbl_nn : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
  have hal_nn : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
  let m := momentCellAt c s
  have hm_rho : thirdAbsoluteMoment P ∈ Icc (m.rmin : ℝ) (m.Rho : ℝ) := hm.rho
  have hpl0_ne : c.pl ≠ 0 := hpl0.ne'
  have hpl1_ne : 1 - c.pl ≠ 0 := by linarith only [hplu, hpu1]
  have hpu0_ne : c.pu ≠ 0 := (hpl0.trans_le hplu).ne'
  have hpu1_ne : 1 - c.pu ≠ 0 := by linarith only [hpu1]
  have hv_mem : 1 - totalCondVariance P ∈ Icc (1 - (c.theta : ℝ)) 1 :=
    ⟨by linarith only [hth], by linarith only [hθ0_real]⟩
  have hsHi_pos : 0 < (s.sHi_hi : ℝ) := by exact_mod_cast hsHi0
  have hsHi_sq : (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) ^ 2 := by exact_mod_cast hsHi_sq_q
  have hsLo_sqR : (s.sLo_lo : ℝ) ^ 2 ≤ (s.sLo : ℝ) := by exact_mod_cast hsLo_sq
  have hsqrt_le_sHi : Real.sqrt (p * (1 - p)) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_sqrt hsHi_ge_ps).trans ((Real.sqrt_le_iff).2 ⟨hsHi_pos.le, hsHi_sq⟩)
  have hsLo_le_sqrt : (s.sLo_lo : ℝ) ≤ Real.sqrt (p * (1 - p)) :=
    Real.le_sqrt_of_sq_le (hsLo_sqR.trans hsLo_le_ps)
  have hpow1 : 1 - (3 / 2 : ℝ) * (c.theta : ℝ) ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) :=
    one_sub_three_halves_mul_le_rpow ⟨hθ0', hθ1⟩
  have hpow2 : (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hθ1) (sub_le_sub_left hth 1) (by norm_num)
  have hpow_le1 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 := by
    calc (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
          (by linarith only [hθ0_real]) (by norm_num)
      _ = 1 := Real.one_rpow _
  let skewMaxQ : ℚ := if c.pu ≤ 1 / 2
    then (1 - 2 * c.pl) / s.sLo_lo
    else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi)
  let cgQ : ℚ := if c.pu ≤ 1 / 2
    then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi)
    else (1 - 2 * c.pu) / s.sLo_lo
  have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hγ_bounds : (cgQ : ℝ) ≤ γV ∧ γV ≤ (skewMaxQ : ℝ) := by
    have hγ_eq : γV = (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
        ((1 - 2 * p) / Real.sqrt (p * (1 - p))) := hP.integral_signMean_cube
    have hp_sqrt : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hp_var_pos
    by_cases hpu_half : c.pu ≤ 1 / 2
    · have hpuR : (c.pu : ℝ) ≤ 1 / 2 := by rw [← h12]; exact Rat.cast_le.mpr hpu_half
      have h12u : 0 ≤ 1 - 2 * (c.pu : ℝ) := by linarith only [hpuR]
      have h12p : 0 ≤ 1 - 2 * p := by linarith only [hp.2, hpuR]
      rw [hγ_eq]; dsimp only [cgQ, skewMaxQ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half), ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
      push_cast
      constructor
      · have h1 := div_le_div_of_nonneg_left h12u hp_sqrt hsqrt_le_sHi
        have h2 := div_le_div_of_nonneg_right (by linarith only [hp.2] : 1 - 2 * (c.pu : ℝ) ≤ 1 - 2 * p) hp_sqrt.le
        exact mul_le_mul (hpow1.trans hpow2) (h1.trans h2)
          (div_nonneg h12u hsHi_pos.le) (Real.rpow_nonneg (sub_nonneg.mpr (hth.trans hθ1)) _)
      · have h1 : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * (c.pl : ℝ)) / (s.sLo_lo : ℝ) :=
          (div_le_div_of_nonneg_right (by linarith only [hp.1]) hp_sqrt.le).trans
            (div_le_div_of_nonneg_left (by linarith only [hp.1, h12p]) hsLoR_pos hsLo_le_sqrt)
        exact (mul_le_of_le_one_left (div_nonneg h12p hp_sqrt.le) hpow_le1).trans h1
    · have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
      have hplR_half : 1 / 2 ≤ (c.pl : ℝ) := by rw [← h12]; exact Rat.cast_le.mpr hpl_half
      have h12l : 1 - 2 * (c.pl : ℝ) ≤ 0 := by linarith only [hplR_half]
      have h12p : 1 - 2 * p ≤ 0 := by linarith only [hp.1, hplR_half]
      have h12u : 1 - 2 * (c.pu : ℝ) ≤ 0 := by linarith only [hp.1, hp.2, hplR_half]
      rw [hγ_eq]; dsimp only [cgQ, skewMaxQ]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half), ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
      push_cast
      constructor
      · have h1 : (1 - 2 * (c.pu : ℝ)) / (s.sLo_lo : ℝ) ≤ (1 - 2 * (c.pu : ℝ)) / Real.sqrt (p * (1 - p)) := by
          have h := div_le_div_of_nonneg_left (by linarith only [h12u] : 0 ≤ -(1 - 2 * (c.pu : ℝ)))
            hsLoR_pos hsLo_le_sqrt
          rw [neg_div, neg_div, neg_le_neg_iff] at h; exact h
        have h2 := div_le_div_of_nonneg_right (by linarith only [hp.2] : 1 - 2 * (c.pu : ℝ) ≤ 1 - 2 * p) hp_sqrt.le
        have hnp := div_nonpos_of_nonpos_of_nonneg h12p hp_sqrt.le
        exact (h1.trans h2).trans (by nlinarith only [hpow_le1, hnp])
      · have h1 := div_le_div_of_nonneg_right (by linarith only [hp.1] : 1 - 2 * p ≤ 1 - 2 * (c.pl : ℝ)) hp_sqrt.le
        have h2 : (1 - 2 * (c.pl : ℝ)) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * (c.pl : ℝ)) / (s.sHi_hi : ℝ) := by
          have h := div_le_div_of_nonneg_left (by linarith only [h12l] : 0 ≤ -(1 - 2 * (c.pl : ℝ)))
            hp_sqrt hsqrt_le_sHi
          rw [neg_div, neg_div, neg_le_neg_iff] at h; exact h
        have hnp := div_nonpos_of_nonpos_of_nonneg h12l hsHi_pos.le
        exact (mul_le_mul_of_nonneg_left (h1.trans h2)
          (Real.rpow_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) _)).trans
            (mul_le_mul_of_nonpos_right (hpow1.trans hpow2) hnp)
  have he := hP.k1Moment_add_conditionalMeanK_mem_Icc
    (Bl := (c.bl : ℝ)) (Bu := (c.R : ℝ)) (bl := (bL : ℝ)) (bu := (bU : ℝ))
    (Al := (c.al : ℝ)) (Au := (c.R : ℝ)) (al := (aL : ℝ)) (au := (aU : ℝ))
    (tPos_l := (m.rmin : ℝ) + (cgQ : ℝ)) (tPos_u := (m.Rho : ℝ) + (skewMaxQ : ℝ))
    (tNeg_l := (m.rmin : ℝ) - (skewMaxQ : ℝ)) (tNeg_u := (m.Rho : ℝ) - (cgQ : ℝ))
    (Theta := (c.theta : ℝ))
    (by linarith only [hbl_nn, hbL0]) (by linarith only [hal_nn, haL0])
    hplus hminus hmeanPos hmeanNeg
    ⟨by linarith only [hm_rho.1, hγ_bounds.1], by linarith only [hm_rho.2, hγ_bounds.2]⟩
    ⟨by linarith only [hm_rho.1, hγ_bounds.2], by linarith only [hm_rho.2, hγ_bounds.1]⟩
    hth
  have hkNeg_cast := (Rat.cast_le (K := ℝ)).2 hkCaps.1
  have hkPos_cast := (Rat.cast_le (K := ℝ)).2 hkCaps.2
  by_cases hpu_half : c.pu ≤ 1 / 2
  · have hpuR : (c.pu : ℝ) ≤ 1 / 2 := by rw [← h12]; exact Rat.cast_le.mpr hpu_half
    have hK := conditionalMeanK_mem_Icc_of_le_half hplR hpuR hp (by linarith only [hθ13R]) le_rfl hv_mem
    have hK_top := hK.2
    have hk_neg_exact : (kNegExactAtQ c s gapLo m : ℝ) =
        conditionalMeanK (c.pl : ℝ) 1 - (c.theta : ℝ) * min 0
          (min (kExactRectMin (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.Rho : ℝ) + skewMaxQ))
               (-kExactRectMax (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.rmin : ℝ) - skewMaxQ))) := by
      unfold kNegExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, skewMaxQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_min, Rat.cast_neg, Rat.cast_zero,
        Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpl0_ne hpl1_ne, kExactRectMinQ_cast, kExactRectMaxQ_cast]
    have hk_pos_exact : (kPosExactAtQ c s gapLo m : ℝ) =
        -conditionalMeanK (c.pu : ℝ) (1 - (c.theta : ℝ)) + (c.theta : ℝ) * max 0
          (max (kExactRectMax (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.rmin : ℝ) + cgQ))
               (-kExactRectMin (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.Rho : ℝ) - cgQ))) := by
      unfold kPosExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, cgQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
        Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpu0_ne hpu1_ne, kExactRectMaxQ_cast, kExactRectMinQ_cast]
    dsimp only [m] at hk_neg_exact hk_pos_exact he
    exact ⟨by linarith only [he.1, hK_top, hk_neg_exact, hkNeg_cast],
      by linarith only [he.2, hK.1, hk_pos_exact, hkPos_cast]⟩
  · have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
    have hplR_half : 1 / 2 ≤ (c.pl : ℝ) := by rw [← h12]; exact Rat.cast_le.mpr hpl_half
    have hK := conditionalMeanK_mem_Icc_of_ge_half hplR_half hpu1R hp (by linarith only [hθ13R]) le_rfl hv_mem
    have hk_neg_exact : (kNegExactAtQ c s gapLo m : ℝ) =
        conditionalMeanK (c.pl : ℝ) (1 - (c.theta : ℝ)) - (c.theta : ℝ) * min 0
          (min (kExactRectMin (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.Rho : ℝ) + skewMaxQ))
               (-kExactRectMax (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.rmin : ℝ) - skewMaxQ))) := by
      unfold kNegExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, skewMaxQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_min, Rat.cast_neg, Rat.cast_zero,
        Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpl0_ne hpl1_ne, kExactRectMinQ_cast, kExactRectMaxQ_cast]
    have hk_pos_exact : (kPosExactAtQ c s gapLo m : ℝ) =
        -conditionalMeanK (c.pu : ℝ) 1 + (c.theta : ℝ) * max 0
          (max (kExactRectMax (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.rmin : ℝ) + cgQ))
               (-kExactRectMin (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.Rho : ℝ) - cgQ))) := by
      unfold kPosExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, cgQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
        Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpu0_ne hpu1_ne, kExactRectMaxQ_cast, kExactRectMinQ_cast]
    dsimp only [m] at hk_neg_exact hk_pos_exact he
    exact ⟨by linarith only [he.1, hK.2, hk_neg_exact, hkNeg_cast],
      by linarith only [he.2, hK.1, hk_pos_exact, hkPos_cast]⟩

private theorem finiteConstATight_bound_pos {c : Floor47Cell} {s : CentralSqrtCert}
    {m : CentralMomentCell} {P0 : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos c s = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hP0 : (P0 : ℝ) ≤ supportGapDefect P)
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right)
    (hm : MomentEnclosesAt m P)
    (hrmin1 : 1 ≤ m.rmin)
    (hm_dout : m.dout = (momentCellAt c s).dout) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
      finiteConstATight c s m P0 (thirdAbsoluteMoment P) := by
  have hR0 : 0 ≤ (c.R : ℝ) := by
    unfold sqrtValidAtPos at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1.le
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  obtain ⟨hA_le, hB_le, hdout_le⟩ :=
    gap_endpoints_and_charge_at_pos hP hs hp hD hθ_act g hgL hgR hAg hBg
  rw [← hm_dout] at hdout_le
  have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hA_mem : -g.left ∈ Icc (c.al : ℝ) (s.vNeg : ℝ) := ⟨hAg, hA_le⟩
  have hB_mem : g.right ∈ Icc (c.bl : ℝ) (s.vPos : ℝ) := ⟨hBg, hB_le⟩
  let G := boundedSupportGaps P
  let F := G.restrict {i | i ≠ g}
  let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
  have hsplit1 : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
    split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
  have hsplit2 : G.J2 = G.charge2 g + ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2) :=
    split_gap_sum G.charge2 (G.summable_charge2 hP h5) g s_pos
  have hcent_eq : thirdAbsoluteMoment P * G.charge1 g - G.charge2 g =
      halfAbsMean P * centralGapG (-g.left) g.right (thirdAbsoluteMoment P) := by
    simpa [G, GapFamily.charge1, GapFamily.charge2, GapFamily.tau, boundedSupportGaps] using
      (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).2.2
  have hcent_le : 3 * (thirdAbsoluteMoment P * G.charge1 g - G.charge2 g) ≤
      3 * centralEnvelopeG (c.al : ℝ) (s.vNeg : ℝ) (c.bl : ℝ) (s.vPos : ℝ)
        (m.ml : ℝ) (m.mu : ℝ) (thirdAbsoluteMoment P) := by
    rw [hcent_eq]
    exact mul_le_mul_of_nonneg_left
      (centralGapG_mul_le_centralEnvelopeG hA_mem hB_mem hm.halfAbs (thirdAbsoluteMoment P))
      (by norm_num)
  have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
    fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
  have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
      (F.restrict s_posᶜ).v i ≤ g.left := by
    intro i
    refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
    rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
    · exact hh
    · exact False.elim (i.property hh)
  have hout := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
    (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
  dsimp only at hout
  have hmax_sq : max (thirdAbsoluteMoment P - g.right) 0 ^ 2 ≤
      max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) ^ 2 := by
    have h1 : max (thirdAbsoluteMoment P - g.right) 0 ≤ max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) :=
      max_le (by linarith only [hBg, le_max_right (0 : ℝ) (thirdAbsoluteMoment P - (c.bl : ℝ))])
        (le_max_left _ _)
    exact (sq_le_sq₀ (le_max_right _ _) (le_max_left _ _)).2 h1
  have houter_le : 3 * (thirdAbsoluteMoment P * ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) -
        ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2)) ≤
      (3 / 8 : ℝ) * (max 0 (thirdAbsoluteMoment P - (c.bl : ℝ)) ^ 2 *
          min ((c.D : ℝ) / 2) ((m.dout : ℝ) / (3162277660 / 1000000000 - 1)) +
        ((c.R : ℝ) - thirdAbsoluteMoment P) ^ 2 *
          min ((c.D : ℝ) / (3162277660 / 1000000000 + 1))
            ((m.dout : ℝ) / (3162277660 / 1000000000 + 1))) := by
    have hcD0 : 0 ≤ (c.D : ℝ) := hP.supportGapDefect_nonneg.trans hD
    have hm_dout0 : 0 ≤ (m.dout : ℝ) := by
      have hgm := hP.central_gap_moment_bounds hA0 hgR.le (measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas)
      have hσ : (1 : ℝ) ≤ Real.sqrt 10 := by linarith only [certConstSqrt10_lower]
      exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hσ) hgm.2.2.1)
        (mul_nonneg (by positivity) hgm.2.2.2.1)).trans hdout_le
    have hm1 := mul_le_mul_of_nonneg_right hmax_sq (by
      have : (0 : ℝ) < 3162277660 / 1000000000 - 1 := by norm_num
      positivity : 0 ≤ min ((c.D : ℝ) / 2) ((m.dout : ℝ) / (3162277660 / 1000000000 - 1)))
    linarith only [hout.2, hm1]
  have hkq := hP.neg_kqMoment_le_max_cubicLoss h5
  have hdef_id : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * signedSecondMoment P * thirdSignedMoment P / 2 =
      signedSecondMoment P *
        ((3 + Real.sqrt 10) * thirdAbsoluteMoment P / 2 + thirdSignedMoment P -
          supportGapDefect P / 2) := by
    have hd_def : supportGapDefect P =
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
    rw [hd_def]; ring
  set wAct := (3 + Real.sqrt 10) * thirdAbsoluteMoment P / 2 + thirdSignedMoment P -
    supportGapDefect P / 2
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hw_lo : (3 + 3162277660 / 1000000000 : ℝ) * thirdAbsoluteMoment P / 2 +
      (m.gl : ℝ) - (c.D : ℝ) / 2 ≤ wAct := by
    have hm_s := mul_le_mul_of_nonneg_right
      (by linarith only [certConstSqrt10_lower] : (3 + 3162277660 / 1000000000 : ℝ) ≤ 3 + Real.sqrt 10)
      hρ_nn
    dsimp [wAct]; linarith only [hm_s, hm.gamma.1, hD]
  have hw_hi : wAct ≤ (3 + 3162277661 / 1000000000 : ℝ) * thirdAbsoluteMoment P / 2 +
      (m.gu : ℝ) - (P0 : ℝ) / 2 := by
    have hm_s := mul_le_mul_of_nonneg_right
      (by linarith only [certConstSqrt10_upper] : 3 + Real.sqrt 10 ≤ (3 + 3162277661 / 1000000000 : ℝ))
      hρ_nn
    dsimp [wAct]; linarith only [hm_s, hm.gamma.2, hP0]
  have hlead := mul_le_jointProductUpper hm.beta.1 hm.beta.2 hw_lo hw_hi
  have hrmin_nn : 0 ≤ (m.rmin : ℝ) := by exact_mod_cast (by linarith only [hrmin1] : (0 : ℚ) ≤ m.rmin)
  have hloss := hP.signedCellDefect_sq_div_four_le_loss hrmin_nn hm.rho hm.beta hm.gamma
  have hJ1_eq : supportGapJ1 P = G.J1 := rfl
  have hJ2_eq : supportGapJ2 P = G.J2 := rfl
  have hcomb : 3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P =
      3 * (thirdAbsoluteMoment P * G.charge1 g - G.charge2 g) +
        3 * (thirdAbsoluteMoment P * ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) -
          ((F.restrict s_pos).J2 + (F.restrict s_posᶜ).J2)) := by
    rw [hJ1_eq, hJ2_eq, hsplit1, hsplit2]; ring
  unfold finiteConstATight
  linarith only [hdef_id, hlead, hcent_le, houter_le, hcomb, hkq, hloss]

/-! ## 3. `15 ≤ n ≤ 19` Panel Contractions, Unpenalized Exit Pricing, & Band Discharger -/

/-- Symmetric right-side central-gap tightening on `1 / 2 ≤ pl`: when `0 < gBl` and
`gBl ^ 2 * (pu * (1 - pu)) ≤ 1 - last.theta`, proves `gBl * (1 - pu - last.inward) ≤ g.right`
by mirroring the `pu ≤ 1 / 2` `gapHi` polynomial identity of `finiteGeomFrame_gap` onto `q = 1 - p`. -/
def effectiveBl15To19 (curBl pl pu : ℚ) (last : FiniteGeomFrame) (gBl : ℚ) : ℚ :=
  let bCand := if 1 / 2 ≤ pl ∧ 0 < gBl ∧ gBl ^ 2 * (pu * (1 - pu)) ≤ 1 - last.theta then
    gBl * (1 - pu - last.inward)
  else 0
  max (max curBl last.bl) bCand

private theorem effectiveBl15To19_le_right {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {g : BoundedSupportGap P} (hL : g.left < 0) (hR : 0 < g.right)
    {curBl pl pu gBl : ℚ} {last : FiniteGeomFrame}
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hpu1 : pu < 1)
    (hin0 : 0 ≤ last.inward)
    (hEnc : FiniteGeomEncloses P g last)
    (hbl_cur : (curBl : ℝ) ≤ g.right) :
    (effectiveBl15To19 curBl pl pu last gBl : ℝ) ≤ g.right := by
  unfold effectiveBl15To19
  dsimp only
  rw [Rat.cast_max, Rat.cast_max]
  refine max_le (max_le hbl_cur hEnc.2.2.2) ?_
  by_cases hcond : 1 / 2 ≤ pl ∧ 0 < gBl ∧ gBl ^ 2 * (pu * (1 - pu)) ≤ 1 - last.theta
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    obtain ⟨hpl_half, hgBl0, hsq_q⟩ := hcond
    let p := (P (Ioi 0) : ℝ)
    let q := 1 - p
    let ql : ℝ := 1 - (pu : ℝ)
    let qu : ℝ := 1 - (pl : ℝ)
    let I : ℝ := (last.inward : ℝ)
    let d := Mixture.signGap P
    let a := negNormInward P (-g.left)
    let b := posNormInward P g.right
    have hgBlR : 0 < (gBl : ℝ) := by exact_mod_cast hgBl0
    have hin0R : 0 ≤ I := by dsimp [I]; exact_mod_cast hin0
    rcases le_or_gt (ql - I) 0 with hnp | hpos_qli
    · push_cast
      exact (mul_nonpos_of_nonneg_of_nonpos hgBlR.le (by dsimp [ql, I] at hnp; exact hnp)).trans hR.le
    · have hplR : (1 / 2 : ℝ) ≤ (pl : ℝ) := by
        have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
        rw [← h12]; exact Rat.cast_le.mpr hpl_half
      have hpu1R : (pu : ℝ) < 1 := by exact_mod_cast hpu1
      have hqu_half : qu ≤ 1 / 2 := by dsimp [qu]; linarith only [hplR]
      have hql_le_q : ql ≤ q := by dsimp [ql, q]; linarith only [hp.2]
      have hq_le_qu : q ≤ qu := by dsimp [q, qu]; linarith only [hp.1]
      have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := hP.real_positive_weight_mem_Ioo
      have hq_pos : 0 < q := by dsimp [q]; linarith only [hp_ioo.2]
      have hpq : 0 < q * (1 - q) := by
        have : q * (1 - q) = p * (1 - p) := by dsimp [q]; ring
        rw [this]; exact mul_one_sub_pos_of_mem_Ioo hp_ioo
      have hid := hP.one_sub_totalCondVariance_eq
      change 1 - totalCondVariance P = d ^ 2 * p * (1 - p) at hid
      have hid_q : 1 - totalCondVariance P = d ^ 2 * (q * (1 - q)) := by
        have : p * (1 - p) = q * (1 - q) := by dsimp [q]; ring
        linarith only [hid, show d ^ 2 * p * (1 - p) = d ^ 2 * (p * (1 - p)) by ring,
          congrArg (d ^ 2 * ·) this]
      have hsqR : (gBl : ℝ) ^ 2 * (ql * (1 - ql)) ≤ 1 - (last.theta : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hsq_q
        push_cast at hc
        have : (pu : ℝ) * (1 - (pu : ℝ)) = ql * (1 - ql) := by dsimp [ql]; ring
        rwa [this] at hc
      have hhi_le_d : (gBl : ℝ) ^ 2 * (ql * (1 - ql)) ≤ d ^ 2 * (q * (1 - q)) := by
        have h1 := hsqR.trans (sub_le_sub_left hEnc.1 1)
        linarith only [h1, hid_q]
      have hpoly_id : (q - I) ^ 2 * (ql * (1 - ql)) - (ql - I) ^ 2 * (q * (1 - q)) =
          (q - ql) * ((q * ql - I ^ 2) * (1 - q - ql) + q * ql * (q + ql - 2 * I)) := by ring
      have hqql_ge : I ^ 2 ≤ q * ql := by
        have hid2 : q * ql - I ^ 2 = (q - I) * ql + I * (ql - I) := by ring
        have h1 : 0 ≤ q - I := by linarith only [hql_le_q, hpos_qli]
        have h2 : 0 ≤ ql := by linarith only [hin0R, hpos_qli]
        nlinarith only [hid2, h1, h2, hin0R, hpos_qli]
      have hpoly_nn : 0 ≤ (q - I) ^ 2 * (ql * (1 - ql)) - (ql - I) ^ 2 * (q * (1 - q)) := by
        rw [hpoly_id]
        have h1 : 0 ≤ q - ql := sub_nonneg.mpr hql_le_q
        have h2 : 0 ≤ q * ql - I ^ 2 := sub_nonneg.mpr hqql_ge
        have h3 : 0 ≤ 1 - q - ql := by linarith only [hql_le_q, hq_le_qu, hqu_half]
        have h4 : 0 ≤ q * ql := mul_nonneg hq_pos.le (by linarith only [hin0R, hpos_qli])
        have h5 : 0 ≤ q + ql - 2 * I := by linarith only [hql_le_q, hpos_qli]
        exact mul_nonneg h1 (add_nonneg (mul_nonneg h2 h3) (mul_nonneg h4 h5))
      have hmul1 := mul_le_mul_of_nonneg_left (sub_nonneg.mp hpoly_nn) (sq_nonneg (gBl : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_right hhi_le_d (sq_nonneg (q - I))
      have hsq_cmp : ((gBl : ℝ) * (ql - I)) ^ 2 * (q * (1 - q)) ≤
          (d * (q - I)) ^ 2 * (q * (1 - q)) := by
        calc ((gBl : ℝ) * (ql - I)) ^ 2 * (q * (1 - q))
            = (gBl : ℝ) ^ 2 * ((ql - I) ^ 2 * (q * (1 - q))) := by ring
          _ ≤ (gBl : ℝ) ^ 2 * ((q - I) ^ 2 * (ql * (1 - ql))) := hmul1
          _ = ((gBl : ℝ) ^ 2 * (ql * (1 - ql))) * (q - I) ^ 2 := by ring
          _ ≤ (d ^ 2 * (q * (1 - q))) * (q - I) ^ 2 := hmul2
          _ = (d * (q - I)) ^ 2 * (q * (1 - q)) := by ring
      have hsq_le := le_of_mul_le_mul_right hsq_cmp hpq
      have hd0 : 0 < d := Mixture.signGap_pos hP
      have hlin_le : (gBl : ℝ) * (ql - I) ≤ d * (q - I) :=
        (sq_le_sq₀ (mul_nonneg hgBlR.le hpos_qli.le)
          (mul_nonneg hd0.le (by linarith only [hql_le_q, hpos_qli]))).1 hsq_le
      obtain ⟨_, _, ha, hb, _⟩ := hP.supportGapDefect_ge_joint_and_simultaneous g hL hR
      change 0 ≤ a at ha
      change 0 ≤ b at hb
      have hb' : d * (q - b) = g.right := by
        have hd_ne : Mixture.signGap P ≠ 0 := hd0.ne'
        dsimp [d, q, p, b, posNormInward, posCentralInward, posSignMeanMag]
        field_simp [hd_ne]; ring
      have hqI_le : q - I ≤ q - b := by linarith only [hEnc.2.1, ha]
      have hgoal : (gBl : ℝ) * (ql - I) ≤ g.right :=
        hlin_le.trans ((mul_le_mul_of_nonneg_left hqI_le hd0.le).trans_eq hb')
      dsimp [ql, I] at hgoal
      push_cast
      linarith only [hgoal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    push_cast; exact hR.le

/-- **Unpenalized exit defect budget (`P0 + iPrice * dAct + base * Θ ≤ supportGapDefect P`):**
combines `supportGapDefect_ge_joint_and_simultaneous` directly with `bernoulli_reserve_with_theta_le`
(`(P0 : ℝ) ≤ (1 - Θ) * √(1 - Θ) * D_B(p)`), eliminating the `-(3/2) * reserve` deduction of
`linear_defect_budget_of_central_gap`. -/
private theorem unpenalized_defect_budget_15To19 {c : Floor47Cell} {s : CentralSqrtCert}
    {e : CentralGeomEnv} {rNeg rPos alEff blEff : ℚ} {last : FiniteGeomFrame}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hs : sqrtValidAtPos c s = true)
    (he : e.Valid = true)
    (hp_c : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hp_e : (P (Ioi 0) : ℝ) ∈ Icc (e.pl : ℝ) (e.pu : ℝ))
    (hθ_c : c.theta = last.theta)
    (hlastV : last.valid e rNeg rPos = true)
    (hEncL : FiniteGeomEncloses P g last)
    (hal0 : 0 ≤ alEff) (hal_le : (alEff : ℝ) ≤ -g.left)
    (hbl0 : 0 ≤ blEff) (hbl_le : (blEff : ℝ) ≤ g.right) :
    let dist : ℚ := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
      (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
    let P0 : ℚ := (6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi * dist ^ 2
    let base : ℚ := min (3 * (3162277660 / 1000000000 + 1) * blEff)
      (3 * (3162277660 / 1000000000 + 3) * alEff)
    let iPrice : ℚ := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
    (P0 : ℝ) + (iPrice : ℝ) * (negNormInward P (-g.left) + posNormInward P g.right) +
      (base : ℝ) * totalCondVariance P ≤ supportGapDefect P := by
  dsimp only
  obtain ⟨_, hd_loL, _, _⟩ := finiteGeomFrame_gap hP hgL hgR he hp_e hlastV hEncL
  unfold sqrtValidAtPos at hs
  simp only [Bool.and_eq_true] at hs
  have hs2 := hs.1.2
  simp only [sqrtValidAt, decide_eq_true_eq] at hs2
  obtain ⟨_, hsHi_eq, _, _, _, _, _, _, _, hθ13, _, _, _,
    _, _, hsHi0, hsHi_sq, _, _, _, _, _, _, hth32_0, hth32_sq, _, _, _, _⟩ := hs2
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
  obtain ⟨_, hθ1_lt, _, hin1, hgLo0, _, _, _, _, _, _, _⟩ := hlastV
  let p := (P (Ioi 0) : ℝ)
  let d := Mixture.signGap P
  let a := negNormInward P (-g.left)
  let b := posNormInward P g.right
  have hθ_act_c : totalCondVariance P ≤ (c.theta : ℝ) := by rw [hθ_c]; exact hEncL.1
  have hθ1R : (c.theta : ℝ) ≤ 1 :=
    (by simpa using (Rat.cast_le (K := ℝ)).2 hθ13 : (c.theta : ℝ) ≤ 1 / 3).trans (by norm_num)
  have hs_le_real := rightExclusion_mul_one_sub_bounds hp_c
  have hs_le_hi : p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1, h2⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1), Rat.cast_le.mp (by rw [h12]; exact h2)⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]
        norm_num
    rw [h2]; exact hs_le_real.2
  have hsqrtHi_le : Real.sqrt (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hsHi0.le)).2 (by exact_mod_cast hsHi_sq)
  have hstar : (4 - 3162277661 / 1000000000 : ℝ) / 2 ≤ pstar ∧
      pstar ≤ (4 - 3162277660 / 1000000000 : ℝ) / 2 := by
    unfold pstar; constructor <;> linarith only [certConstSqrt10_lower, certConstSqrt10_upper]
  let distR : ℝ := max 0 (max ((4 - (3162277661 / 1000000000 : ℝ)) / 2 - (c.pu : ℝ))
    ((c.pl : ℝ) - (4 - (3162277660 / 1000000000 : ℝ)) / 2))
  have hdist_le : distR ≤ |p - pstar| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · linarith only [hstar.1, hp_c.2, neg_le_abs (p - pstar)]
    · linarith only [hstar.2, hp_c.1, le_abs_self (p - pstar)]
  have hθ32_r : (s.thetaThreeHalves : ℝ) ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) := by
    have hsq : (s.thetaThreeHalves : ℝ) ^ 2 ≤ (1 - (c.theta : ℝ)) ^ 3 := by exact_mod_cast hth32_sq
    have h1mc : 0 ≤ 1 - (c.theta : ℝ) := by linarith only [hθ1R]
    have hr := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - (c.theta : ℝ)) 3,
      ← Real.rpow_mul h1mc, show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num] at hr
  have hP0_le := bernoulli_reserve_with_theta_le hP hθ_act_c hθ1R hs_le_hi
    (by exact_mod_cast hsHi0) hsqrtHi_le (by exact_mod_cast hth32_0) hθ32_r
    (le_max_left _ _) hdist_le
  rw [rpow_three_halves_eq_mul_sqrt (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)] at hP0_le
  obtain ⟨_, _, ha, hb, _, _, _, _, hsim⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hgL hgR
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hd0 : 0 < d := Mixture.signGap_pos hP
  have hpq : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hP.real_positive_weight_mem_Ioo
  have hid := hP.one_sub_totalCondVariance_eq
  change 1 - totalCondVariance P = d ^ 2 * p * (1 - p) at hid
  have hm_eq : halfAbsMean P = p * (1 - p) * d := by
    have h1 := (eq_div_iff hpq.ne').mp hP.one_sub_totalCondVariance_eq_halfAbsMean_sq_div
    change (1 - totalCondVariance P) * (p * (1 - p)) = halfAbsMean P ^ 2 at h1
    have h2 : halfAbsMean P ^ 2 = (p * (1 - p) * d) ^ 2 := by
      rw [← h1, hid]; ring
    exact (sq_eq_sq₀ hP.halfAbsMean_pos.le (mul_nonneg hpq.le hd0.le)).mp h2
  have hΔ_n : negCentralInward P (-g.left) = d * a := by
    dsimp only [d, a, negNormInward]
    exact (mul_div_cancel₀ _ hd0.ne').symm
  have hΔ_p : posCentralInward P g.right = d * b := by
    dsimp only [d, b, posNormInward]
    exact (mul_div_cancel₀ _ hd0.ne').symm
  have hA_sum : -g.left + g.right = d * (1 - (a + b)) := by
    have hsum := normInward_sum_eq hP g
    change a + b = 1 - (g.right - g.left) / d at hsum
    have hmul : d * (a + b) = d * (1 - (g.right - g.left) / d) := congrArg (d * ·) hsum
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hd0.ne'] at hmul
    rw [mul_sub, mul_one]
    linarith only [hmul]
  have hmid_id : 6 * halfAbsMean P *
      ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
        negCentralInward P (-g.left) * posCentralInward P g.right) =
      6 * (1 - totalCondVariance P) * d * (1 - (a + b)) * (a + b) +
        6 * (1 - totalCondVariance P) * d * (a * b) := by
    rw [hm_eq, hΔ_n, hΔ_p, hA_sum]
    calc 6 * (p * (1 - p) * d) * (d * (1 - (a + b)) * (d * a + d * b) + d * a * (d * b))
        = 6 * (d ^ 2 * p * (1 - p)) * d * (1 - (a + b)) * (a + b) +
            6 * (d ^ 2 * p * (1 - p)) * d * (a * b) := by ring
      _ = _ := by rw [← hid]
  have h1mth_nn : 0 ≤ 1 - (last.theta : ℝ) := by
    have : (last.theta : ℝ) < 1 := by exact_mod_cast hθ1_lt
    linarith only [this]
  have h1min_nn : 0 ≤ 1 - (last.inward : ℝ) := by
    have : (last.inward : ℝ) ≤ 1 := by exact_mod_cast hin1
    linarith only [this]
  have hgLoR_nn : 0 ≤ (last.gapLo : ℝ) := by exact_mod_cast hgLo0.le
  have h1m_ab_ge : 1 - (last.inward : ℝ) ≤ 1 - (a + b) := sub_le_sub_left hEncL.2.1 1
  have hip_le : 6 * (1 - (last.theta : ℝ)) * (last.gapLo : ℝ) * (1 - (last.inward : ℝ)) ≤
      6 * (1 - totalCondVariance P) * d * (1 - (a + b)) := by
    have hm1 := mul_le_mul (sub_le_sub_left hEncL.1 1) hd_loL hgLoR_nn
      (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
    have hm2 := mul_le_mul hm1 h1m_ab_ge h1min_nn
      (mul_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) hd0.le)
    linarith only [hm2]
  have hmid_ge : ((6 * (1 - last.theta) * last.gapLo * (1 - last.inward) : ℚ) : ℝ) * (a + b) ≤
      6 * halfAbsMean P *
        ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
          negCentralInward P (-g.left) * posCentralInward P g.right) := by
    rw [hmid_id]
    have hm_ab := mul_le_mul_of_nonneg_right hip_le (add_nonneg ha hb)
    have hextra_ab : 0 ≤ 6 * (1 - totalCondVariance P) * d * (a * b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)) hd0.le)
        (mul_nonneg ha hb)
    push_cast
    linarith only [hm_ab, hextra_ab]
  let baseQ : ℚ := min (3 * (3162277660 / 1000000000 + 1) * blEff)
    (3 * (3162277660 / 1000000000 + 3) * alEff)
  have hb1 : (baseQ : ℝ) ≤ 3 * (Real.sqrt 10 + 1) * g.right := by
    dsimp [baseQ]; rw [Rat.cast_min]
    refine (min_le_left _ _).trans ?_
    push_cast
    exact mul_le_mul (by linarith only [certConstSqrt10_lower]) hbl_le
      (by exact_mod_cast hbl0) (by positivity)
  have hb2 : (baseQ : ℝ) ≤ 3 * (Real.sqrt 10 + 3) * (-g.left) := by
    dsimp [baseQ]; rw [Rat.cast_min]
    refine (min_le_right _ _).trans ?_
    push_cast
    exact mul_le_mul (by linarith only [certConstSqrt10_lower]) hal_le
      (by exact_mod_cast hal0) (by positivity)
  have hbase_ge : (baseQ : ℝ) * totalCondVariance P ≤
      3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P := by
    rw [← hP.posCondVariance_add_negCondVariance, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 (posCondVariance_nonneg P))
      (mul_le_mul_of_nonneg_right hb2 (negCondVariance_nonneg P))
  have hP0_cast : (((6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi *
      (max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
        (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))) ^ 2 : ℚ) : ℝ) ≤
      (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
        bernoulliDefectProfile p := by
    push_cast
    exact hP0_le
  dsimp [baseQ, p, a, b] at hP0_cast hmid_ge hbase_ge ⊢
  linarith only [hsim, hP0_cast, hmid_ge, hbase_ge]

/-- Single contraction step on `[pl, pu]` for `15 ≤ n ≤ 19`: extends `FinitePanelStep` with
`(glBox, guBox)` signed-third-moment carry and uses `sqrtValidAtPos` (`0 < st.Rmax`). -/
structure PanelStep15To19 where
  N : ℕ
  K : ℚ
  cap : ℚ
  pl : ℚ
  pu : ℚ
  rNeg : ℚ
  rPos : ℚ
  D : ℚ
  raw : ℚ
  rlBox : ℚ
  ruBox : ℚ
  blBox : ℚ
  buBox : ℚ
  glBox : ℚ
  guBox : ℚ
  McBox : ℚ
  etacBox : ℚ
  env : CentralGeomEnv
  f0 : FiniteGeomFrame
  fRest : List (FiniteGeomFrame × Bool)
  sqrtCert : CentralSqrtCert
  fourier : FinitePanelFourierMode
  kF : ℚ
  sF : ℚ
  kNegCap : ℚ
  kPosCap : ℚ
  rawNext : ℚ
  WNext : ℚ
  rNegNext40 : Option (Nat × URat × SRat)
  rPosNext40 : Option (Nat × URat × SRat)
deriving DecidableEq, Repr

def PanelStep15To19.lastFrame (st : PanelStep15To19) : FiniteGeomFrame :=
  FiniteGeomFrame.last st.f0 st.fRest

def PanelStep15To19.Rmax (st : PanelStep15To19) : ℚ :=
  max st.rNeg st.rPos

def PanelStep15To19.cell (st : PanelStep15To19) : Floor47Cell :=
  let last := st.lastFrame
  ⟨st.pl, st.pu, st.D, last.theta, last.al, last.bl, st.Rmax⟩

def PanelStep15To19.moment (st : PanelStep15To19) : CentralMomentCell :=
  let m0 := momentCellAt st.cell st.sqrtCert
  let rmin := max m0.rmin st.rlBox
  let Rho := min m0.Rho st.ruBox
  let betaLo := max m0.betaLo st.blBox
  let betaHi := min m0.betaHi st.buBox
  let M := min m0.M st.McBox
  let glDef := (316 / 100 : ℚ) * rmin - 3 - st.D
  let gl := max m0.gl (max glDef st.glBox)
  let gu := min m0.gu (min Rho st.guBox)
  let g := max (-gl) gu
  let gammaL := max 0 (max gl (-gu))
  let m4Lo := max (rmin ^ 2) (1 + gammaL ^ 2)
  let eta := min m0.eta (min st.etacBox (st.Rmax * M))
  let j1Lo := m0.ulo - (max (m0.rmin ^ 2) (1 + (max 0 (max m0.gl (-m0.gu))) ^ 2) - 3) / 6
  let j1Hi := m0.uhi - (m0.M - 3) / 6
  let ulo := max (-M / 6) j1Lo + (m4Lo - 3) / 6
  let uhi := min (M / 2) j1Hi + (M - 3) / 6
  { m0 with
    rmin := rmin, Rho := Rho, betaLo := betaLo, betaHi := betaHi,
    M := M, gl := gl, gu := gu, g := g,
    eta := eta, ulo := ulo, uhi := uhi }

def PanelStep15To19.P0 (st : PanelStep15To19) : ℚ :=
  let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - st.pu)
    (st.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
  (6 + 2 * (3162277660 / 1000000000 : ℚ)) * st.sqrtCert.thetaThreeHalves /
    st.sqrtCert.sHi_hi * dist ^ 2

def PanelStep15To19.c0 (st : PanelStep15To19) : ℚ :=
  4097 / 10000 + st.K / (st.N : ℚ)

def PanelStep15To19.c1 (st : PanelStep15To19) : ℚ :=
  min st.cap (40974 / 100000 + st.raw / ((st.N : ℚ) * st.moment.rmin))

def PanelStep15To19.cSplit (st : PanelStep15To19) : ℚ :=
  40974 / 100000 + st.K / (st.N : ℚ)

def PanelStep15To19.cCorners (st : PanelStep15To19) : List ℚ :=
  if st.c0 < st.cSplit ∧ st.cSplit < st.c1 then [st.c0, st.cSplit, st.c1]
  else [st.c0, st.c1]

def PanelStep15To19.cornersCheck (st : PanelStep15To19) : Bool :=
  let m := st.moment
  let p0 := st.P0
  let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let checkOne (c' r' : ℚ) : Bool :=
    let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m p0 r'
    let Qno := centralCurvatureNoExtraQ m phiLo c' r'
    let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
    let Bp := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF true c'
    let Bn := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF false c'
    let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
    decide (0 < Qno ∧ 0 < Qex ∧
      A + Bp ^ 2 / (4 * Qno) ≤ st.rawNext ∧
      A + Bn ^ 2 / (4 * Qno) ≤ st.rawNext ∧
      A - reb + Bp ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext ∧
      A - reb + Bn ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext)
  st.cCorners.all fun c' => checkOne c' m.rmin && checkOne c' m.Rho

def PanelStep15To19.rNegNext (st : PanelStep15To19) : ℚ :=
  match st.rNegNext40 with
  | none => st.rNeg
  | some (R40, _, _) => (R40 : ℚ) / 40

def PanelStep15To19.rPosNext (st : PanelStep15To19) : ℚ :=
  match st.rPosNext40 with
  | none => st.rPos
  | some (R40, _, _) => (R40 : ℚ) / 40

def cornerQuadAt15To19 (st : PanelStep15To19) (pos : Bool) (c' r' : ℚ) (v : ℝ) : ℝ :=
  let m := st.moment
  let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let A_Q := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
  let Qex_Q := centralCurvatureNoExtraQ m phiLo c' r' + extraPhaseCurvatureAtQ st.raw st.N st.D r'
  let B_Q := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF pos c'
  let reb_Q := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
  ((A_Q - reb_Q : ℚ) : ℝ) + (B_Q : ℝ) * v - (Qex_Q : ℝ) * v ^ 2

def PanelStep15To19.validWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (alInit blInit : ℚ) (st : PanelStep15To19) : Bool :=
  let last := st.lastFrame
  let m0 := momentCellAt st.cell st.sqrtCert
  let m := st.moment
  let base0 := min (3 * (3162277660 / 1000000000 + 1) * st.f0.bl)
    (3 * (3162277660 / 1000000000 + 3) * st.f0.al)
  let vPrice0 := base0 - (3 / 2 : ℚ) * st.env.reserve
  let kBoundFb := m.M + 3 * max (-m.betaLo) m.betaHi + (3 / 2 : ℚ) * m.Rho * m.g
  let kOk : Bool :=
    if last.theta ≤ 1 / 3 then
      decide (kNegExactAtQ st.cell st.sqrtCert last.gapLo m0 ≤ st.kNegCap ∧
        kPosExactAtQ st.cell st.sqrtCert last.gapLo m0 ≤ st.kPosCap)
    else
      decide (kBoundFb ≤ st.kNegCap ∧ kBoundFb ≤ st.kPosCap)
  let rayNegOk : Bool :=
    match st.rNegNext40 with
    | none => true
    | some (R40, rhoU, bNegU) =>
      rhoU.pos && bNegU.valid &&
      decide (m.Rho ≤ uratToRat rhoU ∧
        (-m.betaLo ≤ sratToRat bNegU ∨
          (0 < sratToRat bNegU ∧ sratToRat bNegU < 1 ∧
            (uratToRat rhoU) ^ 2 * (1 - (sratToRat bNegU) ^ 2) <
              (1 + (sratToRat bNegU) ^ 2) ^ 2))) &&
      checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat rhoU) S e q
        (DInterval.ofSRat bNegU) R40
  let rayPosOk : Bool :=
    match st.rPosNext40 with
    | none => true
    | some (R40, rhoU, bPosU) =>
      rhoU.pos && bPosU.valid &&
      decide (m.Rho ≤ uratToRat rhoU ∧
        (m.betaHi ≤ sratToRat bPosU ∨
          (0 < sratToRat bPosU ∧ sratToRat bPosU < 1 ∧
            (uratToRat rhoU) ^ 2 * (1 - (sratToRat bPosU) ^ 2) <
              (1 + (sratToRat bPosU) ^ 2) ^ 2))) &&
      checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat rhoU) S e q
        (DInterval.ofSRat bPosU) R40
  st.env.Valid &&
  decide (5 ≤ st.N ∧ 0 ≤ st.K ∧ 0 < st.Rmax ∧ 0 < st.rNeg ∧ 0 < st.rPos ∧
    st.D < (3162 / 1000 : ℚ) - 1 ∧
    st.env.pl = st.pl ∧ st.env.pu = st.pu ∧ st.env.D = st.D ∧
    0 < st.f0.al ∧ st.f0.al ≤ alInit ∧ 0 < st.f0.bl ∧ st.f0.bl ≤ blInit ∧
    0 < vPrice0 ∧ st.D - st.env.reserve ≤ vPrice0 * st.f0.theta ∧
    (st.f0.inward = 1 ∨ st.D ≤ 4 * min st.f0.al st.f0.bl * st.f0.inward) ∧
    1 ≤ st.rlBox ∧ 1 ≤ st.McBox ∧ 1 ≤ st.etacBox) &&
  FiniteGeomFrame.accepted st.env st.rNeg st.rPos st.f0 st.fRest &&
  sqrtValidAtPos { st.cell with theta := min last.theta (1 / 3) } st.sqrtCert &&
  decide (last.theta ≤ 1 / 3 ∧
    1 ≤ m.rmin ∧ m.rmin ≤ m.Rho ∧ m.gl ≤ m.gu ∧
    max (m.rmin ^ 2) (1 + (max 0 (max m.gl (-m.gu))) ^ 2) ≤ m.M ∧
    m.ulo ≤ m.uhi ∧ -st.kNegCap ≤ st.kPosCap ∧ st.c0 ≤ st.c1 ∧
    st.P0 ≤ st.D ∧
    0 ≤ st.raw ∧ st.raw ≤ (2 / 5 : ℚ) * (st.N : ℚ) ∧
    0 < extraPhaseCurvatureAtQ st.raw st.N st.D m.rmin) &&
  kOk &&
  checkPanelFourierModeWithHCap st.N st.Rmax m.M m.eta m.gl m.gu (2 * st.sqrtCert.sLo)
    (last.al + last.bl) st.kF st.sF hcCapOpt st.fourier &&
  rayNegOk && rayPosOk &&
  st.cornersCheck

private theorem panelStep15To19_moment_encloses {st : PanelStep15To19}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAtPos st.cell st.sqrtCert = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (st.Rmax : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hD : supportGapDefect P ≤ (st.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (st.lastFrame.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (st.lastFrame.al : ℝ) ≤ -g.left ∧ (st.lastFrame.bl : ℝ) ≤ g.right)
    (hrlBox : (st.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st.ruBox : ℝ))
    (hblBox : (st.blBox : ℝ) ≤ signedSecondMoment P)
    (hbuBox : signedSecondMoment P ≤ (st.buBox : ℝ))
    (hglBox : (st.glBox : ℝ) ≤ thirdSignedMoment P)
    (hguBox : thirdSignedMoment P ≤ (st.guBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st.etacBox : ℝ)) :
    MomentEnclosesAt st.moment P := by
  have hm0 := momentCellAt_encloses_pos hP hs hS hp hD hθ_act hgap
  let c := st.cell
  let s := st.sqrtCert
  let m0 := momentCellAt c s
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  have hrho_lo : (st.moment.rmin : ℝ) ≤ thirdAbsoluteMoment P := by
    have : st.moment.rmin = max m0.rmin st.rlBox := rfl
    rw [this, Rat.cast_max]; exact max_le hm0.rho.1 hrlBox
  have hrho_hi : thirdAbsoluteMoment P ≤ (st.moment.Rho : ℝ) := by
    have : st.moment.Rho = min m0.Rho st.ruBox := rfl
    rw [this, Rat.cast_min]; exact le_min hm0.rho.2 hruBox
  have hbeta_lo : (st.moment.betaLo : ℝ) ≤ signedSecondMoment P := by
    have : st.moment.betaLo = max m0.betaLo st.blBox := rfl
    rw [this, Rat.cast_max]; exact max_le hm0.beta.1 hblBox
  have hbeta_hi : signedSecondMoment P ≤ (st.moment.betaHi : ℝ) := by
    have : st.moment.betaHi = min m0.betaHi st.buBox := rfl
    rw [this, Rat.cast_min]; exact le_min hm0.beta.2 hbuBox
  have hM : fourthMoment P ≤ (st.moment.M : ℝ) := by
    have : st.moment.M = min m0.M st.McBox := rfl
    rw [this, Rat.cast_min]; exact le_min hm0.fourth hMcBox
  have hgl : (st.moment.gl : ℝ) ≤ thirdSignedMoment P := by
    have : st.moment.gl = max m0.gl (max ((316 / 100 : ℚ) * st.moment.rmin - 3 - st.D) st.glBox) := rfl
    rw [this, Rat.cast_max, Rat.cast_max]
    refine max_le hm0.gamma.1 (max_le ?_ hglBox)
    have hdef : supportGapDefect P =
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
    have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
      hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
    have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
      (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
    have hrmin_nn : 0 ≤ (st.moment.rmin : ℝ) := by
      have hm0_1 : (1 : ℚ) ≤ m0.rmin := le_max_left _ _
      have h1 : (1 : ℝ) ≤ (m0.rmin : ℝ) := by exact_mod_cast hm0_1
      have h2 : (m0.rmin : ℝ) ≤ (st.moment.rmin : ℝ) := by
        have heq : st.moment.rmin = max m0.rmin st.rlBox := rfl
        rw [heq, Rat.cast_max]; exact le_max_left _ _
      linarith only [h1, h2]
    have hrho_mul := mul_le_mul hsq10 hrho_lo hrmin_nn (Real.sqrt_nonneg _)
    push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
  have hgu : thirdSignedMoment P ≤ (st.moment.gu : ℝ) := by
    have : st.moment.gu = min m0.gu (min st.moment.Rho st.guBox) := rfl
    rw [this, Rat.cast_min, Rat.cast_min]
    exact le_min hm0.gamma.2
      (le_min ((le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hrho_hi)) hguBox)
  have habs_g : |thirdSignedMoment P| ≤ (st.moment.g : ℝ) := by
    have : st.moment.g = max (-st.moment.gl) st.moment.gu := rfl
    rw [this, Rat.cast_max, Rat.cast_neg]
    exact abs_le.mpr
      ⟨by linarith only [hgl, le_max_left (-(st.moment.gl : ℝ)) (st.moment.gu : ℝ)],
       hgu.trans (le_max_right _ _)⟩
  have hR0 : 0 ≤ (st.Rmax : ℝ) := by
    unfold sqrtValidAtPos at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1.le
  have heta : fifthAbsoluteMoment P ≤ (st.moment.eta : ℝ) := by
    have : st.moment.eta = min m0.eta (min st.etacBox (st.Rmax * st.moment.M)) := rfl
    rw [this, Rat.cast_min, Rat.cast_min]
    refine le_min hm0.fifth (le_min hetacBox ?_)
    have h5_le_4 : fifthAbsoluteMoment P ≤ (st.Rmax : ℝ) * fourthMoment P := by
      unfold fifthAbsoluteMoment fourthMoment
      rw [← integral_const_mul]
      refine integral_mono_ae h5 (h4.const_mul _) ?_
      filter_upwards [hS] with x hx
      have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
      rw [hx5]; exact mul_le_mul_of_nonneg_right hx (by positivity)
    push_cast; exact h5_le_4.trans (mul_le_mul_of_nonneg_left hM hR0)
  have homega : supportGapOmega P ∈ Icc (st.moment.ulo : ℝ) (st.moment.uhi : ℝ) := by
    let gammaLQ : ℚ := max 0 (max st.moment.gl (-st.moment.gu))
    have h4_ge_gl : 1 + (gammaLQ : ℝ) ^ 2 ≤ fourthMoment P := by
      have hpear := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
      have hγL_abs : (gammaLQ : ℝ) ≤ |thirdSignedMoment P| := by
        dsimp only [gammaLQ]; push_cast
        exact max_le (abs_nonneg _)
          (max_le (hgl.trans (le_abs_self _)) ((neg_le_neg hgu).trans (neg_le_abs _)))
      have hγL_nn : 0 ≤ (gammaLQ : ℝ) := by dsimp only [gammaLQ]; push_cast; exact le_max_left _ _
      have hsq : (gammaLQ : ℝ) ^ 2 ≤ thirdSignedMoment P ^ 2 := by
        rw [← sq_abs (thirdSignedMoment P)]
        exact (sq_le_sq₀ hγL_nn (abs_nonneg _)).2 hγL_abs
      linarith only [hpear, hsq]
    have h4_ge_rmin : (st.moment.rmin : ℝ) ^ 2 ≤ fourthMoment P := by
      have hrmin_nn : 0 ≤ (st.moment.rmin : ℝ) := by
        have hm0_1 : (1 : ℚ) ≤ m0.rmin := le_max_left _ _
        have h1 : (1 : ℝ) ≤ (m0.rmin : ℝ) := by exact_mod_cast hm0_1
        have h2 : (m0.rmin : ℝ) ≤ (st.moment.rmin : ℝ) := by
          have heq : st.moment.rmin = max m0.rmin st.rlBox := rfl
          rw [heq, Rat.cast_max]; exact le_max_left _ _
        linarith only [h1, h2]
      have hsq : (st.moment.rmin : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
        (sq_le_sq₀ hrmin_nn hP.thirdAbsoluteMoment_pos.le).2 hrho_lo
      linarith only [hsq, hP.fourthMoment_sub_rho_sq_nonneg h4]
    have hm4_lo : ((max (st.moment.rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) ≤ fourthMoment P := by
      push_cast; exact max_le h4_ge_rmin h4_ge_gl
    have hs_saved := hs
    unfold sqrtValidAtPos at hs
    simp only [Bool.and_eq_true] at hs
    have hs2 := hs.1.2
    simp only [sqrtValidAt, decide_eq_true_eq] at hs2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hal0, hbl0, _,
      _, _, hsHi0, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hs2
    obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
    obtain ⟨hA_le, hB_le, hdout_le⟩ :=
      gap_endpoints_and_charge_at_pos hP hs_saved hp hD hθ_act g hgL hgR hAg hBg
    have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
    have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
      simpa only [neg_neg] using g.measure_gap
    let G := boundedSupportGaps P
    let F := G.restrict {i | i ≠ g}
    let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
    have hsplit_sum : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
      split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
    have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
      fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
    have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
        (F.restrict s_posᶜ).v i ≤ g.left := by
      intro i
      refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
      rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
      · exact hh
      · exact False.elim (i.property hh)
    have hout_charge := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
      (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
    dsimp only at hout_charge
    have hcent_eq : G.charge1 g = halfAbsMean P * centralGapP1 (-g.left) g.right := by
      simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
        (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).1
    have halR : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
    have hblR : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
    have hP1_lo := centralGapP1_ge_rect_min halR hblR ⟨hAg, hA_le⟩ ⟨hBg, hB_le⟩
    have hP1_hi := centralGapP1_le_clipped_max halR hblR ⟨hAg, hA_le⟩ ⟨hBg, hB_le⟩
    let p1 (A B : ℚ) : ℚ := B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6
    have hp1_eq : ∀ A B : ℚ, ((p1 A B : ℚ) : ℝ) = centralGapP1 (A : ℝ) (B : ℝ) := by
      intro A B; dsimp only [p1]; unfold centralGapP1; push_cast; ring
    let j1_c_loQ : ℚ := min (p1 c.al c.bl) (p1 s.vNeg c.bl)
    let j1_c_hiQ : ℚ := p1 (min (max s.vPos c.al) s.vNeg) s.vPos
    have hj1c_lo : (j1_c_loQ : ℝ) ≤ centralGapP1 (-g.left) g.right := by
      dsimp only [j1_c_loQ]; rw [Rat.cast_min, hp1_eq, hp1_eq]; exact hP1_lo
    have hj1c_hi : centralGapP1 (-g.left) g.right ≤ (j1_c_hiQ : ℝ) := by
      dsimp only [j1_c_hiQ]
      have : ((min (max s.vPos c.al) s.vNeg : ℚ) : ℝ) = min (max (s.vPos : ℝ) c.al) s.vNeg := by
        push_cast only [Rat.cast_min, Rat.cast_max]
      rw [hp1_eq, this]; exact hP1_hi
    have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
    have hcent_lo : min ((m0.ml : ℝ) * j1_c_loQ) ((m0.mu : ℝ) * j1_c_loQ) ≤ G.charge1 g := by
      rw [hcent_eq]
      rcases le_total 0 (j1_c_loQ : ℝ) with hc0 | hc0
      · exact (min_le_left _ _).trans (mul_le_mul hm0.halfAbs.1 hj1c_lo hc0 hm_nn)
      · exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_right hm0.halfAbs.2 hc0).trans
            (mul_le_mul_of_nonneg_left hj1c_lo hm_nn))
    have hcent_hi : G.charge1 g ≤ max 0 ((m0.mu : ℝ) * j1_c_hiQ) := by
      rw [hcent_eq]
      rcases le_total 0 (centralGapP1 (-g.left) g.right) with hp10 | hp10
      · exact (mul_le_mul hm0.halfAbs.2 hj1c_hi hp10
          (by exact_mod_cast hsHi0.le)).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hm_nn hp10).trans (le_max_left _ _)
    have hJ1_def : supportGapJ1 P = G.J1 := rfl
    have hJ1_bd := hP.supportGapJ1_bounds h4
    let j1LoQ : ℚ := m0.ulo - (max (m0.rmin ^ 2) (1 + (max 0 (max m0.gl (-m0.gu))) ^ 2) - 3) / 6
    let j1HiQ : ℚ := m0.uhi - (m0.M - 3) / 6
    have hj1Lo_eq : j1LoQ = max (-m0.M / 6)
        (min (m0.ml * j1_c_loQ) (m0.mu * j1_c_loQ) -
          min ((c.R / 4) * c.D) ((c.R / 2) * m0.dout / (3162277660 / 1000000000 + 1))) := by
      dsimp only [j1LoQ, m0, momentCellAt, p1, j1_c_loQ]; ring
    have hj1Hi_eq : j1HiQ = min (m0.M / 2)
        (max 0 (m0.mu * j1_c_hiQ) +
          min ((c.R / 4) * c.D) ((c.R / 2) * m0.dout / (3162277660 / 1000000000 - 1))) := by
      dsimp only [j1HiQ, m0, momentCellAt, p1, j1_c_hiQ]; ring
    have hcR0 : 0 ≤ (c.R : ℝ) := hR0
    have hJ1_lo0 : (j1LoQ : ℝ) ≤ supportGapJ1 P := by
      rw [hj1Lo_eq]
      push_cast only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_neg, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
      refine max_le (by linarith only [hJ1_bd.1, hm0.fourth]) ?_
      rw [hJ1_def, hsplit_sum]
      have hmin_lo : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          ((m0.dout : ℝ) / (3162277660 / 1000000000 + 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * (m0.dout : ℝ) / (3162277660 / 1000000000 + 1)) := by
        rw [mul_min_of_nonneg _ _ (div_nonneg hcR0 (by norm_num))]
        congr 1 <;> ring
      dsimp only [m0, c, PanelStep15To19.cell] at hcent_lo hmin_lo hout_charge ⊢
      linarith only [hcent_lo, hout_charge.1.1, hmin_lo]
    have hJ1_hi0 : supportGapJ1 P ≤ (j1HiQ : ℝ) := by
      rw [hj1Hi_eq]
      push_cast only [Rat.cast_min, Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
        Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      refine le_min (by linarith only [hJ1_bd.2, hm0.fourth]) ?_
      rw [hJ1_def, hsplit_sum]
      have hmin_hi : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          ((m0.dout : ℝ) / (3162277660 / 1000000000 - 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * (m0.dout : ℝ) / (3162277660 / 1000000000 - 1)) := by
        rw [mul_min_of_nonneg _ _ (div_nonneg hcR0 (by norm_num))]
        congr 1 <;> ring
      dsimp only [m0, c, PanelStep15To19.cell] at hcent_hi hmin_hi hout_charge ⊢
      linarith only [hcent_hi, hout_charge.1.2, hmin_hi]
    have hO_eq : supportGapOmega P = supportGapJ1 P + (fourthMoment P - 3) / 6 := rfl
    have hulo_eq : st.moment.ulo = max (-st.moment.M / 6) j1LoQ +
        (max (st.moment.rmin ^ 2) (1 + gammaLQ ^ 2) - 3) / 6 := rfl
    have huhi_eq : st.moment.uhi = min (st.moment.M / 2) j1HiQ + (st.moment.M - 3) / 6 := rfl
    constructor
    · rw [hO_eq, hulo_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
      have hj1 : ((max (-st.moment.M / 6) j1LoQ : ℚ) : ℝ) ≤ supportGapJ1 P := by
        rw [Rat.cast_max]; exact max_le (by push_cast; linarith only [hJ1_bd.1, hM]) hJ1_lo0
      linarith only [hj1, hm4_lo]
    · rw [hO_eq, huhi_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
      have hj2 : supportGapJ1 P ≤ ((min (st.moment.M / 2) j1HiQ : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; linarith only [hJ1_bd.2, hM]) hJ1_hi0
      linarith only [hj2, hM]
  exact
    { rho := ⟨hrho_lo, hrho_hi⟩
      beta := ⟨hbeta_lo, hbeta_hi⟩
      fourth := hM
      gamma := ⟨hgl, hgu⟩
      abs_gamma := habs_g
      fifth := heta
      omega := homega
      halfAbs := hm0.halfAbs
      gap := hm0.gap }

private theorem list_max_cornerQuad15To19 (st : PanelStep15To19) (pos : Bool) (v : ℝ) :
    ∀ cs : List (ℚ × ℚ), ∃ M : ℝ, (∀ cr ∈ cs, cornerQuadAt15To19 st pos cr.1 cr.2 v ≤ M) ∧
      (cs ≠ [] → ∃ cr ∈ cs, M = cornerQuadAt15To19 st pos cr.1 cr.2 v)
  | [] => ⟨0, fun _ h => False.elim (List.not_mem_nil h), fun h => False.elim (h rfl)⟩
  | [cr] => ⟨cornerQuadAt15To19 st pos cr.1 cr.2 v,
      fun _ h => by rcases List.mem_singleton.mp h with rfl; exact le_rfl,
      fun _ => ⟨cr, List.mem_singleton_self _, rfl⟩⟩
  | cr :: cr2 :: rest => by
      obtain ⟨M', hle', hex'⟩ := list_max_cornerQuad15To19 st pos v (cr2 :: rest)
      obtain ⟨cr_m, hm_mem, rfl⟩ := hex' (List.cons_ne_nil _ _)
      rcases le_total (cornerQuadAt15To19 st pos cr.1 cr.2 v) (cornerQuadAt15To19 st pos cr_m.1 cr_m.2 v) with h | h
      · refine ⟨cornerQuadAt15To19 st pos cr_m.1 cr_m.2 v, fun x hx => ?_,
          fun _ => ⟨cr_m, List.mem_cons_of_mem _ hm_mem, rfl⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hle' x hx'
      · refine ⟨cornerQuadAt15To19 st pos cr.1 cr.2 v, fun x hx => ?_,
          fun _ => ⟨cr, List.mem_cons_self, rfl⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (hle' x hx').trans h

private theorem panelStep15To19_corner_unpack (st : PanelStep15To19) (H : ℝ)
    {m : CentralMomentCell} (hm_eq : st.moment = m)
    {c' r' : ℚ} (hc'0 : 0 ≤ (c' : ℝ))
    (hdec : (let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
       let Qno := centralCurvatureNoExtraQ m ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) c' r'
       let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
       let Bp := centralLinearQ m st.kNegCap st.kPosCap ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF true c'
       let Bn := centralLinearQ m st.kNegCap st.kPosCap ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF false c'
       let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
       decide (0 < Qno ∧ 0 < Qex ∧
         A + Bp ^ 2 / (4 * Qno) ≤ st.rawNext ∧
         A + Bn ^ 2 / (4 * Qno) ≤ st.rawNext ∧
         A - reb + Bp ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext ∧
         A - reb + Bn ^ 2 / (4 * Qex) ≤ (997 / 15000) * st.WNext)) = true)
    (pos : Bool) :
    let φ_lo : ℝ := (39886 / 100000 : ℝ) * (1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)))
    (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) +
      (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ)) * |H| -
      centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) * |H| ^ 2 ≤ (st.rawNext : ℝ) ∧
    cornerQuadAt15To19 st pos c' r' |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) ∧
    (∀ α₀ α₁ : ℝ, (max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000))) * (r' : ℝ) ≤
        (α₀ + α₁ * (c' : ℝ)) * (r' : ℝ) →
      (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) -
        (α₀ + α₁ * (c' : ℝ)) * (r' : ℝ) +
        (centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ)) * |H| -
        (centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) +
          extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (r' : ℝ)) * |H| ^ 2 ≤
        cornerQuadAt15To19 st pos c' r' |H|) := by
  dsimp only at hdec ⊢
  rw [decide_eq_true_eq] at hdec
  obtain ⟨hQn0, hQe0, hrp, hrn, hwp, hwn⟩ := hdec
  let φ_lo : ℝ := (39886 / 100000 : ℝ) * (1 - 5 * (st.raw : ℝ) / (2 * (st.N : ℝ)))
  let phiQ := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let Qno_Q := centralCurvatureNoExtraQ m phiQ c' r'
  let Qex_Q := Qno_Q + extraPhaseCurvatureAtQ st.raw st.N st.D r'
  let A_Q := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m st.P0 r'
  let reb_Q := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
  have hQn_eq : (Qno_Q : ℝ) = centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) := by
    dsimp only [Qno_Q, phiQ, φ_lo]; unfold centralCurvatureNoExtraQ centralCurvatureNoExtra
    push_cast; rfl
  have hQe_eq : (Qex_Q : ℝ) =
      centralCurvatureNoExtra m φ_lo (c' : ℝ) (r' : ℝ) +
        extraPhaseCurvature (st.raw : ℝ) (st.N : ℝ) (st.D : ℝ) (r' : ℝ) := by
    dsimp only [Qex_Q, Qno_Q, phiQ, φ_lo]
    unfold centralCurvatureNoExtraQ extraPhaseCurvatureAtQ centralCurvatureNoExtra extraPhaseCurvature
    push_cast; rfl
  have hB_eq : (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) =
      centralSignedLinear m (st.kNegCap : ℝ) (st.kPosCap : ℝ) φ_lo pos (c' : ℝ) + (st.sF : ℝ) := by
    cases pos
    · unfold centralLinearQ centralSignedLinear; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [phiQ, φ_lo]; push_cast; ring
    · unfold centralLinearQ centralSignedLinear; simp only [↓reduceIte]
      dsimp only [phiQ, φ_lo]; push_cast; ring
  have hA_le : (st.kF : ℝ) + (c' : ℝ) * finiteConstATight st.cell st.sqrtCert m st.P0 (r' : ℝ) ≤ (A_Q : ℝ) := by
    dsimp only [A_Q]; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (finiteConstATight_le_cast st.cell st.sqrtCert m st.P0 r') hc'0)
  have hreb_eq : (reb_Q : ℝ) = max (st.K : ℝ) ((st.N : ℝ) * ((c' : ℝ) - 40974 / 100000)) * (r' : ℝ) := by
    dsimp only [reb_Q]; push_cast; rfl
  have hQnR : 0 < (Qno_Q : ℝ) := by dsimp only [Qno_Q, phiQ]; exact_mod_cast hQn0
  have hQeR : 0 < (Qex_Q : ℝ) := by dsimp only [Qex_Q, Qno_Q, phiQ]; exact_mod_cast hQe0
  have quad_peak {A' B' Q' M' : ℝ} (hQp : 0 < Q') (hcap : A' + B' ^ 2 / (4 * Q') ≤ M') :
      A' + B' * |H| - Q' * |H| ^ 2 ≤ M' := by
    have hsq : 0 ≤ (2 * Q' * |H| - B') ^ 2 / (4 * Q') := div_nonneg (sq_nonneg _) (by positivity)
    have hid : A' + B' * |H| - Q' * |H| ^ 2 =
        (A' + B' ^ 2 / (4 * Q')) - (2 * Q' * |H| - B') ^ 2 / (4 * Q') := by field_simp [hQp.ne']; ring
    linarith only [hid, hsq, hcap]
  have hraw_pk : (A_Q : ℝ) + (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) ^ 2 /
      (4 * (Qno_Q : ℝ)) ≤ (st.rawNext : ℝ) := by
    dsimp only [A_Q, Qno_Q, phiQ]
    cases pos
    · exact_mod_cast hrn
    · exact_mod_cast hrp
  have hW_pk : ((A_Q - reb_Q : ℚ) : ℝ) + (centralLinearQ m st.kNegCap st.kPosCap phiQ st.sF pos c' : ℝ) ^ 2 /
      (4 * (Qex_Q : ℝ)) ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) := by
    dsimp only [A_Q, reb_Q, Qex_Q, Qno_Q, phiQ]
    cases pos
    · have hc := (Rat.cast_le (K := ℝ)).2 hwn; push_cast at hc ⊢; exact hc
    · have hc := (Rat.cast_le (K := ℝ)).2 hwp; push_cast at hc ⊢; exact hc
  refine ⟨?_, ?_, ?_⟩
  · have hpk := quad_peak hQnR hraw_pk
    rw [hQn_eq, hB_eq] at hpk
    dsimp only [φ_lo] at hpk hA_le ⊢
    linarith only [hA_le, hpk]
  · unfold cornerQuadAt15To19; dsimp only; rw [hm_eq]; exact quad_peak hQeR hW_pk
  · intro α₀ α₁ hreb_le
    unfold cornerQuadAt15To19; dsimp only; rw [hm_eq]
    dsimp only [φ_lo, phiQ, A_Q, Qno_Q, Qex_Q, reb_Q] at hQe_eq hB_eq hA_le hreb_eq ⊢
    rw [Rat.cast_sub, ← hQe_eq, ← hB_eq, hreb_eq]
    linarith only [hA_le, hreb_le]

set_option maxHeartbeats 800000 in
theorem panelStep15To19_validWithHCap_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {alInit blInit : ℚ} {st : PanelStep15To19}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hst : st.validWithHCap tbl cRay S e q hcCapOpt alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : st.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (st.K : ℝ) / (st.N : ℝ) ≤ optimalConstant n)
    (hK_exc : (st.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (st.cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNeg : ℝ)) (st.rPos : ℝ))
    (hD : supportGapDefect P ≤ (st.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (st.raw : ℝ))
    (hrlBox : (st.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hruBox : thirdAbsoluteMoment P ≤ (st.ruBox : ℝ))
    (hblBox : (st.blBox : ℝ) ≤ signedSecondMoment P)
    (hbuBox : signedSecondMoment P ≤ (st.buBox : ℝ))
    (hglBox : (st.glBox : ℝ) ≤ thirdSignedMoment P)
    (hguBox : thirdSignedMoment P ≤ (st.guBox : ℝ))
    (hMcBox : fourthMoment P ≤ (st.McBox : ℝ))
    (hetacBox : fifthAbsoluteMoment P ≤ (st.etacBox : ℝ))
    (hgap_init : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    conservationRemainder P n H (optimalConstant n) ≤ (st.rawNext : ℝ) ∧
    (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ) ∧
    (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ)) ∧
    MomentEnclosesAt st.moment P ∧
    (∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      FiniteGeomEncloses P g st.lastFrame ∧
      max (alInit : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left ∧
      max (blInit : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right) ∧
    (∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ corners,
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt15To19 st pos cr.1 cr.2 |H|) := by
  dsimp only
  unfold PanelStep15To19.validWithHCap PanelStep15To19.cornersCheck at hst
  generalize hm0_gen : momentCellAt st.cell st.sqrtCert = m0_val at hst
  generalize hm_gen : st.moment = m at hst ⊢
  have hm_dout_eq : m.dout = (momentCellAt st.cell st.sqrtCert).dout := by
    rw [← hm_gen]; rfl
  have hc1_eq : st.c1 = min st.cap (40974 / 100000 + st.raw / ((st.N : ℚ) * m.rmin)) := by
    unfold PanelStep15To19.c1; rw [hm_gen]
  simp only [Bool.and_eq_true] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, hkOk⟩, hfMode⟩, hrayN⟩, hrayP⟩, hcc⟩ := hst
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨hN25, hK0, _, _, _, hD_lt, hpl_eq, hpu_eq, hD_eq,
    hf0_al0, hf0_alI, hf0_bl0, hf0_blI, hv0, hth0, hin0, _, _, _⟩ := hhdr
  rw [decide_eq_true_eq] at hchecks
  obtain ⟨hθ13, hrmin1, _, _, _, _, _, hc0_le_c1, _, _, hrawN, hqex_pos⟩ := hchecks
  have hsV : sqrtValidAtPos st.cell st.sqrtCert = true := by
    have : { st.cell with theta := min st.lastFrame.theta (1 / 3) } = st.cell := by
      dsimp [PanelStep15To19.cell]; rw [min_eq_left hθ13]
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
  have hEncL := finiteGeomFrame_accepted_sound hP hgL hgR henvV hp_env hD_env hsupp
    st.f0 st.fRest hacc hEnc0
  have hlastV := finiteGeomFrame_last_valid st.f0 st.fRest hacc
  have hS_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (st.Rmax : ℝ) := by
    have hcast : (st.Rmax : ℝ) = max (st.rNeg : ℝ) (st.rPos : ℝ) := Rat.cast_max _ _
    rw [hcast]; exact ae_abs_le_max_of_ae_mem_Icc hsupp
  have hm := panelStep15To19_moment_encloses hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hrlBox hruBox hblBox hbuBox hglBox hguBox hMcBox hetacBox
  rw [hm_gen] at hm
  have hm0 := momentCellAt_encloses_pos hP hsV hS_sym hp hD hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩
  simp only [hθ13, ↓reduceIte, decide_eq_true_eq] at hkOk
  rw [← hm0_gen] at hkOk
  have hsV2 : sqrtValidAt { st.cell with R := max st.cell.R 2 } st.sqrtCert = true := by
    have hsV' := hsV; unfold sqrtValidAtPos at hsV'; simp only [Bool.and_eq_true] at hsV'; exact hsV'.1.2
  have hsHi_le_vHi : st.sqrtCert.sHi ≤ st.env.vHi := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV2
    simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
    rw [hsV2.2.1]; dsimp [PanelStep15To19.cell]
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
  have hk1 := k1Moment_enclosure_at_pos hP hsV ⟨hlastV.2.2.2.2.1, hgLo_sHi⟩ hkOk hS_sym hp hEncL.1
    ⟨g, hgL, hgR, hEncL.2.2.1, hEncL.2.2.2⟩ hm0
  have hsLo_eq : st.sqrtCert.sLo = min (st.pl * (1 - st.pl)) (st.pu * (1 - st.pu)) := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV2; exact hsV2.1
  have htwoS_le : ((2 * st.sqrtCert.sLo : ℚ) : ℝ) ≤
      2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) := by
    rw [← probMeasure_coe_eq_measureReal]
    have hps := (rightExclusion_mul_one_sub_bounds hp).1
    have h1 : (st.sqrtCert.sLo : ℝ) = min ((st.pl : ℝ) * (1 - (st.pl : ℝ))) ((st.pu : ℝ) * (1 - (st.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    push_cast; linarith only [h1, hps]
  have hgapSum : ((st.lastFrame.al + st.lastFrame.bl : ℚ) : ℝ) ≤ -g.left + g.right := by
    dsimp only [PanelStep15To19.lastFrame]; push_cast; linarith only [hEncL.2.2.1, hEncL.2.2.2]
  obtain ⟨_, hE⟩ := checkPanelFourierModeWithHCap_sound hP hNn H hS_sym hm.fourth hm.fifth hm.gamma
    htwoS_le hgL hgR hgapSum hhc_cap hfMode
  have hN0 : 0 < st.N := by omega
  have hrN_R : (st.raw : ℝ) ≤ (2 / 5 : ℝ) * (st.N : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).2 hrawN; push_cast at hc; exact hc
  have hrmin_pos : 0 < (m.rmin : ℝ) := by exact_mod_cast (by linarith only [hrmin1] : (0 : ℚ) < m.rmin)
  obtain ⟨hc_mem_raw, hφ⟩ := density_and_score_at hP hN0 hNn H hatt hc_ce hrN_R hrmin_pos hm.rho.1 hraw
  have hc0_le : (st.c0 : ℝ) ≤ optimalConstant n := by
    unfold PanelStep15To19.c0; push_cast; linarith only [certConstCE_lower, hc_lo_K]
  have hc1_ge : optimalConstant n ≤ (st.c1 : ℝ) := by
    rw [hc1_eq, Rat.cast_min]
    refine le_min hc_cap ?_; push_cast; exact hc_mem_raw.2
  have hc0_nn : 0 ≤ (st.c0 : ℝ) := by
    unfold PanelStep15To19.c0; push_cast
    have : 0 ≤ (st.K : ℝ) / (st.N : ℝ) := div_nonneg (by exact_mod_cast hK0) (by positivity)
    linarith only [this]
  have hc_nn : 0 ≤ optimalConstant n := hc0_nn.trans hc0_le
  have hP0_le : (st.P0 : ℝ) ≤ supportGapDefect P := by
    have hcell := cell_P0_le_defect_pos hP hsV hp hEncL.1 g hgL hgR
    dsimp only [PanelStep15To19.cell] at hcell
    unfold PanelStep15To19.P0
    exact hcell
  have hA_bound := finiteConstATight_bound_pos hP hsV hS_sym hp hP0_le hD hEncL.1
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
          cornerQuadAt15To19 st pos cr.1 cr.2 |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) ∧
          (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt15To19 st pos cr.1 cr.2 |H| := by
    intro cL cR α₀ α₁ hcL0 hcL hcR haff_exc hreb_corners hcL_mem hcR_mem pos hray
    have hall := List.all_eq_true.mp hcc
    have hL_pair := (Bool.and_eq_true _ _).mp (hall cL hcL_mem)
    have hR_pair := (Bool.and_eq_true _ _).mp (hall cR hcR_mem)
    have hcR0 : 0 ≤ (cR : ℝ) := hcL0.trans (hcL.trans hcR)
    have hu00 := panelStep15To19_corner_unpack st H hm_gen hcL0 hL_pair.1 pos
    have hu01 := panelStep15To19_corner_unpack st H hm_gen hcL0 hL_pair.2 pos
    have hu10 := panelStep15To19_corner_unpack st H hm_gen hcR0 hR_pair.1 pos
    have hu11 := panelStep15To19_corner_unpack st H hm_gen hcR0 hR_pair.2 pos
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
        max (max (cornerQuadAt15To19 st pos cL m.rmin |H|) (cornerQuadAt15To19 st pos cL m.Rho |H|))
            (max (cornerQuadAt15To19 st pos cR m.rmin |H|) (cornerQuadAt15To19 st pos cR m.Rho |H|)) := by
      dsimp only [Qex_fun, φ_lo] at hD_le h4c_W hu00 hu01 hu10 hu11 ⊢
      simp only [sub_zero] at hD_le h4c_W
      refine (hD_le.trans h4c_W).trans (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_))
      · exact hu00.2.2 α₀ α₁ (hreb_corners cL (by simp) m.rmin (by simp))
      · exact hu01.2.2 α₀ α₁ (hreb_corners cL (by simp) m.Rho (by simp))
      · exact hu10.2.2 α₀ α₁ (hreb_corners cR (by simp) m.rmin (by simp))
      · exact hu11.2.2 α₀ α₁ (hreb_corners cR (by simp) m.Rho (by simp))
    obtain ⟨M_c, hM_le_all, hM_ex⟩ := list_max_cornerQuad15To19 st pos |H|
      [(cL, m.rmin), (cL, m.Rho), (cR, m.rmin), (cR, m.Rho)]
    obtain ⟨cr, hcr_4, hM_eq⟩ := hM_ex (by simp)
    have hmax4_le_M : max (max (cornerQuadAt15To19 st pos cL m.rmin |H|) (cornerQuadAt15To19 st pos cL m.Rho |H|))
        (max (cornerQuadAt15To19 st pos cR m.rmin |H|) (cornerQuadAt15To19 st pos cR m.Rho |H|)) ≤ M_c :=
      max_le (max_le (hM_le_all (cL, m.rmin) (by simp)) (hM_le_all (cL, m.Rho) (by simp)))
        (max_le (hM_le_all (cR, m.rmin) (by simp)) (hM_le_all (cR, m.Rho) (by simp)))
    have hcr_in_corners : cr ∈ st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)]) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_4
      rcases hcr_4 with rfl | rfl | rfl | rfl
      · exact List.mem_flatMap.mpr ⟨cL, hcL_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cL, hcL_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cR, hcR_mem, by simp⟩
      · exact List.mem_flatMap.mpr ⟨cR, hcR_mem, by simp⟩
    have hcr_W : cornerQuadAt15To19 st pos cr.1 cr.2 |H| ≤ (997 / 15000 : ℝ) * (st.WNext : ℝ) := by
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
      unfold PanelStep15To19.cSplit at hsp_le; push_cast at hsp_le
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
      unfold PanelStep15To19.cSplit at hc'_sp; push_cast at hc'_sp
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
      unfold PanelStep15To19.cSplit at hsp_c'; push_cast at hsp_c'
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
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt15To19 st pos cr.1 cr.2 |H| := by
    intro pos hray
    by_cases hsp_mid : st.c0 < st.cSplit ∧ st.cSplit < st.c1
    · have hcc_eq : st.cCorners = [st.c0, st.cSplit, st.c1] := by
        unfold PanelStep15To19.cCorners; simp [hsp_mid]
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
        unfold PanelStep15To19.cCorners; simp [hsp_mid]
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
  have hsupp_next : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ) := by
    have hneg_ae : ∀ᵐ x ∂(P : Measure ℝ), -(st.rNegNext : ℝ) ≤ x := by
      unfold PanelStep15To19.rNegNext
      cases hrN_eq : st.rNegNext40 with
      | none => exact hsupp.mono fun _ hx => hx.1
      | some trip =>
        rcases trip with ⟨R40, rhoU, bNegU⟩
        rw [hrN_eq] at hrayN
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayN
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbNeg_or⟩, hray_ok⟩ := hrayN
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : -signedSecondMoment P ≤ bNegU.toReal := by
          rcases hbNeg_or with hbNeg_le | ⟨hb0, hb1, hgap_q⟩
          · exact (neg_le_neg hm.beta.1).trans (by rw [← sratToRat_cast]; exact_mod_cast hbNeg_le)
          · have hb0R : 0 < bNegU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
            have hb1R : bNegU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
            have hgapR : rhoU.toReal ^ 2 * (1 - bNegU.toReal ^ 2) < (1 + bNegU.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hP.abs_signedSecondMoment_lt_of_rho_le hρ_le_rU ⟨hb0R.le, hb1R⟩ hgapR
            exact (neg_lt.mp (abs_lt.mp habs).1).le
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayNegWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    have hpos_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ (st.rPosNext : ℝ) := by
      unfold PanelStep15To19.rPosNext
      cases hrP_eq : st.rPosNext40 with
      | none => exact hsupp.mono fun _ hx => hx.2
      | some trip =>
        rcases trip with ⟨R40, rhoU, bPosU⟩
        rw [hrP_eq] at hrayP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayP
        obtain ⟨⟨⟨hrU_p, hbU_v⟩, hRho_le, hbPos_or⟩, hray_ok⟩ := hrayP
        have hρ_le_rU : thirdAbsoluteMoment P ≤ rhoU.toReal :=
          hm.rho.2.trans (by rw [← uratToRat_cast]; exact_mod_cast hRho_le)
        have hβ_le_bU : signedSecondMoment P ≤ bPosU.toReal := by
          rcases hbPos_or with hbPos_le | ⟨hb0, hb1, hgap_q⟩
          · exact hm.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbPos_le)
          · have hb0R : 0 < bPosU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
            have hb1R : bPosU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
            have hgapR : rhoU.toReal ^ 2 * (1 - bPosU.toReal ^ 2) < (1 + bPosU.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hP.abs_signedSecondMoment_lt_of_rho_le hρ_le_rU ⟨hb0R.le, hb1R⟩ hgapR
            exact (abs_lt.mp habs).2.le
        filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
        have hlt := checkSignedSupportRayPosWithTable_sound hP htbl hscale hray_ok
          hnLo hnHi hA hatt hc_ray hq_ge
          (DInterval.mem_ofURat (URat.valid_of_pos hrU_p))
          (DInterval.mem_ofSRat hbU_v) hρ_le_rU hβ_le_bU hy
        push_cast; exact hlt.le
    exact hneg_ae.and hpos_ae
  exact ⟨hmain.1, hmain.2, hsupp_next, hm,
    ⟨g, hgL, hgR, hEncL, max_le hal_g hEncL.2.2.1, max_le hbl_g hEncL.2.2.2⟩,
    fun pos hray => (hbranch pos hray).2.2⟩

/-- Fast exclusion certificate for `15 ≤ n ≤ 19` with positive-radius `sqrtValidAtPos`,
`(glBox, guBox)`, and optional pre-geometry support-ray contractions `(rNeg40Opt, rPos40Opt)`. -/
structure QuickExclude15To19 where
  N : ℕ
  K : ℚ
  cap : ℚ
  pl : ℚ
  pu : ℚ
  rNeg : ℚ
  rPos : ℚ
  D : ℚ
  raw : ℚ
  rlBox : ℚ
  ruBox : ℚ
  blBox : ℚ
  buBox : ℚ
  glBox : ℚ
  guBox : ℚ
  McBox : ℚ
  env : CentralGeomEnv
  rNeg40Opt : Option (Nat × URat × SRat)
  rPos40Opt : Option (Nat × URat × SRat)
  fOpt : Option (FiniteGeomFrame × List (FiniteGeomFrame × Bool) × CentralSqrtCert)
deriving DecidableEq, Repr

def QuickExclude15To19.rNegEff (qe : QuickExclude15To19) : ℚ :=
  match qe.rNeg40Opt with
  | none => qe.rNeg
  | some (R40, _, _) => (R40 : ℚ) / 40

def QuickExclude15To19.rPosEff (qe : QuickExclude15To19) : ℚ :=
  match qe.rPos40Opt with
  | none => qe.rPos
  | some (R40, _, _) => (R40 : ℚ) / 40

def evalQeRayNegOk15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ruBox pl pu thetaHi : ℚ) : Option (Nat × URat × SRat) → Bool
  | none => true
  | some (R40, rhoU, bNegU) =>
    let betaLo0 := 1 - 2 * pu - 2 * (1 - pl) * thetaHi
    rhoU.pos && bNegU.valid &&
    decide (0 < R40 ∧ ruBox ≤ uratToRat rhoU ∧
      (-betaLo0 ≤ sratToRat bNegU ∨
        (0 < sratToRat bNegU ∧ sratToRat bNegU < 1 ∧
          (uratToRat rhoU) ^ 2 * (1 - (sratToRat bNegU) ^ 2) <
            (1 + (sratToRat bNegU) ^ 2) ^ 2))) &&
    checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat rhoU) S e q
      (DInterval.ofSRat bNegU) R40

def evalQeRayPosOk15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ruBox pl pu thetaHi : ℚ) : Option (Nat × URat × SRat) → Bool
  | none => true
  | some (R40, rhoU, bPosU) =>
    let betaHi0 := 1 - 2 * pl + 2 * pu * thetaHi
    rhoU.pos && bPosU.valid &&
    decide (0 < R40 ∧ ruBox ≤ uratToRat rhoU ∧
      (betaHi0 ≤ sratToRat bPosU ∨
        (0 < sratToRat bPosU ∧ sratToRat bPosU < 1 ∧
          (uratToRat rhoU) ^ 2 * (1 - (sratToRat bPosU) ^ 2) <
            (1 + (sratToRat bPosU) ^ 2) ^ 2))) &&
    checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat rhoU) S e q
      (DInterval.ofSRat bPosU) R40

def QuickExclude15To19.valid (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (alInit blInit : ℚ) (qe : QuickExclude15To19) : Bool :=
  qe.env.Valid &&
  decide (5 ≤ qe.N ∧ 0 ≤ qe.K ∧ 0 < qe.rNeg ∧ 0 < qe.rPos ∧ 0 < qe.rNegEff ∧ 0 < qe.rPosEff ∧
    qe.D < (3162 / 1000 : ℚ) - 1 ∧
    qe.env.pl = qe.pl ∧ qe.env.pu = qe.pu ∧ qe.env.D = qe.D ∧
    1 ≤ qe.rlBox ∧ 0 ≤ qe.raw ∧ qe.raw ≤ (2 / 5 : ℚ) * (qe.N : ℚ)) &&
  match qe.fOpt with
  | none =>
    let base0 := min (3 * (3162277660 / 1000000000 + 1) * blInit)
      (3 * (3162277660 / 1000000000 + 3) * alInit)
    decide (qe.rNeg40Opt.isNone ∧ qe.rPos40Opt.isNone ∧
      0 < alInit ∧ 0 < blInit ∧ (3 / 2 : ℚ) * qe.env.reserve ≤ base0 ∧ qe.D < qe.env.reserve)
  | some (f0, fRest, sqC) =>
    let base0 := min (3 * (3162277660 / 1000000000 + 1) * f0.bl)
      (3 * (3162277660 / 1000000000 + 3) * f0.al)
    let vPrice0 := base0 - (3 / 2 : ℚ) * qe.env.reserve
    let last := FiniteGeomFrame.last f0 fRest
    let baseL := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
      (3 * (3162277660 / 1000000000 + 3) * last.al)
    let Rmax := max qe.rNegEff qe.rPosEff
    let cell : Floor47Cell := ⟨qe.pl, qe.pu, qe.D, last.theta, last.al, last.bl, Rmax⟩
    decide (0 < f0.al ∧ f0.al ≤ alInit ∧ 0 < f0.bl ∧ f0.bl ≤ blInit ∧
      0 ≤ f0.theta ∧
      0 < vPrice0 ∧ qe.D - qe.env.reserve ≤ vPrice0 * f0.theta ∧
      (f0.inward = 1 ∨ qe.D ≤ 4 * min f0.al f0.bl * f0.inward)) &&
    evalQeRayNegOk15To19 tbl cRay S e q qe.ruBox qe.pl qe.pu f0.theta qe.rNeg40Opt &&
    evalQeRayPosOk15To19 tbl cRay S e q qe.ruBox qe.pl qe.pu f0.theta qe.rPos40Opt &&
    FiniteGeomFrame.accepted qe.env qe.rNegEff qe.rPosEff f0 fRest &&
    (decide ((3 / 2 : ℚ) * qe.env.reserve ≤ baseL ∧ qe.D < qe.env.reserve) ||
     decide (last.al > sqC.vNeg ∧ 0 ≤ sqC.vNeg ∧ (qe.pu / (1 - qe.pu)) ≤ sqC.vNeg ^ 2) ||
     decide (last.bl > sqC.vPos ∧ 0 ≤ sqC.vPos ∧ ((1 - qe.pl) / qe.pl) ≤ sqC.vPos ^ 2) ||
     (sqrtValidAtPos cell sqC &&
      decide (last.theta ≤ 1 / 3) &&
      (let m0 := momentCellAt cell sqC
       let rmin := max m0.rmin qe.rlBox
       let Rho := min m0.Rho qe.ruBox
       let M := min m0.M qe.McBox
       let gl := max m0.gl (max ((316 / 100 : ℚ) * rmin - 3 - qe.D) qe.glBox)
       let gu := min m0.gu (min Rho qe.guBox)
       let gammaL := max 0 (max gl (-gu))
       let m4Lo := max (rmin ^ 2) (1 + gammaL ^ 2)
       let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - qe.pu)
         (qe.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
       let p0 := (6 + 2 * (3162277660 / 1000000000 : ℚ)) * sqC.thetaThreeHalves /
         sqC.sHi_hi * dist ^ 2
       let c0 := 4097 / 10000 + qe.K / (qe.N : ℚ)
       let c1 := min qe.cap (40974 / 100000 + qe.raw / ((qe.N : ℚ) * rmin))
       decide (qe.D < p0 ∨ Rho < rmin ∨ min m0.betaHi qe.buBox < max m0.betaLo qe.blBox ∨ gu < gl ∨ M < m4Lo ∨ c1 < c0))))

set_option maxHeartbeats 800000 in
theorem quickExclude15To19_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {alInit blInit : ℚ} {qe : QuickExclude15To19}
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hqe : qe.valid tbl cRay S e q alInit blInit = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : qe.N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (qe.K : ℝ) / (qe.N : ℝ) ≤ optimalConstant n)
    (hc_cap : optimalConstant n ≤ (qe.cap : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (qe.pl : ℝ) (qe.pu : ℝ))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(qe.rNeg : ℝ)) (qe.rPos : ℝ))
    (hD : supportGapDefect P ≤ (qe.D : ℝ))
    (hraw : conservationRemainder P n H (optimalConstant n) ≤ (qe.raw : ℝ))
    (hrl : (qe.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hru : thirdAbsoluteMoment P ≤ (qe.ruBox : ℝ))
    (hblB : (qe.blBox : ℝ) ≤ signedSecondMoment P)
    (hbuB : signedSecondMoment P ≤ (qe.buBox : ℝ))
    (hglB : (qe.glBox : ℝ) ≤ thirdSignedMoment P)
    (hguB : thirdSignedMoment P ≤ (qe.guBox : ℝ))
    (hMc : fourthMoment P ≤ (qe.McBox : ℝ))
    (hgap_init : 0 < alInit ∨ 0 < blInit →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        (alInit : ℝ) ≤ -g.left ∧ (blInit : ℝ) ≤ g.right) :
    False := by
  unfold QuickExclude15To19.valid at hqe
  simp only [Bool.and_eq_true] at hqe
  obtain ⟨⟨henvV, hhdr⟩, hfBody⟩ := hqe
  rw [decide_eq_true_eq] at hhdr
  obtain ⟨_, _, _, _, _, _, _, hpl_eq, hpu_eq, hD_eq, _, _, hrawN⟩ := hhdr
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
    obtain ⟨_, _, halI0, hblI0, hbase_ge, hD_lt_res⟩ := hfBody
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
    obtain ⟨⟨⟨⟨hf0_dec, hrayN_ok⟩, hrayP_ok⟩, hacc⟩, hor_excl⟩ := hfBody
    rw [decide_eq_true_eq] at hf0_dec
    obtain ⟨hf0_al0, hf0_alI, hf0_bl0, hf0_blI, hf0_th0, hv0, hth0, hin0⟩ := hf0_dec
    obtain ⟨g, hL, hR, hal_g, hbl_g⟩ := hgap_init (Or.inl (lt_of_lt_of_le hf0_al0 hf0_alI))
    have hEnc0 := finite_f0_encloses hP hL hR henvV hp_env hD_env
      hf0_al0 hf0_bl0
      ((by exact_mod_cast hf0_alI : (f0.al : ℝ) ≤ alInit).trans hal_g)
      ((by exact_mod_cast hf0_blI : (f0.bl : ℝ) ≤ blInit).trans hbl_g)
      hv0 (by rwa [hD_eq]) (by rwa [hD_eq])
    -- Beta bounds from `totalCondVariance P ≤ f0.theta` for optional pre-geometry support rays:
    have hbeta0 : signedSecondMoment P ∈ Icc
        (((1 - 2 * qe.pu - 2 * (1 - qe.pl) * f0.theta : ℚ) : ℝ))
        (((1 - 2 * qe.pl + 2 * qe.pu * f0.theta : ℚ) : ℝ)) := by
      simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
      have hp0 : 0 ≤ (P (Ioi 0) : ℝ) :=
        (by rw [← hpl_eq]; exact_mod_cast henvV.1.le : (0 : ℝ) ≤ qe.pl).trans hp.1
      have hp1 : (P (Ioi 0) : ℝ) ≤ 1 :=
        hp.2.trans (by rw [← hpu_eq]; exact_mod_cast henvV.2.2.1.le : (qe.pu : ℝ) ≤ 1)
      have hth0R : 0 ≤ (f0.theta : ℝ) := by exact_mod_cast hf0_th0
      have hlu := mul_le_mul_of_nonneg_right (sub_le_sub_left hp.1 1) hth0R
      have hll := mul_le_mul_of_nonneg_right hp.2 hth0R
      have z1 := mul_le_mul_of_nonneg_left hEnc0.1 (sub_nonneg.mpr hp1)
      have z2 := mul_le_mul_of_nonneg_left hEnc0.1 hp0
      push_cast
      exact ⟨by linarith only [hP.signedSecondMoment_ge, z1, hlu, hp.2],
        by linarith only [hP.signedSecondMoment_le, z2, hll, hp.1]⟩
    have hsupp_eff : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(qe.rNegEff : ℝ)) (qe.rPosEff : ℝ) := by
      have hneg_ae : ∀ᵐ x ∂(P : Measure ℝ), -(qe.rNegEff : ℝ) ≤ x := by
        unfold QuickExclude15To19.rNegEff
        cases hrN : qe.rNeg40Opt with
        | none => exact hsupp.mono fun _ hx => hx.1
        | some trip =>
          rcases trip with ⟨R40, rhoU, bNegU⟩
          rw [hrN] at hrayN_ok
          unfold evalQeRayNegOk15To19 at hrayN_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayN_ok
          obtain ⟨⟨⟨hrU_p, hbU_v⟩, _, hru_le, hb_or⟩, hray_ok⟩ := hrayN_ok
          have hρ_le : thirdAbsoluteMoment P ≤ rhoU.toReal :=
            hru.trans (by rw [← uratToRat_cast]; exact_mod_cast hru_le)
          have hβ_le : -signedSecondMoment P ≤ bNegU.toReal := by
            rcases hb_or with hb_le | ⟨hb0, hb1, hgap_q⟩
            · exact (neg_le_neg hbeta0.1).trans (by rw [← sratToRat_cast]; exact_mod_cast hb_le)
            · have hb0R : 0 < bNegU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
              have hb1R : bNegU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
              have hgapR : rhoU.toReal ^ 2 * (1 - bNegU.toReal ^ 2) < (1 + bNegU.toReal ^ 2) ^ 2 := by
                have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
                push_cast [uratToRat_cast, sratToRat_cast] at hc; exact hc
              exact (neg_lt.mp (abs_lt.mp (hP.abs_signedSecondMoment_lt_of_rho_le hρ_le ⟨hb0R.le, hb1R⟩ hgapR)).1).le
          filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
          have hlt := checkSignedSupportRayNegWithTable_sound hP htbl hscale hray_ok
            hnLo hnHi hA hatt hc_ray hq_ge
            (DInterval.mem_ofURat (URat.valid_of_pos hrU_p)) (DInterval.mem_ofSRat hbU_v) hρ_le hβ_le hy
          push_cast; exact hlt.le
      have hpos_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ (qe.rPosEff : ℝ) := by
        unfold QuickExclude15To19.rPosEff
        cases hrP : qe.rPos40Opt with
        | none => exact hsupp.mono fun _ hx => hx.2
        | some trip =>
          rcases trip with ⟨R40, rhoU, bPosU⟩
          rw [hrP] at hrayP_ok
          unfold evalQeRayPosOk15To19 at hrayP_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrayP_ok
          obtain ⟨⟨⟨hrU_p, hbU_v⟩, _, hru_le, hb_or⟩, hray_ok⟩ := hrayP_ok
          have hρ_le : thirdAbsoluteMoment P ≤ rhoU.toReal :=
            hru.trans (by rw [← uratToRat_cast]; exact_mod_cast hru_le)
          have hβ_le : signedSecondMoment P ≤ bPosU.toReal := by
            rcases hb_or with hb_le | ⟨hb0, hb1, hgap_q⟩
            · exact hbeta0.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hb_le)
            · have hb0R : 0 < bPosU.toReal := by rw [← sratToRat_cast]; exact_mod_cast hb0
              have hb1R : bPosU.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hb1
              have hgapR : rhoU.toReal ^ 2 * (1 - bPosU.toReal ^ 2) < (1 + bPosU.toReal ^ 2) ^ 2 := by
                have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
                push_cast [uratToRat_cast, sratToRat_cast] at hc; exact hc
              exact (abs_lt.mp (hP.abs_signedSecondMoment_lt_of_rho_le hρ_le ⟨hb0R.le, hb1R⟩ hgapR)).2.le
          filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
          have hlt := checkSignedSupportRayPosWithTable_sound hP htbl hscale hray_ok
            hnLo hnHi hA hatt hc_ray hq_ge
            (DInterval.mem_ofURat (URat.valid_of_pos hrU_p)) (DInterval.mem_ofSRat hbU_v) hρ_le hβ_le hy
          push_cast; exact hlt.le
      exact hneg_ae.and hpos_ae
    have hEncL := finiteGeomFrame_accepted_sound hP hL hR henvV hp_env hD_env hsupp_eff f0 fRest hacc hEnc0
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
      let cell : Floor47Cell := ⟨qe.pl, qe.pu, qe.D, last.theta, last.al, last.bl, max qe.rNegEff qe.rPosEff⟩
      have hS_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (cell.R : ℝ) := by
        have hcast : (cell.R : ℝ) = max (qe.rNegEff : ℝ) (qe.rPosEff : ℝ) := by
          dsimp [cell]; exact Rat.cast_max _ _
        rw [hcast]; exact ae_abs_le_max_of_ae_mem_Icc hsupp_eff
      have hm0 := momentCellAt_encloses_pos hP hsV hS_sym hp hD hEncL.1
        ⟨g, hL, hR, hEncL.2.2.1, hEncL.2.2.2⟩
      have hP0_le := cell_P0_le_defect_pos hP hsV hp hEncL.1 g hL hR
      have h5_ex := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
        (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
          (letFun_eq_elim (letFun_eq_elim h5_ex)))))))))))
      rw [decide_eq_true_eq] at h5_ex
      let m0 := momentCellAt cell sqC
      let rmin := max m0.rmin qe.rlBox
      let Rho := min m0.Rho qe.ruBox
      let M := min m0.M qe.McBox
      let gl := max m0.gl (max ((316 / 100 : ℚ) * rmin - 3 - qe.D) qe.glBox)
      let gu := min m0.gu (min Rho qe.guBox)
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
        dsimp [gl]; rw [Rat.cast_max, Rat.cast_max]
        refine max_le hm0.gamma.1 (max_le ?_ hglB)
        have hdef : supportGapDefect P =
            (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
        have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
          hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
        have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
          (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
        have hrho_mul := mul_le_mul hsq10 hrho_lo (by linarith only [hrmin1]) (Real.sqrt_nonneg _)
        push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
      have hgu_le : thirdSignedMoment P ≤ (gu : ℝ) := by
        dsimp [gu]; rw [Rat.cast_min, Rat.cast_min]
        exact le_min hm0.gamma.2
          (le_min ((le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hrho_hi)) hguB)
      rcases h5_ex with hDp0 | hRho_lt | hb_lt | hgu_lt | hM_lt | hc1_lt
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hDp0
        linarith only [hD, hP0_le, hlt]
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hRho_lt
        linarith only [hrho_lo, hrho_hi, hlt]
      · have hlt := (Rat.cast_lt (K := ℝ)).2 hb_lt
        rw [Rat.cast_min, Rat.cast_max] at hlt
        have hbL : max ((m0.betaLo : ℝ)) (qe.blBox : ℝ) ≤ signedSecondMoment P :=
          max_le hm0.beta.1 hblB
        have hbU : signedSecondMoment P ≤ min ((m0.betaHi : ℝ)) (qe.buBox : ℝ) :=
          le_min hm0.beta.2 hbuB
        linarith only [hbL, hbU, hlt]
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

/-- Running rational state carried across steps of a `PanelCert15To19` chain. -/
structure PanelCarry15To19 where
  rlBox : ℚ
  ruBox : ℚ
  blBox : ℚ
  buBox : ℚ
  glBox : ℚ
  guBox : ℚ
  hHi : ℚ
  McBox : ℚ
  etacBox : ℚ
  rNeg : ℚ
  rPos : ℚ
  D : ℚ
  raw : ℚ
  al : ℚ
  bl : ℚ
deriving DecidableEq, Repr

def initPanelCarry15To19 (rNeg0 rPos0 : ℚ) (exp : PanelBoxExport)
    (ex : PanelExtraExport15To19) : PanelCarry15To19 :=
  { rlBox := max (uratToRat exp.rlLo) (uratToRat ex.rlLo)
    ruBox := min (uratToRat exp.ruHi) (uratToRat ex.ruHi)
    blBox := sratToRat ex.blLo
    buBox := sratToRat ex.buHi
    glBox := sratToRat ex.glLo
    guBox := sratToRat ex.guHi
    hHi := uratToRat ex.hHi
    McBox := uratToRat exp.McHi
    etacBox := uratToRat exp.etacHi
    rNeg := rNeg0
    rPos := rPos0
    D := uratToRat exp.dHi
    raw := uratToRat exp.rawHi
    al := uratToRat exp.alLo
    bl := uratToRat exp.blLo }

/-- Certified terminal outcome of a `PanelStep15To19` chain on `[pl, pu]`.
When `quads = []`, `.toCount` certifies scalar-defect quadratic domination via `cur.D` / `st.WNext`;
when `quads ≠ []`, `.toCount` certifies 4-corner paired quadratic domination. -/
inductive PanelOutcome15To19 where
  | exclude
  | toCount (Hminus Hplus : URat) (gBl : ℚ) (quads : List FiniteQuadSpec)
deriving DecidableEq, Repr

/-- Side-independent threshold gate check against `dFloor = max P0 reserve` (when `(3/2)*reserve ≤ base`,
else `P0`). -/
def checkSignedThresholdGateSide15To19 (st : PanelStep15To19) (base : ℚ) (pos : Bool) (Hcap : ℚ) : Bool :=
  let m := st.moment
  let p0 := st.P0
  let dFloor := if (3 / 2 : ℚ) * st.env.reserve ≤ base then max p0 st.env.reserve else p0
  let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * dFloor
  let checkOne (c' r' : ℚ) : Bool :=
    let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m p0 r'
    let Qno := centralCurvatureNoExtraQ m phiLo c' r'
    let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
    let B := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF pos c'
    let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
    decide (0 ≤ Hcap ∧ B ≤ 2 * Qex * Hcap ∧ A - reb + B * Hcap - Qex * Hcap ^ 2 < rhs)
  st.cCorners.all fun c' => checkOne c' m.rmin && checkOne c' m.Rho

private theorem checkSignedThresholdGateSide15To19_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} {H : ℝ}
    {st : PanelStep15To19} {base Hcap : ℚ} {pos : Bool}
    (hNn : st.N ≤ n)
    (hsV : sqrtValidAtPos st.cell st.sqrtCert = true)
    (henvV : st.env.Valid = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hp_env : (P (Ioi 0) : ℝ) ∈ Icc (st.env.pl : ℝ) (st.env.pu : ℝ))
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hEncL : FiniteGeomEncloses P g st.lastFrame)
    (hbaseR : (base : ℝ) ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)))
    (hcc : st.cornersCheck = true)
    (hgate : checkSignedThresholdGateSide15To19 st base pos Hcap = true)
    (hcorner_env : ∀ pos' : Bool, (if pos' then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)]),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt15To19 st pos' cr.1 cr.2 |H|) :
    if pos then H ≤ (Hcap : ℝ) else -(Hcap : ℝ) ≤ H := by
  have hP0_le : (st.P0 : ℝ) ≤ supportGapDefect P := by
    have hcell := cell_P0_le_defect_pos hP hsV hp hEncL.1 g hgL hgR
    dsimp only [PanelStep15To19.cell] at hcell; unfold PanelStep15To19.P0; exact hcell
  let dFloor : ℚ := if (3 / 2 : ℚ) * st.env.reserve ≤ base then max st.P0 st.env.reserve else st.P0
  have hdFloor_le : (dFloor : ℝ) ≤ supportGapDefect P := by
    dsimp only [dFloor]
    by_cases hres_ok : (3 / 2 : ℚ) * st.env.reserve ≤ base
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hres_ok), Rat.cast_max]
      refine max_le hP0_le ?_
      have hres0R : 0 ≤ (st.env.reserve : ℝ) := by
        simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
        exact_mod_cast henvV.2.2.2.2.2.2.2.2.2.1
      have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
        rw [normInward_sum_eq hP g]
        have : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
          div_nonneg (sub_nonneg.mpr (hgL.trans hgR).le) (Mixture.signGap_pos hP).le
        linarith only [this]
      have hvp_nn : 0 ≤ (base : ℝ) - (3 / 2 : ℝ) * (st.env.reserve : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hres_ok; push_cast at hc; linarith only [hc]
      obtain ⟨_, _, _, _, hbud_res⟩ := hP.linear_defect_budget_of_central_gap g hgL hgR
        (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := (base : ℝ) - (3 / 2 : ℝ) * st.env.reserve)
        hres0R (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
        ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hbaseR (by norm_num) le_rfl
      linarith only [hbud_res, mul_nonneg hvp_nn (totalCondVariance_nonneg P)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hres_ok)]; exact hP0_le
  have rhs_le : ((997 / 15000 : ℚ) * (st.N : ℚ) * dFloor : ℝ) ≤
      (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
    push_cast
    have hdFloor_nn : 0 ≤ (dFloor : ℝ) := by
      have hP0_nn : 0 ≤ (st.P0 : ℝ) := by
        unfold PanelStep15To19.P0
        have hs2 := hsV; unfold sqrtValidAtPos at hs2; simp only [Bool.and_eq_true] at hs2
        have hs2' := hs2.1.2; simp only [sqrtValidAt, decide_eq_true_eq] at hs2'
        have hth0 : 0 ≤ (st.sqrtCert.thetaThreeHalves : ℝ) := by
          exact_mod_cast hs2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsHi0 : 0 < (st.sqrtCert.sHi_hi : ℝ) := by
          exact_mod_cast hs2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        push_cast; positivity
      dsimp only [dFloor]; split_ifs
      · rw [Rat.cast_max]; exact hP0_nn.trans (le_max_left _ _)
      · exact hP0_nn
    have hm1 := mul_le_mul (Nat.cast_le.mpr hNn) hdFloor_le hdFloor_nn (Nat.cast_nonneg n)
    linarith only [mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 997 / 15000),
      show (997 / 15000 : ℝ) * ((st.N : ℝ) * (dFloor : ℝ)) = (997 / 15000 : ℝ) * (st.N : ℝ) * (dFloor : ℝ) by ring,
      show (997 / 15000 : ℝ) * ((n : ℝ) * supportGapDefect P) = (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P by ring]
  unfold checkSignedThresholdGateSide15To19 at hgate
  unfold PanelStep15To19.cornersCheck at hcc
  have hall_g := List.all_eq_true.mp hgate
  have hall_c := List.all_eq_true.mp hcc
  have hc0_mem : st.c0 ∈ st.cCorners := by
    unfold PanelStep15To19.cCorners; split_ifs <;> simp
  have hg0 := ((Bool.and_eq_true _ _).mp (hall_g st.c0 hc0_mem)).1
  dsimp only at hg0; rw [decide_eq_true_eq] at hg0
  have hHc0R : 0 ≤ (Hcap : ℝ) := by exact_mod_cast hg0.1
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hlt_neg
    have hH_neg : H < -(Hcap : ℝ) := not_le.mp hlt_neg
    obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env false
      (show (if false then 0 ≤ H else H ≤ 0) by dsimp; linarith only [hH_neg, hHc0R])
    rcases List.mem_flatMap.mp hcr_mem with ⟨c', hc'_mem, hcr_two⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_two
    have hg_pair := (Bool.and_eq_true _ _).mp (hall_g c' hc'_mem)
    have hc_pair := (Bool.and_eq_true _ _).mp (hall_c c' hc'_mem)
    have h_one : (let m := st.moment
        let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
        let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * dFloor
        let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert m st.P0 cr.2
        let Qex := centralCurvatureNoExtraQ m phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
        let Bn := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF false cr.1
        let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
        0 < Qex ∧ Bn ≤ 2 * Qex * Hcap ∧
          A - reb + Bn * Hcap - Qex * Hcap ^ 2 < rhs) := by
      rcases hcr_two with rfl | rfl
      · have g1 := hg_pair.1; dsimp only at g1; rw [decide_eq_true_eq] at g1
        have c1 := hc_pair.1; dsimp only at c1; rw [decide_eq_true_eq] at c1
        dsimp only; exact ⟨c1.2.1, g1.2.1, g1.2.2⟩
      · have g2 := hg_pair.2; dsimp only at g2; rw [decide_eq_true_eq] at g2
        have c2 := hc_pair.2; dsimp only at c2; rw [decide_eq_true_eq] at c2
        dsimp only; exact ⟨c2.2.1, g2.2.1, g2.2.2⟩
    dsimp only at h_one
    obtain ⟨hQe0, hBn_slope, hval_lt⟩ := h_one
    have habs_gt : (Hcap : ℝ) < |H| := by
      rw [abs_of_nonpos (by linarith only [hH_neg, hHc0R])]; linarith only [hH_neg]
    unfold cornerQuadAt15To19 at hcr_D
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2
    let Qex := centralCurvatureNoExtraQ st.moment phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
    let Bn := centralLinearQ st.moment st.kNegCap st.kPosCap phiLo st.sF false cr.1
    let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
    have hQeR : 0 < (Qex : ℝ) := by dsimp only [Qex, phiLo]; exact_mod_cast hQe0
    have hBnR : (Bn : ℝ) ≤ 2 * (Qex : ℝ) * (Hcap : ℝ) := by
      dsimp only [Bn, Qex, phiLo]
      have hc := (Rat.cast_le (K := ℝ)).2 hBn_slope; push_cast at hc ⊢; exact hc
    have hvalR : ((A - reb : ℚ) : ℝ) + (Bn : ℝ) * (Hcap : ℝ) - (Qex : ℝ) * (Hcap : ℝ) ^ 2 <
        ((997 / 15000 : ℚ) * (st.N : ℚ) * dFloor : ℝ) := by
      dsimp only [A, reb, Bn, Qex, phiLo]
      have hc := (Rat.cast_lt (K := ℝ)).2 hval_lt; push_cast at hc ⊢; exact hc
    have hdec_quad : (((A - reb : ℚ) : ℝ) + (Bn : ℝ) * (Hcap : ℝ) - (Qex : ℝ) * (Hcap : ℝ) ^ 2) -
        (((A - reb : ℚ) : ℝ) + (Bn : ℝ) * |H| - (Qex : ℝ) * |H| ^ 2) =
        (|H| - (Hcap : ℝ)) * ((Qex : ℝ) * (|H| + (Hcap : ℝ)) - (Bn : ℝ)) := by ring
    have hfac_nn : 0 ≤ (Qex : ℝ) * (|H| + (Hcap : ℝ)) - (Bn : ℝ) := by
      nlinarith only [hQeR, habs_gt, hBnR]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr habs_gt.le) hfac_nn
    dsimp only [A, reb, Bn, Qex, phiLo] at hvalR hdec_quad hprod_nn hcr_D
    linarith only [hcr_D, rhs_le, hvalR, hdec_quad, hprod_nn]
  · simp only [↓reduceIte]
    by_contra hgt_pos
    have hH_pos : (Hcap : ℝ) < H := not_le.mp hgt_pos
    obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env true (hHc0R.trans hH_pos.le)
    rcases List.mem_flatMap.mp hcr_mem with ⟨c', hc'_mem, hcr_two⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr_two
    have hg_pair := (Bool.and_eq_true _ _).mp (hall_g c' hc'_mem)
    have hc_pair := (Bool.and_eq_true _ _).mp (hall_c c' hc'_mem)
    have h_one : (let m := st.moment
        let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
        let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * dFloor
        let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert m st.P0 cr.2
        let Qex := centralCurvatureNoExtraQ m phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
        let Bp := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF true cr.1
        let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
        0 < Qex ∧ Bp ≤ 2 * Qex * Hcap ∧
          A - reb + Bp * Hcap - Qex * Hcap ^ 2 < rhs) := by
      rcases hcr_two with rfl | rfl
      · have g1 := hg_pair.1; dsimp only at g1; rw [decide_eq_true_eq] at g1
        have c1 := hc_pair.1; dsimp only at c1; rw [decide_eq_true_eq] at c1
        dsimp only; exact ⟨c1.2.1, g1.2.1, g1.2.2⟩
      · have g2 := hg_pair.2; dsimp only at g2; rw [decide_eq_true_eq] at g2
        have c2 := hc_pair.2; dsimp only at c2; rw [decide_eq_true_eq] at c2
        dsimp only; exact ⟨c2.2.1, g2.2.1, g2.2.2⟩
    dsimp only at h_one
    obtain ⟨hQe0, hBp_slope, hval_lt⟩ := h_one
    have habs_gt : (Hcap : ℝ) < |H| := by
      rw [abs_of_nonneg (hHc0R.trans hH_pos.le)]; exact hH_pos
    unfold cornerQuadAt15To19 at hcr_D
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let A := st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2
    let Qex := centralCurvatureNoExtraQ st.moment phiLo cr.1 cr.2 + extraPhaseCurvatureAtQ st.raw st.N st.D cr.2
    let Bp := centralLinearQ st.moment st.kNegCap st.kPosCap phiLo st.sF true cr.1
    let reb := max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2
    have hQeR : 0 < (Qex : ℝ) := by dsimp only [Qex, phiLo]; exact_mod_cast hQe0
    have hBpR : (Bp : ℝ) ≤ 2 * (Qex : ℝ) * (Hcap : ℝ) := by
      dsimp only [Bp, Qex, phiLo]
      have hc := (Rat.cast_le (K := ℝ)).2 hBp_slope; push_cast at hc ⊢; exact hc
    have hvalR : ((A - reb : ℚ) : ℝ) + (Bp : ℝ) * (Hcap : ℝ) - (Qex : ℝ) * (Hcap : ℝ) ^ 2 <
        ((997 / 15000 : ℚ) * (st.N : ℚ) * dFloor : ℝ) := by
      dsimp only [A, reb, Bp, Qex, phiLo]
      have hc := (Rat.cast_lt (K := ℝ)).2 hval_lt; push_cast at hc ⊢; exact hc
    have hdec_quad : (((A - reb : ℚ) : ℝ) + (Bp : ℝ) * (Hcap : ℝ) - (Qex : ℝ) * (Hcap : ℝ) ^ 2) -
        (((A - reb : ℚ) : ℝ) + (Bp : ℝ) * |H| - (Qex : ℝ) * |H| ^ 2) =
        (|H| - (Hcap : ℝ)) * ((Qex : ℝ) * (|H| + (Hcap : ℝ)) - (Bp : ℝ)) := by ring
    have hfac_nn : 0 ≤ (Qex : ℝ) * (|H| + (Hcap : ℝ)) - (Bp : ℝ) := by
      nlinarith only [hQeR, habs_gt, hBpR]
    have hprod_nn := mul_nonneg (sub_nonneg.mpr habs_gt.le) hfac_nn
    dsimp only [A, reb, Bp, Qex, phiLo] at hvalR hdec_quad hprod_nn hcr_D
    linarith only [hcr_D, rhs_le, hvalR, hdec_quad, hprod_nn]

/-- Outcome check on `(cur, st)` for `15 ≤ n ≤ 19`. -/
def PanelStep15To19.checkOutcome (cur : PanelCarry15To19) (st : PanelStep15To19) :
    PanelOutcome15To19 → Bool
  | .exclude =>
    let last := st.lastFrame
    let alEff := max cur.al last.al
    let blEff := max cur.bl last.bl
    let base := min (3 * (3162277660 / 1000000000 + 1) * blEff)
      (3 * (3162277660 / 1000000000 + 3) * alEff)
    decide (st.WNext < (st.N : ℚ) * st.P0 ∨
      (st.WNext < (st.N : ℚ) * st.env.reserve ∧ (3 / 2 : ℚ) * st.env.reserve ≤ base))
  | .toCount Hminus Hplus gBl quads =>
    let last := st.lastFrame
    let m := st.moment
    let p0 := st.P0
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let alEff := max cur.al last.al
    let blEff := effectiveBl15To19 cur.bl st.pl st.pu last gBl
    let base := min (3 * (3162277660 / 1000000000 + 1) * blEff)
      (3 * (3162277660 / 1000000000 + 3) * alEff)
    let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
    let corners := st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)])
    let hMinusOk := decide (cur.hHi ≤ uratToRat Hminus) ||
      checkSignedThresholdGateSide15To19 st base false (uratToRat Hminus)
    let hPlusOk := decide (cur.hHi ≤ uratToRat Hplus) ||
      checkSignedThresholdGateSide15To19 st base true (uratToRat Hplus)
    let quadsCheck : Bool :=
      match quads with
      | [] => true
      | _ =>
        quads.all FiniteQuadSpec.valid &&
        decide (corners.length = quads.length) &&
        (corners.zip quads).all fun ((c', r'), qSpec) =>
          let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m p0 r'
          let Qno := centralCurvatureNoExtraQ m phiLo c' r'
          let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
          let Bp := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF true c'
          let Bn := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF false c'
          let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
          decide (A - reb ≤ sratToRat qSpec.a ∧
            Bp ≤ sratToRat qSpec.fPlus ∧ Bn ≤ sratToRat qSpec.fMinus ∧
            uratToRat qSpec.qBudget ≤ Qex)
    Hminus.valid && Hplus.valid && hMinusOk && hPlusOk &&
    decide (0 < alEff ∧ 0 < blEff ∧ 0 < base ∧ 0 < iPrice) &&
    quadsCheck

/-- Certified survivor bundle emitted by `.toCount` on `(cur, st)`. -/
structure CountPanelSurvivor15To19 (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (cur : PanelCarry15To19) (st : PanelStep15To19)
    (Hminus Hplus : URat) (gBl : ℚ) (quads : List FiniteQuadSpec) : Prop where
  std : StandardizedLaw P
  prob : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ)
  rho : thirdAbsoluteMoment P ∈ Icc (max cur.rlBox st.moment.rmin : ℝ) (min cur.ruBox st.moment.Rho : ℝ)
  beta : signedSecondMoment P ∈ Icc (st.moment.betaLo : ℝ) (st.moment.betaHi : ℝ)
  theta : totalCondVariance P ≤ (st.lastFrame.theta : ℝ)
  supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ)
  h_bounds : -Hminus.toReal ≤ H ∧ H ≤ Hplus.toReal
  defect_carry : supportGapDefect P ≤ (cur.D : ℝ)
  defect_wnext : (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ)
  quad_dom : quads ≠ [] → ∃ q ∈ quads,
    (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H
  gap : ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right
  gap_bounds : ∀ g : BoundedSupportGap P, g.left < 0 → 0 < g.right →
    let last := st.lastFrame
    let alEff := max cur.al last.al
    let blEff := effectiveBl15To19 cur.bl st.pl st.pu last gBl
    let base := min (3 * (3162277660 / 1000000000 + 1) * blEff)
      (3 * (3162277660 / 1000000000 + 3) * alEff)
    let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
    (alEff : ℝ) ≤ -g.left ∧
    (blEff : ℝ) ≤ g.right ∧
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -((st.rNegNext / last.gapLo - st.pl : ℚ) : ℝ) ≤ u) ∧
    (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ ((st.rPosNext / last.gapLo - (1 - st.pu) : ℚ) : ℝ)) ∧
    0 < (iPrice : ℝ) ∧ 0 < (base : ℝ) ∧ 0 < 1 - (last.theta : ℝ) ∧ 0 < (st.sqrtCert.sHi : ℝ) ∧
    (st.P0 : ℝ) +
      (iPrice : ℝ) * (negNormInward P (-g.left) + posNormInward P g.right) +
      ((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * Mixture.signNoiseBudget P ≤
      supportGapDefect P

def PanelOutcomeRealProp15To19 (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (cur : PanelCarry15To19) (st : PanelStep15To19) : PanelOutcome15To19 → Prop
  | .exclude => False
  | .toCount Hminus Hplus gBl quads =>
    CountPanelSurvivor15To19 P n H cur st Hminus Hplus gBl quads

set_option maxHeartbeats 800000 in
private theorem panelStep15To19_checkOutcome_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} {H : ℝ} {cur : PanelCarry15To19} {st : PanelStep15To19} {outcome : PanelOutcome15To19}
    (hNn : st.N ≤ n)
    (henvV : st.env.Valid = true)
    (hD_lt : st.D < (3162 / 1000 : ℚ) - 1)
    (hpl_eq : st.env.pl = st.pl) (hpu_eq : st.env.pu = st.pu)
    (hlastV : st.lastFrame.valid st.env st.rNeg st.rPos = true)
    (hsV : sqrtValidAtPos st.cell st.sqrtCert = true)
    (hcc : st.cornersCheck = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (st.pl : ℝ) (st.pu : ℝ))
    (hD_cur : supportGapDefect P ≤ (cur.D : ℝ))
    (hD_st : supportGapDefect P ≤ (st.D : ℝ))
    (hrl_cur : (cur.rlBox : ℝ) ≤ thirdAbsoluteMoment P)
    (hru_cur : thirdAbsoluteMoment P ≤ (cur.ruBox : ℝ))
    (hhHi_cur : |H| ≤ (cur.hHi : ℝ))
    (hWNext : (n : ℝ) * supportGapDefect P ≤ (st.WNext : ℝ))
    (hsupp_next : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(st.rNegNext : ℝ)) (st.rPosNext : ℝ))
    (hm : MomentEnclosesAt st.moment P)
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    (hEncL : FiniteGeomEncloses P g st.lastFrame)
    (hal_max : max (cur.al : ℝ) (st.lastFrame.al : ℝ) ≤ -g.left)
    (hbl_max : max (cur.bl : ℝ) (st.lastFrame.bl : ℝ) ≤ g.right)
    (hcorner_env : ∀ pos : Bool, (if pos then 0 ≤ H else H ≤ 0) →
      ∃ cr ∈ st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)]),
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ cornerQuadAt15To19 st pos cr.1 cr.2 |H|)
    (hout : st.checkOutcome cur outcome = true) :
    PanelOutcomeRealProp15To19 P n H cur st outcome := by
  have hp_env : (P (Ioi 0) : ℝ) ∈ Icc (st.env.pl : ℝ) (st.env.pu : ℝ) := by
    rw [hpl_eq, hpu_eq]; exact hp
  have hlastV_saved := hlastV
  obtain ⟨_, hd_loL, _, _⟩ := finiteGeomFrame_gap hP hgL hgR henvV hp_env hlastV_saved hEncL
  simp only [FiniteGeomFrame.valid, decide_eq_true_eq] at hlastV
  have hsV2 : sqrtValidAt { st.cell with R := max st.cell.R 2 } st.sqrtCert = true := by
    have hs' := hsV; unfold sqrtValidAtPos at hs'; simp only [Bool.and_eq_true] at hs'; exact hs'.1.2
  have hsHi_ge_pq : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) ≤ (st.sqrtCert.sHi : ℝ) := by
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV2
    have hps := (rightExclusion_mul_one_sub_bounds hp).2
    have h2 : (st.sqrtCert.sHi : ℝ) = max ((st.pl : ℝ) * (1 - (st.pl : ℝ)))
        (max ((st.pu : ℝ) * (1 - (st.pu : ℝ)))
          (if (st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsV2.2.1]; dsimp [PanelStep15To19.cell]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : st.pl ≤ 1 / 2 ∧ 1 / 2 ≤ st.pu
      · have hr : (st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        simp only [hq, hr]; norm_num
      · have hr : ¬ ((st.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (st.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        simp only [hq, hr]; norm_num
    rw [h2]; exact hps
  have hpq_pos : 0 < (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) :=
    mul_one_sub_pos_of_mem_Ioo hP.real_positive_weight_mem_Ioo
  have hsHi_pos : 0 < (st.sqrtCert.sHi : ℝ) := hpq_pos.trans_le hsHi_ge_pq
  have hP0_le : (st.P0 : ℝ) ≤ supportGapDefect P := by
    have hcell := cell_P0_le_defect_pos hP hsV hp hEncL.1 g hgL hgR
    dsimp only [PanelStep15To19.cell] at hcell; unfold PanelStep15To19.P0; exact hcell
  have hP0_nn : 0 ≤ (st.P0 : ℝ) := by
    unfold PanelStep15To19.P0
    simp only [sqrtValidAt, decide_eq_true_eq] at hsV2
    have hth0 : 0 ≤ (st.sqrtCert.thetaThreeHalves : ℝ) := by
      exact_mod_cast hsV2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsHi0 : 0 < (st.sqrtCert.sHi_hi : ℝ) := by
      exact_mod_cast hsV2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast; positivity
  cases outcome with
  | exclude =>
    unfold PanelStep15To19.checkOutcome at hout
    dsimp only at hout; rw [decide_eq_true_eq] at hout
    rcases hout with hW_p0 | ⟨hW_res, hbase_ge⟩
    · have hm1 := mul_le_mul (Nat.cast_le.mpr hNn) hP0_le hP0_nn (Nat.cast_nonneg n)
      have hW_lt : (st.WNext : ℝ) < (st.N : ℝ) * (st.P0 : ℝ) := by
        have hc := (Rat.cast_lt (K := ℝ)).2 hW_p0; push_cast at hc; exact hc
      linarith only [hWNext, hm1, hW_lt]
    · have hres0R : 0 ≤ (st.env.reserve : ℝ) := by
        simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
        exact_mod_cast henvV.2.2.2.2.2.2.2.2.2.1
      let alEff := max cur.al st.lastFrame.al
      let blEff := max cur.bl st.lastFrame.bl
      let baseR : ℝ := min (3 * (3162277660 / 1000000000 + 1) * (blEff : ℝ))
        (3 * (3162277660 / 1000000000 + 3) * (alEff : ℝ))
      have hbR : baseR ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
        refine le_min ?_ ?_
        · refine (min_le_left _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) ?_ ?_ (by positivity))
          · dsimp [blEff]; rw [Rat.cast_max]; exact hbl_max
          · dsimp [blEff]; rw [Rat.cast_max]; exact (by exact_mod_cast hlastV.2.2.2.2.2.2.2.1.le : (0 : ℝ) ≤ st.lastFrame.bl).trans (le_max_right _ _)
        · refine (min_le_right _ _).trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) ?_ ?_ (by positivity))
          · dsimp [alEff]; rw [Rat.cast_max]; exact hal_max
          · dsimp [alEff]; rw [Rat.cast_max]; exact (by exact_mod_cast hlastV.2.2.2.2.2.2.1.le : (0 : ℝ) ≤ st.lastFrame.al).trans (le_max_right _ _)
      have ha_le1 : negNormInward P (-g.left) + posNormInward P g.right ≤ 1 := by
        rw [normInward_sum_eq hP g]
        have : 0 ≤ (g.right - g.left) / Mixture.signGap P :=
          div_nonneg (sub_nonneg.mpr (hgL.trans hgR).le) (Mixture.signGap_pos hP).le
        linarith only [this]
      have hvp_nn : 0 ≤ baseR - (3 / 2 : ℝ) * (st.env.reserve : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hbase_ge; dsimp [baseR, alEff, blEff]; push_cast at hc ⊢; linarith only [hc]
      obtain ⟨_, _, _, _, hbud_res⟩ := hP.linear_defect_budget_of_central_gap g hgL hgR
        (Θ := totalCondVariance P) (d₀ := 1) (ι := 0) (β := baseR - (3 / 2 : ℝ) * st.env.reserve)
        hres0R (central_geom_reserve_le henvV hp_env) (central_geom_variance_le henvV hp_env)
        ha_le1 le_rfl hP.totalCondVariance_lt_one le_rfl hbR (by norm_num) le_rfl
      have hres_le_D : (st.env.reserve : ℝ) ≤ supportGapDefect P := by
        linarith only [hbud_res, mul_nonneg hvp_nn (totalCondVariance_nonneg P)]
      have hm1 := mul_le_mul (Nat.cast_le.mpr hNn) hres_le_D hres0R (Nat.cast_nonneg n)
      have hW_lt : (st.WNext : ℝ) < (st.N : ℝ) * (st.env.reserve : ℝ) := by
        have hc := (Rat.cast_lt (K := ℝ)).2 hW_res; push_cast at hc; exact hc
      linarith only [hWNext, hm1, hW_lt]
  | toCount Hminus Hplus gBl quads =>
    unfold PanelStep15To19.checkOutcome at hout
    dsimp only at hout
    simp only [Bool.and_eq_true] at hout
    obtain ⟨⟨⟨⟨⟨hHm_v, hHp_v⟩, hHm_ok⟩, hHp_ok⟩, hdec⟩, hq_chk⟩ := hout
    rw [decide_eq_true_eq] at hdec
    obtain ⟨halEff0, hblEff0, hbase0, hiP0⟩ := hdec
    let last := st.lastFrame
    let alEff : ℚ := max cur.al last.al
    let blEff : ℚ := effectiveBl15To19 cur.bl st.pl st.pu last gBl
    let baseQ : ℚ := min (3 * (3162277660 / 1000000000 + 1) * blEff)
      (3 * (3162277660 / 1000000000 + 3) * alEff)
    let iPriceQ : ℚ := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
    have hpu1 : st.pu < 1 := by
      simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at henvV
      rw [← hpu_eq]; exact henvV.2.2.1
    have halEff_le : (alEff : ℝ) ≤ -g.left := by
      dsimp [alEff]; rw [Rat.cast_max]; exact hal_max
    have hblEff_le : (blEff : ℝ) ≤ g.right :=
      effectiveBl15To19_le_right hP hgL hgR hp hpu1 hlastV.2.2.1 hEncL
        ((le_max_left (cur.bl : ℝ) (last.bl : ℝ)).trans hbl_max)
    have hbaseR : (baseQ : ℝ) ≤ min (3 * (Real.sqrt 10 + 1) * g.right) (3 * (Real.sqrt 10 + 3) * (-g.left)) := by
      refine le_min ?_ ?_
      · dsimp [baseQ]; rw [Rat.cast_min]
        refine (min_le_left _ _).trans ?_
        push_cast
        exact mul_le_mul (by linarith only [certConstSqrt10_lower]) hblEff_le
          (by exact_mod_cast hblEff0.le) (by positivity)
      · dsimp [baseQ]; rw [Rat.cast_min]
        refine (min_le_right _ _).trans ?_
        push_cast
        exact mul_le_mul (by linarith only [certConstSqrt10_lower]) halEff_le
          (by exact_mod_cast halEff0.le) (by positivity)
    have hHm_bds : -Hminus.toReal ≤ H := by
      rw [Bool.or_eq_true] at hHm_ok
      rcases hHm_ok with hhHi_le | hgate_m
      · rw [decide_eq_true_eq] at hhHi_le
        have hc : (cur.hHi : ℝ) ≤ Hminus.toReal := by rw [← uratToRat_cast]; exact_mod_cast hhHi_le
        linarith only [(abs_le.mp hhHi_cur).1, hc]
      · have hs := checkSignedThresholdGateSide15To19_sound hP hNn hsV henvV hp hp_env hgL hgR hEncL
          hbaseR hcc hgate_m hcorner_env
        simpa only [Bool.false_eq_true, ↓reduceIte, uratToRat_cast] using hs
    have hHp_bds : H ≤ Hplus.toReal := by
      rw [Bool.or_eq_true] at hHp_ok
      rcases hHp_ok with hhHi_le | hgate_p
      · rw [decide_eq_true_eq] at hhHi_le
        have hc : (cur.hHi : ℝ) ≤ Hplus.toReal := by rw [← uratToRat_cast]; exact_mod_cast hhHi_le
        exact (le_abs_self H).trans (hhHi_cur.trans hc)
      · have hs := checkSignedThresholdGateSide15To19_sound hP hNn hsV henvV hp hp_env hgL hgR hEncL
          hbaseR hcc hgate_p hcorner_env
        simpa only [↓reduceIte, uratToRat_cast] using hs
    -- Conditional sign-noise outer bounds from `hsupp_next`:
    obtain ⟨_, _, _, hno0, hno1⟩ := signNoise_support_of_ae_mem_Icc hP hsupp_next g hgL hgR
    have hgLoR_pos : 0 < (last.gapLo : ℝ) := by exact_mod_cast hlastV.2.2.2.2.1
    have hrNext_nn : 0 ≤ (st.rNegNext : ℝ) ∧ 0 ≤ (st.rPosNext : ℝ) := by
      have hm0_i := integral_mono_ae (integrable_const (-(st.rNegNext : ℝ))) hP.integrable_id
        (hsupp_next.mono fun _ hx => hx.1)
      have hm1_i := integral_mono_ae hP.integrable_id (integrable_const (st.rPosNext : ℝ))
        (hsupp_next.mono fun _ hx => hx.2)
      rw [hP.mean_zero, integral_const, probReal_univ, one_smul] at hm0_i hm1_i
      exact ⟨by linarith only [hm0_i], hm1_i⟩
    have hno0_strip : ∀ᵐ u ∂Mixture.negativeSignNoise P,
        -((st.rNegNext / last.gapLo - st.pl : ℚ) : ℝ) ≤ u := by
      refine hno0.mono fun u hu => le_trans ?_ hu.1
      push_cast
      have hdiv := div_le_div_of_nonneg_left hrNext_nn.1 hgLoR_pos hd_loL
      linarith only [hdiv, hp.1]
    have hno1_strip : ∀ᵐ u ∂Mixture.positiveSignNoise P,
        u ≤ ((st.rPosNext / last.gapLo - (1 - st.pu) : ℚ) : ℝ) := by
      refine hno1.mono fun u hu => hu.2.trans ?_
      push_cast
      have hdiv := div_le_div_of_nonneg_left hrNext_nn.2 hgLoR_pos hd_loL
      linarith only [hdiv, hp.2]
    -- `quad_dom` when `quads ≠ []`:
    let corners := st.cCorners.flatMap (fun c' => [(c', st.moment.rmin), (c', st.moment.Rho)])
    have hquad_dom : quads ≠ [] → ∃ q ∈ quads,
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H := by
      intro hne
      cases hq_eq : quads with
      | nil => exact False.elim (hne hq_eq)
      | cons q0 qRest =>
        rw [hq_eq] at hq_chk
        dsimp only at hq_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_chk
        obtain ⟨⟨_, hlen_eq⟩, hzip⟩ := hq_chk
        rcases le_or_gt 0 H with hH0 | hH0
        · obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env true hH0
          obtain ⟨idx, hidx_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr_mem
          have hidx_q : idx < (q0 :: qRest).length := hlen_eq ▸ hidx_lt
          let qSpec := (q0 :: qRest)[idx]'hidx_q
          have hpair_zip : (cr, qSpec) ∈ corners.zip (q0 :: qRest) := by
            rw [← hcr_eq]
            exact mem_zip_idx corners (q0 :: qRest) idx hidx_lt hidx_q
          have hdom_one := List.all_eq_true.mp hzip (cr, qSpec) hpair_zip
          dsimp only at hdom_one; rw [decide_eq_true_eq] at hdom_one
          obtain ⟨ha_le, hfp_le, _, hq_le⟩ := hdom_one
          refine ⟨qSpec, List.getElem_mem hidx_q, hcr_D.trans ?_⟩
          unfold cornerQuadAt15To19 finiteQuadVal
          rw [ite_eq_left_of_eq_true _ _ (eq_true hH0), abs_of_nonneg hH0]
          have haR : (((st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2) -
              max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2 : ℚ) : ℝ) ≤ qSpec.a.toReal := by
            rw [← sratToRat_cast]; exact_mod_cast ha_le
          have hfpR : (centralLinearQ st.moment st.kNegCap st.kPosCap
              ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF true cr.1 : ℝ) ≤
              qSpec.fPlus.toReal := by
            rw [← sratToRat_cast]; exact_mod_cast hfp_le
          have hqR : qSpec.qBudget.toReal ≤
              ((centralCurvatureNoExtraQ st.moment
                ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) cr.1 cr.2 +
                extraPhaseCurvatureAtQ st.raw st.N st.D cr.2 : ℚ) : ℝ) := by
            rw [← uratToRat_cast]; exact_mod_cast hq_le
          linarith only [haR, mul_le_mul_of_nonneg_right hfpR hH0,
            mul_le_mul_of_nonneg_right hqR (sq_nonneg H)]
        · obtain ⟨cr, hcr_mem, hcr_D⟩ := hcorner_env false hH0.le
          obtain ⟨idx, hidx_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr_mem
          have hidx_q : idx < (q0 :: qRest).length := hlen_eq ▸ hidx_lt
          let qSpec := (q0 :: qRest)[idx]'hidx_q
          have hpair_zip : (cr, qSpec) ∈ corners.zip (q0 :: qRest) := by
            rw [← hcr_eq]
            exact mem_zip_idx corners (q0 :: qRest) idx hidx_lt hidx_q
          have hdom_one := List.all_eq_true.mp hzip (cr, qSpec) hpair_zip
          dsimp only at hdom_one; rw [decide_eq_true_eq] at hdom_one
          obtain ⟨ha_le, _, hfm_le, hq_le⟩ := hdom_one
          refine ⟨qSpec, List.getElem_mem hidx_q, hcr_D.trans ?_⟩
          unfold cornerQuadAt15To19 finiteQuadVal
          rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hH0)), abs_of_neg hH0]
          have haR : (((st.kF + cr.1 * finiteConstATightQ st.cell st.sqrtCert st.moment st.P0 cr.2) -
              max st.K ((st.N : ℚ) * (cr.1 - 40974 / 100000)) * cr.2 : ℚ) : ℝ) ≤ qSpec.a.toReal := by
            rw [← sratToRat_cast]; exact_mod_cast ha_le
          have hfmR : (centralLinearQ st.moment st.kNegCap st.kPosCap
              ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) st.sF false cr.1 : ℝ) ≤
              qSpec.fMinus.toReal := by
            rw [← sratToRat_cast]; exact_mod_cast hfm_le
          have hqR : qSpec.qBudget.toReal ≤
              ((centralCurvatureNoExtraQ st.moment
                ((39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))) cr.1 cr.2 +
                extraPhaseCurvatureAtQ st.raw st.N st.D cr.2 : ℚ) : ℝ) := by
            rw [← uratToRat_cast]; exact_mod_cast hq_le
          have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
          rw [hsq_neg]
          linarith only [haR, mul_le_mul_of_nonneg_right hfmR (neg_pos.mpr hH0).le,
            mul_le_mul_of_nonneg_right hqR (sq_nonneg H)]
    -- Unpenalized exit resource budget & `base * Θ` to `sAct` conversion:
    have huniq := unique_central_gap_of_defect_lt hP hD_st hD_lt
    have hbaseR_pos : 0 < (baseQ : ℝ) := by exact_mod_cast hbase0
    have hiPR_pos : 0 < (iPriceQ : ℝ) := by exact_mod_cast hiP0
    have h1mth_pos : 0 < 1 - (last.theta : ℝ) := by
      have hc : (last.theta : ℝ) < 1 := by exact_mod_cast hlastV.2.1
      linarith only [hc]
    have hbud_unp := unpenalized_defect_budget_15To19 hP hgL hgR hsV henvV hp hp_env rfl
      hlastV_saved hEncL halEff0.le halEff_le hblEff0.le hblEff_le
    dsimp only [PanelStep15To19.cell] at hbud_unp
    have hv_to_s : ((baseQ * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * Mixture.signNoiseBudget P ≤
        (baseQ : ℝ) * totalCondVariance P := by
      let sAct := Mixture.signNoiseBudget P
      have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
      have hθ_ratio := conditionalVariance_eq_budget_ratio hP
      have hden_ne : (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + Mixture.signNoiseBudget P ≠ 0 :=
        (add_pos_of_pos_of_nonneg hpq_pos hsAct_nn).ne'
      have h1m_th : 1 - totalCondVariance P =
          (P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) /
            ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct) := by
        rw [hθ_ratio]; dsimp only [sAct]
        field_simp [hden_ne]; ring
      have hstep1 : (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ) ≤
          (1 - totalCondVariance P) / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) :=
        (div_le_div_of_nonneg_left h1mth_pos.le hpq_pos hsHi_ge_pq).trans
          (div_le_div_of_nonneg_right (sub_le_sub_left hEncL.1 1) hpq_pos.le)
      have hstep2 : (1 - totalCondVariance P) / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))) =
          1 / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct) := by
        rw [h1m_th, div_div, mul_comm _ ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ))),
          ← div_div, div_self hpq_pos.ne']
      rw [hstep2] at hstep1
      have hm_s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 hbaseR_pos.le) hsAct_nn
      rw [hθ_ratio]; push_cast
      linarith only [hm_s,
        show (baseQ : ℝ) * (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ) * sAct =
          (baseQ : ℝ) * ((1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ)) * sAct by ring,
        show (baseQ : ℝ) * (1 / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct)) * sAct =
          (baseQ : ℝ) * (sAct / ((P (Ioi 0) : ℝ) * (1 - (P (Ioi 0) : ℝ)) + sAct)) by ring]
    exact {
      std := hP
      prob := hp
      rho := ⟨max_le hrl_cur hm.rho.1, le_min hru_cur hm.rho.2⟩
      beta := hm.beta
      theta := hEncL.1
      supp := hsupp_next
      h_bounds := ⟨hHm_bds, hHp_bds⟩
      defect_carry := hD_cur
      defect_wnext := hWNext
      quad_dom := hquad_dom
      gap := huniq
      gap_bounds := fun g' hg'L hg'R => by
        have hgeq : g' = g := ExistsUnique.unique huniq ⟨hg'L, hg'R⟩ ⟨hgL, hgR⟩
        subst hgeq
        dsimp only
        refine ⟨halEff_le, hblEff_le, hno0_strip, hno1_strip, hiPR_pos, hbaseR_pos,
          h1mth_pos, hsHi_pos, ?_⟩
        unfold PanelStep15To19.P0
        dsimp only [baseQ, iPriceQ, alEff, blEff, last] at hbud_unp hv_to_s ⊢
        linarith only [hbud_unp, hv_to_s]
    }

/-- Computable compatibility check verifying that a `CountPanelSurvivor15To19` on `(cur, st)`
implies `FiniteCountHyp spec P H` at sample size `n = spec.n` (supporting both 4-corner paired
quadratics when `quads ≠ []` and constant scalar-defect quadratics when `quads = []`). -/
def checkCountPanelMatchesSpec15To19 (cur : PanelCarry15To19) (st : PanelStep15To19)
    (Hminus Hplus : URat) (gBl : ℚ) (quads : List FiniteQuadSpec) (spec : FiniteCountSpec) : Bool :=
  let last := st.lastFrame
  let m := st.moment
  let alEff := max cur.al last.al
  let blEff := effectiveBl15To19 cur.bl st.pl st.pu last gBl
  let base := min (3 * (3162277660 / 1000000000 + 1) * blEff)
    (3 * (3162277660 / 1000000000 + 3) * alEff)
  let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
  let E_n := max 0 (min ((spec.n : ℚ) * cur.D) st.WNext - (spec.n : ℚ) * st.P0)
  let out0 := st.rNegNext / last.gapLo - st.pl
  let out1 := st.rPosNext / last.gapLo - (1 - st.pu)
  let constCap := (997 / 15000 : ℚ) * (spec.n : ℚ) * min cur.D (st.WNext / (spec.n : ℚ))
  let quadOk : Bool :=
    match spec.quads with
    | [] => true
    | _ =>
      match quads with
      | [] =>
        spec.quads.any fun qS =>
          decide (maxQuadDiffOnIccZero (constCap - sratToRat qS.a)
              (-sratToRat qS.fPlus) (-uratToRat qS.qBudget) (uratToRat Hplus) ≤ 0 ∧
            maxQuadDiffOnIccZero (constCap - sratToRat qS.a)
              (-sratToRat qS.fMinus) (-uratToRat qS.qBudget) (uratToRat Hminus) ≤ 0)
      | _ =>
        quads.all fun qOut =>
          spec.quads.any fun qS =>
            decide (maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
                (sratToRat qOut.fPlus - sratToRat qS.fPlus)
                (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hplus) ≤ 0 ∧
              maxQuadDiffOnIccZero (sratToRat qOut.a - sratToRat qS.a)
                (sratToRat qOut.fMinus - sratToRat qS.fMinus)
                (uratToRat qOut.qBudget - uratToRat qS.qBudget) (uratToRat Hminus) ≤ 0)
  let thetaOk : Bool :=
    match spec.thetaHiOpt with
    | none => true
    | some th => decide (last.theta ≤ uratToRat th)
  let betaOk : Bool :=
    match spec.betaOpt with
    | none => true
    | some (bl, bh) =>
      let rHi := min (uratToRat spec.rhoHi) (min cur.ruBox m.Rho)
      decide (
        (sratToRat bl ≤ m.betaLo ∨
          (sratToRat bl < 0 ∧ -1 < sratToRat bl ∧
            rHi ^ 2 * (1 - (sratToRat bl) ^ 2) < (1 + (sratToRat bl) ^ 2) ^ 2)) ∧
        (m.betaHi ≤ sratToRat bh ∨
          (0 < sratToRat bh ∧ sratToRat bh < 1 ∧
            rHi ^ 2 * (1 - (sratToRat bh) ^ 2) < (1 + (sratToRat bh) ^ 2) ^ 2)))
  spec.valid && quadOk && thetaOk && betaOk &&
  decide (st.N ≤ spec.n ∧
    0 < uratToRat spec.gapA ∧ uratToRat spec.gapA ≤ alEff ∧
    0 < uratToRat spec.gapB ∧ uratToRat spec.gapB ≤ blEff ∧
    st.rNegNext ≤ uratToRat spec.rNeg ∧ st.rPosNext ≤ uratToRat spec.rPos ∧
    out0 ≤ uratToRat spec.outer0 ∧ out1 ≤ uratToRat spec.outer1 ∧
    uratToRat Hminus ≤ uratToRat spec.hMinus ∧ uratToRat Hplus ≤ uratToRat spec.hPlus ∧
    min cur.D (st.WNext / (spec.n : ℚ)) ≤ uratToRat spec.dCap ∧
    st.sqrtCert.sHi * E_n / (base * (1 - last.theta)) ≤ uratToRat spec.lamMax ∧
    E_n / ((spec.n : ℚ) * iPrice) ≤ uratToRat spec.d0 ∧
    uratToRat spec.bCharge ≤ st.P0 ∧
    uratToRat spec.gCharge ≤ iPrice ∧
    uratToRat spec.hCharge ≤ base * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi))

theorem checkCountPanelMatchesSpec15To19_sound {P : ProbabilityMeasure ℝ} {n : ℕ} {H : ℝ}
    {cur : PanelCarry15To19} {st : PanelStep15To19}
    {Hminus Hplus : URat} {gBl : ℚ} {quads : List FiniteQuadSpec} {spec : FiniteCountSpec}
    (hsurv : CountPanelSurvivor15To19 P n H cur st Hminus Hplus gBl quads)
    (hn_eq : spec.n = n)
    (hmatch : checkCountPanelMatchesSpec15To19 cur st Hminus Hplus gBl quads spec = true)
    (hp_spec : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc spec.pL.toReal spec.pU.toReal)
    (hrho_spec : thirdAbsoluteMoment P ∈ Icc spec.rhoLo.toReal spec.rhoHi.toReal) :
    FiniteCountHyp spec P H := by
  subst hn_eq
  unfold checkCountPanelMatchesSpec15To19 at hmatch
  simp only [Bool.and_eq_true] at hmatch
  obtain ⟨⟨⟨⟨hsp_v, hq_ok⟩, hth_ok⟩, hbe_ok⟩, hdec⟩ := hmatch
  rw [decide_eq_true_eq] at hdec
  obtain ⟨hNn, hgapA0, hgapA_le, hgapB0, hgapB_le, hrN_le, hrP_le, hout0_le, hout1_le,
    hHm_le, hHp_le, hdCap_le, hlam_le, hd0_le, hbCh_le, hgCh_le, hhCh_le⟩ := hdec
  obtain ⟨g0, ⟨hg0L, hg0R⟩, _⟩ := hsurv.gap
  have hgb0 := hsurv.gap_bounds g0 hg0L hg0R
  dsimp only at hgb0
  obtain ⟨hal_g0, hbl_g0, hno0_g0, hno1_g0, hiP_pos, hbase_pos, h1mth_pos, hsHi_pos, hbud_g0⟩ := hgb0
  have hgapA_pos : 0 < spec.gapA.toReal := by rw [← uratToRat_cast]; exact_mod_cast hgapA0
  have hgapB_pos : 0 < spec.gapB.toReal := by rw [← uratToRat_cast]; exact_mod_cast hgapB0
  have hgapA_R : spec.gapA.toReal ≤ -g0.left :=
    (by rw [← uratToRat_cast]; exact_mod_cast hgapA_le : spec.gapA.toReal ≤ ((max cur.al st.lastFrame.al : ℚ) : ℝ)).trans hal_g0
  have hgapB_R : spec.gapB.toReal ≤ g0.right :=
    (by rw [← uratToRat_cast]; exact_mod_cast hgapB_le : spec.gapB.toReal ≤ ((effectiveBl15To19 cur.bl st.pl st.pu st.lastFrame gBl : ℚ) : ℝ)).trans hbl_g0
  have hsupp_compl : (P : Measure ℝ).support ⊆ (Ioo g0.left g0.right)ᶜ :=
    Measure.support_subset_of_isClosed isOpen_Ioo.isClosed_compl
      (measure_eq_zero_iff_ae_notMem.mp g0.measure_gap)
  have hsupp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-spec.gapA.toReal) spec.gapB.toReal := by
    intro y hy hy_mem
    exact hsupp_compl hy ⟨by linarith only [hy_mem.1, hgapA_R], by linarith only [hy_mem.2, hgapB_R]⟩
  have hzero_notMem : (0 : ℝ) ∉ (P : Measure ℝ).support := fun h0 =>
    hsupp_gap 0 h0 ⟨by linarith only [hgapA_pos], hgapB_pos⟩
  have hsupp_mem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-spec.rNeg.toReal) spec.rPos.toReal := by
    have hrN_R : (st.rNegNext : ℝ) ≤ spec.rNeg.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrN_le
    have hrP_R : (st.rPosNext : ℝ) ≤ spec.rPos.toReal := by rw [← uratToRat_cast]; exact_mod_cast hrP_le
    exact hsurv.supp.mono fun _ hx => ⟨by linarith only [hx.1, hrN_R], hx.2.trans hrP_R⟩
  have hout0_R : ((st.rNegNext / st.lastFrame.gapLo - st.pl : ℚ) : ℝ) ≤ spec.outer0.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hout0_le
  have hout1_R : ((st.rPosNext / st.lastFrame.gapLo - (1 - st.pu) : ℚ) : ℝ) ≤ spec.outer1.toReal := by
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
  have hmin_D_act : supportGapDefect P ≤ ((min cur.D (st.WNext / (spec.n : ℚ)) : ℚ) : ℝ) := by
    have hW_div : supportGapDefect P ≤ (st.WNext : ℝ) / (spec.n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith only [hsurv.defect_wnext])
    rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
    exact le_min hsurv.defect_carry hW_div
  have hdCap_act : supportGapDefect P ≤ spec.dCap.toReal :=
    hmin_D_act.trans (by rw [← uratToRat_cast]; exact_mod_cast hdCap_le)
  have hquad_bd : spec.quads ≠ [] →
      ∃ q ∈ spec.quads, (997 / 15000 : ℝ) * (spec.n : ℝ) * supportGapDefect P ≤ finiteQuadVal q H := by
    intro hne
    cases hsq_eq : spec.quads with
    | nil => exact False.elim (hne hsq_eq)
    | cons qs0 qsRest =>
      rw [hsq_eq] at hq_ok
      dsimp only at hq_ok
      cases hq_out_eq : quads with
      | nil =>
        rw [hq_out_eq] at hq_ok
        dsimp only at hq_ok
        obtain ⟨qS, hqS_mem, hqS_dec⟩ := List.any_eq_true.mp hq_ok
        rw [decide_eq_true_eq] at hqS_dec
        let constCap : ℚ := (997 / 15000 : ℚ) * (spec.n : ℚ) * min cur.D (st.WNext / (spec.n : ℚ))
        have hconst_ge : (997 / 15000 : ℝ) * (spec.n : ℝ) * supportGapDefect P ≤ (constCap : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left hmin_D_act (mul_nonneg (by norm_num : (0 : ℝ) ≤ 997 / 15000) hn_pos.le)
          dsimp only [constCap]; push_cast at hm1 ⊢
          linarith only [hm1]
        refine ⟨qS, hqS_mem, hconst_ge.trans ?_⟩
        unfold finiteQuadVal
        split_ifs with hH0
        · have hdiff := maxQuadDiffOnIccZero_sound
            (constCap - sratToRat qS.a) (-sratToRat qS.fPlus) (-uratToRat qS.qBudget) (uratToRat Hplus)
            hH0 (by rw [uratToRat_cast]; exact hsurv.h_bounds.2)
          have hle0 : (maxQuadDiffOnIccZero (constCap - sratToRat qS.a)
              (-sratToRat qS.fPlus) (-uratToRat qS.qBudget) (uratToRat Hplus) : ℝ) ≤ 0 := by
            dsimp only [constCap]; exact_mod_cast hqS_dec.1
          push_cast [sratToRat_cast, uratToRat_cast] at hdiff
          linarith only [hdiff, hle0]
        · have hH_neg : 0 ≤ -H := by linarith [not_le.mp hH0]
          have hdiff := maxQuadDiffOnIccZero_sound
            (constCap - sratToRat qS.a) (-sratToRat qS.fMinus) (-uratToRat qS.qBudget) (uratToRat Hminus)
            hH_neg (by rw [uratToRat_cast]; linarith only [hsurv.h_bounds.1])
          have hle0 : (maxQuadDiffOnIccZero (constCap - sratToRat qS.a)
              (-sratToRat qS.fMinus) (-uratToRat qS.qBudget) (uratToRat Hminus) : ℝ) ≤ 0 := by
            dsimp only [constCap]; exact_mod_cast hqS_dec.2
          push_cast [sratToRat_cast, uratToRat_cast] at hdiff
          have hsq_neg : (-H) ^ 2 = H ^ 2 := neg_sq H
          rw [hsq_neg] at hdiff
          linarith only [hdiff, hle0]
      | cons qOut0 qOutRest =>
        rw [hq_out_eq] at hq_ok
        dsimp only at hq_ok
        obtain ⟨qOut, hqOut_mem, hqOut_val⟩ := hsurv.quad_dom (by simp [hq_out_eq])
        rw [hq_out_eq] at hqOut_mem
        obtain ⟨qS, hqS_mem, hqS_dec⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq_ok qOut hqOut_mem)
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
  let alEff := max cur.al last.al
  let blEff := effectiveBl15To19 cur.bl st.pl st.pu last gBl
  let base := min (3 * (3162277660 / 1000000000 + 1) * blEff)
    (3 * (3162277660 / 1000000000 + 3) * alEff)
  let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
  let E_n : ℚ := max 0 (min ((spec.n : ℚ) * cur.D) st.WNext - (spec.n : ℚ) * st.P0)
  let sAct := Mixture.signNoiseBudget P
  let dAct := negNormInward P (-g0.left) + posNormInward P g0.right
  have hsAct_nn : 0 ≤ sAct := Mixture.signNoiseBudget_nonneg P
  have hdAct_nn : 0 ≤ dAct := by
    obtain ⟨_, _, ha, hb, _⟩ := hsurv.std.supportGapDefect_ge_joint_and_simultaneous g0 hg0L hg0R
    exact add_nonneg ha hb
  have hmul_n := mul_le_mul_of_nonneg_left hbud_g0 hn_pos.le
  have hmin_nD_act : (spec.n : ℝ) * supportGapDefect P ≤
      ((min ((spec.n : ℚ) * cur.D) st.WNext : ℚ) : ℝ) := by
    have hn_curD : (spec.n : ℝ) * supportGapDefect P ≤ (spec.n : ℝ) * (cur.D : ℝ) :=
      mul_le_mul_of_nonneg_left hsurv.defect_carry hn_pos.le
    rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
    exact le_min hn_curD hsurv.defect_wnext
  have hjoint_E : ((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
      (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) ≤ (E_n : ℝ) := by
    have hE_ge : ((min ((spec.n : ℚ) * cur.D) st.WNext : ℚ) : ℝ) - (spec.n : ℝ) * (st.P0 : ℝ) ≤ (E_n : ℝ) := by
      dsimp [E_n]; push_cast; exact le_max_right _ _
    have hid_n : (spec.n : ℝ) * ((st.P0 : ℝ) + (iPrice : ℝ) * dAct +
        ((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * sAct) =
        (spec.n : ℝ) * (st.P0 : ℝ) + ((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
        (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) := by ring
    dsimp only [dAct, sAct, iPrice, base, alEff, blEff, last] at hid_n ⊢
    linarith only [hmul_n, hmin_nD_act, hE_ge, hid_n]
  have hvCoeff_pos : 0 < ((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) := by
    push_cast; positivity
  have hiCoeff_pos : 0 < (spec.n : ℝ) * (iPrice : ℝ) := mul_pos hn_pos hiP_pos
  have hlam_R : ((st.sqrtCert.sHi * E_n / (base * (1 - last.theta)) : ℚ) : ℝ) ≤ spec.lamMax.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hlam_le
  have hd0_R : ((E_n / ((spec.n : ℚ) * iPrice) : ℚ) : ℝ) ≤ spec.d0.toReal := by
    rw [← uratToRat_cast]; exact_mod_cast hd0_le
  have hlam_max : (spec.n : ℝ) * sAct ≤ spec.lamMax.toReal := by
    refine le_trans ?_ hlam_R
    push_cast
    rw [le_div_iff₀ (by dsimp only [base, alEff, blEff, last]; exact mul_pos hbase_pos h1mth_pos)]
    have h1 : (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) ≤ (E_n : ℝ) := by
      linarith only [hjoint_E, mul_nonneg hiCoeff_pos.le hdAct_nn]
    push_cast at h1
    have hm := mul_le_mul_of_nonneg_left h1 hsHi_pos.le
    have hid : (st.sqrtCert.sHi : ℝ) *
        (((base : ℝ) * (1 - (last.theta : ℝ)) / (st.sqrtCert.sHi : ℝ)) * ((spec.n : ℝ) * sAct)) =
        ((spec.n : ℝ) * sAct) * ((base : ℝ) * (1 - (last.theta : ℝ))) := by
      field_simp [hsHi_pos.ne']
    dsimp only [base, alEff, blEff, last] at hm hid ⊢
    linarith only [hm, hid]
  have hlam_pos : 0 < spec.lamMax.toReal := spec.lamMax.toReal_pos_of_pos hsp_parts.2.1
  have hd0_pos : 0 < spec.d0.toReal := spec.d0.toReal_pos_of_pos hsp_parts.2.2
  have hinward_aff_g0 : dAct ≤ spec.d0.toReal * (1 - ((spec.n : ℝ) * sAct) / spec.lamMax.toReal) := by
    have hE_nn : 0 ≤ (E_n : ℝ) := by dsimp [E_n]; push_cast; exact le_max_left _ _
    rcases eq_or_lt_of_le hE_nn with hEz | hE_pos
    · have hd_z : dAct = 0 := by
        have hnn1 : 0 ≤ ((spec.n : ℝ) * (iPrice : ℝ)) * dAct := mul_nonneg hiCoeff_pos.le hdAct_nn
        have hnn2 : 0 ≤ (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct) :=
          mul_nonneg hvCoeff_pos.le (mul_nonneg hn_pos.le hsAct_nn)
        have hprod_z : ((spec.n : ℝ) * (iPrice : ℝ)) * dAct = 0 := by
          linarith only [hjoint_E, hEz, hnn1, hnn2]
        exact (mul_eq_zero.mp hprod_z).resolve_left hiCoeff_pos.ne'
      rw [hd_z]
      exact mul_nonneg hd0_pos.le (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hlam_max))
    · have hsum_one : dAct / spec.d0.toReal + ((spec.n : ℝ) * sAct) / spec.lamMax.toReal ≤ 1 := by
        let dCapE : ℝ := (E_n : ℝ) / ((spec.n : ℝ) * (iPrice : ℝ))
        let lCapE : ℝ := (st.sqrtCert.sHi : ℝ) * (E_n : ℝ) / ((base : ℝ) * (1 - (last.theta : ℝ)))
        have hdCapE_pos : 0 < dCapE := div_pos hE_pos hiCoeff_pos
        have hlCapE_pos : 0 < lCapE := div_pos (mul_pos hsHi_pos hE_pos) (mul_pos hbase_pos h1mth_pos)
        have hdCapE_le : dCapE ≤ spec.d0.toReal := by push_cast at hd0_R; exact hd0_R
        have hlCapE_le : lCapE ≤ spec.lamMax.toReal := by push_cast at hlam_R; exact hlam_R
        have h1 : dAct / spec.d0.toReal ≤ dAct / dCapE :=
          div_le_div_of_nonneg_left hdAct_nn hdCapE_pos hdCapE_le
        have h2 : ((spec.n : ℝ) * sAct) / spec.lamMax.toReal ≤ ((spec.n : ℝ) * sAct) / lCapE :=
          div_le_div_of_nonneg_left (mul_nonneg hn_pos.le hsAct_nn) hlCapE_pos hlCapE_le
        have hid_sum : dAct / dCapE + ((spec.n : ℝ) * sAct) / lCapE =
            (((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
              (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct)) / (E_n : ℝ) := by
          dsimp [dCapE, lCapE]; push_cast
          field_simp [hE_pos.ne', hn_pos.ne', hiP_pos.ne', hsHi_pos.ne', hbase_pos.ne', h1mth_pos.ne']
        have hle1 : (((spec.n : ℝ) * (iPrice : ℝ)) * dAct +
            (((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ)) * ((spec.n : ℝ) * sAct)) / (E_n : ℝ) ≤ 1 :=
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
    have hb_R : spec.bCharge.toReal ≤ (st.P0 : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hbCh_le
    have hg_R : spec.gCharge.toReal ≤ (iPrice : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hgCh_le
    have hh_R : spec.hCharge.toReal ≤ ((base * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi) : ℚ) : ℝ) := by
      rw [← uratToRat_cast]; exact_mod_cast hhCh_le
    have hm_g := mul_le_mul_of_nonneg_right hg_R hdAct_nn
    have hm_h := mul_le_mul_of_nonneg_right hh_R (mul_nonneg hn_pos.le hsAct_nn)
    have hid_h : ((base * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi) : ℚ) : ℝ) *
        ((spec.n : ℝ) * sAct) =
        ((base * (1 - last.theta) / st.sqrtCert.sHi : ℚ) : ℝ) * sAct := by
      push_cast; field_simp [hn_pos.ne', hsHi_pos.ne']
    dsimp only [dAct, sAct, iPrice, base, alEff, blEff, last] at hm_g hm_h hid_h ⊢
    linarith only [hbud_g0, hb_R, hm_g, hm_h, hid_h]
  exact {
    std := hsurv.std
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
        rw [hbe] at hbe_ok; dsimp only at hbe_ok; rw [decide_eq_true_eq] at hbe_ok
        have hρ_rHi : thirdAbsoluteMoment P ≤
            min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ)) :=
          le_min hrho_spec.2 hsurv.rho.2
        refine ⟨?_, ?_⟩
        · rcases hbe_ok.1 with hbl_le | ⟨hbl_neg, hbl_m1, hgap_q⟩
          · exact (by rw [← sratToRat_cast]; exact_mod_cast hbl_le : bl.toReal ≤ (st.moment.betaLo : ℝ)).trans hsurv.beta.1
          · have hb0 : 0 < -bl.toReal := by
              have hc : bl.toReal < 0 := by rw [← sratToRat_cast]; exact_mod_cast hbl_neg
              linarith only [hc]
            have hb1 : -bl.toReal < 1 := by
              have hc : -1 < bl.toReal := by rw [← sratToRat_cast]; exact_mod_cast hbl_m1
              linarith only [hc]
            have hgapR : (min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ))) ^ 2 *
                (1 - (-bl.toReal) ^ 2) < (1 + (-bl.toReal) ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              simpa only [neg_sq] using hc
            have habs := hsurv.std.abs_signedSecondMoment_lt_of_rho_le hρ_rHi ⟨hb0.le, hb1⟩ hgapR
            linarith only [(abs_lt.mp habs).1]
        · rcases hbe_ok.2 with hbh_ge | ⟨hbh0, hbh1, hgap_q⟩
          · exact hsurv.beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbh_ge)
          · have hb0 : 0 < bh.toReal := by rw [← sratToRat_cast]; exact_mod_cast hbh0
            have hb1 : bh.toReal < 1 := by rw [← sratToRat_cast]; exact_mod_cast hbh1
            have hgapR : (min spec.rhoHi.toReal (min (cur.ruBox : ℝ) (st.moment.Rho : ℝ))) ^ 2 *
                (1 - bh.toReal ^ 2) < (1 + bh.toReal ^ 2) ^ 2 := by
              have hc := (Rat.cast_lt (K := ℝ)).2 hgap_q
              push_cast [uratToRat_cast, sratToRat_cast] at hc
              exact hc
            have habs := hsurv.std.abs_signedSecondMoment_lt_of_rho_le hρ_rHi ⟨hb0.le, hb1⟩ hgapR
            exact (abs_lt.mp habs).2.le
  }

/-- Multi-step panel certificate on `[pl, pu]` for `15 ≤ n ≤ 19`. -/
inductive PanelCert15To19 where
  | quickExclude (qe : QuickExclude15To19)
  | chainQuickExclude (steps : List PanelStep15To19) (qe : QuickExclude15To19)
  | chain (steps : List PanelStep15To19) (finalStep : PanelStep15To19) (outcome : PanelOutcome15To19)
deriving DecidableEq, Repr

/-- Single entry in a contiguous probability-panel cover over `[pStart, pEnd]` for `15 ≤ n ≤ 19`. -/
structure PanelEntry15To19 where
  pl : ℚ
  pu : ℚ
  boxPanelIdx : ℕ
  cert : PanelCert15To19
deriving DecidableEq, Repr

def stepPanelCarry15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry15To19)
    (st : PanelStep15To19) : Option PanelCarry15To19 :=
  if st.validWithHCap tbl cRay S e q hcCapOpt cur.al cur.bl &&
     decide (st.N = N ∧ st.K = K ∧ st.cap = cap ∧ st.pl = pl ∧ st.pu = pu ∧
       cur.rNeg ≤ st.rNeg ∧ cur.rPos ≤ st.rPos ∧ cur.D ≤ st.D ∧ cur.raw ≤ st.raw ∧
       st.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ st.ruBox ∧
       st.blBox ≤ cur.blBox ∧ cur.buBox ≤ st.buBox ∧
       st.glBox ≤ cur.glBox ∧ cur.guBox ≤ st.guBox ∧
       cur.McBox ≤ st.McBox ∧ cur.etacBox ≤ st.etacBox) then
    some {
      rlBox := max cur.rlBox st.moment.rmin
      ruBox := min cur.ruBox st.moment.Rho
      blBox := max cur.blBox st.moment.betaLo
      buBox := min cur.buBox st.moment.betaHi
      glBox := max cur.glBox st.moment.gl
      guBox := min cur.guBox st.moment.gu
      hHi := cur.hHi
      McBox := min cur.McBox st.moment.M
      etacBox := min cur.etacBox st.moment.eta
      rNeg := st.rNegNext
      rPos := st.rPosNext
      D := min cur.D (st.WNext / (N : ℚ))
      raw := min cur.raw st.rawNext
      al := max cur.al st.lastFrame.al
      bl := max cur.bl st.lastFrame.bl
    }
  else none

def foldPanelStepList15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry15To19) :
    List PanelStep15To19 → Option PanelCarry15To19
  | [] => some cur
  | st :: rest =>
    match stepPanelCarry15To19 tbl cRay S e q hcCapOpt N K cap pl pu cur st with
    | none => none
    | some next => foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu next rest

def checkPanelCert15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu rNeg0 rPos0 : ℚ)
    (exp : PanelBoxExport) (ex : PanelExtraExport15To19) : PanelCert15To19 → Bool
  | .quickExclude qe =>
    qe.valid tbl cRay S e q (uratToRat exp.alLo) (uratToRat exp.blLo) &&
    decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
      rNeg0 ≤ qe.rNeg ∧ rPos0 ≤ qe.rPos ∧
      uratToRat exp.dHi ≤ qe.D ∧ uratToRat exp.rawHi ≤ qe.raw ∧
      qe.rlBox ≤ max (uratToRat exp.rlLo) (uratToRat ex.rlLo) ∧
      min (uratToRat exp.ruHi) (uratToRat ex.ruHi) ≤ qe.ruBox ∧
      qe.blBox ≤ sratToRat ex.blLo ∧ sratToRat ex.buHi ≤ qe.buBox ∧
      qe.glBox ≤ sratToRat ex.glLo ∧ sratToRat ex.guHi ≤ qe.guBox ∧
      uratToRat exp.McHi ≤ qe.McBox)
  | .chainQuickExclude steps qe =>
    match foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu
        (initPanelCarry15To19 rNeg0 rPos0 exp ex) steps with
    | none => false
    | some cur =>
      qe.valid tbl cRay S e q cur.al cur.bl &&
      decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
        cur.rNeg ≤ qe.rNeg ∧ cur.rPos ≤ qe.rPos ∧
        cur.D ≤ qe.D ∧ cur.raw ≤ qe.raw ∧
        qe.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ qe.ruBox ∧
        qe.blBox ≤ cur.blBox ∧ cur.buBox ≤ qe.buBox ∧
        qe.glBox ≤ cur.glBox ∧ cur.guBox ≤ qe.guBox ∧
        cur.McBox ≤ qe.McBox)
  | .chain steps finalStep outcome =>
    match foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu
        (initPanelCarry15To19 rNeg0 rPos0 exp ex) steps with
    | none => false
    | some cur =>
      finalStep.validWithHCap tbl cRay S e q hcCapOpt cur.al cur.bl &&
      decide (finalStep.N = N ∧ finalStep.K = K ∧ finalStep.cap = cap ∧
        finalStep.pl = pl ∧ finalStep.pu = pu ∧
        cur.rNeg ≤ finalStep.rNeg ∧ cur.rPos ≤ finalStep.rPos ∧
        cur.D ≤ finalStep.D ∧ cur.raw ≤ finalStep.raw ∧
        finalStep.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ finalStep.ruBox ∧
        finalStep.blBox ≤ cur.blBox ∧ cur.buBox ≤ finalStep.buBox ∧
        finalStep.glBox ≤ cur.glBox ∧ cur.guBox ≤ finalStep.guBox ∧
        cur.McBox ≤ finalStep.McBox ∧ cur.etacBox ≤ finalStep.etacBox) &&
      finalStep.checkOutcome cur outcome

def checkPanelEntry15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap rNeg0 rPos0 : ℚ)
    (panelExports : List (Nat × PanelBoxExport))
    (extraExports : List (Nat × PanelExtraExport15To19))
    (en : PanelEntry15To19) : Bool :=
  decide (en.boxPanelIdx < 100 ∧
    (en.boxPanelIdx : ℚ) / 100 ≤ en.pl ∧ en.pl < en.pu ∧
    en.pu ≤ ((en.boxPanelIdx + 1 : ℕ) : ℚ) / 100) &&
  match lookupPanelExport en.boxPanelIdx panelExports,
        lookupPanelExtraExport15To19 en.boxPanelIdx extraExports with
  | some exp, some ex =>
    exp.valid && ex.valid &&
    checkPanelCert15To19 tbl cRay S e q hcCapOpt N K cap en.pl en.pu rNeg0 rPos0 exp ex en.cert
  | _, _ => false

def panelEntriesCoverAux15To19 (curPu pEnd : ℚ) : List PanelEntry15To19 → Bool
  | [] => decide (pEnd ≤ curPu)
  | en :: rest => decide (en.pl = curPu) && panelEntriesCoverAux15To19 en.pu pEnd rest

def checkPanelCover15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec)
    (extraExports : List (Nat × PanelExtraExport15To19))
    (pStart pEnd : ℚ) (entries : List PanelEntry15To19) : Bool :=
  match entries with
  | [] => false
  | first :: rest =>
    decide (first.pl ≤ pStart ∧ pStart ≤ pEnd) &&
    panelEntriesCoverAux15To19 first.pu pEnd rest &&
    entries.all (checkPanelEntry15To19 tbl cRay S e q hcCapOpt ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos)
      ch.panelExports extraExports)

def checkSharpPanelEntryDischarged15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec)
    (extraExports : List (Nat × PanelExtraExport15To19))
    (n : ℕ) (verifiedSpecs : List FiniteCountSpec) (en : PanelEntry15To19) : Bool :=
  match lookupPanelExport en.boxPanelIdx ch.panelExports,
        lookupPanelExtraExport15To19 en.boxPanelIdx extraExports with
  | some exp, some ex =>
    match en.cert with
    | .quickExclude _ => true
    | .chainQuickExclude _ _ => true
    | .chain steps finalStep outcome =>
      match foldPanelStepList15To19 tbl cRay S e q hcCapOpt ch.N
          (uratToRat ch.K) (uratToRat ch.cap) en.pl en.pu
          (initPanelCarry15To19 (uratToRat ch.rNeg) (uratToRat ch.rPos) exp ex) steps with
      | none => false
      | some cur =>
        match outcome with
        | .exclude => true
        | .toCount Hminus Hplus gBl quads =>
          let candSpecs := verifiedSpecs.filter fun sp =>
            decide (sp.n = n ∧ ¬(uratToRat sp.pU < en.pl ∨ en.pu < uratToRat sp.pL)) &&
            checkCountPanelMatchesSpec15To19 cur finalStep Hminus Hplus gBl quads sp
          specsCoverRectAux 6 en.pl en.pu
            (max (uratToRat ch.root.rl) (max cur.rlBox finalStep.moment.rmin))
            (min (uratToRat ch.root.ru) (min cur.ruBox finalStep.moment.Rho)) candSpecs
  | _, _ => false

def checkSharpPanelCoverDischarged15To19 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec)
    (extraExports : List (Nat × PanelExtraExport15To19))
    (n : ℕ) (pStart pEnd : ℚ) (entries : List PanelEntry15To19)
    (verifiedSpecs : List FiniteCountSpec) : Bool :=
  checkPanelCover15To19 tbl cRay S e q hcCapOpt ch extraExports pStart pEnd entries &&
  entries.all (checkSharpPanelEntryDischarged15To19 tbl cRay S e q hcCapOpt ch extraExports n verifiedSpecs)

private def PanelCarrySound15To19 (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    (cur : PanelCarry15To19) : Prop :=
  thirdAbsoluteMoment P ∈ Icc (cur.rlBox : ℝ) (cur.ruBox : ℝ) ∧
  signedSecondMoment P ∈ Icc (cur.blBox : ℝ) (cur.buBox : ℝ) ∧
  thirdSignedMoment P ∈ Icc (cur.glBox : ℝ) (cur.guBox : ℝ) ∧
  |H| ≤ (cur.hHi : ℝ) ∧
  fourthMoment P ≤ (cur.McBox : ℝ) ∧
  fifthAbsoluteMoment P ≤ (cur.etacBox : ℝ) ∧
  (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(cur.rNeg : ℝ)) (cur.rPos : ℝ)) ∧
  supportGapDefect P ≤ (cur.D : ℝ) ∧
  conservationRemainder P n H (optimalConstant n) ≤ (cur.raw : ℝ) ∧
  (0 < cur.al ∨ 0 < cur.bl →
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (cur.al : ℝ) ≤ -g.left ∧ (cur.bl : ℝ) ≤ g.right)

private theorem stepPanelCarry15To19_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {N n : ℕ} {K cap pl pu : ℚ}
    {cur next : PanelCarry15To19} {st : PanelStep15To19}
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
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hcur : PanelCarrySound15To19 P n H cur)
    (hstep : stepPanelCarry15To19 tbl cRay S e q hcCapOpt N K cap pl pu cur st = some next) :
    PanelCarrySound15To19 P n H next := by
  unfold stepPanelCarry15To19 at hstep
  split_ifs at hstep with hcond
  injection hstep with hnext_eq; subst hnext_eq
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hst_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hD_le, hraw_le,
    hrl_le, hru_le, hbl_le, hbu_le, hgl_le, hgu_le, hMc_le, hetac_le⟩ := hcond
  have hst_v' := hst_v; unfold PanelStep15To19.validWithHCap at hst_v'
  simp only [Bool.and_eq_true] at hst_v'
  have hhdr := hst_v'.1.1.1.1.1.1.1.1.2; rw [decide_eq_true_eq] at hhdr
  have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.1
  have hN25 : 5 ≤ st.N := hhdr.1
  obtain ⟨hcar_rho, hcar_beta, hcar_gam, hcar_h, hcar_Mc, hcar_eta, hcar_supp, hcar_D, hcar_raw, hcar_gap⟩ := hcur
  obtain ⟨hraw_nxt, hW_nxt, hsupp_nxt, hm_nxt, ⟨g, hgL, hgR, _, hal_m, hbl_m⟩, _⟩ :=
    panelStep15To19_validWithHCap_sound htbl hscale hst_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K hK_exc hc_cap hhc_cap hp
      (hcar_supp.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ st.rNeg by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      (hcar_D.trans (by exact_mod_cast hD_le))
      (hcar_raw.trans (by exact_mod_cast hraw_le))
      ((by exact_mod_cast hrl_le : (st.rlBox : ℝ) ≤ cur.rlBox).trans hcar_rho.1)
      (hcar_rho.2.trans (by exact_mod_cast hru_le))
      ((by exact_mod_cast hbl_le : (st.blBox : ℝ) ≤ cur.blBox).trans hcar_beta.1)
      (hcar_beta.2.trans (by exact_mod_cast hbu_le))
      ((by exact_mod_cast hgl_le : (st.glBox : ℝ) ≤ cur.glBox).trans hcar_gam.1)
      (hcar_gam.2.trans (by exact_mod_cast hgu_le))
      (hcar_Mc.trans (by exact_mod_cast hMc_le))
      (hcar_eta.trans (by exact_mod_cast hetac_le))
      (hcar_gap (Or.inl hal_pos))
  refine ⟨?_, ?_, ?_, hcar_h, ?_, ?_, hsupp_nxt, ?_, ?_, ?_⟩
  · constructor
    · rw [Rat.cast_max]; exact max_le hcar_rho.1 hm_nxt.rho.1
    · rw [Rat.cast_min]; exact le_min hcar_rho.2 hm_nxt.rho.2
  · constructor
    · rw [Rat.cast_max]; exact max_le hcar_beta.1 hm_nxt.beta.1
    · rw [Rat.cast_min]; exact le_min hcar_beta.2 hm_nxt.beta.2
  · constructor
    · rw [Rat.cast_max]; exact max_le hcar_gam.1 hm_nxt.gamma.1
    · rw [Rat.cast_min]; exact le_min hcar_gam.2 hm_nxt.gamma.2
  · rw [Rat.cast_min]; exact le_min hcar_Mc hm_nxt.fourth
  · rw [Rat.cast_min]; exact le_min hcar_eta hm_nxt.fifth
  · rw [Rat.cast_min]; refine le_min hcar_D ?_
    rw [Rat.cast_div, Rat.cast_natCast, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < st.N))]
    have hm_n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) hP.supportGapDefect_nonneg
    linarith only [hm_n, hW_nxt, show (st.WNext : ℝ) * 1 = st.WNext by ring,
      show supportGapDefect P * (st.N : ℝ) = (st.N : ℝ) * supportGapDefect P by ring]
  · rw [Rat.cast_min]; exact le_min hcar_raw hraw_nxt
  · intro _; refine ⟨g, hgL, hgR, ?_, ?_⟩
    · rw [Rat.cast_max]; exact hal_m
    · rw [Rat.cast_max]; exact hbl_m

private theorem foldPanelStepList15To19_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {N n : ℕ} {K cap pl pu : ℚ}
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
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ)) :
    ∀ (steps : List PanelStep15To19) {cur out : PanelCarry15To19},
      PanelCarrySound15To19 P n H cur →
      foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu cur steps = some out →
      PanelCarrySound15To19 P n H out
  | [], _, _, hcur, h => by simp only [foldPanelStepList15To19, Option.some.injEq] at h; subst h; exact hcur
  | st :: rest, cur, out, hcur, h => by
      unfold foldPanelStepList15To19 at h
      cases hst : stepPanelCarry15To19 tbl cRay S e q hcCapOpt N K cap pl pu cur st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rw [hst] at h
        exact foldPanelStepList15To19_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_K hK_exc hc_cap hhc_cap hp rest
          (stepPanelCarry15To19_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
            hc_lo_K hK_exc hc_cap hhc_cap hp hcur hst) h

theorem checkPanelCert15To19_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat}
    {N n : ℕ} {K cap pl pu rNeg0 rPos0 : ℚ}
    {exp : PanelBoxExport} {ex : PanelExtraExport15To19} {cert : PanelCert15To19}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (htbl : checkSupportBandTable m_tbl nLo nHi H0_tbl tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hNn : N ≤ n) (hnLo : nLo ≤ n) (hnHi : n ≤ nHi) {H A_pred : ℝ}
    (hN_pos : 0 < N)
    (hA : optimalConstant (n - 1) ≤ A_pred)
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_ray : cRay.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A_pred - optimalConstant n) ≤ q.toReal)
    (hc_lo_K : esseenConstant + (K : ℝ) / (N : ℝ) ≤ optimalConstant n)
    (hK_exc : (K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ (cap : ℝ))
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (pl : ℝ) (pu : ℝ))
    (hsupp0 : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(rNeg0 : ℝ)) (rPos0 : ℝ))
    (hexp_raw : conservationRemainder P n H (optimalConstant n) ≤ exp.rawHi.toReal)
    (hexp_D : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * exp.dHi.toReal)
    (hexp_rho : thirdAbsoluteMoment P ∈ Icc exp.rlLo.toReal exp.ruHi.toReal)
    (hex_rho : thirdAbsoluteMoment P ∈ Icc ex.rlLo.toReal ex.ruHi.toReal)
    (hex_beta : signedSecondMoment P ∈ Icc ex.blLo.toReal ex.buHi.toReal)
    (hex_gam : thirdSignedMoment P ∈ Icc ex.glLo.toReal ex.guHi.toReal)
    (hex_h : |H| ≤ ex.hHi.toReal)
    (hexp_Mc : fourthMoment P ≤ exp.McHi.toReal)
    (hexp_etac : fifthAbsoluteMoment P ≤ exp.etacHi.toReal)
    (hexp_gap : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal →
      ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
        exp.alLo.toReal ≤ -g.left ∧ exp.blLo.toReal ≤ g.right)
    (hchk : checkPanelCert15To19 tbl cRay S e q hcCapOpt N K cap pl pu rNeg0 rPos0 exp ex cert = true) :
    match cert with
    | .quickExclude _ => False
    | .chainQuickExclude _ _ => False
    | .chain steps finalStep outcome =>
      ∃ cur : PanelCarry15To19,
        foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu
          (initPanelCarry15To19 rNeg0 rPos0 exp ex) steps = some cur ∧
        PanelOutcomeRealProp15To19 P n H cur finalStep outcome := by
  have hd_init : supportGapDefect P ≤ (uratToRat exp.dHi : ℝ) := by
    rw [uratToRat_cast]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hNn)
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNn) exp.dHi.toReal_nonneg
    exact le_of_mul_le_mul_left (hexp_D.trans hm) hn_pos
  have hrho_init : thirdAbsoluteMoment P ∈
      Icc ((max (uratToRat exp.rlLo) (uratToRat ex.rlLo) : ℚ) : ℝ)
        ((min (uratToRat exp.ruHi) (uratToRat ex.ruHi) : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_min, uratToRat_cast, uratToRat_cast, uratToRat_cast, uratToRat_cast]
    exact ⟨max_le hexp_rho.1 hex_rho.1, le_min hexp_rho.2 hex_rho.2⟩
  have hinit_sound : PanelCarrySound15To19 P n H (initPanelCarry15To19 rNeg0 rPos0 exp ex) := by
    unfold PanelCarrySound15To19 initPanelCarry15To19; dsimp only
    refine ⟨hrho_init,
      ⟨by rw [sratToRat_cast]; exact hex_beta.1, by rw [sratToRat_cast]; exact hex_beta.2⟩,
      ⟨by rw [sratToRat_cast]; exact hex_gam.1, by rw [sratToRat_cast]; exact hex_gam.2⟩,
      by rwa [uratToRat_cast], by rwa [uratToRat_cast], by rwa [uratToRat_cast],
      hsupp0, hd_init, by rwa [uratToRat_cast], fun hpos => ?_⟩
    have hposR : 0 < exp.alLo.toReal ∨ 0 < exp.blLo.toReal := by
      rcases hpos with h1 | h2
      · exact Or.inl (by rw [← uratToRat_cast]; exact_mod_cast h1)
      · exact Or.inr (by rw [← uratToRat_cast]; exact_mod_cast h2)
    obtain ⟨g, hgL, hgR, ha, hb⟩ := hexp_gap hposR
    exact ⟨g, hgL, hgR, by rwa [uratToRat_cast], by rwa [uratToRat_cast]⟩
  cases cert with
  | quickExclude qe =>
    unfold checkPanelCert15To19 at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le,
      hrl_le, hru_le, hbl_le, hbu_le, hgl_le, hgu_le, hMc_le⟩ := hchk
    exact quickExclude15To19_sound htbl hscale hqe_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
      hc_lo_K hc_cap hp
      (hsupp0.mono fun _ hx => ⟨by linarith only [hx.1, show (rNeg0 : ℝ) ≤ qe.rNeg by exact_mod_cast hrN_le],
        hx.2.trans (by exact_mod_cast hrP_le)⟩)
      (hd_init.trans (by exact_mod_cast hd_le))
      (hexp_raw.trans (by rw [← uratToRat_cast]; exact_mod_cast hraw_le))
      ((by exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ _).trans hrho_init.1)
      (hrho_init.2.trans (by exact_mod_cast hru_le))
      ((by rw [← sratToRat_cast]; exact_mod_cast hbl_le : (qe.blBox : ℝ) ≤ ex.blLo.toReal).trans hex_beta.1)
      (hex_beta.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hbu_le))
      ((by rw [← sratToRat_cast]; exact_mod_cast hgl_le : (qe.glBox : ℝ) ≤ ex.glLo.toReal).trans hex_gam.1)
      (hex_gam.2.trans (by rw [← sratToRat_cast]; exact_mod_cast hgu_le))
      (hexp_Mc.trans (by rw [← uratToRat_cast]; exact_mod_cast hMc_le))
      hinit_sound.2.2.2.2.2.2.2.2.2
  | chainQuickExclude steps qe =>
    unfold checkPanelCert15To19 at hchk
    dsimp only at hchk
    cases hfold : foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu
        (initPanelCarry15To19 rNeg0 rPos0 exp ex) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hqe_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hd_le, hraw_le,
        hrl_le, hru_le, hbl_le, hbu_le, hgl_le, hgu_le, hMc_le⟩ := hchk
      have hcur := foldPanelStepList15To19_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hhc_cap hp steps hinit_sound hfold
      obtain ⟨hcar_rho, hcar_beta, hcar_gam, _, hcar_Mc, _, hcar_supp, hcar_D, hcar_raw, hcar_gap⟩ := hcur
      exact quickExclude15To19_sound htbl hscale hqe_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hc_cap hp
        (hcar_supp.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ qe.rNeg by exact_mod_cast hrN_le],
          hx.2.trans (by exact_mod_cast hrP_le)⟩)
        (hcar_D.trans (by exact_mod_cast hd_le))
        (hcar_raw.trans (by exact_mod_cast hraw_le))
        ((by exact_mod_cast hrl_le : (qe.rlBox : ℝ) ≤ cur.rlBox).trans hcar_rho.1)
        (hcar_rho.2.trans (by exact_mod_cast hru_le))
        ((by exact_mod_cast hbl_le : (qe.blBox : ℝ) ≤ cur.blBox).trans hcar_beta.1)
        (hcar_beta.2.trans (by exact_mod_cast hbu_le))
        ((by exact_mod_cast hgl_le : (qe.glBox : ℝ) ≤ cur.glBox).trans hcar_gam.1)
        (hcar_gam.2.trans (by exact_mod_cast hgu_le))
        (hcar_Mc.trans (by exact_mod_cast hMc_le))
        hcar_gap
  | chain steps finalStep outcome =>
    unfold checkPanelCert15To19 at hchk
    dsimp only at hchk
    cases hfold : foldPanelStepList15To19 tbl cRay S e q hcCapOpt N K cap pl pu
        (initPanelCarry15To19 rNeg0 rPos0 exp ex) steps with
    | none => rw [hfold] at hchk; cases hchk
    | some cur =>
      rw [hfold] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hf_v, rfl, rfl, rfl, rfl, rfl, hrN_le, hrP_le, hD_le, hraw_le,
        hrl_le, hru_le, hbl_le, hbu_le, hgl_le, hgu_le, hMc_le, hetac_le⟩, hout_chk⟩ := hchk
      have hcur := foldPanelStepList15To19_sound hP htbl hscale hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
        hc_lo_K hK_exc hc_cap hhc_cap hp steps hinit_sound hfold
      obtain ⟨hcar_rho, hcar_beta, hcar_gam, hcar_h, hcar_Mc, hcar_eta, hcar_supp, hcar_D, hcar_raw, hcar_gap⟩ := hcur
      have hf_v' := hf_v; unfold PanelStep15To19.validWithHCap at hf_v'
      simp only [Bool.and_eq_true] at hf_v'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨henvV, hhdr⟩, hacc⟩, hsV_min⟩, hchecks⟩, _⟩, _⟩, _⟩, _⟩, hcc⟩ := hf_v'
      rw [decide_eq_true_eq] at hhdr
      rw [decide_eq_true_eq] at hchecks
      have hal_pos : 0 < cur.al := lt_of_lt_of_le hhdr.2.2.2.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.2.2.2.1
      have hsV : sqrtValidAtPos finalStep.cell finalStep.sqrtCert = true := by
        have : { finalStep.cell with theta := min finalStep.lastFrame.theta (1 / 3) } = finalStep.cell := by
          dsimp [PanelStep15To19.cell]; rw [min_eq_left hchecks.1]
        rwa [this] at hsV_min
      obtain ⟨_, hW_nxt, hsupp_nxt, hm_nxt, ⟨g, hgL, hgR, hEncL, hal_m, hbl_m⟩, hcorner_env⟩ :=
        panelStep15To19_validWithHCap_sound htbl hscale hf_v hP hNn hnLo hnHi hA hatt hc_ce hc_ray hq_ge
          hc_lo_K hK_exc hc_cap hhc_cap hp
          (hcar_supp.mono fun _ hx => ⟨by linarith only [hx.1, show (cur.rNeg : ℝ) ≤ finalStep.rNeg by exact_mod_cast hrN_le],
            hx.2.trans (by exact_mod_cast hrP_le)⟩)
          (hcar_D.trans (by exact_mod_cast hD_le))
          (hcar_raw.trans (by exact_mod_cast hraw_le))
          ((by exact_mod_cast hrl_le : (finalStep.rlBox : ℝ) ≤ cur.rlBox).trans hcar_rho.1)
          (hcar_rho.2.trans (by exact_mod_cast hru_le))
          ((by exact_mod_cast hbl_le : (finalStep.blBox : ℝ) ≤ cur.blBox).trans hcar_beta.1)
          (hcar_beta.2.trans (by exact_mod_cast hbu_le))
          ((by exact_mod_cast hgl_le : (finalStep.glBox : ℝ) ≤ cur.glBox).trans hcar_gam.1)
          (hcar_gam.2.trans (by exact_mod_cast hgu_le))
          (hcar_Mc.trans (by exact_mod_cast hMc_le))
          (hcar_eta.trans (by exact_mod_cast hetac_le))
          (hcar_gap (Or.inl hal_pos))
      have hout_prop := panelStep15To19_checkOutcome_sound hP hNn henvV hhdr.2.2.2.2.2.1
        hhdr.2.2.2.2.2.2.1 hhdr.2.2.2.2.2.2.2.1
        (finiteGeomFrame_last_valid finalStep.f0 finalStep.fRest hacc) hsV hcc hp
        hcar_D (hcar_D.trans (by exact_mod_cast hD_le))
        hcar_rho.1 hcar_rho.2 hcar_h hW_nxt hsupp_nxt hm_nxt hgL hgR hEncL hal_m hbl_m hcorner_env hout_chk
      exact ⟨cur, hfold, hout_prop⟩

private theorem panelEntriesCoverAux15To19_sound {curPu pEnd : ℚ} {p : ℝ} :
    ∀ (rest : List PanelEntry15To19),
      panelEntriesCoverAux15To19 curPu pEnd rest = true →
      p ≤ (pEnd : ℝ) →
      p ≤ (curPu : ℝ) ∨ ∃ en ∈ rest, p ∈ Icc (en.pl : ℝ) (en.pu : ℝ)
  | [], hcov, hle => by
      simp only [panelEntriesCoverAux15To19, decide_eq_true_eq] at hcov
      exact Or.inl (hle.trans (by exact_mod_cast hcov))
  | en :: rest, hcov, hle => by
      simp only [panelEntriesCoverAux15To19, Bool.and_eq_true, decide_eq_true_eq] at hcov
      rcases le_or_gt p (curPu : ℝ) with hp_le | hp_gt
      · exact Or.inl hp_le
      · rcases panelEntriesCoverAux15To19_sound rest hcov.2 hle with hp_pu | ⟨en', hen', hp_en'⟩
        · exact Or.inr ⟨en, List.Mem.head _, ⟨by rw [hcov.1]; exact hp_gt.le, hp_pu⟩⟩
        · exact Or.inr ⟨en', List.Mem.tail _ hen', hp_en'⟩

/-- **End-to-end sharp-band exclusion theorem for `15 ≤ n ≤ 19`.** -/
theorem checkSharpPanelCoverDischarged15To19_sound
    {m_tbl nLo nHi H0_tbl : Nat} {tbl : List (Nat × SInt × SInt)} {cRay S e q : URat}
    {hcCapOpt : Option URat} {ch : FiniteInitChainSpec}
    {extraExports : List (Nat × PanelExtraExport15To19)}
    {n : ℕ} {pStart pEnd : ℚ} {entries : List PanelEntry15To19}
    {verifiedSpecs : List FiniteCountSpec}
    (hch : checkInitChain15To19 ch hcCapOpt = true)
    (hex : checkInitExtraExports15To19 ch hcCapOpt extraExports = true)
    (hdis : checkSharpPanelCoverDischarged15To19 tbl cRay S e q hcCapOpt ch extraExports
      n pStart pEnd entries verifiedSpecs = true)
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
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal)
    (hp_band : (P (Ioi 0) : ℝ) ∈ Icc (pStart : ℝ) (pEnd : ℝ))
    (hjobs : ∀ sp ∈ verifiedSpecs, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant) :
    False := by
  have hN5 : 5 ≤ ch.N := by
    have hch' := hch
    unfold checkInitChain15To19 initChainHeaderOk15To19 at hch'
    rw [Bool.and_eq_true] at hch'
    have hhdr := hch'.1
    simp only [Bool.and_eq_true] at hhdr
    exact Nat.le_of_ble_eq_true hhdr.1.1.1.1.1.1.1.1.2
  obtain ⟨_, _, _, _, _, hpanels⟩ := checkInitChain15To19_sound hch hP hNn hatt hc_ce
    hc_lo_K hK_exc hc_cap hhc_cap hρ_root hsupp
  have hextra := checkInitExtraExports15To19_sound hch hex hP hNn hatt hc_ce
    hc_lo_K hK_exc hc_cap hhc_cap hρ_root hsupp
  unfold checkSharpPanelCoverDischarged15To19 checkPanelCover15To19 at hdis
  cases entries with
  | nil => cases hdis
  | cons first rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdis
    obtain ⟨⟨⟨⟨hf_pl, _⟩, haux⟩, hall_en⟩, hall_dis⟩ := hdis
    have hex_en : ∃ en ∈ first :: rest, (P (Ioi 0) : ℝ) ∈ Icc (en.pl : ℝ) (en.pu : ℝ) := by
      rcases panelEntriesCoverAux15To19_sound rest haux hp_band.2 with hp_f | ⟨en', hen', hp_en'⟩
      · exact ⟨first, List.Mem.head _, ⟨(by exact_mod_cast hf_pl : (first.pl : ℝ) ≤ pStart).trans hp_band.1, hp_f⟩⟩
      · exact ⟨en', List.Mem.tail _ hen', hp_en'⟩
    obtain ⟨en, hen_mem, hp_en⟩ := hex_en
    have hen_chk := List.all_eq_true.mp hall_en en hen_mem
    have hen_dis := List.all_eq_true.mp hall_dis en hen_mem
    unfold checkPanelEntry15To19 at hen_chk
    rw [Bool.and_eq_true, decide_eq_true_eq] at hen_chk
    obtain ⟨⟨hj_lt, hpl_ge, _, hpu_le⟩, hlk_body⟩ := hen_chk
    have hp_j : (P : Measure ℝ).real (Ioi 0) ∈
        Icc ((en.boxPanelIdx : ℝ) / 100) (((en.boxPanelIdx + 1 : ℕ) : ℝ) / 100) := by
      rw [← probMeasure_coe_eq_measureReal]
      have h1 : ((en.boxPanelIdx : ℝ) / 100) ≤ (en.pl : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hpl_ge; push_cast at hc; exact hc
      have h2 : (en.pu : ℝ) ≤ (((en.boxPanelIdx + 1 : ℕ) : ℝ) / 100) := by
        have hc := (Rat.cast_le (K := ℝ)).2 hpu_le; push_cast at hc ⊢; exact hc
      exact ⟨h1.trans hp_en.1, hp_en.2.trans h2⟩
    obtain ⟨exp, hlk_exp, _, hexp_raw, hexp_D, hexp_rho, hexp_Mc, hexp_etac, hexp_gap⟩ :=
      hpanels en.boxPanelIdx hj_lt hp_j
    obtain ⟨ex, hlk_ex, _, hex_rho, hex_beta, hex_gam, hex_h⟩ := hextra en.boxPanelIdx hj_lt hp_j
    rw [hlk_exp, hlk_ex] at hlk_body
    dsimp only at hlk_body
    simp only [Bool.and_eq_true] at hlk_body
    obtain ⟨⟨_, _⟩, hcert_chk⟩ := hlk_body
    have hc_lo_K' : esseenConstant + (uratToRat ch.K : ℝ) / (ch.N : ℝ) ≤ optimalConstant n := by
      rwa [uratToRat_cast]
    have hK_exc' : (uratToRat ch.K : ℝ) ≤ (n : ℝ) * (optimalConstant n - esseenConstant) := by
      rwa [uratToRat_cast]
    have hc_cap' : optimalConstant n ≤ (uratToRat ch.cap : ℝ) := by
      rwa [uratToRat_cast]
    have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(uratToRat ch.rNeg : ℝ)) (uratToRat ch.rPos : ℝ) := by
      rwa [uratToRat_cast, uratToRat_cast]
    unfold checkSharpPanelEntryDischarged15To19 at hen_dis
    rw [hlk_exp, hlk_ex] at hen_dis
    dsimp only at hen_dis
    cases hce : en.cert with
    | quickExclude qe =>
      rw [hce] at hcert_chk
      exact checkPanelCert15To19_sound hP htbl hscale hNn hnLo hnHi (by omega) hA hatt
        hc_ce hc_ray hq_ge hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp'
        hexp_raw hexp_D hexp_rho hex_rho hex_beta hex_gam hex_h hexp_Mc hexp_etac hexp_gap hcert_chk
    | chainQuickExclude steps qe =>
      rw [hce] at hcert_chk
      exact checkPanelCert15To19_sound hP htbl hscale hNn hnLo hnHi (by omega) hA hatt
        hc_ce hc_ray hq_ge hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp'
        hexp_raw hexp_D hexp_rho hex_rho hex_beta hex_gam hex_h hexp_Mc hexp_etac hexp_gap hcert_chk
    | chain steps finalStep outcome =>
      rw [hce] at hcert_chk hen_dis
      dsimp only at hen_dis
      obtain ⟨cur, hfold, hout_prop⟩ := checkPanelCert15To19_sound hP htbl hscale hNn hnLo hnHi
        (by omega) hA hatt hc_ce hc_ray hq_ge hc_lo_K' hK_exc' hc_cap' hhc_cap hp_en hsupp'
        hexp_raw hexp_D hexp_rho hex_rho hex_beta hex_gam hex_h hexp_Mc hexp_etac hexp_gap hcert_chk
      rw [hfold] at hen_dis; dsimp only at hen_dis
      cases outcome with
      | exclude => exact hout_prop
      | toCount Hminus Hplus gBl quads =>
        dsimp only at hen_dis
        have hρ_root_q : thirdAbsoluteMoment P ∈
            Icc (uratToRat ch.root.rl : ℝ) (uratToRat ch.root.ru : ℝ) := by
          rwa [uratToRat_cast, uratToRat_cast]
        have hρ_q : thirdAbsoluteMoment P ∈
            Icc ((max (uratToRat ch.root.rl) (max cur.rlBox finalStep.moment.rmin) : ℚ) : ℝ)
              ((min (uratToRat ch.root.ru) (min cur.ruBox finalStep.moment.Rho) : ℚ) : ℝ) := by
          rw [Rat.cast_max, Rat.cast_max, Rat.cast_min, Rat.cast_min]
          exact ⟨max_le hρ_root_q.1 hout_prop.rho.1, le_min hρ_root_q.2 hout_prop.rho.2⟩
        obtain ⟨sp, hsp_filt, hp_sp, hρ_sp⟩ :=
          specsCoverRectAux_sound 6 hen_dis hp_en hρ_q
        rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hsp_filt
        obtain ⟨hsp_mem, ⟨hsp_n, _⟩, hsp_match⟩ := hsp_filt
        have hhyp := checkCountPanelMatchesSpec15To19_sound hout_prop hsp_n hsp_match hp_sp hρ_sp
        have hlt := hjobs sp hsp_mem hhyp
        rw [hsp_n, hatt] at hlt
        linarith only [hc_ce, hlt]

/-- Negative-control theorem: `checkPanelCover15To19` rejects an empty panel list. -/
theorem checkPanelCover15To19_rejects_corrupted :
    checkPanelCover15To19 [] ⟨819, 2000⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨0, 1⟩ none
      { N := 19, K := ⟨0, 1⟩, rNeg := ⟨5, 2⟩, rPos := ⟨5, 2⟩, cap := ⟨417, 1000⟩,
        root := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 1, 1⟩, bu := ⟨false, 1, 1⟩,
                  gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨227272, 500000⟩, mu := ⟨1, 2⟩ },
        stages := [],
        finalStage := { rawIn := none, dIn := none, rawTarget := ⟨1, 1⟩, dTarget := ⟨1, 1⟩, tree := .leafEmpty },
        panelExports := [] }
      [] (37 / 100) (63 / 100) [] = false := by decide

/-- Negative-control theorem: `checkPanelCover15To19` rejects a non-contiguous panel cover
with an uncovered probability gap (`[37/100, 45/100]` followed by `[46/100, 63/100]`). -/
theorem checkPanelCover15To19_rejects_gap :
    let dummyQe : QuickExclude15To19 := {
      N := 19, K := 0, cap := 417 / 1000, pl := 37 / 100, pu := 45 / 100,
      rNeg := 5 / 2, rPos := 5 / 2, D := 0, raw := 1,
      rlBox := 1, ruBox := 11 / 10, blBox := -1, buBox := 1, glBox := -11 / 10, guBox := 11 / 10, McBox := 4,
      env := { pl := 37 / 100, pu := 45 / 100, vHi := 1 / 4, rootHi := 1 / 2, reserve := 1, D := 0 },
      rNeg40Opt := none, rPos40Opt := none, fOpt := none
    }
    checkPanelCover15To19 [] ⟨819, 2000⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨0, 1⟩ none
      { N := 19, K := ⟨0, 1⟩, rNeg := ⟨5, 2⟩, rPos := ⟨5, 2⟩, cap := ⟨417, 1000⟩,
        root := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 1, 1⟩, bu := ⟨false, 1, 1⟩,
                  gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨227272, 500000⟩, mu := ⟨1, 2⟩ },
        stages := [],
        finalStage := { rawIn := none, dIn := none, rawTarget := ⟨1, 1⟩, dTarget := ⟨1, 1⟩, tree := .leafEmpty },
        panelExports := [] }
      [] (37 / 100) (63 / 100)
      [{ pl := 37 / 100, pu := 45 / 100, boxPanelIdx := 37, cert := .quickExclude dummyQe },
       { pl := 46 / 100, pu := 63 / 100, boxPanelIdx := 46, cert := .quickExclude dummyQe }] = false := by
  decide +kernel

/-- Negative-control theorem: `checkMomentRootBox15To19` rejects an over-contracted symmetric `β`
interval (`[-1/5, 1/5]` on `ρ ∈ [1, 11/10]`, where `(11/10)^2 * (1 - 1/25) = 2904/2500 > (26/25)^2 = 2704/2500`). -/
theorem checkMomentRootBox15To19_rejects_too_narrow_beta :
    checkMomentRootBox15To19 {
      rl := ⟨1, 1⟩, ru := ⟨11, 10⟩,
      bl := ⟨true, 1, 5⟩, bu := ⟨false, 1, 5⟩,
      gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩,
      ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩
    } = false := by decide

end FiniteAcq
end BerryEsseen
