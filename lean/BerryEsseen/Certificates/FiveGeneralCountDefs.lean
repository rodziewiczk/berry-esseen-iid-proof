module

public import BerryEsseen.Certificates.FiveCount002Defs

/-!
# General Five-Summand Count-Forest Checker Definitions (`0 < pL ≤ pU ≤ 99 / 100`, Arbitrary `[ρLo, ρHi]`)

Generalizes `BerryEsseen.Certificates.FiveCount002Defs` and `FiveB0PanelDefs` from `pU ≤ 2 / 5` on
`B0` to arbitrary probability slabs `0 < pL ≤ pU ≤ 99 / 100` and arbitrary third-moment bands
`[ρLo, ρHi]` (covering all of `B0`, `BN`, `B2`, and `B3` at `n = 5`):

1. **`Box5.validGen` and `splitBox5GenChecked`:** replaces `pU ≤ 2 / 5` with `pU ≤ 99 / 100`
   while retaining the exact `Box5` coordinate representation.
2. **Non-monotone Bernoulli variance enclosure (`vlI`, `vhI`):** encloses `p (1 - p)` across
   `p ≤ 1 / 2`, `p ≥ 1 / 2`, and `1 / 2`-straddling boxes (`vhI = 1 / 4` when `pL ≤ 1 / 2 ≤ pU`).
3. **Unclamped binary-defect polynomial (`buildGeneralLeafPlanesDI`):** uses the raw degree-4
   Bernstein minimum `binLo := binLoRaw` without `SInt.maxZero` (avoiding the `p ≤ 2 / 5`
   sign condition near `p_* = (4 - √10) / 2 ≈ 0.41886`) and parameterizes the upper third-moment
   cap by `spec.rhoHi`.
4. **Resource-priced inward budget (`dAffS`, `dBudS`, `dGapS`) and explicit leaf-exclusion modes
   (`emptyPhaseResource`, `emptySupportVar`, `emptySharpBox`, `emptyVarId`, `emptyRhoUpper`).**
-/

@[expose] public section

namespace BerryEsseen

/-- General leaf-certification modes for `n = 5` across `(0, 99 / 100]`. -/
inductive GenLeafMode where
  | emptyMean : GenLeafMode
  | emptyPhase : GenLeafMode
  | emptyPhaseResource : GenLeafMode
  | emptySupportVar : GenLeafMode
  | emptySharpBox : GenLeafMode
  | emptyRho : GenLeafMode
  | emptyRhoUpper : GenLeafMode
  | emptyVarId : GenLeafMode
  | fast : GenLeafMode
  | coupled : Nat → DualWeights5 → GenLeafMode
  | normalized : Nat → NormPieceCert → NormPieceCert → GenLeafMode
deriving Repr, DecidableEq

/-- General leaf witness pairing optional sharp cuts with a `GenLeafMode`. -/
structure GenLeafCert where
  sharpCuts : List (Bool × SInt)
  mode : GenLeafMode
deriving Repr, DecidableEq

/-- Binary spatial-subdivision tree with `GenLeafCert` leaves. -/
inductive GenCountTree where
  | leaf : Box5 → GenLeafCert → GenCountTree
  | split : Nat → SRat → GenCountTree → GenCountTree → GenCountTree
deriving Repr, DecidableEq

/-- General validity guard on `Box5` allowing `0 < pL ≤ pU ≤ 99 / 100`. -/
def Box5.validGen (b : Box5) : Bool :=
  b.pL.pos && b.pU.valid &&
  URat.leVal b.pL b.pU && URat.leVal b.pU ⟨99, 100⟩ &&
  b.lamL.valid && b.lamU.valid && URat.leVal b.lamL b.lamU &&
  b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩ &&
  b.uL.valid && b.uU.valid &&
  SRat.leVal ⟨true, 1, 2⟩ b.uL && SRat.leVal b.uL b.uU && SRat.leVal b.uU ⟨false, 1, 2⟩ &&
  b.a0L.valid && b.a0U.valid && URat.leVal b.a0L b.a0U

/-- Checked 5D box split under `Box5.validGen`. -/
def splitBox5GenChecked (b : Box5) (axis : Nat) (cut : SRat) : Option (Box5 × Box5) :=
  if !(b.validGen && cut.valid) then none
  else
    match axis with
    | 0 =>
      if cut.neg then none
      else
        let cu : URat := ⟨cut.num, cut.den⟩
        if URat.leVal b.pL cu && URat.leVal cu b.pU then
          some ({ b with pU := cu }, { b with pL := cu })
        else none
    | 1 =>
      if cut.neg then none
      else
        let cu : URat := ⟨cut.num, cut.den⟩
        if URat.leVal b.lamL cu && URat.leVal cu b.lamU then
          some ({ b with lamU := cu }, { b with lamL := cu })
        else none
    | 2 =>
      if cut.neg then none
      else
        let cu : URat := ⟨cut.num, cut.den⟩
        if URat.leVal b.alL cu && URat.leVal cu b.alU then
          some ({ b with alU := cu }, { b with alL := cu })
        else none
    | 3 =>
      if SRat.leVal b.uL cut && SRat.leVal cut b.uU then
        some ({ b with uU := cut }, { b with uL := cut })
      else none
    | 4 =>
      if cut.neg then none
      else
        let cu : URat := ⟨cut.num, cut.den⟩
        if URat.leVal b.a0L cu && URat.leVal cu b.a0U then
          some ({ b with a0U := cu }, { b with a0L := cu })
        else none
    | _ => none

/-- Parameterized specification for general five-summand count-forest verification. -/
structure General5CountSpec where
  scoreCap : URat
  rootBox : Box5
  rhoLo : URat
  rhoHi : URat
  rNeg : URat
  rPos : URat
  mLo : URat
  mHi : URat
  gammaHi : SRat
  gapA : URat
  gapB : URat
  hMax : URat
  dCap : URat
  lamTight : URat
  bCharge : URat
  gCharge : URat
  hCharge : URat
deriving Repr, DecidableEq

/-- Positivity and validity guards on `General5CountSpec`. -/
def General5CountSpec.valid (spec : General5CountSpec) : Bool :=
  spec.scoreCap.pos &&
  spec.rootBox.validGen &&
  spec.rootBox.lamU.pos &&
  spec.rootBox.a0U.pos &&
  spec.rhoLo.pos &&
  URat.leVal ⟨1, 1⟩ spec.rhoLo &&
  spec.rhoHi.pos &&
  URat.leVal spec.rhoLo spec.rhoHi &&
  spec.rNeg.pos &&
  spec.rPos.pos &&
  spec.mLo.pos &&
  spec.mHi.pos &&
  spec.gammaHi.valid &&
  spec.gapA.pos &&
  spec.gapB.pos &&
  spec.hMax.valid &&
  spec.dCap.valid &&
  spec.lamTight.valid &&
  spec.bCharge.valid &&
  spec.gCharge.pos &&
  spec.hCharge.valid

/-- Builds the `(m_0, m_1)` half-planes without clamping `binLoRaw` to `0`, and using `rhoHi`. -/
def buildGeneralLeafPlanesDI (rhoHi : URat)
    (plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt : DInterval)
    (a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS : SInt) :
    List (DInterval × DInterval × DInterval) × SInt :=
  let one := DInterval.ofNat 1
  let ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  let a0Pt : DInterval := ⟨a0S, a0S⟩
  let a1Pt : DInterval := ⟨a1S, a1S⟩
  let qC0u :=
    if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
    else DInterval.sub one ⟨plI.lo, plI.lo⟩
  let pC1u : DInterval :=
    if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
  let rawHi := DInterval.add
    (DInterval.add
      (DInterval.add
        (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
        (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
      (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
    (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
  let rawHiPos := SInt.maxZero rawHi.hi
  let rhohS := SInt.min
    (DInterval.ofURat rhoHi).hi
    (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi
  let pmI := DInterval.divNat (DInterval.add plI puI) 2
  let wI := DInterval.divNat (DInterval.sub puI plI) 2
  let tlS := (DInterval.sub
    (DInterval.sub
      (DInterval.mul rhoLoPt h3LoPt)
      (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi))))
    (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).lo
  let thS := (DInterval.sub
    (DInterval.sub
      (DInterval.mul ⟨rhohS, rhohS⟩ h3HiPt)
      (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo))))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))).hi
  let maxSumMag := SInt.max (SInt.absVal (SInt.add xlS ylS)) (SInt.absVal (SInt.add xhS yhS))
  let errRhoS := (DInterval.mul wI ⟨maxSumMag, maxSumMag⟩).hi
  let stripLoS := SInt.sub tlS errRhoS
  let stripHiS := SInt.add thS errRhoS
  let cxRho := DInterval.neg (DInterval.sub one pmI)
  let cyRho := pmI
  let basePlanes : List (DInterval × DInterval × DInterval) :=
    [ (cxRho, cyRho, ⟨stripHiS, stripHiS⟩)
    , (DInterval.neg cxRho, DInterval.neg cyRho, ⟨SInt.negate stripLoS, SInt.negate stripLoS⟩) ]
  let l0D := SInt.max a0lS (DInterval.divPos ⟨s0.lo, s0.lo⟩ o0).lo
  let l1D := (DInterval.divPos ⟨s1.lo, s1.lo⟩ o1).lo
  let plLo : DInterval := ⟨plI.lo, plI.lo⟩
  let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  let c0D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ssLo (DInterval.ofNat 3)))
    (DInterval.mulNat 6 a0Pt)
  let c1D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ssLo one))
    (DInterval.mulNat 6 a1Pt)
  let planes : List (DInterval × DInterval × DInterval) :=
    match inwardMinDI l0D a0S l1D a1S dS with
    | some inwMin =>
      if SInt.ble SInt.zero inwMin && SInt.ble SInt.zero c0D.lo && SInt.ble SInt.zero c1D.lo then
        let coBin : Coeffs5DI :=
          ⟨DInterval.zero,
           DInterval.sub ssLo one,
           DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
           DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
           DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
        let (binLo, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
        let baseDef := DInterval.add
          (DInterval.add
            (DInterval.add ⟨binLo, binLo⟩ (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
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
          (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ h3HiPt) ⟨baseDef.lo, baseDef.lo⟩)
          ⟨errD.hi, errD.hi⟩
        basePlanes ++ [(axD, byD, ⟨upperD.hi, upperD.hi⟩)]
      else basePlanes
    | none => basePlanes
  let baseNorm := DInterval.add
    (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))
  let offsetLoS := SInt.sub baseNorm.lo errRhoS
  (planes, offsetLoS)

/-- Stage 4 mode dispatch for `GenLeafMode` (`.emptyRhoUpper`, `.fast`, `.coupled`, `.normalized`). -/
def checkGeneral5LeafStage4ModeDI (spec : General5CountSpec) (k : Nat) (mode : GenLeafMode)
    (plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
     bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  if !rhoLoPt.posGuard then false
  else
    let multHiS := (DInterval.divPos ⟨sqrt5DI.hi, sqrt5DI.hi⟩ rhoLoPt).hi
    let capDI := DInterval.ofURat spec.scoreCap
    let a0Pt : DInterval := ⟨a0S, a0S⟩
    let a1Pt : DInterval := ⟨a1S, a1S⟩
    let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
    let massLo : DInterval := ⟨bkLo, bkLo⟩
    match mode with
    | .emptyRhoUpper =>
      match cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
            DInterval.sqrtChecked (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
      | some c0uS, some c1uS, some h3LoD =>
        let h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
        if !h3LoPt.posGuard then false
        else
          let qC0u :=
            if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
            else DInterval.sub one ⟨plI.lo, plI.lo⟩
          let pC1u : DInterval :=
            if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
          let rawHi := DInterval.add
            (DInterval.add
              (DInterval.add
                (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
              (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
            (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
          let rawHiPos := SInt.maxZero rawHi.hi
          SInt.blt rawHi.hi SInt.zero ||
          SInt.blt (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi (DInterval.ofURat spec.rhoLo).lo
      | _, _, _ => false
    | .fast =>
      let ownLossLo :=
        (DInterval.mul massLo ⟨SInt.sub one.lo cheapS, SInt.sub one.lo cheapS⟩).lo
      let d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
      let d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
      let diffFast := SInt.maxZero (SInt.min d1 d2)
      let fastScore := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨diffFast, diffFast⟩).hi
      SInt.ble fastScore capDI.lo
    | .coupled aa20 dw =>
      if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
      else
        let aa := DInterval.ofURat ⟨aa20, 20⟩
        let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        if !denomQ.posGuard then false
        else
          match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S,
                cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                DInterval.sqrtChecked (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
          | some xlS, some xhS, some ylS, some yhS, some c0uS, some c1uS, some h3LoD =>
            let h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
            if !(SInt.ble xlS xhS && SInt.ble ylS yhS && h3LoPt.posGuard) then false
            else
              let m0Box : DInterval := ⟨xlS, xhS⟩
              let m1Box : DInterval := ⟨ylS, yhS⟩
              let (planes, _) := buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
                h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
              let baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
              let maxCoupled := evalCoupledBernstein5Hi k m0Box m1Box
                planes baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ dw
              let maxPos := SInt.maxZero maxCoupled
              let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
              SInt.ble scS capDI.lo
          | _, _, _, _, _, _, _ => false
    | .normalized aa20 p1 p2 =>
      if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
      else
        let aa := DInterval.ofURat ⟨aa20, 20⟩
        let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        if !denomQ.posGuard then false
        else
          match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S,
                cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                DInterval.sqrtChecked (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
          | some xlS, some xhS, some ylS, some yhS, some c0uS, some c1uS, some h3LoD =>
            let h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
            if !(SInt.ble xlS xhS && SInt.ble ylS yhS && h3LoPt.posGuard) then false
            else
              let m0Box : DInterval := ⟨xlS, xhS⟩
              let m1Box : DInterval := ⟨ylS, yhS⟩
              let (planes, offsetLoS) := buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
                h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
              let baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
              let pmI := DInterval.divNat (DInterval.add plI puI) 2
              let cxRho := DInterval.neg (DInterval.sub one pmI)
              let cyRho := pmI
              let swI := DInterval.sub (DInterval.mul h3HiPt rhoLoPt) ⟨offsetLoS, offsetLoS⟩
              let planesP1 := planes ++ [(cxRho, cyRho, ⟨swI.hi, swI.hi⟩)]
              let planesP2 := planes ++ [(DInterval.neg cxRho, DInterval.neg cyRho,
                ⟨SInt.negate swI.lo, SInt.negate swI.lo⟩)]
              let invH3 := DInterval.invPos h3HiPt
              let cDen := DInterval.mul ⟨capDI.lo, capDI.lo⟩ ⟨invH3.lo, invH3.lo⟩
              let sq5Hi : DInterval := ⟨sqrt5DI.hi, sqrt5DI.hi⟩
              let ok1 := match p1 with
                | .empty ws => checkDualEmptyDI m0Box m1Box planesP1 ws
                | .active dw =>
                  checkNormPiece5 k false m0Box m1Box planesP1
                    baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                    sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
              let ok2 := match p2 with
                | .empty ws => checkDualEmptyDI m0Box m1Box planesP2 ws
                | .active dw =>
                  checkNormPiece5 k true m0Box m1Box planesP2
                    baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                    sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
              ok1 && ok2
          | _, _, _, _, _, _, _ => false
    | _ => false

/-- Stage 4 wrapper handling `.emptyVarId` and precomputing Binomial/Gaussian/incoming terms. -/
def checkGeneral5LeafStage4DI (spec : General5CountSpec) (k : Nat) (b : Box5) (mode : GenLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let nVl := DInterval.mulNat 5 vlLo
  let nVh := DInterval.mulNat 5 vhHi
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if !nV.posGuard then false
  else
    let vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI)) nV))
    let vLo := SInt.maxZero vRaw.lo
    let vHi := vRaw.hi
    let vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
    match mode with
    | .emptyVarId =>
      SInt.blt vHi vSum.lo || SInt.blt vSum.hi vLo
    | _ =>
      if !(SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) then false
      else
        let vInt : DInterval := ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩
        let bkLo := (binom5MassBoundsDI b.pL b.pU k).1
        let cumBkHi := binom5CumHiAux plI (Nat.add k 1)
        let cheapOpt : Option SInt :=
          if SInt.blt uhI.hi SInt.zero then
            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
            if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
          else some one.lo
        let a1Pt : DInterval := ⟨a1S, a1S⟩
        let numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
        let denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
        match cheapOpt,
              incomingPerCount5DI k b.pL b.pU plI puI pI loI hiI lamI alI ahI alphaI
                ulI uhI s0 s1 o0 a1Pt nVl nVh,
              normalLowerDI numNorm denNorm,
              centeredBinomGauss5DI k b.pL b.pU plI puI pI loI hiI ulI nVl nVh with
        | some cheapS, some (incS, incLeftS, incLipS, gaussLipS), some normLoS, some centHiS =>
          checkGeneral5LeafStage4ModeDI spec k mode
            plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
            a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
            bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
        | _, _, _, _ => false

/-- Stage 2/3 sharp support/variance cuts and third-moment lower bound (`rhoLoS`). -/
def checkGeneral5LeafStage3DI (spec : General5CountSpec) (k : Nat) (b : Box5) (cert : GenLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let o0S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi
  let o1S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHi, srHi⟩)
    (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  let o0 : DInterval := ⟨o0S, o0S⟩
  let o1 : DInterval := ⟨o1S, o1S⟩
  let ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  let ssSub1 := DInterval.sub ssLo one
  let oneSubP := DInterval.sub one pI
  let muI := DInterval.ofURat spec.mHi
  let mu3 := DInterval.mulNat 3 muI
  let rlI := DInterval.ofURat spec.rhoLo
  let lamUI := DInterval.ofURat spec.rootBox.lamU
  let a0UI := DInterval.ofURat spec.rootBox.a0U
  let gChI := DInterval.ofURat spec.gCharge
  if !(o0.posGuard && o1.posGuard && ssSub1.posGuard &&
       pI.posGuard && oneSubP.posGuard && mu3.posGuard &&
       lamUI.posGuard && gChI.posGuard) then false
  else
    let ghI := DInterval.ofSRat spec.gammaHi
    let priceLo := SInt.sub
      (SInt.max (DInterval.mul ssSub1 rlI).lo (DInterval.sub (DInterval.mul ssLo rlI) ghI).lo)
      dCapS
    let sq1 := (DInterval.sub (DInterval.mulNat 2 rlI)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo
    let sq2 :=
      if SInt.blt SInt.zero priceLo then
        (DInterval.divPos (DInterval.mulNat 2 ⟨priceLo, priceLo⟩) mu3).lo
      else SInt.zero
    let sqLo := SInt.max SInt.zero (SInt.max sq1 sq2)
    match DInterval.sqrtChecked ⟨sqLo, sqLo⟩ with
    | none => false
    | some gapD =>
      let gapABLo := (DInterval.add (DInterval.ofURat spec.gapA) (DInterval.ofURat spec.gapB)).lo
      let gapLo := SInt.max gapABLo gapD.lo
      let loPt : DInterval := ⟨loI.lo, loI.lo⟩
      let budgetHi := (DInterval.sub
        (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
        (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi
      match cert.mode with
      | .emptyPhaseResource => SInt.blt budgetHi SInt.zero
      | _ =>
        if !SInt.ble SInt.zero budgetHi then false
        else
          let dAffS := (DInterval.mul a0UI
            (DInterval.sub one (DInterval.divPos loPt lamUI))).hi
          let dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
          let dGapS := (DInterval.sub one (DInterval.mul ⟨gapLo, gapLo⟩ ⟨srLo, srLo⟩)).hi
          let dS := SInt.min dAffS (SInt.min dBudS dGapS)
          if SInt.blt dS SInt.zero then
            match cert.mode with
            | .emptySupportVar => true
            | _ => false
          else
            let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
            let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
            let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
              (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLo, srLo⟩)).hi
            let sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
              (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLo, srLo⟩)).hi
            let a0lS := SInt.max (DInterval.ofURat b.a0L).lo
              (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
            let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
            let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
            let a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
            if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then
              match cert.mode with
              | .emptySupportVar => true
              | _ => false
            else
              let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
              let s1Hi1 := SInt.min s1Init.hi
                (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
              if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then
                match cert.mode with
                | .emptySupportVar => true
                | _ => false
              else if !(SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) then false
              else
                let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
                let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
                match applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                        a0lS l1S dS dCapS a0hS a1InitS cert.sharpCuts with
                | none => false
                | some (a0S, a1S) =>
                  match cert.mode with
                  | .emptySharpBox =>
                    match boxSharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                            a0lS a0S l1S a1S dS with
                    | some vBsl => SInt.blt dCapS vBsl
                    | none => false
                  | _ =>
                    let a0Pt : DInterval := ⟨a0S, a0S⟩
                    let a1Pt : DInterval := ⟨a1S, a1S⟩
                    let s0Hi2 := SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi
                    let s1Hi2 := SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi
                    if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2) then
                      match cert.mode with
                      | .emptySupportVar => true
                      | _ => false
                    else
                      let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
                      let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
                      let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                      let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                      match boundedCubicLoDI s0 a0S, boundedCubicLoDI s1 a1S,
                            DInterval.sqrtChecked
                              (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3) with
                      | some c0S, some c1S, some h3HiD =>
                        let h3Hi := h3HiD.hi
                        let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
                        if !(h3HiPt.posGuard && vlLo.posGuard) then false
                        else
                          let qC0 :=
                            if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
                            else DInterval.sub one ⟨puI.hi, puI.hi⟩
                          let pC1 : DInterval :=
                            if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩ else ⟨plI.lo, plI.lo⟩
                          let rawRho := DInterval.add
                            (DInterval.add
                              (DInterval.add
                                (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                                (DInterval.mul (DInterval.mulNat 3 vlLo)
                                  (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
                              (DInterval.mul qC0 ⟨c0S, c0S⟩))
                            (DInterval.mul pC1 ⟨c1S, c1S⟩)
                          let rawRhoPos := SInt.maxZero rawRho.lo
                          let rhoLoS := SInt.max rlI.lo
                            (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo
                          match cert.mode with
                          | .emptyRho => SInt.blt (DInterval.ofURat spec.rhoHi).hi rhoLoS
                          | _ =>
                            checkGeneral5LeafStage4DI spec k b cert.mode
                              plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI
                              sI s0 s1 o0 o1 a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
                      | _, _, _ => false

/-- Verifies a single leaf `b` of count `k ≤ 5` against `spec : General5CountSpec`. -/
def checkGeneral5LeafDI (spec : General5CountSpec) (k : Nat) (b : Box5) (cert : GenLeafCert) : Bool :=
  if !(spec.valid && Nat.ble k 5 && b.validGen &&
       URat.leVal b.lamU spec.rootBox.lamU && URat.leVal b.a0U spec.rootBox.a0U) then false
  else if URat.ltVal spec.lamTight b.lamL then true
  else
    let hiU : URat := if URat.leVal b.lamU spec.lamTight then b.lamU else spec.lamTight
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let pI := DInterval.hullURat b.pL b.pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let loI := DInterval.ofURat b.lamL
    let hiI := DInterval.ofURat hiU
    let lamI := DInterval.hullURat b.lamL hiU
    let sI := DInterval.divNat lamI 5
    let alI := DInterval.ofURat b.alL
    let ahI := DInterval.ofURat b.alU
    let alphaI := DInterval.hullURat b.alL b.alU
    let ulI := DInterval.ofSRat b.uL
    let uhI := DInterval.ofSRat b.uU
    match cert.mode with
    | .emptyMean =>
      match DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩),
            DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
      | some denMh, some denMl =>
        if denMh.posGuard && denMl.posGuard then
          let mhS := (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi
          let mlS := (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo
          SInt.blt mhS (DInterval.ofURat spec.mLo).lo ||
          SInt.blt (DInterval.ofURat spec.mHi).hi mlS
        else false
      | _, _ => false
    | _ =>
      match DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩),
            DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
      | some srLoD, some srHiD =>
        let srLo := srLoD.lo
        let srHi := srHiD.hi
        if !SInt.ble ulI.lo uhI.hi then false
        else
          let sr : DInterval := ⟨srLo, srHi⟩
          if !sr.posGuard then false
          else
            let hRaw := DInterval.divPos
              (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                (DInterval.mulNat 5 pI)) sr
            let hMaxHi := (DInterval.ofURat spec.hMax).hi
            let hlS := SInt.max hRaw.lo (SInt.negate hMaxHi)
            let hhS := SInt.min hRaw.hi hMaxHi
            match cert.mode with
            | .emptyPhase => SInt.blt hhS hlS
            | _ =>
              if !SInt.ble hlS hhS then false
              else
                let dCapS := (DInterval.ofURat spec.dCap).hi
                checkGeneral5LeafStage3DI spec k b cert
                  plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI
                  srLo srHi dCapS
      | _, _ => false

/-- Recursively verifies a `GenCountTree` on `curBox` at count `k` against `spec`. -/
def checkGeneral5TreeAux (spec : General5CountSpec) (k : Nat) (curBox : Box5) : GenCountTree → Bool
  | .leaf box cert =>
    Box5.eqVal box curBox &&
    forceCountBool (checkGeneral5LeafDI spec k curBox cert) id
  | .split axis cut left right =>
    match splitBox5GenChecked curBox axis cut with
    | none => false
    | some (lBox, rBox) =>
      forceCountBool (checkGeneral5TreeAux spec k lBox left) fun okL =>
        if okL then checkGeneral5TreeAux spec k rBox right else false

/-- Verifies a complete 6-root `(k = 0..5)` general count forest against `spec`. -/
def checkGeneral5Forest (spec : General5CountSpec) (roots : List (Nat × GenCountTree)) : Bool :=
  spec.valid &&
  match roots with
  | [(k0, t0), (k1, t1), (k2, t2), (k3, t3), (k4, t4), (k5, t5)] =>
    Nat.beq k0 0 && Nat.beq k1 1 && Nat.beq k2 2 &&
    Nat.beq k3 3 && Nat.beq k4 4 && Nat.beq k5 5 &&
    checkGeneral5TreeAux spec 0 spec.rootBox t0 &&
    checkGeneral5TreeAux spec 1 spec.rootBox t1 &&
    checkGeneral5TreeAux spec 2 spec.rootBox t2 &&
    checkGeneral5TreeAux spec 3 spec.rootBox t3 &&
    checkGeneral5TreeAux spec 4 spec.rootBox t4 &&
    checkGeneral5TreeAux spec 5 spec.rootBox t5
  | _ => false

end BerryEsseen
