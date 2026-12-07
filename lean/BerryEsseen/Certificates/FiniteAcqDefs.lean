module

public import BerryEsseen.Certificates.FiniteCountDefs
public import BerryEsseen.Certificates.RationalValue
public import BerryEsseen.Certificates.FiveGeneralInitialDefs
public import BerryEsseen.Probability.Floor47CellEngine

/-! Rational checks for sign-probability panels. A successful panel either rules out an
attaining law or gives bounds for the count comparison. -/

@[expose] public section

namespace BerryEsseen
namespace FiniteAcq

open Floor40CentralCoarse Floor47CellEngine

/-! ## 1. Band Support Tables and Signed Support-Ray Verifiers -/

@[inline] def ptFA (s : SInt) : DInterval := ⟨s, s⟩

/-- Exact `Nat` check of `2 ≤ n`, `supportScale n ≤ S.toReal`, and `supportScaleExcess n ≤ e.toReal`
(`n * S.den^2 ≤ (n - 1) * S.num^2` and `4 * n^3 * e.den^2 ≤ (n - 1) * ((2n + 1) * e.den + 2 * e.num)^2`). -/
def checkScaleBoundsNat (n : Nat) (S e : URat) : Bool :=
  Nat.ble 2 n && S.valid && e.valid &&
    Nat.ble (Nat.mul n (Nat.mul S.den S.den))
      (Nat.mul (Nat.sub n 1) (Nat.mul S.num S.num)) &&
    (let lhs := Nat.mul 4 (Nat.mul (Nat.mul n (Nat.mul n n)) (Nat.mul e.den e.den))
     let base := Nat.add (Nat.mul (Nat.add (Nat.mul 2 n) 1) e.den) (Nat.mul 2 e.num)
     Nat.ble lhs (Nat.mul (Nat.sub n 1) (Nat.mul base base)))

/-- Checks `checkScaleBoundsNat n S e` for every `n` from `cur` through `cur + rem`. -/
def checkScaleBoundsBandAux (cur rem : Nat) (S e : URat) : Bool :=
  checkScaleBoundsNat cur S e &&
    match rem with
    | 0 => true
    | rem' + 1 => checkScaleBoundsBandAux (Nat.add cur 1) rem' S e

/-- Checks `checkScaleBoundsNat n S e` uniformly across `n ∈ [nLo, nHi]`. -/
def checkScaleBoundsBandNat (nLo nHi : Nat) (S e : URat) : Bool :=
  Nat.ble 2 nLo && Nat.ble nLo nHi &&
    checkScaleBoundsBandAux nLo (Nat.sub nHi nLo) S e

/-- Accumulates `(max Upos, max Uneg)` of `evalDirectSupportBoundsMesh m n R40 H0` across
`n = cur, ..., cur + rem`. -/
def evalDirectSupportBoundsBandAux (m cur rem R40 H0 : Nat)
    (accP accN : SInt) : Option (SInt × SInt) :=
  match rem with
  | 0 => some (accP, accN)
  | rem' + 1 =>
    let nNext := Nat.add cur 1
    match evalDirectSupportBoundsMesh m nNext R40 H0 with
    | none => none
    | some (up, un) =>
      evalDirectSupportBoundsBandAux m nNext rem' R40 H0 (SInt.max accP up) (SInt.max accN un)

/-- Computes uniform `(Upos, Uneg)` bounds across all `n ∈ [nLo, nHi]` at radius `R40 / 40`. -/
def evalDirectSupportBoundsBand (m nLo nHi R40 H0 : Nat) : Option (SInt × SInt) :=
  if !(Nat.ble 2 nLo && Nat.ble nLo nHi) then none
  else
    match evalDirectSupportBoundsMesh m nLo R40 H0 with
    | none => none
    | some (up0, un0) =>
      evalDirectSupportBoundsBandAux m nLo (Nat.sub nHi nLo) R40 H0 up0 un0

/-- Verifies a precomputed `(R40, Upos, Uneg)` table against `evalDirectSupportBoundsBand`. -/
def checkSupportBandTable (m nLo nHi H0 : Nat) (tbl : List (Nat × SInt × SInt)) : Bool :=
  Nat.ble 2 nLo && Nat.ble nLo nHi &&
    tbl.all fun (R40, upT, unT) =>
      Nat.ble 40 R40 &&
      match evalDirectSupportBoundsBand m nLo nHi R40 H0 with
      | none => false
      | some (up, un) => SInt.ble up upT && SInt.ble un unT

/-- Looks up `(Upos, Uneg)` at `R40` in a verified support-band table. -/
def lookupSupportBandTable (tbl : List (Nat × SInt × SInt)) (R40 : Nat) : Option (SInt × SInt) :=
  match tbl with
  | [] => none
  | (r, up, un) :: rest =>
    if Nat.beq r R40 then some (up, un) else lookupSupportBandTable rest R40

/-- Core `DInterval` check of the five `directSupportPoly` ray gates plus margin
`U + c * Q(R) + r * S * q < 0` at `R = R40 / 40 ≥ 1` and `1 / 5 - 3 * c < 0`. -/
def checkSignedSupportRayDI (c : URat) (rI : DInterval) (S e q : URat)
    (BI : DInterval) (R40 : Nat) (U : SInt) : Bool :=
  c.pos && S.valid && e.valid && q.valid &&
    Nat.ble 40 R40 &&
    Nat.blt c.den (Nat.mul 15 c.num) &&
    rI.posGuard &&
    (let cI := DInterval.ofURat c
     let SI := DInterval.ofURat S
     let eI := DInterval.ofURat e
     let qI := DInterval.ofURat q
     let RI := DInterval.ofURat ⟨R40, 40⟩
     let R2 := DInterval.sq RI
     let R3 := DInterval.pow RI 3
     let QR := DInterval.add
       (DInterval.add
         (DInterval.add (DInterval.neg R3)
           (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) rI) R2))
         (DInterval.mulNat 3 (DInterval.mul BI RI)))
       (DInterval.mul rI eI)
     let Q1R := DInterval.add
       (DInterval.add (DInterval.neg (DInterval.mulNat 3 R2))
         (DInterval.mulNat 3 (DInterval.mul rI RI)))
       (DInterval.mulNat 3 BI)
     let Q2R := DInterval.add (DInterval.neg (DInterval.mulNat 6 RI)) (DInterval.mulNat 3 rI)
     let LR := DInterval.add
       (DInterval.mul (DInterval.ofURat ⟨2, 5⟩)
         (DInterval.add (DInterval.add (DInterval.divNat R2 2) (DInterval.ofURat ⟨1, 2⟩)) eI))
       (DInterval.mul cI Q1R)
     let L1R := DInterval.add (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) RI) (DInterval.mul cI Q2R)
     let cQR := DInterval.mul cI QR
     let predI := DInterval.mul (DInterval.mul rI SI) qI
     let tot := DInterval.add (DInterval.add (ptFA U) cQR) predI
     SInt.blt QR.hi SInt.zero &&
       SInt.blt Q1R.hi SInt.zero &&
       SInt.blt Q2R.hi SInt.zero &&
       SInt.blt LR.hi SInt.zero &&
       SInt.blt L1R.hi SInt.zero &&
       SInt.blt tot.hi SInt.zero)

/-- Positive-ray check (`y < R40 / 40` on support) using `Upos` from `tbl`. -/
def checkSignedSupportRayPosWithTable (tbl : List (Nat × SInt × SInt))
    (c : URat) (rI : DInterval) (S e q : URat) (BposI : DInterval) (R40 : Nat) : Bool :=
  match lookupSupportBandTable tbl R40 with
  | none => false
  | some (up, _) => checkSignedSupportRayDI c rI S e q BposI R40 up

/-- Negative-ray check (`-(R40 / 40) < y` on support) using `Uneg` from `tbl`. -/
def checkSignedSupportRayNegWithTable (tbl : List (Nat × SInt × SInt))
    (c : URat) (rI : DInterval) (S e q : URat) (BnegI : DInterval) (R40 : Nat) : Bool :=
  match lookupSupportBandTable tbl R40 with
  | none => false
  | some (_, un) => checkSignedSupportRayDI c rI S e q BnegI R40 un

/-! ## 2. General-`N` `DInterval` Fourier Evaluators -/

/-- Accumulates `∑_{j = cur}^{cur + rem - 1} j^{-3}` in `DInterval`. -/
def sumInvCubeLoopDI (cur rem : Nat) (acc : DInterval) : DInterval :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let j3 := Nat.mul cur (Nat.mul cur cur)
    sumInvCubeLoopDI (Nat.add cur 1) rem' (DInterval.add acc (DInterval.invPos (DInterval.ofNat j3)))

/-- `2^60` enclosure of `highSeriesS3 = (∑_{j = 1}^{20} j^{-3}) + 1 / 800`. -/
def evalS3DI : DInterval :=
  DInterval.add (sumInvCubeLoopDI 1 20 DInterval.zero) (DInterval.ofURat ⟨1, 800⟩)

/-- Accumulates `∑_{j = cur}^{cur + rem - 1} (j - w)^{-5}` in `DInterval` (`0 < w ≤ 1/4 < 1 ≤ cur`). -/
def sumInvSubPow5LoopDI (cur rem : Nat) (wI acc : DInterval) : Option DInterval :=
  match rem with
  | 0 => some acc
  | rem' + 1 =>
    let diffI := DInterval.sub (DInterval.ofNat cur) wI
    let p5I := DInterval.pow diffI 5
    if !p5I.posGuard then none
    else sumInvSubPow5LoopDI (Nat.add cur 1) rem' wI (DInterval.add acc (DInterval.invPos p5I))

/-- `2^60` enclosure of `highSeriesS5 w = (∑_{j = 1}^{20} (j - w)^{-5}) + (20 - w)^{-4} / 4`. -/
def evalS5DI (w : URat) : Option DInterval :=
  if !(w.pos && Nat.ble (Nat.mul 4 w.num) w.den) then none
  else
    let wI := DInterval.ofURat w
    match sumInvSubPow5LoopDI 1 20 wI DInterval.zero with
    | none => none
    | some s20 =>
      let p4I := DInterval.pow (DInterval.sub (DInterval.ofNat 20) wI) 4
      if !p4I.posGuard then none
      else some (DInterval.add s20 (DInterval.divNat (DInterval.invPos p4I) 4))

/-- Standard window pool `w ∈ {9/100, 1/8, 4/25, 9/50, 1/5, 11/50, 1/4}`. -/
def windowPoolURats : List URat :=
  [⟨9, 100⟩, ⟨1, 8⟩, ⟨4, 25⟩, ⟨9, 50⟩, ⟨1, 5⟩, ⟨11, 50⟩, ⟨1, 4⟩]

/-- Enclosure of `highTailRationalL x = (x + 2) / (x^2 + 4x + 2)` at `x ≥ xI.lo ≥ 0`
(using antitonicity of `highTailRationalL` on `[0, ∞)`). -/
def ratTailDI (xI : DInterval) : Option DInterval :=
  if !xI.nonnegGuard then none
  else
    let xl := ptFA xI.lo
    let twoI := DInterval.ofNat 2
    let num := DInterval.add xl twoI
    let den := DInterval.add (DInterval.add (DInterval.sq xl) (DInterval.mulNat 4 xl)) twoI
    if !den.posGuard then none
    else some (DInterval.divPos num den)

/-- Evaluates an upper `SInt` bound on `highRefinedSum M α d w M_E N` (when `1/4 ≤ N κ b^2`) or
`highBasicSum M α d w M_E N` (when `requireRefined = false` and `1/4 > N κ b^2`) across all
`M ∈ MI`, `α ∈ aI`, `d ∈ dI`, `M_E ∈ mI` at floor `N ≥ 5`, verifying all floor-`N`
monotonicity guards (`2 N c_*(M) ≥ 1`, `2 N α h(w)^2 w^2 ≥ 1`, `2 N α (23/48)^2 ≥ 1`,
`N ≥ 4` so `2 N (1/8) ≥ 1`, and `1/4 ≤ N κ b^2` whenever `requireRefined = true` or
refined `highTerm1Opt` / `highTerm4Opt` terms are used). -/
def highPriceOneDI (requireRefined : Bool) (N : Nat) (MI aI dI : DInterval) (w : URat)
    (mI : DInterval) : Option SInt :=
  if !(Nat.ble 5 N && aI.posGuard && dI.posGuard && mI.nonnegGuard &&
       SInt.ble (DInterval.ofNat 1).lo MI.lo && SInt.ble MI.lo MI.hi &&
       w.pos && Nat.ble (Nat.mul 4 w.num) w.den) then none
  else
    let oneI := DInterval.ofNat 1
    let pI := DInterval.ofURat ⟨333, 106⟩
    let spI := DInterval.ofURat ⟨4431, 2500⟩
    let b2I := DInterval.ofURat ⟨81, 100⟩
    let b4I := DInterval.ofURat ⟨6561, 10000⟩
    let w2UR : URat := ⟨Nat.mul w.num w.num, Nat.mul w.den w.den⟩
    let w2I := DInterval.ofURat w2UR
    -- h(w) = 333/106 - (22/7)^3 * w^2 / 6 = 333/106 - (10648 / 2058) * w^2 = 333/106 - (5324 / 1029) * w^2
    let hI := DInterval.sub pI (DInterval.mul (DInterval.ofURat ⟨5324, 1029⟩) w2I)
    if !hI.posGuard then none
    else
      let Mp3 := DInterval.add MI (DInterval.ofNat 3)
      let cQtrI := DInterval.sub (DInterval.ofURat ⟨1, 8⟩) (DInterval.divNat Mp3 384)
      let cBI := DInterval.sub (DInterval.ofURat ⟨81, 200⟩) (DInterval.divNat (DInterval.mul Mp3 b4I) 24)
      let cStarLo := SInt.min cQtrI.lo cBI.lo
      let ahw2I := DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)
      let a2348I := DInterval.mul aI (DInterval.ofURat ⟨529, 2304⟩)
      if !(SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA cStarLo)).lo &&
           SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA ahw2I.lo)).lo &&
           SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA a2348I.lo)).lo) then none
      else
        let kapI := DInterval.mul a2348I (DInterval.sq dI)
        let xKap := DInterval.mulNat N (DInterval.mul kapI b2I)
        let refinedOk : Bool := SInt.ble oneI.hi (DInterval.mulNat 4 (ptFA xKap.lo)).lo
        if requireRefined && !refinedOk then none
        else
          match DInterval.sqrtCheckedPos (DInterval.ofNat N), DInterval.sqrtCheckedPos aI, evalS5DI w with
          | some sqrtNI, some sqrtAI, some s5I =>
            match expNegNonnegChecked (DInterval.mulNat N (ptFA cStarLo)) with
            | none => none
            | some eCstar =>
              let firstBase := (DInterval.mulNat 2 (DInterval.mul (ptFA sqrtNI.hi) eCstar)).hi
              let slopeI := DInterval.divNat
                (DInterval.sub oneI (DInterval.divNat (DInterval.mulNat 53 Mp3) 600)) 2
              let firstHi : SInt :=
                if refinedOk && SInt.blt SInt.zero slopeI.lo &&
                   SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA cQtrI.lo)).lo then
                  match expNegNonnegChecked (DInterval.mulNat N (ptFA cQtrI.lo)),
                        ratTailDI (DInterval.divNat (DInterval.mulNat N (ptFA slopeI.lo)) 4) with
                  | some eCq, some rt1 =>
                    SInt.min firstBase
                      (DInterval.mul (DInterval.mulNat 2 (DInterval.mul (ptFA sqrtNI.hi) eCq)) rt1).hi
                  | _, _ => firstBase
                else firstBase
              let nah2 := DInterval.mulNat N (DInterval.mul aI (DInterval.sq hI))
              let den2 := DInterval.mulNat 4
                (DInterval.mul pI (DInterval.mul spI (DInterval.mul hI (ptFA sqrtAI.lo))))
              let den4 := DInterval.mulNat 2 (DInterval.mul b4I (DInterval.mul kapI (ptFA sqrtNI.lo)))
              let xComp := DInterval.ofURat ⟨N, 8⟩
              if !(nah2.posGuard && den2.posGuard && den4.posGuard) then none
              else
                let brack2 := DInterval.add evalS3DI (DInterval.divPos (DInterval.mulNat 3 s5I) nah2)
                let coreHi := (DInterval.mul (DInterval.divPos mI den2) brack2).hi
                match expNegNonnegChecked (DInterval.mulNat N (ptFA ahw2I.lo)),
                      expNegNonnegChecked (ptFA xKap.lo),
                      expNegNonnegChecked (DInterval.mulNat N (ptFA a2348I.lo)),
                      expNegNonnegChecked xComp,
                      ratTailDI xComp,
                      DInterval.sqrtChecked (DInterval.sub (ptFA MI.hi) oneI) with
                | some eWing, some eKap, some e5, some eComp, some rtComp, some sqMm1 =>
                  let wingsHi := (DInterval.mul
                    (DInterval.divPos (DInterval.mul mI (ptFA sqrtNI.hi)) (DInterval.mulNat 2 (DInterval.sq pI)))
                    eWing).hi
                  let halfBase := (DInterval.divPos eKap den4).hi
                  let halfHi : SInt :=
                    if refinedOk then
                      match ratTailDI (ptFA xKap.lo) with
                      | some rt4 =>
                        SInt.min halfBase
                          (DInterval.divPos
                            (DInterval.mul (ptFA sqrtNI.hi) (DInterval.mul eKap rt4))
                            (DInterval.mulNat 2 b2I)).hi
                      | none => halfBase
                    else halfBase
                  let t5Hi := (DInterval.mul
                    (DInterval.divPos (ptFA sqrtNI.hi) (DInterval.mulNat 2 b2I)) e5).hi
                  let compHi := (DInterval.mul
                    (DInterval.mul (ptFA sqrtNI.hi) eComp)
                    (DInterval.add (DInterval.mulNat 2 rtComp) (DInterval.divNat (ptFA sqMm1.hi) 3))).hi
                  some (SInt.add (SInt.add (SInt.add (SInt.add (SInt.add firstHi coreHi) wingsHi) halfHi) t5Hi) compHi)
                | _, _, _, _, _, _ => none
          | _, _, _ => none

/-- Best `highPriceOneDI requireRefined` across `pool : List URat`. -/
def highBestDI (requireRefined : Bool) (N : Nat) (MI aI dI mI : DInterval)
    (pool : List URat) : Option SInt :=
  pool.foldl (fun acc w =>
    match highPriceOneDI requireRefined N MI aI dI w mI with
    | none => acc
    | some v =>
      match acc with
      | none => some v
      | some b => some (SInt.min b v)) none

/-- Unpaired triangle low-frequency triple `(L0_hi, LH_hi, L2_hi)` at floor `N ≥ 3` (`1 ≤ M ≤ 111/10`,
`0 ≤ g ≤ 37/20`). -/
def sixthDI (N : Nat) (RI MI gI etacI : DInterval) : Option (SInt × SInt × SInt) :=
  let oneI := DInterval.ofNat 1
  let halfI := DInterval.ofURat ⟨1, 2⟩
  if !(Nat.ble 3 N && RI.posGuard && etacI.nonnegGuard &&
       SInt.ble oneI.lo MI.lo && SInt.ble MI.lo MI.hi &&
       SInt.ble MI.hi (DInterval.ofURat ⟨111, 10⟩).lo &&
       gI.nonnegGuard && SInt.ble gI.lo gI.hi &&
       SInt.ble gI.hi (DInterval.ofURat ⟨37, 20⟩).lo) then none
  else
    let zLinHi := (DInterval.add etacI (DInterval.mulNat 10 (ptFA gI.hi))).hi
    let twoG := DInterval.mulNat 2 (ptFA gI.hi)
    let r0I : DInterval := ⟨SInt.max RI.lo twoG.lo, SInt.max RI.hi twoG.hi⟩
    let rgDiff := DInterval.sub r0I (ptFA gI.hi)
    let zHi : SInt :=
      if SInt.ble MI.hi (DInterval.ofNat 5).lo && rgDiff.posGuard then
        let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 MI)
        let tq := DInterval.divPos tenSub2M (DInterval.mulNat 2 rgDiff)
        let tStar : DInterval := ⟨SInt.min gI.hi tq.lo, SInt.min gI.hi tq.hi⟩
        let zQuad := DInterval.sub
          (DInterval.add (DInterval.mul r0I (DInterval.sub MI oneI)) (DInterval.mul tenSub2M tStar))
          (DInterval.mul rgDiff (DInterval.sq tStar))
        SInt.min zLinHi zQuad.hi
      else zLinHi
    let ZI := DInterval.divNat (ptFA (SInt.maxZero zHi)) 120
    let max2Mm3 := SInt.max (DInterval.ofNat 2).hi (DInterval.sub (ptFA MI.hi) (DInterval.ofNat 3)).hi
    let AI := DInterval.divNat (ptFA max2Mm3) 24
    let g2I := DInterval.sq (ptFA gI.hi)
    let EI := DInterval.add
      (DInterval.add (DInterval.divNat (DInterval.mul RI etacI) 720) (DInterval.divNat g2I 72))
      (DInterval.divNat (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
    let BI := DInterval.add AI (DInterval.add (DInterval.divNat ZI 2) (DInterval.divNat EI 4))
    let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
    let b0I := DInterval.divNat
      (DInterval.mul (DInterval.sub (DInterval.ofNat 45) MI) (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
    if !(a0I.posGuard && b0I.posGuard && SInt.blt b0I.hi halfI.lo) then none
    else
      let denC0 := DInterval.mulNat 16 (DInterval.pow (ptFA a0I.lo) 3)
      if !denC0.posGuard then none
      else
        let c0Sq := DInterval.divPos (DInterval.ofURat ⟨22, 7⟩) denC0
        match DInterval.sqrtChecked c0Sq with
        | none => none
        | some c0I =>
          let c1Hi := (DInterval.divNat (ptFA c0I.hi) 2).hi
          let l0Hi := (DInterval.add
            (DInterval.add (DInterval.mul (ptFA c0I.hi) ZI)
              (DInterval.mul (ptFA c1Hi) (DInterval.mul AI (ptFA gI.hi))))
            (DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptFA gI.hi) 3))).hi
          let lhHi := (DInterval.add (DInterval.mul (ptFA c0I.hi) AI)
            (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
          let denL2A := DInterval.mulNat 2 (DInterval.sq (ptFA a0I.lo))
          let denL2B := DInterval.mulNat 2 (DInterval.pow (ptFA b0I.lo) 3)
          if !(denL2A.posGuard && denL2B.posGuard) then none
          else
            let l2Hi := (DInterval.add (DInterval.divPos EI denL2A)
              (DInterval.divPos (DInterval.sq BI) denL2B)).hi
            some (l0Hi, lhHi, l2Hi)

/-- Backward continued-fraction denominator enclosure matching `millsDenomFrom j rem x`. -/
def millsDenomFromDI (j : Nat) : Nat → DInterval → DInterval
  | 0, _ => DInterval.ofNat 1
  | n + 1, xI =>
    let sub := millsDenomFromDI (Nat.add j 1) n xI
    DInterval.add (DInterval.ofNat 1) (DInterval.divPos (DInterval.ofNat j) (DInterval.mul xI sub))

/-- `2^60` upper bound on `pairedCancelNorm zS.toReal cS.toReal` (`0 ≤ cS.toReal`) via
`pairedCancelNorm_le_linear_upper` (when `zS ≤ 0` or `cS = 0`) and
`pairedCancelNorm_le_outward_V` (when `zS > 0` and `cS > 0`). -/
def pairedCancelBoundDI (zS cS : SInt) : Option SInt :=
  if SInt.blt cS SInt.zero then none
  else if SInt.ble zS SInt.zero || SInt.ble cS SInt.zero then
    let lin := DInterval.mul (DInterval.ofURat ⟨251, 200⟩)
      (DInterval.add (ptFA (SInt.absVal zS)) (DInterval.mulNat 3 (ptFA (SInt.absVal cS))))
    some lin.hi
  else
    let xI := DInterval.divPos (ptFA zS) (ptFA cS)
    if !xI.posGuard then none
    else
      let threeC := (DInterval.mulNat 3 (ptFA cS)).lo
      let depth : Nat := if SInt.ble threeC zS then 11 else 12
      let idirI := if SInt.blt zS threeC then DInterval.ofURat ⟨5, 4⟩ else DInterval.ofURat ⟨251, 200⟩
      let denI := millsDenomFromDI 1 depth xI
      if !denI.posGuard then none
      else
        let mcfI := DInterval.invPos denI
        let facI := DInterval.add (DInterval.ofNat 6)
          (DInterval.divPos
            (DInterval.mulNat 2 (DInterval.mul (DInterval.sub (DInterval.ofNat 3) xI) mcfI)) xI)
        if !facI.nonnegGuard then none
        else
          match DInterval.sqrtChecked (DInterval.mul (ptFA zS) (ptFA cS)),
                expNegNonnegChecked (DInterval.divNat (ptFA xI.lo) 2) with
          | some sqCZ, some eHalf =>
            let leadI := DInterval.mul idirI (DInterval.sub (ptFA zS) (DInterval.mulNat 3 (ptFA cS)))
            let tailI := DInterval.mul ⟨SInt.zero, sqCZ.hi⟩
              (DInterval.mul ⟨SInt.zero, eHalf.hi⟩ facI)
            some (DInterval.add leadI tailI).hi
          | _, _ => none

/-- Optional `SInt` upper-bound cap (`none` leaves `s` unchanged). -/
@[inline] def capSIntOpt (s : SInt) : Option SInt → SInt
  | none => s
  | some c => SInt.min s c

/-- Converts an optional `URat` HIGH cap into its upper `SInt` endpoint. -/
@[inline] def hcCapSOptOf : Option URat → Option SInt
  | none => none
  | some u => some (DInterval.ofURat u).hi

/-- Central-gap positive-rectangle paired LOW + strict-opposite-sign refined HIGH evaluator
at floor `N ≥ 5`, with optional pre-certified HIGH cap `hcCapSOpt`. -/
def pairedFourierDIWithHCap (N : Nat) (RmaxI : DInterval)
    (McS etacS glS guS alphaS dPairS : SInt) (hcCapSOpt : Option SInt) : Option (SInt × SInt) :=
  let oneI := DInterval.ofNat 1
  let twoI := DInterval.ofNat 2
  let halfI := DInterval.ofURat ⟨1, 2⟩
  if !(Nat.ble 5 N && RmaxI.posGuard &&
       SInt.blt SInt.zero alphaS && SInt.blt SInt.zero dPairS &&
       SInt.ble oneI.lo McS && SInt.blt McS (DInterval.ofNat 3).lo &&
       SInt.ble SInt.zero etacS && SInt.ble glS guS) then none
  else
    let gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
    let gRawS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
    match DInterval.sqrtChecked (DInterval.sub (ptFA McS) oneI) with
    | none => none
    | some sqMcM1 =>
      let gS := SInt.min gRawS sqMcM1.hi
      let g2I := DInterval.sq (ptFA gS)
      let gammaL2I := DInterval.sq (ptFA gammaLS)
      let rgDiffI := DInterval.sub RmaxI (ptFA gS)
      if !(SInt.blt g2I.hi twoI.lo &&
           SInt.blt (DInterval.mulNat 2 (ptFA gS)).hi RmaxI.lo &&
           SInt.ble (DInterval.add oneI gammaL2I).lo McS &&
           rgDiffI.posGuard) then none
      else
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
        if !(SInt.ble zLS zUS && SInt.ble cLS cUS) then none
        else
          match pairedCancelBoundDI zLS cLS, pairedCancelBoundDI zLS cUS,
                pairedCancelBoundDI zUS cLS, pairedCancelBoundDI zUS cUS with
          | some j00, some j01, some j10, some j11 =>
            let juS := SInt.max (SInt.max j00 j01) (SInt.max j10 j11)
            let ratN := DInterval.ofURat ⟨N, Nat.sub N 1⟩
            match DInterval.sqrtChecked ratN, DInterval.sqrtCheckedPos (DInterval.ofNat N) with
            | some sqRatN, some sqrtNI =>
              let fNI := DInterval.mul ratN (ptFA sqRatN.hi)
              let iUI := DInterval.ofURat ⟨251, 200⟩
              let l0T1 := DInterval.mul fNI (ptFA juS)
              let l0In := DInterval.add
                (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul aStarI (DInterval.pow (ptFA gS) 3))) 48)
                (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul (ptFA ZS) g2I)) 24)
              let l0T2 := DInterval.mul (DInterval.divNat (DInterval.mul fNI iUI) (Nat.sub N 1)) l0In
              let l0T3 := DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptFA gS) 3)
              let l0Hi := (DInterval.add (DInterval.add l0T1 l0T2) l0T3).hi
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
                (DInterval.divNat (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
              let b6I := DInterval.add aStarI (DInterval.add (DInterval.divNat (ptFA ZS) 2) (DInterval.divNat e6I 4))
              let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
              let b0I := DInterval.divNat
                (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptFA McS))
                  (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
              let denL2A := DInterval.mulNat 2 (DInterval.sq (ptFA a0I.lo))
              let denL2B := DInterval.mulNat 2 (DInterval.pow (ptFA b0I.lo) 3)
              if !(a0I.posGuard && b0I.posGuard && denL2A.posGuard && denL2B.posGuard) then none
              else
                let l2Hi := (DInterval.add (DInterval.divPos e6I denL2A)
                  (DInterval.divPos (DInterval.sq b6I) denL2B)).hi
                let mEI := DInterval.divPos twoI (ptFA alphaS)
                match highBestDI true N (ptFA McS) (ptFA alphaS) (ptFA dPairS) (ptFA mEI.hi) windowPoolURats with
                | none => none
                | some hcHi =>
                  let kfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
                    (DInterval.add (ptFA (SInt.add l0Hi (capSIntOpt hcHi hcCapSOpt)))
                      (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
                  let lhIn := DInterval.add aStarI
                    (DInterval.divNat (DInterval.mulNat 5 (DInterval.mul (ptFA ZS) (ptFA gS)))
                      (Nat.mul 2 (Nat.sub N 1)))
                  let lhHi := (DInterval.add (DInterval.mul (DInterval.mul fNI iUI) lhIn)
                    (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
                  let sfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptFA lhHi)).hi
                  some (kfHi, sfHi)
            | _, _ => none
          | _, _, _, _ => none

/-- Central-gap positive-rectangle paired LOW + strict-opposite-sign refined HIGH evaluator
at floor `N ≥ 5`, discharging `abs_fourierRemainderE_le_uniform_paired_rect_refined_212_333_of_central_gap`. -/
def pairedFourierDI (N : Nat) (RmaxI : DInterval)
    (McS etacS glS guS alphaS dPairS : SInt) : Option (SInt × SInt) :=
  pairedFourierDIWithHCap N RmaxI McS etacS glS guS alphaS dPairS none

/-! ## 3. 4D `Box4` Conservation-Initializer Stage & 100-Panel Export Verifiers -/

/-- Compact 4D `Box4` split tree for general-`N` conservation initialization. -/
inductive FiniteInitTree4 where
  | leafEmpty : FiniteInitTree4
  | leafOk : FiniteInitTree4
  | split (axis : Nat) (mid : SRat) (left right : FiniteInitTree4) : FiniteInitTree4
deriving Repr, DecidableEq

/-- Certified export bounds on a non-empty `1 / 100` probability panel `[j / 100, (j + 1) / 100]`. -/
structure PanelBoxExport where
  rawHi : URat
  dHi : URat
  alLo : URat
  blLo : URat
  rlLo : URat
  ruHi : URat
  McHi : URat
  etacHi : URat
deriving Repr, DecidableEq

def PanelBoxExport.valid (e : PanelBoxExport) : Bool :=
  e.rawHi.valid && e.dHi.valid && e.alLo.valid && e.blLo.valid &&
  e.rlLo.pos && e.ruHi.pos && URat.leVal ⟨1, 1⟩ e.rlLo && URat.leVal e.rlLo e.ruHi &&
  e.McHi.pos && e.etacHi.pos

/-- Specification of a single 4D `Box4` conservation-contraction stage at floor `N`. -/
structure FiniteInitStageSpec where
  rawIn : Option URat
  dIn : Option URat
  rawTarget : URat
  dTarget : URat
  tree : FiniteInitTree4
deriving Repr, DecidableEq

/-- Complete multi-stage `Box4` initializer chain at floor `N` with optional charge `K ≥ 0`. -/
structure FiniteInitChainSpec where
  N : Nat
  K : URat
  rNeg : URat
  rPos : URat
  cap : URat
  root : Box4
  stages : List FiniteInitStageSpec
  finalStage : FiniteInitStageSpec
  panelExports : List (Nat × PanelBoxExport)
deriving Repr, DecidableEq

/-- Leaf evaluation output of `evalFiniteBox4DI`. -/
structure FiniteBoxInfo where
  rawHi : SInt
  dHi : SInt
  plS : SInt
  puS : SInt
  rlS : SInt
  ruS : SInt
  Al0S : SInt
  Bl0S : SInt
  McS : SInt
  etacS : SInt

/-- Outcome of `evalFiniteBox4DI` on a `Box4` cell. -/
inductive FiniteBoxEvalResult where
  | empty : FiniteBoxEvalResult
  | ok (info : FiniteBoxInfo) : FiniteBoxEvalResult
  | fail : FiniteBoxEvalResult

/-- Upper `SInt` bound on `max_{c ∈ cI, k ∈ [kl, ku], φ ∈ [phlo, 2/5], u ∈ [ulo, uhi]} |c k + φ u|`. -/
def linCornerMaxSInt (cI : DInterval) (klS kuS phloS uloS uhiS : SInt) : SInt :=
  let twoFifthsI := DInterval.ofURat ⟨2, 5⟩
  let evalPt (cS kS phS uS : SInt) : SInt :=
    let tI := DInterval.add (DInterval.mul (ptFA cS) (ptFA kS)) (DInterval.mul (ptFA phS) (ptFA uS))
    SInt.max (SInt.absVal tI.lo) (SInt.absVal tI.hi)
  let cs := [cI.lo, cI.hi]
  let ks := [klS, kuS]
  let phs := [phloS, twoFifthsI.lo, twoFifthsI.hi]
  let us := [uloS, uhiS]
  cs.foldl (fun acc1 cS =>
    ks.foldl (fun acc2 kS =>
      phs.foldl (fun acc3 phS =>
        us.foldl (fun acc4 uS => SInt.max acc4 (evalPt cS kS phS uS)) acc3) acc2) acc1) SInt.zero

/-- Evaluates a single `Box4` cell at floor `N ≥ 5` (`pL = 0, pU = 1`), checking all moment/Hankel/
Gram/central-gap emptiness conditions and bounding `(raw, D)` across `[c0, ccap] × [rl, ru]`,
with optional pre-certified HIGH cap `hcCapSOpt`. -/
def evalFiniteBox4DIWithHCap (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (hcCapSOpt : Option SInt)
    (box : Box4) : FiniteBoxEvalResult :=
  if !(Nat.ble 5 N && box.valid && RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
       KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RmaxI.lo) then .fail
  else
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
    let pL_lo := SInt.zero
    let pU_hi := oneI.hi
    let rlS := (DInterval.ofURat box.rl).lo
    let ruS := (DInterval.ofURat box.ru).hi
    let blS := (DInterval.ofSRat box.bl).lo
    let buS := (DInterval.ofSRat box.bu).hi
    let glS := (DInterval.ofSRat box.gl).lo
    let guS := (DInterval.ofSRat box.gu).hi
    let ml0S := (DInterval.ofURat box.ml).lo
    let muS := (DInterval.ofURat box.mu).hi
    if !(SInt.ble oneI.lo rlS && SInt.ble rlS ruS && SInt.ble blS buS &&
         SInt.ble glS guS && SInt.blt SInt.zero ml0S && SInt.ble ml0S muS) then .fail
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
          let e1 := SInt.blt (DInterval.mul (ptFA pU_hi) (ptFA asu0S)).hi m2Lo ||
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA pL_lo)) (ptFA asu1S)).hi m2Lo ||
            SInt.blt (DInterval.divNat (DInterval.sub oneI (DInterval.sq (ptFA bminS))) 4).hi m2Lo
          let e2Pos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu0S)).hi (DInterval.sq (ptFA asl0S)).lo
          let e2Neg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu1S)).hi (DInterval.sq (ptFA asl1S)).lo
          let e2Cs := SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptFA muS) (ptFA ruS))).hi
            (DInterval.add oneI (DInterval.sq (ptFA bminS))).lo
          let e2CubPos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA pU_hi) (DInterval.sq (ptFA bsu0S))).hi
              (DInterval.pow (ptFA asl0S) 3).lo
          let e2CubNeg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA pL_lo)) (DInterval.sq (ptFA bsu1S))).hi
              (DInterval.pow (ptFA asl1S) 3).lo
          if e1 || e2Pos || e2Neg || e2Cs || e2CubPos || e2CubNeg then .empty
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
                let numHk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA mlS)) (ptFA asu0S)).lo
                let plHk := (DInterval.add (DInterval.divPos (ptFA mlS) RposI)
                  (DInterval.divPos (DInterval.sq (ptFA numHk0)) denHk0)).lo
                let plS := SInt.max pL_lo (SInt.max plCs plHk)
                let qlCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu1S)).lo
                let numHk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA mlS)) (ptFA asu1S)).lo
                let qlHk := (DInterval.add (DInterval.divPos (ptFA mlS) RnegI)
                  (DInterval.divPos (DInterval.sq (ptFA numHk1)) denHk1)).lo
                let puS := SInt.min pU_hi (DInterval.sub oneI (ptFA (SInt.max qlCs qlHk))).hi
                if SInt.blt puS plS then .empty
                else if !(SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) then .fail
                else
                  let dlowerBaseS := SInt.maxZero
                    (DInterval.sub (DInterval.sub (DInterval.mul (ptFA sigma10DI.lo) (ptFA rlS)) (ptFA guS))
                      (DInterval.mulNat 6 (ptFA muS))).lo
                  let e5d := match dInOpt with
                    | some dInS => SInt.blt dInS dlowerBaseS
                    | none => false
                  if e5d then .empty
                  else
                    let denR := DInterval.add RmaxI halfI
                    let denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
                    if !(denR.posGuard && denB.posGuard) then .fail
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
                        if SInt.blt McS oneI.lo || SInt.blt McS gramLoS then .empty
                        else
                          let corr5_0S := (DInterval.divPos
                            (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo)))
                            (ptFA DU0I.hi)).lo
                          let corr5_1S := (DInterval.divPos
                            (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo)))
                            (ptFA DU1I.hi)).lo
                          let etaRadS := SInt.min (DInterval.mul RmaxI (ptFA MradS)).hi
                            (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptFA ruS) oneI))).hi
                          let etaHankS := (DInterval.sub
                            (DInterval.add (DInterval.mul RposI (ptFA c4u0S)) (DInterval.mul RnegI (ptFA c4u1S)))
                            (DInterval.add (ptFA corr5_0S) (ptFA corr5_1S))).hi
                          let etacS := SInt.min etaRadS (SInt.min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS)
                          if SInt.blt etacS oneI.lo then .empty
                          else
                            let gapEpRes : Option GenGapEpResult :=
                              match dInOpt with
                              | none => none
                              | some dInS =>
                                computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
                                  bsl0S bsl1S rlS guS RposI RnegI dInS
                            match gapEpRes with
                            | some .empty => .empty
                            | _ =>
                              let gapEpOpt : Option GenGapEndpoints :=
                                match gapEpRes with
                                | some (.ok ep) => some ep
                                | _ => none
                              let ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
                                asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
                              let klS := ko.kLoS
                              let kuS := ko.kHiS
                              let uloS := ko.uloS
                              let uhiS := ko.uhiS
                              if SInt.blt kuS klS || SInt.blt uhiS uloS then .empty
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
                                          let wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
                                          let hcHi : SInt := capSIntOpt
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
                                          let kfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩)
                                            (DInterval.add (ptFA (SInt.add l0Hi hcHi))
                                              (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
                                          let slopeHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩) (ptFA lhHi)).hi
                                          let pfOpt : Option (SInt × SInt) :=
                                            match gapEpOpt with
                                            | some ep =>
                                              let dPairLo := SInt.add ep.Al0S ep.Bl0S
                                              if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
                                                 SInt.blt SInt.zero evLo && SInt.blt SInt.zero dPairLo then
                                                pairedFourierDIWithHCap N RmaxI McS etacS glS guS evLo dPairLo hcCapSOpt
                                              else none
                                            | none => none
                                          let aUnlicFrom (chS : SInt) : SInt :=
                                            (DInterval.sub
                                              (DInterval.sub
                                                (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chS))
                                                  (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                                                (DInterval.divNat (ptDI002 rlS) 2))
                                              ko.lossValI).hi
                                          let licQuad : SInt × SInt × SInt × SInt :=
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
                                                (dlowerNew, SInt.min (aUnlicFrom chNew) AcEffS, ep.Al0S, ep.Bl0S)
                                              else
                                                (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS, SInt.zero, SInt.zero)
                                            | _, _ =>
                                              (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS, SInt.zero, SInt.zero)
                                          let (dlowerS, AS, Al0S, Bl0S) := licQuad
                                          let ccapRes : Option (SInt × SInt) :=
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
                                          match ccapRes with
                                          | none => .fail
                                          | some (phloS, ccapS) =>
                                            if SInt.blt ccapS c0Lo then .empty
                                            else
                                              let qExtraOpt : Option SInt :=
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
                                              match qExtraOpt with
                                              | none => .fail
                                              | some qExtraS =>
                                                let c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
                                                let splitI := DInterval.add (ptFA c40974Hi)
                                                  (DInterval.divNat (ptFA KI.lo) N)
                                                let glTermS := SInt.min
                                                  (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA glS)) 2).lo
                                                  (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA glS)) 2).lo
                                                let evalOneCorner (kfS sfS : SInt) (cI : DInterval) : Option (SInt × SInt) :=
                                                  let linHi := linCornerMaxSInt cI klS kuS phloS uloS uhiS
                                                  let linTot := SInt.add linHi sfS
                                                  let qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS))
                                                    (ptFA glTermS)).lo
                                                  let qbLo := SInt.add qLo qExtraS
                                                  if !(SInt.blt SInt.zero qLo && SInt.blt SInt.zero qbLo) then none
                                                  else
                                                    let cAHi := SInt.max
                                                      (DInterval.mul (ptFA cI.lo) (ptFA AS)).hi
                                                      (DInterval.mul (ptFA cI.hi) (ptFA AS)).hi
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
                                                let evalAllCorners (kfS sfS : SInt) : Option (SInt × SInt) :=
                                                  match evalOneCorner kfS sfS (ptFA c0Lo),
                                                        evalOneCorner kfS sfS (ptFA ccapS) with
                                                  | some (v0, b0), some (v1, b1) =>
                                                    if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
                                                      match evalOneCorner kfS sfS splitI with
                                                      | some (vs, bs) =>
                                                        some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
                                                      | none => none
                                                    else
                                                      some (SInt.max v0 v1, SInt.max b0 b1)
                                                  | _, _ => none
                                                match evalAllCorners kfHi slopeHi with
                                                | none => .fail
                                                | some (pvBase, pbBase) =>
                                                  let (peakVal, peakBud) :=
                                                    match pfOpt with
                                                    | none => (pvBase, pbBase)
                                                    | some (pfKf, pfSf) =>
                                                      match evalAllCorners pfKf pfSf with
                                                      | some (pvP, pbP) => (SInt.min pvBase pvP, SInt.min pbBase pbP)
                                                      | none => (pvBase, pbBase)
                                                  let licBoundLo :=
                                                    (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo
                                                  if SInt.blt peakBud SInt.zero &&
                                                     SInt.blt peakVal licBoundLo then .empty
                                                  else
                                                    let dCellHi := (DInterval.mul
                                                      (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩)
                                                      (ptFA peakBud)).hi
                                                    .ok {
                                                      rawHi := peakVal, dHi := dCellHi,
                                                      plS := plS, puS := puS, rlS := rlS, ruS := ruS,
                                                      Al0S := Al0S, Bl0S := Bl0S, McS := McS, etacS := etacS
                                                    }
                                | _, _ => .fail

/-- Evaluates a single `Box4` cell at floor `N ≥ 5` without external HIGH cap (`hcCapSOpt = none`). -/
def evalFiniteBox4DI (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (box : Box4) : FiniteBoxEvalResult :=
  evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt none box

/-- Recursively verifies an intermediate `FiniteInitTree4` against `(rawTargetS, dTargetS)` with `hcCapSOpt`. -/
def checkFiniteInitTreeWithHCap (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (hcCapSOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | .ok info => SInt.ble info.rawHi rawTargetS && SInt.ble info.dHi dTargetS
    | .fail => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt rawTargetS dTargetS bL left &&
      checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt rawTargetS dTargetS bR right

/-- Recursively verifies an intermediate `FiniteInitTree4` against `(rawTargetS, dTargetS)`. -/
def checkFiniteInitTree (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (box : Box4) (tr : FiniteInitTree4) : Bool :=
  checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt none
    rawTargetS dTargetS box tr

/-- Looks up panel `j` in `panelExports`. -/
def lookupPanelExport (j : Nat) : List (Nat × PanelBoxExport) → Option PanelBoxExport
  | [] => none
  | (k, e) :: rest => if Nat.beq k j then some e else lookupPanelExport j rest

/-- Checks that `info` on an active leaf is enclosed by `panelExports` for every `1 / 100` panel
`j ∈ {0, ..., 99}` whose `[j / 100, (j + 1) / 100]` can intersect `[info.plS, info.puS]`. -/
def checkLeafAgainstPanelExportsAux (cur rem : Nat) (info : FiniteBoxInfo)
    (panelExports : List (Nat × PanelBoxExport)) : Bool :=
  let pLoS := (DInterval.ofURat ⟨cur, 100⟩).lo
  let pHiS := (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi
  let disjoint := SInt.blt info.puS pLoS || SInt.blt pHiS info.plS
  let okHere : Bool :=
    if disjoint then true
    else
      match lookupPanelExport cur panelExports with
      | none => false
      | some e =>
        SInt.ble info.rawHi (DInterval.ofURat e.rawHi).lo &&
        SInt.ble info.dHi (DInterval.ofURat e.dHi).lo &&
        SInt.ble (DInterval.ofURat e.alLo).hi info.Al0S &&
        SInt.ble (DInterval.ofURat e.blLo).hi info.Bl0S &&
        SInt.ble (DInterval.ofURat e.rlLo).hi info.rlS &&
        SInt.ble info.ruS (DInterval.ofURat e.ruHi).lo &&
        SInt.ble info.McS (DInterval.ofURat e.McHi).lo &&
        SInt.ble info.etacS (DInterval.ofURat e.etacHi).lo
  okHere &&
    match rem with
    | 0 => true
    | rem' + 1 => checkLeafAgainstPanelExportsAux (Nat.add cur 1) rem' info panelExports

/-- Recursively verifies the final export `FiniteInitTree4` against both `(rawTargetS, dTargetS)`
and all `100` panels `[j / 100, (j + 1) / 100]` (`j = 0, ..., 99`), with `hcCapSOpt`. -/
def checkFiniteInitExportTreeWithHCap (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt) (hcCapSOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (panelExports : List (Nat × PanelBoxExport))
    (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .empty => true
    | .ok info =>
      SInt.ble info.rawHi rawTargetS &&
      SInt.ble info.dHi dTargetS &&
      checkLeafAgainstPanelExportsAux 0 99 info panelExports
    | .fail => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports bL left &&
      checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports bR right

/-- Recursively verifies the final export `FiniteInitTree4` against both `(rawTargetS, dTargetS)`
and all `100` panels `[j / 100, (j + 1) / 100]` (`j = 0, ..., 99`). -/
def checkFiniteInitExportTree (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (panelExports : List (Nat × PanelBoxExport))
    (box : Box4) (tr : FiniteInitTree4) : Bool :=
  checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt none
    rawTargetS dTargetS panelExports box tr

/-- Checks `5 * r ≤ 2 * N` (`5 * r.num ≤ 2 * N * r.den`). -/
@[inline] def uratFiveLeTwoN (r : URat) (N : Nat) : Bool :=
  Nat.ble (Nat.mul 5 r.num) (Nat.mul (Nat.mul 2 N) r.den)

/-- Checks that `b : Box4` encloses `(ρ, β, γ, m)` for every `StandardizedLaw P` with
`ρ = thirdAbsoluteMoment P ∈ [b.rl.toReal, b.ru.toReal]`. -/
def checkMomentRootBox (b : Box4) : Bool :=
  b.valid && URat.leVal ⟨1, 1⟩ b.rl && b.ml.pos &&
  SRat.leVal b.bl ⟨true, 1, 1⟩ && SRat.leVal ⟨false, 1, 1⟩ b.bu &&
  SRat.leVal b.gl ⟨true, b.ru.num, b.ru.den⟩ && SRat.leVal ⟨false, b.ru.num, b.ru.den⟩ b.gu &&
  Nat.ble (Nat.mul 2 (Nat.mul b.ml.num b.ru.num)) (Nat.mul b.ml.den b.ru.den) &&
  URat.leVal ⟨1, 2⟩ b.mu

/-- Validates a single `FiniteInitStageSpec` given `(curRawOpt, curDOpt)` and `hcCapSOpt`, returning
the next `(some st.rawTarget, some st.dTarget)`. -/
def checkFiniteInitStageWithHCap (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (hcCapSOpt : Option SInt) (root : Box4) (curRaw : Option URat) (curD : Option URat)
    (st : FiniteInitStageSpec) : Option (Option URat × Option URat) :=
  if !(st.rawTarget.valid && st.dTarget.valid &&
       uratFiveLeTwoN st.rawTarget N) then none
  else
    let okRawIn : Option (Option DInterval) :=
      match st.rawIn, curRaw with
      | none, _ => some none
      | some rIn, some rCur =>
        if rIn.valid && rCur.valid && URat.leVal rCur rIn &&
           uratFiveLeTwoN rIn N then
          some (some (DInterval.ofURat rIn))
        else none
      | some _, none => none
    let okDIn : Option (Option SInt) :=
      match st.dIn, curD with
      | none, _ => some none
      | some dIn, some dCur =>
        if dIn.valid && dCur.valid && URat.leVal dCur dIn then
          some (some (DInterval.ofURat dIn).hi)
        else none
      | some _, none => none
    match okRawIn, okDIn with
    | some rawInOpt, some dInOpt =>
      let rawTgtS := (DInterval.ofURat st.rawTarget).lo
      let dTgtS := (DInterval.ofURat st.dTarget).lo
      if checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
          rawTgtS dTgtS root st.tree then
        let nextRaw := match curRaw with
          | none => some st.rawTarget
          | some rC => some (if URat.leVal rC st.rawTarget then rC else st.rawTarget)
        let nextD := match curD with
          | none => some st.dTarget
          | some dC => some (if URat.leVal dC st.dTarget then dC else st.dTarget)
        some (nextRaw, nextD)
      else none
    | _, _ => none

/-- Validates a single `FiniteInitStageSpec` given `(curRawOpt, curDOpt)` and returns the next
`(some st.rawTarget, some st.dTarget)`. -/
def checkFiniteInitStage (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (root : Box4) (curRaw : Option URat) (curD : Option URat)
    (st : FiniteInitStageSpec) : Option (Option URat × Option URat) :=
  checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi none root curRaw curD st

def checkFiniteInitStageListWithHCap (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (hcCapSOpt : Option SInt) (root : Box4) (curRaw curD : Option URat) :
    List FiniteInitStageSpec → Option (Option URat × Option URat)
  | [] => some (curRaw, curD)
  | st :: rest =>
    match checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st with
    | none => none
    | some (nextRaw, nextD) =>
      checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root nextRaw nextD rest

def checkFiniteInitStageList (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo capHi : SInt)
    (root : Box4) (curRaw curD : Option URat) (stages : List FiniteInitStageSpec) :
    Option (Option URat × Option URat) :=
  checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi none root curRaw curD stages

/-- Complete top-level `Bool` verifier for a `FiniteInitChainSpec` with optional `hcCapOpt`. -/
def checkFiniteInitChainWithHCap (ch : FiniteInitChainSpec) (hcCapOpt : Option URat) : Bool :=
  (match hcCapOpt with | none => true | some u => u.pos) &&
  Nat.ble 5 ch.N && ch.K.valid && ch.rNeg.pos && ch.rPos.pos && ch.cap.pos &&
  URat.leVal ⟨1, 1⟩ ch.rNeg && URat.leVal ⟨1, 1⟩ ch.rPos &&
  checkMomentRootBox ch.root &&
  ch.panelExports.all (fun (j, e) => Nat.blt j 100 && e.valid) &&
  (let KI := DInterval.ofURat ch.K
   let RnegI := DInterval.ofURat ch.rNeg
   let RposI := DInterval.ofURat ch.rPos
   let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
   let RmaxI := DInterval.ofURat RmaxUR
   let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
   let capHi := (DInterval.ofURat ch.cap).hi
   let hcCapSOpt := hcCapSOptOf hcCapOpt
   match checkFiniteInitStageListWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
   | none => false
   | some (curRaw, curD) =>
     let st := ch.finalStage
     if !(st.rawTarget.valid && st.dTarget.valid &&
          uratFiveLeTwoN st.rawTarget ch.N) then false
     else
       let okRawIn : Option (Option DInterval) :=
         match st.rawIn, curRaw with
         | none, _ => some none
         | some rIn, some rCur =>
           if rIn.valid && rCur.valid && URat.leVal rCur rIn &&
              uratFiveLeTwoN rIn ch.N then
             some (some (DInterval.ofURat rIn))
           else none
         | some _, none => none
       let okDIn : Option (Option SInt) :=
         match st.dIn, curD with
         | none, _ => some none
         | some dIn, some dCur =>
           if dIn.valid && dCur.valid && URat.leVal dCur dIn then
             some (some (DInterval.ofURat dIn).hi)
           else none
         | some _, none => none
       match okRawIn, okDIn with
       | some rawInOpt, some dInOpt =>
         checkFiniteInitExportTreeWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
           (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo
           ch.panelExports ch.root st.tree
       | _, _ => false)

/-- Complete top-level `Bool` verifier for a `FiniteInitChainSpec`. -/
def checkFiniteInitChain (ch : FiniteInitChainSpec) : Bool :=
  checkFiniteInitChainWithHCap ch none

/-! ## 4. Per-Panel `ℚ` Contraction & 4-Outcome Exporter (`FiniteGeomFrame`, `FinitePanelStep`) -/

/-- Coupled `(theta, inward, gapLo, gapHi, al, bl)` geometry frame on `[pl, pu] ⊆ (0, 1)`,
without any `3 / 8` lower-bound assumption on `al, bl` and supporting `gapHi` (`pu ≤ 1 / 2`)
plus coupled harmonic `theta` tightening (`coupled_noise_and_inward_caps`) under `(-rNeg, rPos)`. -/
structure FiniteGeomFrame where
  theta : ℚ
  inward : ℚ
  gapLo : ℚ
  gapHi : ℚ
  al : ℚ
  bl : ℚ
deriving DecidableEq, Repr

def FiniteGeomFrame.valid (e : CentralGeomEnv) (rNeg rPos : ℚ) (s : FiniteGeomFrame) : Bool :=
  decide (0 ≤ s.theta ∧ s.theta < 1 ∧ 0 ≤ s.inward ∧ s.inward ≤ 1 ∧
    0 < s.gapLo ∧ 0 < s.gapHi ∧ 0 < s.al ∧ 0 < s.bl ∧
    0 < rNeg ∧ 0 < rPos ∧
    s.gapLo ^ 2 * e.vHi ≤ 1 - s.theta ∧
    (if e.pu ≤ 1 / 2 then s.gapHi ^ 2 * (e.pl * (1 - e.pl)) ≤ 1 - s.theta
     else s.gapHi = s.gapLo))

def FiniteGeomFrame.step (e : CentralGeomEnv) (rNeg rPos : ℚ)
    (s t : FiniteGeomFrame) (useCoupled : Bool) : Bool :=
  let sLo := min (e.pl * (1 - e.pl)) (e.pu * (1 - e.pu))
  let base := min (3 * (3162277660 / 1000000000 + 1) * s.bl)
    (3 * (3162277660 / 1000000000 + 3) * s.al)
  let iPrice := 6 * (1 - s.theta) * s.gapLo * (1 - s.inward)
  let vPrice := base - (3 / 2 : ℚ) * e.reserve
  let o0 := rNeg / s.gapLo - e.pl
  let o1 := rPos / s.gapLo - (1 - e.pu)
  let Bg := max o0 o1 * max e.pu (1 - e.pl)
  let thetaOk : Bool :=
    if useCoupled then
      decide (0 < iPrice ∧ 0 < vPrice ∧ 0 < o0 ∧ 0 < o1 ∧ 0 < Bg ∧ e.reserve ≤ e.D ∧
        (let sNew := (e.D - e.reserve) / (iPrice / Bg + vPrice * (1 - s.theta) / e.vHi)
         sNew / (sLo + sNew) ≤ t.theta))
    else
      decide (0 < vPrice ∧ e.D - e.reserve ≤ vPrice * t.theta)
  s.valid e rNeg rPos && t.valid e rNeg rPos && thetaOk &&
    decide (t.al ≤ max s.al (s.gapHi * (e.pl - s.inward)) ∧
      t.bl ≤ max s.bl (s.gapLo * (1 - e.pu - s.inward)) ∧
      0 < iPrice ∧ e.D - e.reserve ≤ iPrice * t.inward)

def FiniteGeomFrame.accepted (e : CentralGeomEnv) (rNeg rPos : ℚ) :
    FiniteGeomFrame → List (FiniteGeomFrame × Bool) → Bool
  | s, [] => s.valid e rNeg rPos
  | s, (t, useC) :: rest =>
    s.step e rNeg rPos t useC && FiniteGeomFrame.accepted e rNeg rPos t rest

def FiniteGeomFrame.last : FiniteGeomFrame → List (FiniteGeomFrame × Bool) → FiniteGeomFrame
  | s, [] => s
  | _, (t, _) :: rest => FiniteGeomFrame.last t rest

/-- Exact rational conversion of an `SRat` to `ℚ`. -/
@[inline] def sratToRat (s : SRat) : ℚ :=
  if s.neg then -((s.num : ℚ) / (s.den : ℚ)) else (s.num : ℚ) / (s.den : ℚ)

/-- Upper rational check `s.toReal ≤ q` (`s.toInt ≤ q * 2^60`). -/
def sintLeRat (s : SInt) (q : ℚ) : Bool :=
  decide ((s.toInt : ℚ) ≤ q * (prawitzGridScale : ℚ))

/-- Fourier witness mode for a `FinitePanelStep`: either `pairedFourierDI` or `sixthDI + highBestDI`. -/
inductive FinitePanelFourierMode where
  | paired (Rmax : URat) (Mc etac : URat) (gl gu : SRat) (alpha dPair : URat)
  | unpaired (Rmax : URat) (Mc g etac : URat) (alpha dPair : URat)
deriving DecidableEq, Repr

/-- Checks `mode` at floor `N` against panel moment bounds `(R, M, eta, gl, gu, 2 * sLo, al + bl)`,
`(kF, sF)`, and optional pre-certified HIGH cap `hcCapOpt`. -/
def checkPanelFourierModeWithHCap (N : Nat) (R M eta gl gu twoSLo gapSum kF sF : ℚ)
    (hcCapOpt : Option URat) : FinitePanelFourierMode → Bool
  | .paired Rmax Mc etac glU guU alpha dPair =>
    (match hcCapOpt with | none => true | some u => u.pos) &&
    Rmax.pos && Mc.pos && etac.pos && glU.valid && guU.valid && alpha.pos && dPair.pos &&
    decide (R ≤ uratToRat Rmax ∧ M ≤ uratToRat Mc ∧ eta ≤ uratToRat etac ∧
      sratToRat glU ≤ gl ∧ gu ≤ sratToRat guU ∧
      uratToRat alpha ≤ twoSLo ∧ uratToRat dPair ≤ gapSum) &&
    match pairedFourierDIWithHCap N (DInterval.ofURat Rmax)
        (DInterval.ofURat Mc).hi (DInterval.ofURat etac).hi
        (DInterval.ofSRat glU).lo (DInterval.ofSRat guU).hi
        (DInterval.ofURat alpha).lo (DInterval.ofURat dPair).lo
        (hcCapSOptOf hcCapOpt) with
    | none => false
    | some (kfS, sfS) => sintLeRat kfS kF && sintLeRat sfS sF
  | .unpaired Rmax Mc gU etac alpha dPair =>
    (match hcCapOpt with | none => true | some u => u.pos) &&
    Rmax.pos && Mc.pos && gU.valid && etac.pos && alpha.pos && dPair.pos &&
    decide (R ≤ uratToRat Rmax ∧ M ≤ uratToRat Mc ∧
      max (-gl) gu ≤ uratToRat gU ∧ eta ≤ uratToRat etac ∧
      uratToRat alpha ≤ twoSLo ∧ uratToRat dPair ≤ gapSum) &&
    match sixthDI N (DInterval.ofURat Rmax) (DInterval.ofURat Mc)
            (DInterval.ofURat gU) (DInterval.ofURat etac),
          DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | some (l0Hi, lhHi, l2Hi), some sqrtNI =>
      let aI := DInterval.ofURat alpha
      if !aI.posGuard then false
      else
        let mI := DInterval.divPos (DInterval.ofNat 2) aI
        match highBestDI false N (DInterval.ofURat Mc) (ptFA aI.lo) (ptFA (DInterval.ofURat dPair).lo)
            (ptFA mI.hi) windowPoolURats with
        | none => false
        | some hcHi =>
          let kfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩)
            (DInterval.add (ptFA (SInt.add l0Hi (capSIntOpt hcHi (hcCapSOptOf hcCapOpt))))
              (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
          let sfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩) (ptFA lhHi)).hi
          sintLeRat kfHi kF && sintLeRat sfHi sF
    | _, _ => false

/-- Checks `mode` at floor `N` against panel moment bounds `(R, M, eta, gl, gu, 2 * sLo, al + bl)`
and `(kF, sF)`. -/
def checkPanelFourierMode (N : Nat) (R M eta gl gu twoSLo gapSum kF sF : ℚ)
    (mode : FinitePanelFourierMode) : Bool :=
  checkPanelFourierModeWithHCap N R M eta gl gu twoSLo gapSum kF sF none mode

/-- Tightened `A(ρ)` on `[pl, pu]` combining `3 β J / 2 + 3 β γ / 2 = β ((3 + √10) ρ / 2 + γ - D / 2)`
and replacing `-D / 2` on the upper endpoint by `-P_0 / 2` (`P_0 ≤ supportGapDefect P ≤ D`). -/
def finiteConstATightQ (c : Floor47Cell) (s : CentralSqrtCert) (m : CentralMomentCell)
    (P0 rho : ℚ) : ℚ :=
  let sm1 : ℚ := 3162277660 / 1000000000 - 1
  let sp1 : ℚ := 3162277660 / 1000000000 + 1
  let outer : ℚ := (3 / 8 : ℚ) *
    (max 0 (rho - c.bl) ^ 2 * min (c.D / 2) (m.dout / sm1) +
      (c.R - rho) ^ 2 * min (c.D / sp1) (m.dout / sp1))
  let wLo : ℚ := (3 + 3162277660 / 1000000000) * rho / 2 + m.gl - c.D / 2
  let wHi : ℚ := (3 + 3162277661 / 1000000000) * rho / 2 + m.gu - P0 / 2
  let lead : ℚ := Floor40LeftResources.jointProductUpperQ m.betaLo m.betaHi wLo wHi
  lead +
    3 * Floor40LeftResources.centralEnvelopeGQ c.al s.vNeg c.bl s.vPos m.ml m.mu rho +
    outer + rho ^ 3 / 4 - rho / 2 -
    Floor40LeftResources.signedCellDefectLowerQ m.rmin m.Rho m.betaLo m.betaHi m.gl m.gu ^ 2 / 4

/-- One conservation-contraction step on `[pl, pu]` at floor `N` with optional charge `K ≥ 0`,
`Box4` moment caps `(rlBox, ruBox, McBox, etacBox)`, and asymmetric support `(rNeg, rPos)`. -/
structure FinitePanelStep where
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

def FinitePanelStep.lastFrame (st : FinitePanelStep) : FiniteGeomFrame :=
  FiniteGeomFrame.last st.f0 st.fRest

def FinitePanelStep.Rmax (st : FinitePanelStep) : ℚ :=
  max st.rNeg st.rPos

def FinitePanelStep.cell (st : FinitePanelStep) : Floor47Cell :=
  let last := st.lastFrame
  ⟨st.pl, st.pu, st.D, last.theta, last.al, last.bl, st.Rmax⟩

/-- Intersects `momentCellAt st.cell st.sqrtCert` with `(rlBox, ruBox, McBox, etacBox)`. -/
def FinitePanelStep.moment (st : FinitePanelStep) : CentralMomentCell :=
  let m0 := momentCellAt st.cell st.sqrtCert
  let rmin := max m0.rmin st.rlBox
  let Rho := min m0.Rho st.ruBox
  let M := min m0.M st.McBox
  let glDef := (316 / 100 : ℚ) * rmin - 3 - st.D
  let gl := max m0.gl glDef
  let gu := min m0.gu Rho
  let g := max (-gl) gu
  let gammaL := max 0 (max gl (-gu))
  let m4Lo := max (rmin ^ 2) (1 + gammaL ^ 2)
  let eta := min m0.eta (min st.etacBox (st.Rmax * M))
  let j1Lo := m0.ulo - (max (m0.rmin ^ 2) (1 + (max 0 (max m0.gl (-m0.gu))) ^ 2) - 3) / 6
  let j1Hi := m0.uhi - (m0.M - 3) / 6
  let ulo := max (-M / 6) j1Lo + (m4Lo - 3) / 6
  let uhi := min (M / 2) j1Hi + (M - 3) / 6
  { m0 with
    rmin := rmin, Rho := Rho, M := M, gl := gl, gu := gu, g := g,
    eta := eta, ulo := ulo, uhi := uhi }

def FinitePanelStep.P0 (st : FinitePanelStep) : ℚ :=
  let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - st.pu)
    (st.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
  (6 + 2 * (3162277660 / 1000000000 : ℚ)) * st.sqrtCert.thetaThreeHalves /
    st.sqrtCert.sHi_hi * dist ^ 2

def FinitePanelStep.c0 (st : FinitePanelStep) : ℚ :=
  4097 / 10000 + st.K / (st.N : ℚ)

def FinitePanelStep.c1 (st : FinitePanelStep) : ℚ :=
  min st.cap (40974 / 100000 + st.raw / ((st.N : ℚ) * st.moment.rmin))

def FinitePanelStep.cSplit (st : FinitePanelStep) : ℚ :=
  40974 / 100000 + st.K / (st.N : ℚ)

def FinitePanelStep.cCorners (st : FinitePanelStep) : List ℚ :=
  if st.c0 < st.cSplit ∧ st.cSplit < st.c1 then [st.c0, st.cSplit, st.c1]
  else [st.c0, st.c1]

def FinitePanelStep.cornersCheck (st : FinitePanelStep) : Bool :=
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

def FinitePanelStep.rNegNext (st : FinitePanelStep) : ℚ :=
  match st.rNegNext40 with
  | none => st.rNeg
  | some (R40, _, _) => (R40 : ℚ) / 40

def FinitePanelStep.rPosNext (st : FinitePanelStep) : ℚ :=
  match st.rPosNext40 with
  | none => st.rPos
  | some (R40, _, _) => (R40 : ℚ) / 40

/-- Full validity check for a single `FinitePanelStep` given `(alInit, blInit)`,
`(tbl, cRay, S, e, q)`, and optional HIGH cap `hcCapOpt`. -/
def FinitePanelStep.validWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (alInit blInit : ℚ) (st : FinitePanelStep) : Bool :=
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
  decide (5 ≤ st.N ∧ 0 ≤ st.K ∧ 2 ≤ st.Rmax ∧ 0 < st.rNeg ∧ 0 < st.rPos ∧
    st.D < (3162 / 1000 : ℚ) - 1 ∧
    st.env.pl = st.pl ∧ st.env.pu = st.pu ∧ st.env.D = st.D ∧
    0 < st.f0.al ∧ st.f0.al ≤ alInit ∧ 0 < st.f0.bl ∧ st.f0.bl ≤ blInit ∧
    0 < vPrice0 ∧ st.D - st.env.reserve ≤ vPrice0 * st.f0.theta ∧
    (st.f0.inward = 1 ∨ st.D ≤ 4 * min st.f0.al st.f0.bl * st.f0.inward) ∧
    1 ≤ st.rlBox ∧ 1 ≤ st.McBox ∧ 1 ≤ st.etacBox) &&
  FiniteGeomFrame.accepted st.env st.rNeg st.rPos st.f0 st.fRest &&
  sqrtValidAt { st.cell with theta := min last.theta (1 / 3) } st.sqrtCert &&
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

/-- Full validity check for a single `FinitePanelStep` given `(alInit, blInit)` and `(tbl, cRay, S, e, q)`. -/
def FinitePanelStep.valid (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (alInit blInit : ℚ) (st : FinitePanelStep) : Bool :=
  st.validWithHCap tbl cRay S e q none alInit blInit

/-- Zero-step fast exclusion on `[pl, pu]` (by reserve, `theta`-reserve `P0`, `rmin > ruBox`,
`gl > gu`, `M < m4Lo`, `uhi < ulo`, or `c1 < c0`) without needing Fourier or 4-corner evaluation. -/
structure FiniteQuickExcludeCert where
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
  McBox : ℚ
  env : CentralGeomEnv
  fOpt : Option (FiniteGeomFrame × List (FiniteGeomFrame × Bool) × CentralSqrtCert)
deriving DecidableEq, Repr

def FiniteQuickExcludeCert.valid (alInit blInit : ℚ) (qe : FiniteQuickExcludeCert) : Bool :=
  qe.env.Valid &&
  decide (5 ≤ qe.N ∧ 0 ≤ qe.K ∧ 0 < qe.rNeg ∧ 0 < qe.rPos ∧ 2 ≤ max qe.rNeg qe.rPos ∧
    qe.D < (3162 / 1000 : ℚ) - 1 ∧
    qe.env.pl = qe.pl ∧ qe.env.pu = qe.pu ∧ qe.env.D = qe.D ∧
    1 ≤ qe.rlBox ∧ 0 ≤ qe.raw ∧ qe.raw ≤ (2 / 5 : ℚ) * (qe.N : ℚ)) &&
  match qe.fOpt with
  | none =>
    let base0 := min (3 * (3162277660 / 1000000000 + 1) * blInit)
      (3 * (3162277660 / 1000000000 + 3) * alInit)
    decide (0 < alInit ∧ 0 < blInit ∧ (3 / 2 : ℚ) * qe.env.reserve ≤ base0 ∧ qe.D < qe.env.reserve)
  | some (f0, fRest, sqC) =>
    let base0 := min (3 * (3162277660 / 1000000000 + 1) * f0.bl)
      (3 * (3162277660 / 1000000000 + 3) * f0.al)
    let vPrice0 := base0 - (3 / 2 : ℚ) * qe.env.reserve
    let last := FiniteGeomFrame.last f0 fRest
    let baseL := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
      (3 * (3162277660 / 1000000000 + 3) * last.al)
    let Rmax := max qe.rNeg qe.rPos
    let cell : Floor47Cell := ⟨qe.pl, qe.pu, qe.D, last.theta, last.al, last.bl, Rmax⟩
    decide (0 < f0.al ∧ f0.al ≤ alInit ∧ 0 < f0.bl ∧ f0.bl ≤ blInit ∧
      0 < vPrice0 ∧ qe.D - qe.env.reserve ≤ vPrice0 * f0.theta ∧
      (f0.inward = 1 ∨ qe.D ≤ 4 * min f0.al f0.bl * f0.inward)) &&
    FiniteGeomFrame.accepted qe.env qe.rNeg qe.rPos f0 fRest &&
    (decide ((3 / 2 : ℚ) * qe.env.reserve ≤ baseL ∧ qe.D < qe.env.reserve) ||
     decide (last.al > sqC.vNeg ∧ 0 ≤ sqC.vNeg ∧ (qe.pu / (1 - qe.pu)) ≤ sqC.vNeg ^ 2) ||
     decide (last.bl > sqC.vPos ∧ 0 ≤ sqC.vPos ∧ ((1 - qe.pl) / qe.pl) ≤ sqC.vPos ^ 2) ||
     (sqrtValidAt cell sqC &&
      decide (last.theta ≤ 1 / 3) &&
      (let m0 := momentCellAt cell sqC
       let rmin := max m0.rmin qe.rlBox
       let Rho := min m0.Rho qe.ruBox
       let M := min m0.M qe.McBox
       let gl := max m0.gl ((316 / 100 : ℚ) * rmin - 3 - qe.D)
       let gu := min m0.gu Rho
       let gammaL := max 0 (max gl (-gu))
       let m4Lo := max (rmin ^ 2) (1 + gammaL ^ 2)
       let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - qe.pu)
         (qe.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
       let p0 := (6 + 2 * (3162277660 / 1000000000 : ℚ)) * sqC.thetaThreeHalves /
         sqC.sHi_hi * dist ^ 2
       let c0 := 4097 / 10000 + qe.K / (qe.N : ℚ)
       let c1 := min qe.cap (40974 / 100000 + qe.raw / ((qe.N : ℚ) * rmin))
       decide (qe.D < p0 ∨ Rho < rmin ∨ gu < gl ∨ M < m4Lo ∨ c1 < c0))))

/-- Certified terminal outcome of a `FinitePanelStep` chain on `[pl, pu]`. -/
inductive FinitePanelOutcome where
  | exclude
  | toCount (Hminus Hplus : URat) (lamMax d0Max alMin blMin betaMax rhoMax : URat)
      (rNegU rPosU : URat) (quads : List FiniteQuadSpec)
deriving DecidableEq, Repr

/-- Checks `Bp ≤ 2 * Qex * Hplus` and `A - reb + Bp * Hplus - Qex * Hplus^2 < (997/15000) * N * reserve`
on positive thresholds (and symmetrically `Hminus` on negative thresholds) across all `(c', r')` corners. -/
def checkSignedThresholdGates (st : FinitePanelStep) (Hminus Hplus : ℚ) : Bool :=
  let m := st.moment
  let p0 := st.P0
  let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
  let rhs := (997 / 15000 : ℚ) * (st.N : ℚ) * st.env.reserve
  let checkOne (c' r' : ℚ) : Bool :=
    let A := st.kF + c' * finiteConstATightQ st.cell st.sqrtCert m p0 r'
    let Qno := centralCurvatureNoExtraQ m phiLo c' r'
    let Qex := Qno + extraPhaseCurvatureAtQ st.raw st.N st.D r'
    let Bp := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF true c'
    let Bn := centralLinearQ m st.kNegCap st.kPosCap phiLo st.sF false c'
    let reb := max st.K ((st.N : ℚ) * (c' - 40974 / 100000)) * r'
    decide (0 ≤ Hplus ∧ 0 ≤ Hminus ∧
      Bp ≤ 2 * Qex * Hplus ∧ A - reb + Bp * Hplus - Qex * Hplus ^ 2 < rhs ∧
      Bn ≤ 2 * Qex * Hminus ∧ A - reb + Bn * Hminus - Qex * Hminus ^ 2 < rhs)
  st.cCorners.all fun c' => checkOne c' m.rmin && checkOne c' m.Rho

/-- Maximum of `dA + df * v - dQ * v^2` over `v ∈ [0, U]` (`0 ≤ U`). -/
def maxQuadDiffOnIccZero (dA df dQ U : ℚ) : ℚ :=
  let endMax := max dA (dA + df * U - dQ * U ^ 2)
  if 0 < dQ then
    let vStar := df / (2 * dQ)
    if 0 < vStar ∧ vStar < U then max endMax (dA + df * vStar - dQ * vStar ^ 2)
    else endMax
  else endMax

/-- Outcome check on the terminal `FinitePanelStep` of a panel chain. -/
def FinitePanelStep.checkOutcome (st : FinitePanelStep) : FinitePanelOutcome → Bool
  | .exclude =>
    let last := st.lastFrame
    let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
      (3 * (3162277660 / 1000000000 + 3) * last.al)
    decide (st.WNext < (st.N : ℚ) * st.env.reserve ∧ (3 / 2 : ℚ) * st.env.reserve ≤ base)
  | .toCount Hminus Hplus lamMax d0Max alMin blMin betaMax rhoMax rNegU rPosU quads =>
    let last := st.lastFrame
    let m := st.moment
    let p0 := st.P0
    let phiLo := (39886 / 100000 : ℚ) * (1 - 5 * st.raw / (2 * (st.N : ℚ)))
    let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
      (3 * (3162277660 / 1000000000 + 3) * last.al)
    let vPrice := base - (3 / 2 : ℚ) * st.env.reserve
    let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
    let corners := st.cCorners.flatMap (fun c' => [(c', m.rmin), (c', m.Rho)])
    Hminus.valid && Hplus.valid && lamMax.valid && d0Max.valid &&
    alMin.pos && blMin.pos && betaMax.valid && rhoMax.pos && rNegU.pos && rPosU.pos &&
    quads.all FiniteQuadSpec.valid &&
    checkSignedThresholdGates st (uratToRat Hminus) (uratToRat Hplus) &&
    decide ((3 / 2 : ℚ) * st.env.reserve ≤ base ∧ 0 < vPrice ∧ 0 < iPrice ∧
      st.WNext ≥ (st.N : ℚ) * st.env.reserve ∧
      st.sqrtCert.sHi * (st.WNext - (st.N : ℚ) * st.env.reserve) /
        (vPrice * (1 - last.theta)) ≤ uratToRat lamMax ∧
      (st.WNext - (st.N : ℚ) * st.env.reserve) / ((st.N : ℚ) * iPrice) ≤ uratToRat d0Max ∧
      uratToRat alMin ≤ last.al ∧ uratToRat blMin ≤ last.bl ∧
      max (-m.betaLo) m.betaHi ≤ uratToRat betaMax ∧
      m.Rho ≤ uratToRat rhoMax ∧
      st.rNegNext ≤ uratToRat rNegU ∧ st.rPosNext ≤ uratToRat rPosU ∧
      corners.length = quads.length) &&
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

/-- Multi-step panel certificate on `[pl, pu]`: either a zero-step `FiniteQuickExcludeCert`,
a multi-step contraction followed by `FiniteQuickExcludeCert` (`chainQuickExclude`), or
a non-empty chain of `FinitePanelStep`s ending in a `FinitePanelOutcome`. -/
inductive FinitePanelCert where
  | quickExclude (qe : FiniteQuickExcludeCert)
  | chainQuickExclude (steps : List FinitePanelStep) (qe : FiniteQuickExcludeCert)
  | chain (steps : List FinitePanelStep) (finalStep : FinitePanelStep) (outcome : FinitePanelOutcome)
deriving DecidableEq, Repr

/-- Running rational state carried across steps of a `FinitePanelCert` chain. -/
structure PanelCarry where
  rlBox : ℚ
  ruBox : ℚ
  McBox : ℚ
  etacBox : ℚ
  rNeg : ℚ
  rPos : ℚ
  D : ℚ
  raw : ℚ
  al : ℚ
  bl : ℚ
deriving DecidableEq, Repr

def initPanelCarry (rNeg0 rPos0 : ℚ) (exp : PanelBoxExport) : PanelCarry :=
  { rlBox := uratToRat exp.rlLo
    ruBox := uratToRat exp.ruHi
    McBox := uratToRat exp.McHi
    etacBox := uratToRat exp.etacHi
    rNeg := rNeg0
    rPos := rPos0
    D := uratToRat exp.dHi
    raw := uratToRat exp.rawHi
    al := uratToRat exp.alLo
    bl := uratToRat exp.blLo }

def stepPanelCarryWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry)
    (st : FinitePanelStep) : Option PanelCarry :=
  if st.validWithHCap tbl cRay S e q hcCapOpt cur.al cur.bl &&
     decide (st.N = N ∧ st.K = K ∧ st.cap = cap ∧ st.pl = pl ∧ st.pu = pu ∧
       cur.rNeg ≤ st.rNeg ∧ cur.rPos ≤ st.rPos ∧ cur.D ≤ st.D ∧ cur.raw ≤ st.raw ∧
       st.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ st.ruBox ∧
       cur.McBox ≤ st.McBox ∧ cur.etacBox ≤ st.etacBox) then
    some {
      rlBox := max cur.rlBox st.moment.rmin
      ruBox := min cur.ruBox st.moment.Rho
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

def stepPanelCarry (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry) (st : FinitePanelStep) : Option PanelCarry :=
  stepPanelCarryWithHCap tbl cRay S e q none N K cap pl pu cur st

def foldPanelStepListWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry) :
    List FinitePanelStep → Option PanelCarry
  | [] => some cur
  | st :: rest =>
    match stepPanelCarryWithHCap tbl cRay S e q hcCapOpt N K cap pl pu cur st with
    | none => none
    | some next => foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu next rest

def foldPanelStepList (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry) (steps : List FinitePanelStep) :
    Option PanelCarry :=
  foldPanelStepListWithHCap tbl cRay S e q none N K cap pl pu cur steps

/-- Validates `cert : FinitePanelCert` on `[pl, pu]` given `Box4` panel exports `exp : PanelBoxExport`
and optional HIGH cap `hcCapOpt`. -/
def checkFinitePanelCertWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap pl pu rNeg0 rPos0 : ℚ) (exp : PanelBoxExport) :
    FinitePanelCert → Bool
  | .quickExclude qe =>
    qe.valid (uratToRat exp.alLo) (uratToRat exp.blLo) &&
    decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
      rNeg0 ≤ qe.rNeg ∧ rPos0 ≤ qe.rPos ∧
      uratToRat exp.dHi ≤ qe.D ∧ uratToRat exp.rawHi ≤ qe.raw ∧
      qe.rlBox ≤ uratToRat exp.rlLo ∧ uratToRat exp.ruHi ≤ qe.ruBox ∧
      uratToRat exp.McHi ≤ qe.McBox)
  | .chainQuickExclude steps qe =>
    match foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => false
    | some cur =>
      qe.valid cur.al cur.bl &&
      decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
        cur.rNeg ≤ qe.rNeg ∧ cur.rPos ≤ qe.rPos ∧
        cur.D ≤ qe.D ∧ cur.raw ≤ qe.raw ∧
        qe.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ qe.ruBox ∧
        cur.McBox ≤ qe.McBox)
  | .chain steps finalStep outcome =>
    match foldPanelStepListWithHCap tbl cRay S e q hcCapOpt N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => false
    | some cur =>
      finalStep.validWithHCap tbl cRay S e q hcCapOpt cur.al cur.bl &&
      decide (finalStep.N = N ∧ finalStep.K = K ∧ finalStep.cap = cap ∧
        finalStep.pl = pl ∧ finalStep.pu = pu ∧
        cur.rNeg ≤ finalStep.rNeg ∧ cur.rPos ≤ finalStep.rPos ∧
        cur.D ≤ finalStep.D ∧ cur.raw ≤ finalStep.raw ∧
        finalStep.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ finalStep.ruBox ∧
        cur.McBox ≤ finalStep.McBox ∧ cur.etacBox ≤ finalStep.etacBox) &&
      finalStep.checkOutcome outcome

/-- Validates `cert : FinitePanelCert` on `[pl, pu]` given `Box4` panel exports `exp : PanelBoxExport`. -/
def checkFinitePanelCert (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (N : ℕ) (K cap pl pu rNeg0 rPos0 : ℚ) (exp : PanelBoxExport) (cert : FinitePanelCert) : Bool :=
  checkFinitePanelCertWithHCap tbl cRay S e q none N K cap pl pu rNeg0 rPos0 exp cert

/-- Single entry in a contiguous probability-panel cover over `[pStart, pEnd]`, linking `[pl, pu]`
to its enclosing `1 / 100` `Box4` export panel `boxPanelIdx` (`[pl, pu] ⊆ [j/100, (j+1)/100]`). -/
structure FinitePanelEntry where
  pl : ℚ
  pu : ℚ
  boxPanelIdx : ℕ
  cert : FinitePanelCert
deriving DecidableEq, Repr

/-- Validates one `FinitePanelEntry` against `panelExports` with optional HIGH cap `hcCapOpt`. -/
def checkFinitePanelEntryWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (N : ℕ) (K cap rNeg0 rPos0 : ℚ)
    (panelExports : List (Nat × PanelBoxExport)) (en : FinitePanelEntry) : Bool :=
  decide (en.boxPanelIdx < 100 ∧
    (en.boxPanelIdx : ℚ) / 100 ≤ en.pl ∧ en.pl < en.pu ∧
    en.pu ≤ ((en.boxPanelIdx + 1 : ℕ) : ℚ) / 100) &&
  match lookupPanelExport en.boxPanelIdx panelExports with
  | none => false
  | some exp =>
    exp.valid &&
    checkFinitePanelCertWithHCap tbl cRay S e q hcCapOpt N K cap en.pl en.pu rNeg0 rPos0 exp en.cert

/-- Validates one `FinitePanelEntry` against `panelExports`. -/
def checkFinitePanelEntry (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (N : ℕ) (K cap rNeg0 rPos0 : ℚ) (panelExports : List (Nat × PanelBoxExport))
    (en : FinitePanelEntry) : Bool :=
  checkFinitePanelEntryWithHCap tbl cRay S e q none N K cap rNeg0 rPos0 panelExports en

/-- Contiguous closed-interval cover check across `[curPu, pEnd]` (matching `cellListCovers`). -/
def panelEntriesCoverAux (curPu pEnd : ℚ) : List FinitePanelEntry → Bool
  | [] => decide (pEnd ≤ curPu)
  | en :: rest => decide (en.pl = curPu) && panelEntriesCoverAux en.pu pEnd rest

/-- Complete verifier for a contiguous probability cover `entries` of `[pStart, pEnd]`
using the `panelExports` certified by `ch : FiniteInitChainSpec` and optional `hcCapOpt`. -/
def checkFinitePanelCoverWithHCap (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (hcCapOpt : Option URat) (ch : FiniteInitChainSpec) (pStart pEnd : ℚ)
    (entries : List FinitePanelEntry) : Bool :=
  match entries with
  | [] => false
  | first :: rest =>
    decide (first.pl ≤ pStart ∧ pStart ≤ pEnd) &&
    panelEntriesCoverAux first.pu pEnd rest &&
    entries.all (checkFinitePanelEntryWithHCap tbl cRay S e q hcCapOpt ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos) ch.panelExports)

/-- Complete verifier for a contiguous probability cover `entries` of `[pStart, pEnd]`
using the `panelExports` certified by `ch : FiniteInitChainSpec`. -/
def checkFinitePanelCover (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat)
    (ch : FiniteInitChainSpec) (pStart pEnd : ℚ) (entries : List FinitePanelEntry) : Bool :=
  match entries with
  | [] => false
  | first :: rest =>
    decide (first.pl ≤ pStart ∧ pStart ≤ pEnd) &&
    panelEntriesCoverAux first.pu pEnd rest &&
    entries.all (checkFinitePanelEntry tbl cRay S e q ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos) ch.panelExports)

end FiniteAcq
end BerryEsseen
