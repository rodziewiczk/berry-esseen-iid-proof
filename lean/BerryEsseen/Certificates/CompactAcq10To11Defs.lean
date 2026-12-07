module

public import BerryEsseen.Certificates.FiniteAcqDefs

/-!
# Compact Acquisition Certificate Definitions for `n ∈ {10, 11}` (`CompactAcq10To11Defs`)

Adapts the `FiniteAcq` conservation-initializer (`Box4`) and probability-panel resource definitions
to `n ∈ {10, 11}` (`5 ≤ N`) with an externally certified whole-band high-frequency cap `hcHi : SInt`
(`√n * fourierHighIntegral P n ≤ hcHi.toReal`, supplied by `CompactHigh10To11`):

1. `pairedLowWithHighCapDI`: evaluates the paired Pearson low-frequency triple `(L0, LH, L2)` via
   `pairedCancelBoundDI` and combines it with `hcHi` under the `212 / 333` (`> 2 / π`) prefactor,
   requiring **no** central-gap hypothesis (so paired cancellation applies from Stage 0 onward).
2. `evalBox4PreFourierDI` / `evalBox4PostFourierDI` / `evalBox4WithHighCapDI` and
   `checkInitChainWithHighCap`: `5 ≤ N` `Box4` conservation-contraction stages and `100`-panel
   exports parameterized by `hcHi : SInt`.
3. `PanelFourier1011`, `PanelStep1011`, `FiniteQuickExcludeCert.valid1011`, `PanelCert1011`,
   `PanelEntry1011`, `checkPanelCover1011`, `checkSharpPanelEntry1011Discharged`, and
   `checkSharpPanelCover1011Discharged` (supporting asymmetric geometry support radii `rNeg, rPos`
   below `2` while maintaining `2 ≤ base.Rmax` on `Floor47Cell`).
-/

@[expose] public section

namespace BerryEsseen
namespace FiniteAcq

open Floor40CentralCoarse Floor47CellEngine

/-- Point `DInterval` wrapper local to `CompactAcq10To11`. -/
@[inline] def ptCA (x : SInt) : DInterval := ⟨x, x⟩

/-- Paired Pearson low-frequency evaluator combined with an externally certified high-frequency
bound `hcHi : SInt` (`0 ≤ hcHi.toReal` and `√n * fourierHighIntegral P n ≤ hcHi.toReal`) at floor
`N ≥ 5`, without requiring any central support gap. -/
def pairedLowWithHighCapDI (N : Nat) (RmaxI : DInterval)
    (McS etacS glS guS hcHi : SInt) : Option (SInt × SInt) :=
  let oneI := DInterval.ofNat 1
  let twoI := DInterval.ofNat 2
  let halfI := DInterval.ofURat ⟨1, 2⟩
  let g0 : Bool :=
    Nat.ble 5 N && RmaxI.posGuard && SInt.ble SInt.zero hcHi &&
    SInt.ble oneI.lo McS && SInt.blt McS (DInterval.ofNat 3).lo &&
    SInt.ble SInt.zero etacS && SInt.ble glS guS
  cond g0
    (Option.bind (DInterval.sqrtChecked (DInterval.sub (ptCA McS) oneI)) fun sqMcM1 =>
      let gammaLS := SInt.maxZero (SInt.max glS (SInt.negate guS))
      let gRawS := SInt.max (SInt.absVal glS) (SInt.absVal guS)
      let gS := SInt.min gRawS sqMcM1.hi
      let g2I := DInterval.sq (ptCA gS)
      let gammaL2I := DInterval.sq (ptCA gammaLS)
      let rgDiffI := DInterval.sub RmaxI (ptCA gS)
      let g1 : Bool :=
        SInt.blt g2I.hi twoI.lo &&
        SInt.blt (DInterval.mulNat 2 (ptCA gS)).hi RmaxI.lo &&
        SInt.ble (DInterval.add oneI gammaL2I).lo McS &&
        rgDiffI.posGuard
      cond g1
        (let aStarI := DInterval.divNat (DInterval.sub twoI (ptCA gammaL2I.lo)) 24
         let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 (ptCA McS))
         let tqI := DInterval.divPos tenSub2M (DInterval.mulNat 2 rgDiffI)
         let tStarI : DInterval := ⟨SInt.min gS tqI.lo, SInt.min gS tqI.hi⟩
         let zLinHi := (DInterval.add (ptCA etacS) (DInterval.mulNat 10 (ptCA gS))).hi
         let zQuadHi := (DInterval.sub
           (DInterval.add (DInterval.mul RmaxI (DInterval.sub (ptCA McS) oneI))
             (DInterval.mul tenSub2M tStarI))
           (DInterval.mul rgDiffI (DInterval.sq tStarI))).hi
         let ZS := (DInterval.divNat (ptCA (SInt.maxZero (SInt.min zLinHi zQuadHi))) 120).hi
         let m1mG2Hi := SInt.maxZero (DInterval.sub (DInterval.sub (ptCA McS) oneI) (ptCA gammaL2I.lo)).hi
         let zLCand := (DInterval.divNat
           (DInterval.sub
             (DInterval.sub (DInterval.mulNat 8 (ptCA gammaLS)) (DInterval.pow (ptCA gammaLS) 3))
             (DInterval.mul (DInterval.add RmaxI (DInterval.mulNat 2 (ptCA gammaLS))) (ptCA m1mG2Hi)))
           120).lo
         let zLS := SInt.max (SInt.negate ZS) zLCand
         let zUS := ZS
         let cLS := SInt.maxZero
           (DInterval.divNat (DInterval.mul (DInterval.sub (DInterval.ofNat 3) (ptCA McS)) (ptCA gammaLS)) 144).lo
         let cUS := (DInterval.divNat
           (DInterval.mul (DInterval.sub twoI (ptCA gammaL2I.lo)) (ptCA gS)) 144).hi
         let g2 : Bool := SInt.ble zLS zUS && SInt.ble cLS cUS
         cond g2
           (Option.bind (pairedCancelBoundDI zLS cLS) fun j00 =>
            Option.bind (pairedCancelBoundDI zLS cUS) fun j01 =>
            Option.bind (pairedCancelBoundDI zUS cLS) fun j10 =>
            Option.bind (pairedCancelBoundDI zUS cUS) fun j11 =>
            let ratN := DInterval.ofURat ⟨N, Nat.sub N 1⟩
            Option.bind (DInterval.sqrtChecked ratN) fun sqRatN =>
            Option.bind (DInterval.sqrtCheckedPos (DInterval.ofNat N)) fun sqrtNI =>
              let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
              let b0I := DInterval.divNat
                (DInterval.mul (DInterval.sub (DInterval.ofNat 45) (ptCA McS))
                  (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
              let denL2A := DInterval.mulNat 2 (DInterval.sq (ptCA a0I.lo))
              let denL2B := DInterval.mulNat 2 (DInterval.pow (ptCA b0I.lo) 3)
              let g3 : Bool := a0I.posGuard && b0I.posGuard && denL2A.posGuard && denL2B.posGuard
              cond g3
                (let juS := SInt.max (SInt.max j00 j01) (SInt.max j10 j11)
                 let fNI := DInterval.mul ratN (ptCA sqRatN.hi)
                 let iUI := DInterval.ofURat ⟨251, 200⟩
                 let l0T1 := DInterval.mul fNI (ptCA juS)
                 let l0In := DInterval.add
                   (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul aStarI (DInterval.pow (ptCA gS) 3))) 48)
                   (DInterval.divNat (DInterval.mulNat 35 (DInterval.mul (ptCA ZS) g2I)) 24)
                 let l0T2 := DInterval.mul (DInterval.divNat (DInterval.mul fNI iUI) (Nat.sub N 1)) l0In
                 let l0T3 := DInterval.mul (DInterval.ofURat ⟨251, 17280⟩) (DInterval.pow (ptCA gS) 3)
                 let l0Hi := (DInterval.add (DInterval.add l0T1 l0T2) l0T3).hi
                 let m6_1 := (DInterval.mul RmaxI (ptCA etacS)).hi
                 let m6_2 := (DInterval.add
                   (DInterval.add oneI (DInterval.add (DInterval.mulNat 3 g2I) (DInterval.sq g2I)))
                   (DInterval.mul
                     (DInterval.add
                       (DInterval.add (DInterval.sq RmaxI) (DInterval.mulNat 2 (DInterval.mul RmaxI (ptCA gS))))
                       (DInterval.add (DInterval.mulNat 3 g2I) twoI))
                     (ptCA m1mG2Hi))).hi
                 let m6S := SInt.maxZero (SInt.min m6_1 m6_2)
                 let e6I := DInterval.add
                   (DInterval.add (DInterval.divNat (ptCA m6S) 720) (DInterval.divNat g2I 72))
                   (DInterval.divNat (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
                 let b6I := DInterval.add aStarI
                   (DInterval.add (DInterval.divNat (ptCA ZS) 2) (DInterval.divNat e6I 4))
                 let l2Hi := (DInterval.add (DInterval.divPos e6I denL2A)
                   (DInterval.divPos (DInterval.sq b6I) denL2B)).hi
                 let kfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
                   (DInterval.add (ptCA (SInt.add l0Hi hcHi))
                     (DInterval.divPos (ptCA l2Hi) (ptCA sqrtNI.lo)))).hi
                 let lhIn := DInterval.add aStarI
                   (DInterval.divNat (DInterval.mulNat 5 (DInterval.mul (ptCA ZS) (ptCA gS)))
                     (Nat.mul 2 (Nat.sub N 1)))
                 let lhHi := (DInterval.add (DInterval.mul (DInterval.mul fNI iUI) lhIn)
                   (DInterval.mul (DInterval.ofURat ⟨251, 4800⟩) g2I)).hi
                 let sfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptCA lhHi)).hi
                 some (kfHi, sfHi))
                none)
           none)
        none)
    none

/-- Intermediate active-cell bundle produced by `evalBox4PreFourierDI`. -/
structure Box4ActivePre where
  plS : SInt
  puS : SInt
  mlS : SInt
  muS : SInt
  rlS : SInt
  ruS : SInt
  blS : SInt
  buS : SInt
  glS : SInt
  guS : SInt
  bsu0S : SInt
  bsu1S : SInt
  McS : SInt
  etacS : SInt
  gapEpOpt : Option GenGapEndpoints
  ko : GenBoxKOmegaUnlic

/-- Outcome of `evalBox4PreFourierDI`. -/
inductive Box4PreResult where
  | empty : Box4PreResult
  | active (pre : Box4ActivePre) : Box4PreResult
  | fail : Box4PreResult

/-- Moment, Hankel, Gram, Pearson, central-gap, and `ko` pre-Fourier stage of `Box4` evaluation
at floor `N ≥ 5`. -/
def evalBox4PreFourierDI (N : Nat) (KI RnegI RposI RmaxI : DInterval) (c0Lo : SInt)
    (dInOpt : Option SInt) (box : Box4) : Box4PreResult :=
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
                        let gammaLPearS := SInt.maxZero (SInt.max glS (SInt.negate guS))
                        let pearLoS := (DInterval.add oneI (DInterval.sq (ptFA gammaLPearS))).lo
                        if SInt.blt McS oneI.lo || SInt.blt McS gramLoS || SInt.blt McS pearLoS then .empty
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
                              if SInt.blt ko.kHiS ko.kLoS || SInt.blt ko.uhiS ko.uloS then .empty
                              else
                                .active {
                                  plS := plS, puS := puS, mlS := mlS, muS := muS,
                                  rlS := rlS, ruS := ruS, blS := blS, buS := buS,
                                  glS := glS, guS := guS, bsu0S := bsu0S, bsu1S := bsu1S,
                                  McS := McS, etacS := etacS, gapEpOpt := gapEpOpt, ko := ko
                                }

/-- Single-corner evaluation for `Box4` at floor `N ≥ 5`. -/
def evalBoxOneCorner1011 (N : Nat) (KI : DInterval) (c40974Hi phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS AS kfS sfS : SInt) (cI : DInterval) : Option (SInt × SInt) :=
  let linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
  let linTot := SInt.add linHi sfS
  let qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
  let qbLo := SInt.add qLo qExtraS
  let gOk : Bool := SInt.blt SInt.zero qLo && SInt.blt SInt.zero qbLo
  cond gOk
    (let cAHi := SInt.max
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
     some (valC, budC))
    none

/-- All-corners `(c0Lo, splitI, ccapS)` evaluation for `Box4` at floor `N ≥ 5`. -/
def evalBoxAllCorners1011 (N : Nat) (KI splitI : DInterval)
    (c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS AS kfS sfS : SInt) : Option (SInt × SInt) :=
  Option.bind (evalBoxOneCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS
      kLoS kHiS uloS uhiS AS kfS sfS (ptFA c0Lo)) fun (v0, b0) =>
  Option.bind (evalBoxOneCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS
      kLoS kHiS uloS uhiS AS kfS sfS (ptFA ccapS)) fun (v1, b1) =>
    if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
      Option.bind (evalBoxOneCorner1011 N KI c40974Hi phloS rlS glTermS qExtraS
          kLoS kHiS uloS uhiS AS kfS sfS splitI) fun (vs, bs) =>
        some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
    else
      some (SInt.max v0 v1, SInt.max b0 b1)

/-- Post-Fourier `Box4` evaluation combining `sixthDI` + `hcHi` and unconditional
`pairedLowWithHighCapDI` (active on all stages including Stage 0) with licensed gap charges
and 2/3-corner maximization. -/
def evalBox4PostFourierDI (N : Nat) (hcHi : SInt) (KI RnegI RmaxI : DInterval)
    (c0Lo capHi : SInt) (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (pre : Box4ActivePre) : FiniteBoxEvalResult :=
  let oneI := DInterval.ofNat 1
  if !(Nat.ble 5 N && SInt.ble SInt.zero hcHi) then .fail
  else
    match DInterval.sqrtChecked (DInterval.sub (ptFA pre.McS) oneI),
          DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | some sqMcM1, some sqrtNI =>
      let gAbsHiS := SInt.min pre.ruS
        (SInt.min (SInt.max (SInt.absVal pre.glS) (SInt.absVal pre.guS)) sqMcM1.hi)
      match sixthDI N RmaxI (ptFA pre.McS) (ptFA gAbsHiS) (ptFA pre.etacS) with
      | none => .fail
      | some (l0Hi, lhHi, l2Hi) =>
        let vPl := (DInterval.mul (ptFA pre.plS) (DInterval.sub oneI (ptFA pre.plS))).lo
        let vPu := (DInterval.mul (ptFA pre.puS) (DInterval.sub oneI (ptFA pre.puS))).lo
        let evLo := (DInterval.mulNat 2 (ptFA (SInt.min vPl vPu))).lo
        let hcEff : SInt :=
          match pre.gapEpOpt with
          | some ep =>
            let dGapLo := SInt.add ep.Al0S ep.Bl0S
            if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
               SInt.blt SInt.zero evLo && SInt.blt SInt.zero dGapLo then
              let mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
              match highBestDI false N (ptFA pre.McS) (ptFA evLo) (ptFA dGapLo)
                  (ptFA mevHi) windowPoolURats with
              | some hcGap => SInt.min hcHi hcGap
              | none => hcHi
            else hcHi
          | none => hcHi
        let kfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
          (DInterval.add (ptFA (SInt.add l0Hi hcEff))
            (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
        let slopeHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptFA lhHi)).hi
        let pfOpt : Option (SInt × SInt) :=
          pairedLowWithHighCapDI N RmaxI pre.McS pre.etacS pre.glS pre.guS hcEff
        let wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
        let aUnlicFrom (chS : SInt) : SInt :=
          (DInterval.sub
            (DInterval.sub
              (DInterval.add (DInterval.add (ptDI002 pre.ko.bjS) (ptDI002 chS))
                (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
              (DInterval.divNat (ptDI002 pre.rlS) 2))
            pre.ko.lossValI).hi
        let licQuad : SInt × SInt × SInt × SInt :=
          match pre.gapEpOpt, dInOpt with
          | some ep, some dInS =>
            let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
            if wpI.posGuard && wmI.posGuard &&
               SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
               SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
              let dlowerNew := SInt.max pre.ko.dlowerBaseS ep.mqLoS
              let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS pre.rlS).hi
                (centralGapGAtRDI ep.AuS pre.ruS).hi
              let centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 pre.muS) (ptDI002 gMaxHi))
              let kpI := DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (ptDI002 pre.ruS) (ptDI002 ep.Bl0S)).hi))
              let kmI := DInterval.sq (DInterval.sub RnegI (ptDI002 pre.rlS))
              let tpS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu0S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
              let tmS := SInt.min
                (SInt.maxZero (DInterval.sub (ptDI002 pre.bsu1S)
                  (DInterval.mul (ptDI002 pre.mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
                (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
              let coeffCS := (DInterval.divNat
                (DInterval.mulNat 3 (ptDI002 (SInt.max (DInterval.divPos kpI wpI).hi
                  (DInterval.divPos kmI wmI).hi))) 8).hi
              let outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
              let outer2S := (DInterval.divNat
                (DInterval.mulNat 3
                  (DInterval.add (DInterval.mul kpI (ptDI002 tpS))
                    (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
              let chNew := SInt.min pre.ko.chargeUnlicS
                (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi
              let wLoS := (DInterval.add
                (DInterval.divNat
                  (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo)) (ptDI002 pre.rlS)) 2)
                (ptDI002 pre.glS)).lo
              let wHiS := (DInterval.add
                (DInterval.divNat
                  (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 pre.ruS)) 2)
                (ptDI002 pre.guS)).hi
              let leadHiS := (DInterval.mul ⟨pre.blS, pre.buS⟩ ⟨wLoS, wHiS⟩).hi
              let AcentralS := (DInterval.sub
                (DInterval.sub
                  (DInterval.add
                    (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
                      (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
                    (DInterval.divNat (DInterval.pow (ptDI002 pre.ruS) 3) 4))
                  (DInterval.divNat (ptDI002 pre.rlS) 2))
                pre.ko.lossValI).hi
              let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 pre.blS) 2) (ptDI002 coeffCS)).lo
              let dForPrice := if SInt.ble SInt.zero priceCentralS then dlowerNew else dInS
              let AcEffS := (DInterval.sub (ptDI002 AcentralS)
                (DInterval.mul (ptDI002 priceCentralS) (ptDI002 dForPrice))).hi
              (dlowerNew, SInt.min (aUnlicFrom chNew) AcEffS, ep.Al0S, ep.Bl0S)
            else
              (pre.ko.dlowerBaseS, aUnlicFrom pre.ko.chargeUnlicS, SInt.zero, SInt.zero)
          | _, _ =>
            (pre.ko.dlowerBaseS, aUnlicFrom pre.ko.chargeUnlicS, SInt.zero, SInt.zero)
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
                  (DInterval.divPos (ptFA numE.hi) (ptFA pre.rlS))).hi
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
                  (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA pre.rlS))
                  (DInterval.divNat (ptFA dInS) 15)
                if oneSub.posGuard && ceTerm.posGuard then
                  some (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo
                else none
              | _, _ => some SInt.zero
            match qExtraOpt with
            | none => .fail
            | some qExtraS =>
              let c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
              let splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
              let glTermS := SInt.min
                (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA pre.glS)) 2).lo
                (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA pre.glS)) 2).lo
              let evalAllCorners (kfS sfS : SInt) : Option (SInt × SInt) :=
                evalBoxAllCorners1011 N KI splitI c40974Hi c0Lo ccapS phloS pre.rlS glTermS qExtraS
                  pre.ko.kLoS pre.ko.kHiS pre.ko.uloS pre.ko.uhiS AS kfS sfS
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
                  (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA pre.rlS))).lo
                if SInt.blt peakBud SInt.zero && SInt.blt peakVal licBoundLo then .empty
                else
                  let dCellHi := (DInterval.mul
                    (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩)
                    (ptFA peakBud)).hi
                  .ok {
                    rawHi := peakVal, dHi := dCellHi,
                    plS := pre.plS, puS := pre.puS, rlS := pre.rlS, ruS := pre.ruS,
                    Al0S := Al0S, Bl0S := Bl0S, McS := pre.McS, etacS := pre.etacS
                  }
    | _, _ => .fail

/-- Complete `Box4` cell evaluator at floor `N ≥ 5` with external high-frequency cap `hcHi : SInt`. -/
def evalBox4WithHighCapDI (N : Nat) (hcHi : SInt) (KI RnegI RposI RmaxI : DInterval)
    (c0Lo capHi : SInt) (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (box : Box4) : FiniteBoxEvalResult :=
  match evalBox4PreFourierDI N KI RnegI RposI RmaxI c0Lo dInOpt box with
  | .empty => .empty
  | .fail => .fail
  | .active pre => evalBox4PostFourierDI N hcHi KI RnegI RmaxI c0Lo capHi rawInOpt dInOpt pre

/-- Recursively verifies an intermediate `FiniteInitTree4` with `hcHi`. -/
def checkInitTreeWithHighCap (N : Nat) (hcHi : SInt) (KI RnegI RposI RmaxI : DInterval)
    (c0Lo capHi : SInt) (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
    | .empty => true
    | .ok info => SInt.ble info.rawHi rawTargetS && SInt.ble info.dHi dTargetS
    | .fail => false
  | .split axis mid left right =>
    match box.splitAt axis mid with
    | none => false
    | some (bL, bR) =>
      checkInitTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt rawTargetS dTargetS bL left &&
      checkInitTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt rawTargetS dTargetS bR right

/-- Recursively verifies the final export `FiniteInitTree4` with `hcHi` against all `100` panels. -/
def checkInitExportTreeWithHighCap (N : Nat) (hcHi : SInt) (KI RnegI RposI RmaxI : DInterval)
    (c0Lo capHi : SInt) (rawInOpt : Option DInterval) (dInOpt : Option SInt)
    (rawTargetS dTargetS : SInt) (panelExports : List (Nat × PanelBoxExport))
    (box : Box4) : FiniteInitTree4 → Bool
  | .leafEmpty =>
    match evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
    | .empty => true
    | _ => false
  | .leafOk =>
    match evalBox4WithHighCapDI N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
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
      checkInitExportTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
        rawTargetS dTargetS panelExports bL left &&
      checkInitExportTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
        rawTargetS dTargetS panelExports bR right

/-- Validates a single `FiniteInitStageSpec` with `hcHi`. -/
def checkInitStageWithHighCap (N : Nat) (hcHi : SInt) (KI RnegI RposI RmaxI : DInterval)
    (c0Lo capHi : SInt) (root : Box4) (curRaw : Option URat) (curD : Option URat)
    (st : FiniteInitStageSpec) : Option (Option URat × Option URat) :=
  if !(st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) then none
  else
    let okRawIn : Option (Option DInterval) :=
      match st.rawIn, curRaw with
      | none, _ => some none
      | some rIn, some rCur =>
        if rIn.valid && rCur.valid && URat.leVal rCur rIn && uratFiveLeTwoN rIn N then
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
      if checkInitTreeWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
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

/-- Folds `checkInitStageWithHighCap` across a list of intermediate stages. -/
def checkInitStageListWithHighCap (N : Nat) (hcHi : SInt) (KI RnegI RposI RmaxI : DInterval)
    (c0Lo capHi : SInt) (root : Box4) (curRaw : Option URat) (curD : Option URat) :
    List FiniteInitStageSpec → Option (Option URat × Option URat)
  | [] => some (curRaw, curD)
  | st :: rest =>
    match checkInitStageWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi root curRaw curD st with
    | none => none
    | some (nextRaw, nextD) =>
      checkInitStageListWithHighCap N hcHi KI RnegI RposI RmaxI c0Lo capHi root nextRaw nextD rest

/-- Complete executable verifier for `FiniteInitChainSpec` at floor `N ≥ 5` with external
high-frequency cap `hcap : URat` (`hcHi = (DInterval.ofURat hcap).hi`). -/
def checkInitChainWithHighCap (hcap : URat) (ch : FiniteInitChainSpec) : Bool :=
  Nat.ble 5 ch.N && hcap.pos && ch.K.valid && ch.rNeg.pos && ch.rPos.pos && ch.cap.pos &&
  URat.leVal ⟨1, 1⟩ ch.rNeg && URat.leVal ⟨1, 1⟩ ch.rPos &&
  checkMomentRootBox ch.root &&
  ch.panelExports.all (fun (j, e) => Nat.blt j 100 && e.valid) &&
  (let hcHi := (DInterval.ofURat hcap).hi
   let KI := DInterval.ofURat ch.K
   let RnegI := DInterval.ofURat ch.rNeg
   let RposI := DInterval.ofURat ch.rPos
   let RmaxU := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
   let RmaxI := DInterval.ofURat RmaxU
   let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
   let capHi := (DInterval.ofURat ch.cap).hi
   match checkInitStageListWithHighCap ch.N hcHi KI RnegI RposI RmaxI c0Lo capHi
       ch.root none none ch.stages with
   | none => false
   | some (curRaw, curD) =>
     let fst := ch.finalStage
     if !(fst.rawTarget.valid && fst.dTarget.valid && uratFiveLeTwoN fst.rawTarget ch.N) then false
     else
       let okRawIn : Option (Option DInterval) :=
         match fst.rawIn, curRaw with
         | none, _ => some none
         | some rIn, some rCur =>
           if rIn.valid && rCur.valid && URat.leVal rCur rIn && uratFiveLeTwoN rIn ch.N then
             some (some (DInterval.ofURat rIn))
           else none
         | some _, none => none
       let okDIn : Option (Option SInt) :=
         match fst.dIn, curD with
         | none, _ => some none
         | some dIn, some dCur =>
           if dIn.valid && dCur.valid && URat.leVal dCur dIn then
             some (some (DInterval.ofURat dIn).hi)
           else none
         | some _, none => none
       match okRawIn, okDIn with
       | some rawInOpt, some dInOpt =>
         checkInitExportTreeWithHighCap ch.N hcHi KI RnegI RposI RmaxI c0Lo capHi
           rawInOpt dInOpt (DInterval.ofURat fst.rawTarget).lo (DInterval.ofURat fst.dTarget).lo
           ch.panelExports ch.root fst.tree
       | _, _ => false)

/-! ## Panel Resource Step, Quick-Exclude, and Cover Verifiers for `n ∈ {10, 11}` -/

/-- Fourier witness mode for a `PanelStep1011` using either an external high-frequency cap `hcHi : SInt`
or central-gap refined `FinitePanelFourierMode`. -/
inductive PanelFourier1011 where
  | paired (Rmax Mc etac : URat) (gl gu : SRat)
  | unpaired (Rmax Mc g etac : URat)
  | gapMode (mode : FinitePanelFourierMode)
deriving DecidableEq, Repr

/-- Checks `mode : PanelFourier1011` at floor `N ≥ 5` with external high-frequency cap `hcHi`
or central-gap parameters `(twoSLo, gapSum)`. -/
def checkPanelFourierWithHighCap (N : Nat) (hcHi : SInt)
    (R M eta gl gu twoSLo gapSum kF sF : ℚ) : PanelFourier1011 → Bool
  | .paired Rmax Mc etac glU guU =>
    Rmax.pos && Mc.pos && etac.pos && glU.valid && guU.valid && SInt.ble SInt.zero hcHi &&
    decide (R ≤ uratToRat Rmax ∧ M ≤ uratToRat Mc ∧ eta ≤ uratToRat etac ∧
      sratToRat glU ≤ gl ∧ gu ≤ sratToRat guU) &&
    match pairedLowWithHighCapDI N (DInterval.ofURat Rmax)
        (DInterval.ofURat Mc).hi (DInterval.ofURat etac).hi
        (DInterval.ofSRat glU).lo (DInterval.ofSRat guU).hi hcHi with
    | none => false
    | some (kfS, sfS) => sintLeRat kfS kF && sintLeRat sfS sF
  | .unpaired Rmax Mc gU etac =>
    Rmax.pos && Mc.pos && gU.valid && etac.pos && SInt.ble SInt.zero hcHi &&
    decide (R ≤ uratToRat Rmax ∧ M ≤ uratToRat Mc ∧
      max (-gl) gu ≤ uratToRat gU ∧ eta ≤ uratToRat etac) &&
    match sixthDI N (DInterval.ofURat Rmax) (DInterval.ofURat Mc)
            (DInterval.ofURat gU) (DInterval.ofURat etac),
          DInterval.sqrtCheckedPos (DInterval.ofNat N) with
    | some (l0Hi, lhHi, l2Hi), some sqrtNI =>
      let kfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩)
        (DInterval.add (ptFA (SInt.add l0Hi hcHi))
          (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
      let sfHi := (DInterval.mul (DInterval.ofURat ⟨212, 333⟩) (ptFA lhHi)).hi
      sintLeRat kfHi kF && sintLeRat sfHi sF
    | _, _ => false
  | .gapMode mode =>
    checkPanelFourierMode N R M eta gl gu twoSLo gapSum kF sF mode

/-- One conservation-contraction step on `[pl, pu]` at floor `N ≥ 5` with external `hcHi`,
allowing tight geometry support `(rNegGeom, rPosGeom)` below `2` while keeping `2 ≤ base.Rmax`. -/
structure PanelStep1011 where
  base : FinitePanelStep
  rNegGeom : ℚ
  rPosGeom : ℚ
  fourier1011 : PanelFourier1011
deriving DecidableEq, Repr

/-- Validity check for `PanelStep1011` given `(alInit, blInit)` and `(tbl, cRay, S, e, q, hcHi)`. -/
def PanelStep1011.valid (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat) (hcHi : SInt)
    (alInit blInit : ℚ) (st11 : PanelStep1011) : Bool :=
  let st := st11.base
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
      decide (m.Rho ≤ uratToRat rhoU ∧ -m.betaLo ≤ sratToRat bNegU) &&
      checkSignedSupportRayNegWithTable tbl cRay (DInterval.ofURat rhoU) S e q
        (DInterval.ofSRat bNegU) R40
  let rayPosOk : Bool :=
    match st.rPosNext40 with
    | none => true
    | some (R40, rhoU, bPosU) =>
      rhoU.pos && bPosU.valid &&
      decide (m.Rho ≤ uratToRat rhoU ∧ m.betaHi ≤ sratToRat bPosU) &&
      checkSignedSupportRayPosWithTable tbl cRay (DInterval.ofURat rhoU) S e q
        (DInterval.ofSRat bPosU) R40
  st.env.Valid &&
  decide (5 ≤ st.N ∧ 0 ≤ st.K ∧ 2 ≤ st.Rmax ∧
    0 < st11.rNegGeom ∧ 0 < st11.rPosGeom ∧
    st11.rNegGeom ≤ st.rNeg ∧ st11.rPosGeom ≤ st.rPos ∧
    st.D < (3162 / 1000 : ℚ) - 1 ∧
    st.env.pl = st.pl ∧ st.env.pu = st.pu ∧ st.env.D = st.D ∧
    0 < st.f0.al ∧ st.f0.al ≤ alInit ∧ 0 < st.f0.bl ∧ st.f0.bl ≤ blInit ∧
    0 < vPrice0 ∧ st.D - st.env.reserve ≤ vPrice0 * st.f0.theta ∧
    (st.f0.inward = 1 ∨ st.D ≤ 4 * min st.f0.al st.f0.bl * st.f0.inward) ∧
    1 ≤ st.rlBox ∧ 1 ≤ st.McBox ∧ 1 ≤ st.etacBox) &&
  FiniteGeomFrame.accepted st.env st11.rNegGeom st11.rPosGeom st.f0 st.fRest &&
  sqrtValidAt { st.cell with theta := min last.theta (1 / 3) } st.sqrtCert &&
  decide (last.theta ≤ 1 / 3 ∧
    1 ≤ m.rmin ∧ m.rmin ≤ m.Rho ∧ m.gl ≤ m.gu ∧
    max (m.rmin ^ 2) (1 + (max 0 (max m.gl (-m.gu))) ^ 2) ≤ m.M ∧
    m.ulo ≤ m.uhi ∧ -st.kNegCap ≤ st.kPosCap ∧ st.c0 ≤ st.c1 ∧
    st.P0 ≤ st.D ∧
    0 ≤ st.raw ∧ st.raw ≤ (2 / 5 : ℚ) * (st.N : ℚ) ∧
    0 < extraPhaseCurvatureAtQ st.raw st.N st.D m.rmin) &&
  kOk &&
  checkPanelFourierWithHighCap st.N hcHi st.Rmax m.M m.eta m.gl m.gu
    (2 * st.sqrtCert.sLo) (last.al + last.bl) st.kF st.sF st11.fourier1011 &&
  rayNegOk && rayPosOk &&
  st.cornersCheck

/-- `5 ≤ N` quick-exclusion check allowing asymmetric geometry radii `(rNegGeom, rPosGeom)` below `2`
while using `max 2 (max qe.rNeg qe.rPos)` as the `Floor47Cell` radius (`qe.rNeg ≥ rNegGeom`,
`qe.rPos ≥ rPosGeom`, `2 ≤ max qe.rNeg qe.rPos`). -/
def FiniteQuickExcludeCert.valid1011 (rNegGeom rPosGeom alInit blInit : ℚ)
    (qe : FiniteQuickExcludeCert) : Bool :=
  qe.env.Valid &&
  decide (5 ≤ qe.N ∧ 0 ≤ qe.K ∧
    0 < rNegGeom ∧ 0 < rPosGeom ∧ rNegGeom ≤ qe.rNeg ∧ rPosGeom ≤ qe.rPos ∧
    2 ≤ max qe.rNeg qe.rPos ∧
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
    FiniteGeomFrame.accepted qe.env rNegGeom rPosGeom f0 fRest &&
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

/-- Multi-step panel certificate on `[pl, pu]` for `n ∈ {10, 11}`. -/
inductive PanelCert1011 where
  | quickExclude (rNegGeom rPosGeom : ℚ) (qe : FiniteQuickExcludeCert)
  | chainQuickExclude (steps : List PanelStep1011) (rNegGeom rPosGeom : ℚ) (qe : FiniteQuickExcludeCert)
  | chain (steps : List PanelStep1011) (finalStep : PanelStep1011) (outcome : FinitePanelOutcome)
deriving DecidableEq, Repr

/-- Single entry in a contiguous probability-panel cover over `[pStart, pEnd]` for `n ∈ {10, 11}`. -/
structure PanelEntry1011 where
  pl : ℚ
  pu : ℚ
  boxPanelIdx : ℕ
  cert : PanelCert1011
deriving DecidableEq, Repr

/-- Next tight negative radius from `st11`: either `(R40 : ℚ) / 40` or `st11.rNegGeom`. -/
def PanelStep1011.rNegNextGeom (st11 : PanelStep1011) : ℚ :=
  match st11.base.rNegNext40 with
  | none => st11.rNegGeom
  | some (R40, _, _) => (R40 : ℚ) / 40

/-- Next tight positive radius from `st11`: either `(R40 : ℚ) / 40` or `st11.rPosGeom`. -/
def PanelStep1011.rPosNextGeom (st11 : PanelStep1011) : ℚ :=
  match st11.base.rPosNext40 with
  | none => st11.rPosGeom
  | some (R40, _, _) => (R40 : ℚ) / 40

/-- Updates `PanelCarry` across one `PanelStep1011`. -/
def stepPanelCarry1011 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat) (hcHi : SInt)
    (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry) (st11 : PanelStep1011) : Option PanelCarry :=
  let st := st11.base
  if st11.valid tbl cRay S e q hcHi cur.al cur.bl &&
     decide (st.N = N ∧ st.K = K ∧ st.cap = cap ∧ st.pl = pl ∧ st.pu = pu ∧
       cur.rNeg ≤ st11.rNegGeom ∧ cur.rPos ≤ st11.rPosGeom ∧
       cur.D ≤ st.D ∧ cur.raw ≤ st.raw ∧
       st.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ st.ruBox ∧
       cur.McBox ≤ st.McBox ∧ cur.etacBox ≤ st.etacBox) then
    some {
      rlBox := max cur.rlBox st.moment.rmin
      ruBox := min cur.ruBox st.moment.Rho
      McBox := min cur.McBox st.moment.M
      etacBox := min cur.etacBox st.moment.eta
      rNeg := st11.rNegNextGeom
      rPos := st11.rPosNextGeom
      D := min cur.D (st.WNext / (N : ℚ))
      raw := min cur.raw st.rawNext
      al := max cur.al st.lastFrame.al
      bl := max cur.bl st.lastFrame.bl
    }
  else none

/-- Folds `stepPanelCarry1011` across a list of `PanelStep1011`s. -/
def foldPanelStepList1011 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat) (hcHi : SInt)
    (N : ℕ) (K cap pl pu : ℚ) (cur : PanelCarry) :
    List PanelStep1011 → Option PanelCarry
  | [] => some cur
  | st :: rest =>
    match stepPanelCarry1011 tbl cRay S e q hcHi N K cap pl pu cur st with
    | none => none
    | some next => foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu next rest

/-- Validates `cert : PanelCert1011` on `[pl, pu]` given `exp : PanelBoxExport`. -/
def checkPanelCert1011 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat) (hcHi : SInt)
    (N : ℕ) (K cap pl pu rNeg0 rPos0 : ℚ) (exp : PanelBoxExport) : PanelCert1011 → Bool
  | .quickExclude rNegG rPosG qe =>
    qe.valid1011 rNegG rPosG (uratToRat exp.alLo) (uratToRat exp.blLo) &&
    decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
      rNeg0 ≤ rNegG ∧ rPos0 ≤ rPosG ∧
      uratToRat exp.dHi ≤ qe.D ∧ uratToRat exp.rawHi ≤ qe.raw ∧
      qe.rlBox ≤ uratToRat exp.rlLo ∧ uratToRat exp.ruHi ≤ qe.ruBox ∧
      uratToRat exp.McHi ≤ qe.McBox)
  | .chainQuickExclude steps rNegG rPosG qe =>
    match foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => false
    | some cur =>
      qe.valid1011 rNegG rPosG cur.al cur.bl &&
      decide (qe.N = N ∧ qe.K = K ∧ qe.cap = cap ∧ qe.pl = pl ∧ qe.pu = pu ∧
        cur.rNeg ≤ rNegG ∧ cur.rPos ≤ rPosG ∧
        cur.D ≤ qe.D ∧ cur.raw ≤ qe.raw ∧
        qe.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ qe.ruBox ∧
        cur.McBox ≤ qe.McBox)
  | .chain steps finalStep11 outcome =>
    match foldPanelStepList1011 tbl cRay S e q hcHi N K cap pl pu (initPanelCarry rNeg0 rPos0 exp) steps with
    | none => false
    | some cur =>
      let finalStep := finalStep11.base
      -- Ensure `finalStep.rNegNext` and `finalStep.rPosNext` match the tight geometry radii
      -- (`finalStep11.rNegNextGeom ≤ finalStep.rNegNext` holds with equality when `rNegNext40 = some _`
      -- or `rNegGeom = finalStep.rNeg`).
      finalStep11.valid tbl cRay S e q hcHi cur.al cur.bl &&
      decide (finalStep.N = N ∧ finalStep.K = K ∧ finalStep.cap = cap ∧
        finalStep.pl = pl ∧ finalStep.pu = pu ∧
        cur.rNeg ≤ finalStep11.rNegGeom ∧ cur.rPos ≤ finalStep11.rPosGeom ∧
        cur.D ≤ finalStep.D ∧ cur.raw ≤ finalStep.raw ∧
        finalStep.rlBox ≤ cur.rlBox ∧ cur.ruBox ≤ finalStep.ruBox ∧
        cur.McBox ≤ finalStep.McBox ∧ cur.etacBox ≤ finalStep.etacBox) &&
      finalStep.checkOutcome outcome

/-- Validates one `PanelEntry1011` against `panelExports`. -/
def checkPanelEntry1011 (tbl : List (Nat × SInt × SInt)) (cRay S e q : URat) (hcHi : SInt)
    (N : ℕ) (K cap rNeg0 rPos0 : ℚ) (panelExports : List (Nat × PanelBoxExport))
    (en : PanelEntry1011) : Bool :=
  decide (en.boxPanelIdx < 100 ∧
    (en.boxPanelIdx : ℚ) / 100 ≤ en.pl ∧ en.pl < en.pu ∧
    en.pu ≤ ((en.boxPanelIdx + 1 : ℕ) : ℚ) / 100) &&
  match lookupPanelExport en.boxPanelIdx panelExports with
  | none => false
  | some exp =>
    exp.valid &&
    checkPanelCert1011 tbl cRay S e q hcHi N K cap en.pl en.pu rNeg0 rPos0 exp en.cert

/-- Contiguous closed-interval cover check across `[curPu, pEnd]` for `PanelEntry1011`. -/
def panelEntries1011CoverAux (curPu pEnd : ℚ) : List PanelEntry1011 → Bool
  | [] => decide (pEnd ≤ curPu)
  | en :: rest => decide (en.pl = curPu) && panelEntries1011CoverAux en.pu pEnd rest

/-- Complete verifier for a contiguous probability cover `entries` of `[pStart, pEnd]` over `ch`. -/
def checkPanelCover1011 (tbl : List (Nat × SInt × SInt)) (cRay S e q hcap : URat)
    (ch : FiniteInitChainSpec) (pStart pEnd : ℚ) (entries : List PanelEntry1011) : Bool :=
  hcap.pos &&
  let hcHi := (DInterval.ofURat hcap).hi
  match entries with
  | [] => false
  | first :: rest =>
    decide (first.pl ≤ pStart ∧ pStart ≤ pEnd) &&
    panelEntries1011CoverAux first.pu pEnd rest &&
    entries.all (checkPanelEntry1011 tbl cRay S e q hcHi ch.N
      (uratToRat ch.K) (uratToRat ch.cap) (uratToRat ch.rNeg) (uratToRat ch.rPos) ch.panelExports)

/-- Compatibility check between a `CountPanelSurvivor` on `finalStep11` (using tight
`finalStep11.rNegNextGeom` / `finalStep11.rPosNextGeom` for `rNeg`, `rPos`, `outer0`, `outer1`)
and `spec : FiniteCountSpec`. -/
def checkCountPanelMatchesSpec1011 (cur : PanelCarry) (finalStep11 : PanelStep1011)
    (Hminus Hplus : URat) (quads : List FiniteQuadSpec) (spec : FiniteCountSpec) : Bool :=
  let st := finalStep11.base
  let last := st.lastFrame
  let m := st.moment
  let base := min (3 * (3162277660 / 1000000000 + 1) * last.bl)
    (3 * (3162277660 / 1000000000 + 3) * last.al)
  let vPrice := base - (3 / 2 : ℚ) * st.env.reserve
  let iPrice := 6 * (1 - last.theta) * last.gapLo * (1 - last.inward)
  let E_n := max 0 (st.WNext - (spec.n : ℚ) * st.env.reserve)
  let rN := finalStep11.rNegNextGeom
  let rP := finalStep11.rPosNextGeom
  let out0 := rN / last.gapLo - st.pl
  let out1 := rP / last.gapLo - (1 - st.pu)
  let quadOk : Bool :=
    match spec.quads with
    | [] => true
    | _ =>
      !quads.isEmpty &&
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
    | some (bl, bh) => decide (sratToRat bl ≤ m.betaLo ∧ m.betaHi ≤ sratToRat bh)
  spec.valid && quadOk && thetaOk && betaOk &&
  decide (st.N ≤ spec.n ∧
    0 < uratToRat spec.gapA ∧ uratToRat spec.gapA ≤ max cur.al last.al ∧
    0 < uratToRat spec.gapB ∧ uratToRat spec.gapB ≤ max cur.bl last.bl ∧
    rN ≤ uratToRat spec.rNeg ∧ rP ≤ uratToRat spec.rPos ∧
    out0 ≤ uratToRat spec.outer0 ∧ out1 ≤ uratToRat spec.outer1 ∧
    uratToRat Hminus ≤ uratToRat spec.hMinus ∧ uratToRat Hplus ≤ uratToRat spec.hPlus ∧
    min cur.D (st.WNext / (spec.n : ℚ)) ≤ uratToRat spec.dCap ∧
    st.sqrtCert.sHi * E_n / (vPrice * (1 - last.theta)) ≤ uratToRat spec.lamMax ∧
    E_n / ((spec.n : ℚ) * iPrice) ≤ uratToRat spec.d0 ∧
    uratToRat spec.bCharge ≤ st.env.reserve ∧
    uratToRat spec.gCharge ≤ iPrice ∧
    uratToRat spec.hCharge ≤ vPrice * (1 - last.theta) / ((spec.n : ℚ) * st.sqrtCert.sHi))

/-- Recursive rectangular `(p, ρ)` cover check across candidate `FiniteCountSpec`s. -/
def specsCoverRect1011Aux : Nat → ℚ → ℚ → ℚ → ℚ → List FiniteCountSpec → Bool
  | 0, pl, pu, rl, ru, specs =>
    specs.any fun sp =>
      decide (uratToRat sp.pL ≤ pl ∧ pu ≤ uratToRat sp.pU ∧
        uratToRat sp.rhoLo ≤ rl ∧ ru ≤ uratToRat sp.rhoHi)
  | fuel + 1, pl, pu, rl, ru, specs =>
    (specs.any fun sp =>
      decide (uratToRat sp.pL ≤ pl ∧ pu ≤ uratToRat sp.pU ∧
        uratToRat sp.rhoLo ≤ rl ∧ ru ≤ uratToRat sp.rhoHi)) ||
    specs.any (fun sp =>
      let m := uratToRat sp.pU
      decide (pl < m ∧ m < pu) &&
      specsCoverRect1011Aux fuel pl m rl ru specs &&
      specsCoverRect1011Aux fuel m pu rl ru specs) ||
    specs.any (fun sp =>
      let m := uratToRat sp.rhoHi
      decide (rl < m ∧ m < ru) &&
      specsCoverRect1011Aux fuel pl pu rl m specs &&
      specsCoverRect1011Aux fuel pl pu m ru specs)

/-- Checks that a validated `PanelEntry1011` on `ch` is completely discharged at sample size `n`
either by `.quickExclude`, `.chainQuickExclude`, `.exclude`, or `.toCount` covered by
`verifiedSpecs` (including quartered `[pL, pU]` panels with shared closed endpoints). -/
def checkSharpPanelEntry1011Discharged (tbl : List (Nat × SInt × SInt)) (cRay S e q hcap : URat)
    (ch : FiniteInitChainSpec) (n : ℕ) (verifiedSpecs : List FiniteCountSpec)
    (en : PanelEntry1011) : Bool :=
  hcap.pos &&
  let hcHi := (DInterval.ofURat hcap).hi
  match lookupPanelExport en.boxPanelIdx ch.panelExports with
  | none => false
  | some exp =>
    match en.cert with
    | .quickExclude _ _ _ => true
    | .chainQuickExclude _ _ _ _ => true
    | .chain steps finalStep11 outcome =>
      match foldPanelStepList1011 tbl cRay S e q hcHi ch.N (uratToRat ch.K) (uratToRat ch.cap)
          en.pl en.pu (initPanelCarry (uratToRat ch.rNeg) (uratToRat ch.rPos) exp) steps with
      | none => false
      | some cur =>
        let finalStep := finalStep11.base
        match outcome with
        | .exclude => true
        | .toCount Hminus Hplus _ _ _ _ _ _ _ _ quads =>
          let candSpecs := verifiedSpecs.filter fun sp =>
            decide (sp.n = n ∧ ¬(uratToRat sp.pU < en.pl ∨ en.pu < uratToRat sp.pL)) &&
            checkCountPanelMatchesSpec1011 cur finalStep11 Hminus Hplus quads sp
          specsCoverRect1011Aux 6 en.pl en.pu
            (max (uratToRat ch.root.rl) (max cur.rlBox finalStep.moment.rmin))
            (min (uratToRat ch.root.ru) (min cur.ruBox finalStep.moment.Rho)) candSpecs

/-- Computable verifier certifying that `entries` both forms a valid probability-panel cover of
`[pStart, pEnd]` over `ch` and discharges every panel at sample size `n` via `verifiedSpecs`. -/
def checkSharpPanelCover1011Discharged (tbl : List (Nat × SInt × SInt)) (cRay S e q hcap : URat)
    (ch : FiniteInitChainSpec) (n : ℕ) (pStart pEnd : ℚ)
    (entries : List PanelEntry1011) (verifiedSpecs : List FiniteCountSpec) : Bool :=
  checkPanelCover1011 tbl cRay S e q hcap ch pStart pEnd entries &&
  entries.all (checkSharpPanelEntry1011Discharged tbl cRay S e q hcap ch n verifiedSpecs)

end FiniteAcq
end BerryEsseen
