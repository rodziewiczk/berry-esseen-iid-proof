module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p51 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨33517, 500000⟩, d0 := ⟨3863, 200000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨254557, 250000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨8, 5⟩,
    outer0 := ⟨85809, 250000⟩, outer1 := ⟨64609, 200000⟩,
    hMinus := ⟨69227, 50000⟩, hPlus := ⟨69227, 50000⟩,
    dCap := ⟨16813, 40000⟩,
    bCharge := ⟨202341, 1000000⟩, gCharge := ⟨176339, 15625⟩, hCharge := ⟨1625921, 500000⟩,
    gapA := ⟨7821, 8000⟩, gapB := ⟨918427, 1000000⟩,
    quads := [
    { a := ⟨false, 393043, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 1489, 31250⟩, ⟨true, 5937, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p51 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p51_eq :
    sqN_b0_p51 = sqrtCheckedF (DInterval.ofNat spec_b0_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p51 : ProbSlabCache :=
  { n := 14, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 39735351861070⟩, ⟨false, 53032836981206⟩), (⟨false, 602652836559564⟩, ⟨false, 772764196011864⟩), (⟨false, 4243680390773642⟩, ⟨false, 5227986346488360⟩), (⟨false, 18389281693352388⟩, ⟨false, 21765494177216972⟩), (⟨false, 54784735044779740⟩, ⟨false, 62298174660299578⟩), (⟨false, 118700259263688102⟩, ⟨false, 129681914598990754⟩), (⟨false, 192887921303495418⟩, ⟨false, 202462580955567933⟩), (⟨false, 238813616851946136⟩, ⟨false, 240830125451521320⟩), (⟨false, 219327435679059708⟩, ⟨false, 226375407640909527⟩), (⟨false, 152186383940570980⟩, ⟨false, 163493349962878936⟩), (⟨false, 79199036540501878⟩, ⟨false, 88558897896560091⟩), (⟨false, 29975145555217772⟩, ⟨false, 34886838565311460⟩), (⟨false, 7799655221000552⟩, ⟨false, 9448518778105134⟩), (⟨false, 1248924383896462⟩, ⟨false, 1574753129684196⟩), (⟨false, 92850063525831⟩, ⟨false, 121855896939848⟩)],
    cumHiTbl := [⟨false, 53032836981206⟩, ⟨false, 825797032993070⟩, ⟨false, 6053783379481430⟩, ⟨false, 27819277556698402⟩, ⟨false, 90117452216997980⟩, ⟨false, 219799366815988734⟩, ⟨false, 422261947771556667⟩, ⟨false, 663092073223077987⟩, ⟨false, 882419508902140698⟩, ⟨false, 1034605892842715682⟩, ⟨false, 1113804929383218561⟩, ⟨false, 1143780074938436697⟩, ⟨false, 1151579730159437340⟩, ⟨false, 1152828654543333830⟩, ⟨false, 1152921504606859663⟩],
    cdfMidTbl := [⟨⟨false, 45939268998523⟩, ⟨false, 45939268998525⟩⟩, ⟨⟨false, 728871494729145⟩, ⟨false, 728871494729175⟩⟩, ⟨⟨false, 5442511959952380⟩, ⟨false, 5442511959952501⟩⟩, ⟨⟨false, 25463335379251264⟩, ⟨false, 25463335379251749⟩⟩, ⟨⟨false, 83926203766018108⟩, ⟨false, 83926203766019594⟩⟩, ⟨⟨false, 208084460339975714⟩, ⟨false, 208084460339979202⟩⟩, ⟨⟨false, 405841683439735037⟩, ⟨false, 405841683439741528⟩⟩, ⟨⟨false, 645829830470958485⟩, ⟨false, 645829830470968408⟩⟩, ⟨⟨false, 868808508318267869⟩, ⟨false, 868808508318280795⟩⟩, ⟨⟨false, 1026655957241105543⟩, ⟨false, 1026655957241120471⟩⟩, ⟨⟨false, 1110461561566117112⟩, ⟨false, 1110461561566134042⟩⟩, ⟨⟨false, 1142821363798455420⟩, ⟨false, 1142821363798472714⟩⟩, ⟨⟨false, 1151411723669411192⟩, ⟨false, 1151411723669428577⟩⟩, ⟨⟨false, 1152815065567442034⟩, ⟨false, 1152815065567459447⟩⟩, ⟨⟨false, 1152921504606836126⟩, ⟨false, 1152921504606853540⟩⟩] }

private theorem rc0_b0_p51_eq :
    rc0_b0_p51 = buildProbSlabCache spec_b0_p51.n
      spec_b0_p51.rootBoxShift.pL spec_b0_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p51_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_1 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 0
      spec_b0_p51.rootBoxShift t_b0_p51_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_2 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 1
      spec_b0_p51.rootBoxShift t_b0_p51_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_3 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 2
      spec_b0_p51.rootBoxShift t_b0_p51_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_4 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 3
      spec_b0_p51.rootBoxShift t_b0_p51_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_5 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 4
      spec_b0_p51.rootBoxShift t_b0_p51_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_6 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 5
      spec_b0_p51.rootBoxShift t_b0_p51_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p51_7 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 6
      spec_b0_p51.rootBoxShift t_b0_p51_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_8 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p51_8 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_9 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))) .leafJointInward))

private theorem ok_b0_p51_9 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_10 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 4, true⟩)))) .leafJointInward))

private theorem ok_b0_p51_10 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_11 : SlimCountTreeJ := .split 2 t_b0_p51_9 t_b0_p51_10

private theorem ok_b0_p51_11 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_9 ok_b0_p51_10

private def t_b0_p51_12 : SlimCountTreeJ := .split 3 t_b0_p51_8 t_b0_p51_11

private theorem ok_b0_p51_12 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_8 ok_b0_p51_11

private def t_b0_p51_13 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p51_13 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_14 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p51_14 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_15 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p51_15 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_16 : SlimCountTreeJ := .split 2 t_b0_p51_14 t_b0_p51_15

private theorem ok_b0_p51_16 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_14 ok_b0_p51_15

private def t_b0_p51_17 : SlimCountTreeJ := .split 3 t_b0_p51_13 t_b0_p51_16

private theorem ok_b0_p51_17 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_13 ok_b0_p51_16

private def t_b0_p51_18 : SlimCountTreeJ := .split 2 t_b0_p51_12 t_b0_p51_17

private theorem ok_b0_p51_18 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_12 ok_b0_p51_17

private def t_b0_p51_19 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p51_19 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ } t_b0_p51_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_20 : SlimCountTreeJ := .split 3 t_b0_p51_18 t_b0_p51_19

private theorem ok_b0_p51_20 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 7
      spec_b0_p51.rootBoxShift t_b0_p51_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨33517, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨3863, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p51_18 ok_b0_p51_19

private def t_b0_p51_21 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p51_21 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 8
      spec_b0_p51.rootBoxShift t_b0_p51_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_22 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 9
      spec_b0_p51.rootBoxShift t_b0_p51_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_23 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 10
      spec_b0_p51.rootBoxShift t_b0_p51_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_24 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 11
      spec_b0_p51.rootBoxShift t_b0_p51_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_25 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 12
      spec_b0_p51.rootBoxShift t_b0_p51_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_26 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 13
      spec_b0_p51.rootBoxShift t_b0_p51_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p51_27 :
    checkJointSubtreeFast sqN_b0_p51 rc0_b0_p51 spec_b0_p51 14
      spec_b0_p51.rootBoxShift t_b0_p51_27 = true := by
  prawitz_kernel_rfl

private def roots_b0_p51 : List SlimCountTreeJ :=
  [t_b0_p51_1, t_b0_p51_2, t_b0_p51_3, t_b0_p51_4, t_b0_p51_5, t_b0_p51_6, t_b0_p51_7, t_b0_p51_20, t_b0_p51_21, t_b0_p51_22, t_b0_p51_23, t_b0_p51_24, t_b0_p51_25, t_b0_p51_26, t_b0_p51_27]

private theorem roots_b0_p51_ok :
    checkJointCountForestFast spec_b0_p51 roots_b0_p51 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p51_eq rc0_b0_p51_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p51_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p51_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p51_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p51_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p51_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p51_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p51_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p51_20
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p51_21
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p51_22
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p51_23
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p51_24
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p51_25
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p51_26
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p51_27
    (by decide))))))))))))))))

theorem b0_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p51_ok

end BerryEsseen.Data.Finite12To14.N14

end
