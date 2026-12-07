module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p50 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨1301, 20000⟩, d0 := ⟨19139, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨203197, 200000⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨8, 5⟩,
    outer0 := ⟨4417, 12500⟩, outer1 := ⟨313163, 1000000⟩,
    hMinus := ⟨69227, 50000⟩, hPlus := ⟨69227, 50000⟩,
    dCap := ⟨376391, 1000000⟩,
    bCharge := ⟨10023, 62500⟩, gCharge := ⟨564369, 50000⟩, hCharge := ⟨3320889, 1000000⟩,
    gapA := ⟨957929, 1000000⟩, gapB := ⟨938203, 1000000⟩,
    quads := [
    { a := ⟨false, 352161, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 13851, 500000⟩, ⟨false, 393, 50000⟩)),
    useAlloc := false }

private def sqN_b0_p50 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p50_eq :
    sqN_b0_p50 = sqrtCheckedF (DInterval.ofNat spec_b0_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p50 : ProbSlabCache :=
  { n := 14, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 53032836981205⟩, ⟨false, 70368744177664⟩), (⟨false, 772764196011836⟩, ⟨false, 985162418487296⟩), (⟨false, 5227986346488269⟩, ⟨false, 6403555720167424⟩), (⟨false, 21765494177216608⟩, ⟨false, 25614222880669696⟩), (⟨false, 62298174660298577⟩, ⟨false, 70439112921841664⟩), (⟨false, 129681914598988752⟩, ⟨false, 140878225843683328⟩), (⟨false, 202462580955564930⟩, ⟨false, 211317338765524992⟩), (⟨false, 240830125451517888⟩, ⟨false, 241505530017742848⟩), (⟨false, 211317338765524992⟩, ⟨false, 219327435679062711⟩), (⟨false, 140878225843683328⟩, ⟨false, 152186383940574984⟩), (⟨false, 70439112921841664⟩, ⟨false, 79199036540502879⟩), (⟨false, 25614222880669696⟩, ⟨false, 29975145555218136⟩), (⟨false, 6403555720167424⟩, ⟨false, 7799655221000643⟩), (⟨false, 985162418487296⟩, ⟨false, 1248924383896490⟩), (⟨false, 70368744177664⟩, ⟨false, 92850063525833⟩)],
    cumHiTbl := [⟨false, 70368744177664⟩, ⟨false, 1055531162664960⟩, ⟨false, 7459086882832384⟩, ⟨false, 33073309763502080⟩, ⟨false, 103512422685343744⟩, ⟨false, 244390648529027072⟩, ⟨false, 455707987294552064⟩, ⟨false, 697213517312294912⟩, ⟨false, 908530856077819904⟩, ⟨false, 1049409081921503232⟩, ⟨false, 1119848194843344896⟩, ⟨false, 1145462417724014592⟩, ⟨false, 1151865973444182016⟩, ⟨false, 1152851135862669312⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 61132551854156⟩, ⟨false, 61132551854158⟩⟩, ⟨⟨false, 934278292478166⟩, ⟨false, 934278292478196⟩⟩, ⟨⟨false, 6724381107828292⟩, ⟨false, 6724381107828413⟩⟩, ⟨⟨false, 30352679465418764⟩, ⟨false, 30352679465419249⟩⟩, ⟨⟨false, 96643183190880780⟩, ⟨false, 96643183190882266⟩⟩, ⟨⟨false, 231902594832733278⟩, ⟨false, 231902594832736766⟩⟩, ⟨⟨false, 438890482345266405⟩, ⟨false, 438890482345272896⟩⟩, ⟨⟨false, 680227009199705421⟩, ⟨false, 680227009199715344⟩⟩, ⟨⟨false, 895662519914462754⟩, ⟨false, 895662519914475680⟩⟩, ⟨⟨false, 1042187682084095000⟩, ⟨false, 1042187682084109928⟩⟩, ⟨⟨false, 1116930315312038681⟩, ⟨false, 1116930315312054610⟩⟩, ⟨⟨false, 1144658528189990449⟩, ⟨false, 1144658528190006742⟩⟩, ⟨⟨false, 1151730622888659904⟩, ⟨false, 1151730622888676379⟩⟩, ⟨⟨false, 1152840617549989528⟩, ⟨false, 1152840617550006031⟩⟩, ⟨⟨false, 1152921504606839667⟩, ⟨false, 1152921504606856171⟩⟩] }

private theorem rc0_b0_p50_eq :
    rc0_b0_p50 = buildProbSlabCache spec_b0_p50.n
      spec_b0_p50.rootBoxShift.pL spec_b0_p50.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p50_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_1 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 0
      spec_b0_p50.rootBoxShift t_b0_p50_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_2 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 1
      spec_b0_p50.rootBoxShift t_b0_p50_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_3 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 2
      spec_b0_p50.rootBoxShift t_b0_p50_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_4 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 3
      spec_b0_p50.rootBoxShift t_b0_p50_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_5 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 4
      spec_b0_p50.rootBoxShift t_b0_p50_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_6 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 5
      spec_b0_p50.rootBoxShift t_b0_p50_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p50_7 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 6
      spec_b0_p50.rootBoxShift t_b0_p50_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_8 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))

private theorem ok_b0_p50_8 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_9 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)))) .leafJointInward))

private theorem ok_b0_p50_9 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_10 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))) .leafJointInward))

private theorem ok_b0_p50_10 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_11 : SlimCountTreeJ := .split 2 t_b0_p50_9 t_b0_p50_10

private theorem ok_b0_p50_11 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 4⟩, alU := ⟨1, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 4⟩, alU := ⟨2, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_9 ok_b0_p50_10

private def t_b0_p50_12 : SlimCountTreeJ := .split 3 t_b0_p50_8 t_b0_p50_11

private theorem ok_b0_p50_12 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_8 ok_b0_p50_11

private def t_b0_p50_13 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_b0_p50_13 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_14 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [], 0, true⟩))))) .leafJointInward))

private theorem ok_b0_p50_14 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_15 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))))) .leafJointInward))

private theorem ok_b0_p50_15 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_16 : SlimCountTreeJ := .split 2 t_b0_p50_14 t_b0_p50_15

private theorem ok_b0_p50_16 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_14 ok_b0_p50_15

private def t_b0_p50_17 : SlimCountTreeJ := .split 3 t_b0_p50_13 t_b0_p50_16

private theorem ok_b0_p50_17 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_13 ok_b0_p50_16

private def t_b0_p50_18 : SlimCountTreeJ := .split 2 t_b0_p50_12 t_b0_p50_17

private theorem ok_b0_p50_18 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_12 ok_b0_p50_17

private def t_b0_p50_19 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p50_19 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ } t_b0_p50_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_20 : SlimCountTreeJ := .split 3 t_b0_p50_18 t_b0_p50_19

private theorem ok_b0_p50_20 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 7
      spec_b0_p50.rootBoxShift t_b0_p50_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 20000⟩, lamU := ⟨1301, 20000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨19139, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_18 ok_b0_p50_19

private def t_b0_p50_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p50_21 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 8
      spec_b0_p50.rootBoxShift t_b0_p50_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_22 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 9
      spec_b0_p50.rootBoxShift t_b0_p50_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_23 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 10
      spec_b0_p50.rootBoxShift t_b0_p50_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_24 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_24 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 11
      spec_b0_p50.rootBoxShift t_b0_p50_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_25 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_25 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 12
      spec_b0_p50.rootBoxShift t_b0_p50_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_26 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 13
      spec_b0_p50.rootBoxShift t_b0_p50_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_27 :
    checkJointSubtreeFast sqN_b0_p50 rc0_b0_p50 spec_b0_p50 14
      spec_b0_p50.rootBoxShift t_b0_p50_27 = true := by
  prawitz_kernel_rfl

private def roots_b0_p50 : List SlimCountTreeJ :=
  [t_b0_p50_1, t_b0_p50_2, t_b0_p50_3, t_b0_p50_4, t_b0_p50_5, t_b0_p50_6, t_b0_p50_7, t_b0_p50_20, t_b0_p50_21, t_b0_p50_22, t_b0_p50_23, t_b0_p50_24, t_b0_p50_25, t_b0_p50_26, t_b0_p50_27]

private theorem roots_b0_p50_ok :
    checkJointCountForestFast spec_b0_p50 roots_b0_p50 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p50_eq rc0_b0_p50_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p50_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p50_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p50_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p50_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p50_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p50_6
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p50_7
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p50_20
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p50_21
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p50_22
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p50_23
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p50_24
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p50_25
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p50_26
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p50_27
    (by decide))))))))))))))))

theorem b0_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p50_ok

end BerryEsseen.Data.Finite12To14.N14

end
