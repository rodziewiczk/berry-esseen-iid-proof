module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p41 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨41, 100⟩, pU := ⟨42, 100⟩,
    lamMax := ⟨29421, 100000⟩, d0 := ⟨52131, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨49941, 125000⟩, outer1 := ⟨96501, 200000⟩,
    hMinus := ⟨190009, 125000⟩, hPlus := ⟨190009, 125000⟩,
    dCap := ⟨184059, 200000⟩,
    bCharge := ⟨0, 1⟩, gCharge := ⟨8826781, 1000000⟩, hCharge := ⟨125121, 40000⟩,
    gapA := ⟨606399, 1000000⟩, gapB := ⟨187911, 200000⟩,
    quads := [
    { a := ⟨false, 92153, 125000⟩, fPlus := ⟨false, 58047, 200000⟩, fMinus := ⟨false, 133971, 250000⟩, qBudget := ⟨45077, 100000⟩ },
    { a := ⟨false, 787831, 1000000⟩, fPlus := ⟨false, 58047, 200000⟩, fMinus := ⟨false, 133971, 250000⟩, qBudget := ⟨524797, 1000000⟩ },
    { a := ⟨false, 737491, 1000000⟩, fPlus := ⟨false, 290161, 1000000⟩, fMinus := ⟨false, 536067, 1000000⟩, qBudget := ⟨451019, 1000000⟩ },
    { a := ⟨false, 24629, 31250⟩, fPlus := ⟨false, 290161, 1000000⟩, fMinus := ⟨false, 536067, 1000000⟩, qBudget := ⟨525061, 1000000⟩ },
    { a := ⟨false, 307891, 500000⟩, fPlus := ⟨false, 57473, 200000⟩, fMinus := ⟨false, 542971, 1000000⟩, qBudget := ⟨28777, 62500⟩ },
    { a := ⟨false, 3299, 5000⟩, fPlus := ⟨false, 57473, 200000⟩, fMinus := ⟨false, 542971, 1000000⟩, qBudget := ⟨535027, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 20771, 200000⟩, ⟨false, 219689, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p41 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p41_eq :
    sqN_b0_p41 = sqrtCheckedF (DInterval.ofNat spec_b0_p41.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p41 : ProbSlabCache :=
  { n := 14, pL := ⟨41, 100⟩, pU := ⟨42, 100⟩,
    massTbl := [(⟨false, 562071609876048⟩, ⟨false, 714048815117854⟩), (⟨false, 5698243217364068⟩, ⟨false, 6946847794536412⟩), (⟨false, 26821041350696411⟩, ⟨false, 31378558258372143⟩), (⟨false, 77688533567534344⟩, ⟨false, 87221755158864872⟩), (⟨false, 154707338397417806⟩, ⟨false, 166682252443423717⟩), (⟨false, 224058903885915098⟩, ⟨false, 231660079667132116⟩), (⟨false, 241476184737771984⟩, ⟨false, 243374326634703264⟩), (⟨false, 191777696353482096⟩, ⟨false, 201413235835616376⟩), (⟨false, 116610590791205511⟩, ⟨false, 127619593395843549⟩), (⟨false, 54022985564287740⟩, ⟨false, 61609458880751782⟩), (⟨false, 18770698374031604⟩, ⟨false, 22306873043031577⟩), (⟨false, 4743288957382248⟩, ⟨false, 5873910142992528⟩), (⟨false, 824045962935104⟩, ⟨false, 1063380284507268⟩), (⟨false, 88098786128640⟩, ⟨false, 118466769096312⟩), (⟨false, 4372942168613⟩, ⟨false, 6127591504981⟩)],
    cumHiTbl := [⟨false, 714048815117854⟩, ⟨false, 7660896609654266⟩, ⟨false, 39039454868026409⟩, ⟨false, 126261210026891281⟩, ⟨false, 292943462470314998⟩, ⟨false, 524603542137447114⟩, ⟨false, 766079726875222101⟩, ⟨false, 957857423228707629⟩, ⟨false, 1074468014019916143⟩, ⟨false, 1128490999584205885⟩, ⟨false, 1147261697958238490⟩, ⟨false, 1152004986915621466⟩, ⟨false, 1152829032878556661⟩, ⟨false, 1152917131664685329⟩, ⟨false, 1152921504606853943⟩],
    cdfMidTbl := [⟨⟨false, 633843243055255⟩, ⟨false, 633843243055256⟩⟩, ⟨⟨false, 6928935964680949⟩, ⟨false, 6928935964680964⟩⟩, ⟨⟨false, 35956307958843855⟩, ⟨false, 35956307958843961⟩⟩, ⟨⟨false, 118324577207237711⟩, ⟨false, 118324577207238181⟩⟩, ⟨⟨false, 279013102471731938⟩, ⟨false, 279013102471734410⟩⟩, ⟨⟨false, 506998531479476346⟩, ⟨false, 506998531479480820⟩⟩, ⟨⟨false, 749598411064639446⟩, ⟨false, 749598411064646923⟩⟩, ⟨⟨false, 946285004525624502⟩, ⟨false, 946285004525638843⟩⟩, ⟨⟨false, 1068373584441045621⟩, ⟨false, 1068373584441062965⟩⟩, ⟨⟨false, 1126113482634663261⟩, ⟨false, 1126113482634682607⟩⟩, ⟨⟨false, 1146593873874279569⟩, ⟨false, 1146593873874299916⟩⟩, ⟨⟨false, 1151877082803224789⟩, ⟨false, 1151877082803245500⟩⟩, ⟨⟨false, 1152814062164554801⟩, ⟨false, 1152814062164575603⟩⟩, ⟨⟨false, 1152916322896955047⟩, ⟨false, 1152916322896975877⟩⟩, ⟨⟨false, 1152921504606838576⟩, ⟨false, 1152921504606859407⟩⟩] }

private theorem rc0_b0_p41_eq :
    rc0_b0_p41 = buildProbSlabCache spec_b0_p41.n
      spec_b0_p41.rootBoxShift.pL spec_b0_p41.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p41_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_1 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 0
      spec_b0_p41.rootBoxShift t_b0_p41_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_2 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 1
      spec_b0_p41.rootBoxShift t_b0_p41_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_3 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 2
      spec_b0_p41.rootBoxShift t_b0_p41_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_4 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 3
      spec_b0_p41.rootBoxShift t_b0_p41_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_5 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 4
      spec_b0_p41.rootBoxShift t_b0_p41_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_6 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_7 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13081064], [0, 0, 0, 11817558], [0, 0, 0, 10554052], [0, 0, 0, 9290546], [0, 0, 0, 8287598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p41_8 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 6, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13309301], [0, 0, 0, 12045795], [0, 0, 0, 10782289], [0, 0, 0, 9518784], [0, 0, 0, 8717734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p41_9 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_10 : SlimCountTreeJ := .split 1 t_b0_p41_8 t_b0_p41_9

private theorem ok_b0_p41_10 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_8 ok_b0_p41_9

private def t_b0_p41_11 : SlimCountTreeJ := .split 3 t_b0_p41_7 t_b0_p41_10

private theorem ok_b0_p41_11 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_7 ok_b0_p41_10

private def t_b0_p41_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 4, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p41_12 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 13669066], [0, 0, 0, 12405560], [0, 0, 0, 11142054], [0, 0, 0, 9878548], [0, 0, 0, 9310119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 18769187], [0, 0, 0, 16300658], [0, 0, 0, 13832129], [0, 0, 0, 11363600], [0, 0, 0, 9783708]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_b0_p41_13 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_14 : SlimCountTreeJ := .split 2 t_b0_p41_12 t_b0_p41_13

private theorem ok_b0_p41_14 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_12 ok_b0_p41_13

private def t_b0_p41_15 : SlimCountTreeJ := .split 1 t_b0_p41_11 t_b0_p41_14

private theorem ok_b0_p41_15 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_11 ok_b0_p41_14

private def t_b0_p41_16 : SlimCountTreeJ := .split 3 t_b0_p41_6 t_b0_p41_15

private theorem ok_b0_p41_16 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_6 ok_b0_p41_15

private def t_b0_p41_17 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_17 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_18 : SlimCountTreeJ := .split 1 t_b0_p41_16 t_b0_p41_17

private theorem ok_b0_p41_18 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_16 ok_b0_p41_17

private def t_b0_p41_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 5, true⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4229360], [0, 0, 0, 5047944], [0, 0, 0, 5866528], [0, 0, 0, 6685112], [0, 0, 0, 7503696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 1812322], [0, 0, 0, 2519541], [0, 0, 0, 3226759], [0, 0, 0, 3933978], [0, 0, 0, 4641197]⟩) (.active ⟨[0, 0, 0, 1488209], [0, 0, 0, 780990], [0, 0, 0, 73771], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p41_19 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_20 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3320803], [0, 0, 0, 3674413], [0, 0, 0, 4028022], [0, 0, 0, 4381631], [0, 0, 0, 4735240]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩))))

private theorem ok_b0_p41_20 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_21 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 37115644637725427⟩), (false, ⟨false, 33168972392531887⟩), (false, ⟨false, 31195636269935117⟩), (false, ⟨false, 30208968208636732⟩), (false, ⟨false, 29715634177987540⟩), (false, ⟨false, 29592300670325242⟩), (false, ⟨false, 29561467293409667⟩), (false, ⟨false, 29546050604951880⟩), (true, ⟨false, 7893344490387079⟩), (true, ⟨false, 3946672245193539⟩), (true, ⟨false, 1973336122596769⟩), (true, ⟨false, 986668061298384⟩), (true, ⟨false, 493334030649192⟩), (true, ⟨false, 246667015324596⟩), (true, ⟨false, 231250326866808⟩)], [(false, ⟨false, 29384175376145114⟩), (false, ⟨false, 29303237761741731⟩), (false, ⟨false, 29262768954540039⟩), (false, ⟨false, 29242534550939193⟩), (false, ⟨false, 29232417349138770⟩), (false, ⟨false, 29227358748238559⟩), (false, ⟨false, 29224829447788453⟩), (false, ⟨false, 29223564797563400⟩), (false, ⟨false, 29222932472450874⟩), (false, ⟨false, 29222616309894611⟩), (false, ⟨false, 29222458228616479⟩), (false, ⟨false, 29222379187977413⟩), (true, ⟨false, 115625163433404⟩), (true, ⟨false, 57812581716702⟩), (true, ⟨false, 28906290858351⟩), (true, ⟨false, 14453145429175⟩), (true, ⟨false, 7226572714587⟩), (true, ⟨false, 3613286357293⟩), (true, ⟨false, 1806643178646⟩), (true, ⟨false, 903321589323⟩), (true, ⟨false, 451660794661⟩), (true, ⟨false, 225830397330⟩), (true, ⟨false, 112915198665⟩), (true, ⟨false, 56457599332⟩), (false, ⟨false, 29222339667657880⟩), (false, ⟨false, 29222319907498114⟩), (false, ⟨false, 29222310027418231⟩), (false, ⟨false, 29222305087378289⟩), (false, ⟨false, 29222302617358318⟩), (false, ⟨false, 29222301382348333⟩), (false, ⟨false, 29222300764843340⟩), (false, ⟨false, 29222300456090844⟩), (false, ⟨false, 29222300301714596⟩), (false, ⟨false, 29222300224526472⟩), (false, ⟨false, 29222300185932410⟩), (false, ⟨false, 29222300166635379⟩), (true, ⟨false, 28228799666⟩), (true, ⟨false, 14114399833⟩), (true, ⟨false, 7057199916⟩), (true, ⟨false, 3528599958⟩), (true, ⟨false, 1764299979⟩), (true, ⟨false, 882149989⟩), (true, ⟨false, 441074994⟩), (true, ⟨false, 220537497⟩), (true, ⟨false, 110268748⟩), (true, ⟨false, 55134374⟩), (true, ⟨false, 27567187⟩), (true, ⟨false, 13783593⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 42539013758818530⟩), (false, ⟨false, 41706719158101018⟩), (false, ⟨false, 41290571857742262⟩), (false, ⟨false, 41186535032652573⟩), (false, ⟨false, 41134516620107728⟩), (false, ⟨false, 41108507413835306⟩), (false, ⟨false, 41095502810699095⟩), (true, ⟨false, 13316713611480182⟩), (true, ⟨false, 9987535208610136⟩), (true, ⟨false, 9571387908251380⟩), (true, ⟨false, 9363314258072002⟩), (true, ⟨false, 9259277432982313⟩), (true, ⟨false, 9246272829846101⟩)], [(false, ⟨false, 40724465227469071⟩), (false, ⟨false, 40538946435854059⟩), (false, ⟨false, 40492566737950306⟩), (false, ⟨false, 40486769275712336⟩), (false, ⟨false, 40483870544593351⟩), (false, ⟨false, 40481121137758083⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 31869014363270235⟩), (false, ⟨false, 30320579246806317⟩), (false, ⟨false, 29546361688574358⟩), (false, ⟨false, 29449584493795363⟩), (false, ⟨false, 29425390195100614⟩), (false, ⟨false, 29419341620426926⟩), (true, ⟨false, 23986713007028476⟩), (true, ⟨false, 20889842774100641⟩), (true, ⟨false, 20502733994984661⟩), (true, ⟨false, 20405956800205666⟩), (true, ⟨false, 20357568202816168⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_b0_p41_21 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_22 : SlimCountTreeJ := .split 1 t_b0_p41_20 t_b0_p41_21

private theorem ok_b0_p41_22 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_20 ok_b0_p41_21

private def t_b0_p41_23 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4754986], [0, 0, 0, 5468474], [0, 0, 0, 6181962], [0, 0, 0, 6895450], [0, 0, 0, 7608938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6229851], [0, 0, 0, 7153488], [0, 0, 0, 8077126], [0, 0, 0, 9000763], [0, 0, 0, 9924401]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6123868], [0, 0, 0, 7039390], [0, 0, 0, 7954911], [0, 0, 0, 8870433], [0, 0, 0, 9785955]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6195655], [0, 0, 0, 7111177], [0, 0, 0, 8026698], [0, 0, 0, 8942220], [0, 0, 0, 9857742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p41_23 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_24 : SlimCountTreeJ := .split 3 t_b0_p41_22 t_b0_p41_23

private theorem ok_b0_p41_24 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_22 ok_b0_p41_23

private def t_b0_p41_25 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 51835527099939619⟩), (false, ⟨false, 50107676196608298⟩), (false, ⟨false, 49243750744942638⟩), (false, ⟨false, 48811788019109808⟩), (false, ⟨false, 48703797337651600⟩), (false, ⟨false, 48649801996922496⟩), (true, ⟨false, 67077197778844128⟩), (true, ⟨false, 66861216415927712⟩), (true, ⟨false, 66807221075198608⟩), (true, ⟨false, 66780223404834056⟩), (true, ⟨false, 66766724569651780⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3365338], [0, 0, 0, 4566666], [0, 0, 0, 5767994], [0, 0, 0, 6969322], [0, 0, 0, 8170649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward))))

private theorem ok_b0_p41_25 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_26 : SlimCountTreeJ := .split 2 t_b0_p41_24 t_b0_p41_25

private theorem ok_b0_p41_26 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_24 ok_b0_p41_25

private def t_b0_p41_27 : SlimCountTreeJ := .split 1 t_b0_p41_19 t_b0_p41_26

private theorem ok_b0_p41_27 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_19 ok_b0_p41_26

private def t_b0_p41_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p41_28 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_29 : SlimCountTreeJ := .split 3 t_b0_p41_27 t_b0_p41_28

private theorem ok_b0_p41_29 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_27 ok_b0_p41_28

private def t_b0_p41_30 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p41_30 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_31 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p41_31 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_32 : SlimCountTreeJ := .split 3 t_b0_p41_30 t_b0_p41_31

private theorem ok_b0_p41_32 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_30 ok_b0_p41_31

private def t_b0_p41_33 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_33 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_34 : SlimCountTreeJ := .split 2 t_b0_p41_32 t_b0_p41_33

private theorem ok_b0_p41_34 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_32 ok_b0_p41_33

private def t_b0_p41_35 : SlimCountTreeJ := .split 1 t_b0_p41_29 t_b0_p41_34

private theorem ok_b0_p41_35 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_29 ok_b0_p41_34

private def t_b0_p41_36 : SlimCountTreeJ := .split 3 t_b0_p41_18 t_b0_p41_35

private theorem ok_b0_p41_36 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 5
      spec_b0_p41.rootBoxShift t_b0_p41_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_18 ok_b0_p41_35

private def t_b0_p41_37 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p41_37 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p41_38 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_39 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p41_39 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_40 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 30420351], [0, 0, 0, 29294826], [0, 0, 0, 28169301], [0, 0, 0, 27043776], [0, 0, 0, 25918251]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38785336293252721⟩), (false, ⟨false, 37807422998121687⟩), (false, ⟨false, 37562944674338928⟩), (false, ⟨false, 37440705512447549⟩), (false, ⟨false, 37379585931501859⟩), (true, ⟨false, 28830204239837741⟩), (true, ⟨false, 26874377649575673⟩), (true, ⟨false, 25896464354444639⟩), (true, ⟨false, 25881184459208216⟩), (true, ⟨false, 25873544511590005⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_b0_p41_40 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_41 : SlimCountTreeJ := .split 1 t_b0_p41_39 t_b0_p41_40

private theorem ok_b0_p41_41 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_39 ok_b0_p41_40

private def t_b0_p41_42 : SlimCountTreeJ := .split 3 t_b0_p41_38 t_b0_p41_41

private theorem ok_b0_p41_42 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_38 ok_b0_p41_41

private def t_b0_p41_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 41875114225562013⟩), (false, ⟨false, 36548694490669975⟩), (false, ⟨false, 36465469182312286⟩), (true, ⟨false, 54558961011194284⟩), (true, ⟨false, 51895751143748265⟩), (true, ⟨false, 50564146210025255⟩), (true, ⟨false, 49898343743163750⟩), (true, ⟨false, 49565442509732998⟩), (true, ⟨false, 49398991893017622⟩), (true, ⟨false, 49315766584659934⟩), (true, ⟨false, 49294960257570512⟩), (true, ⟨false, 49284557094025801⟩)], [], .fast⟩, [], [6], 5, true⟩)) .leafJointInward)))

private theorem ok_b0_p41_43 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_44 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 .leafJointInward (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)) .leafJointInward)))

private theorem ok_b0_p41_44 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_45 : SlimCountTreeJ := .split 3 t_b0_p41_43 t_b0_p41_44

private theorem ok_b0_p41_45 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_43 ok_b0_p41_44

private def t_b0_p41_46 : SlimCountTreeJ := .split 2 t_b0_p41_42 t_b0_p41_45

private theorem ok_b0_p41_46 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_42 ok_b0_p41_45

private def t_b0_p41_47 : SlimCountTreeJ := .split 1 t_b0_p41_37 t_b0_p41_46

private theorem ok_b0_p41_47 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_37 ok_b0_p41_46

private def t_b0_p41_48 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p41_48 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_49 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 29024050], [0, 0, 0, 27418123], [0, 0, 0, 25812197], [0, 0, 0, 24206270], [0, 0, 0, 22600343]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20412463], [0, 0, 0, 19286938], [0, 0, 0, 18161413], [0, 0, 0, 17035888], [0, 0, 0, 15910362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p41_49 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_50 : SlimCountTreeJ := .split 1 t_b0_p41_48 t_b0_p41_49

private theorem ok_b0_p41_50 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_48 ok_b0_p41_49

private def pc_b0_p41_51 : ProbSlabCache :=
  { n := 14, pL := ⟨82, 200⟩, pU := ⟨83, 200⟩,
    massTbl := [(⟨false, 633843243055255⟩, ⟨false, 714048815117854⟩), (⟨false, 6295092721625694⟩, ⟨false, 6946847794536412⟩), (⟨false, 29027371994162906⟩, ⟨false, 31378558258372143⟩), (⟨false, 82368269248393856⟩, ⟨false, 87221755158864872⟩), (⟨false, 160688525264494227⟩, ⟨false, 166682252443423717⟩), (⟨false, 227985429007744408⟩, ⟨false, 231660079667132116⟩), (⟨false, 241476184737771984⟩, ⟨false, 242599879585166103⟩), (⟨false, 191777696353482096⟩, ⟨false, 196686593460991920⟩), (⟨false, 116610590791205511⟩, ⟨false, 122088579915424122⟩), (⟨false, 54022985564287740⟩, ⟨false, 57739898193619642⟩), (⟨false, 18770698374031604⟩, ⟨false, 20480391239617309⟩), (⟨false, 4743288957382248⟩, ⟨false, 5283208928945584⟩), (⟨false, 824045962935104⟩, ⟨false, 936979361330103⟩), (⟨false, 88098786128640⟩, ⟨false, 102260732400274⟩), (⟨false, 4372942168613⟩, ⟨false, 5181709883530⟩)],
    cumHiTbl := [⟨false, 714048815117854⟩, ⟨false, 7660896609654266⟩, ⟨false, 39039454868026409⟩, ⟨false, 126261210026891281⟩, ⟨false, 292943462470314998⟩, ⟨false, 524603542137447114⟩, ⟨false, 766079726875222101⟩, ⟨false, 957857423228707629⟩, ⟨false, 1074468014019916143⟩, ⟨false, 1128490999584205885⟩, ⟨false, 1147261697958238490⟩, ⟨false, 1152004986915621466⟩, ⟨false, 1152829032878556661⟩, ⟨false, 1152917131664685329⟩, ⟨false, 1152921504606853943⟩],
    cdfMidTbl := [⟨⟨false, 672837104271798⟩, ⟨false, 672837104271799⟩⟩, ⟨⟨false, 7286682682432864⟩, ⟨false, 7286682682432893⟩⟩, ⟨⟨false, 37471148140210495⟩, ⟨false, 37471148140210706⟩⟩, ⟨⟨false, 122244540489713807⟩, ⟨false, 122244540489714382⟩⟩, ⟨⟨false, 285929335292211776⟩, ⟨false, 285929335292213352⟩⟩, ⟨⟨false, 515784579057420838⟩, ⟨false, 515784579057424416⟩⟩, ⟨⟨false, 757866165576099745⟩, ⟨false, 757866165576106326⟩⟩, ⟨⟨false, 952120083025737505⟩, ⟨false, 952120083025747518⟩⟩, ⟨⟨false, 1071462250395063406⟩, ⟨false, 1071462250395076422⟩⟩, ⟨⟨false, 1127324541504107826⟩, ⟨false, 1127324541504124846⟩⟩, ⟨⟨false, 1146935771361538037⟩, ⟨false, 1146935771361557059⟩⟩, ⟨⟨false, 1151942893878328613⟩, ⟨false, 1151942893878348363⟩⟩, ⟨⟨false, 1152821803681807775⟩, ⟨false, 1152821803681827707⟩⟩, ⟨⟨false, 1152916743202314529⟩, ⟨false, 1152916743202334489⟩⟩, ⟨⟨false, 1152921504606838424⟩, ⟨false, 1152921504606858385⟩⟩] }

private theorem pc_b0_p41_51_eq :
    pc_b0_p41_51 = buildProbSlabCache spec_b0_p41.n ⟨82, 200⟩ ⟨83, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p41_52 : ProbSlabCache :=
  { n := 14, pL := ⟨83, 200⟩, pU := ⟨84, 200⟩,
    massTbl := [(⟨false, 562071609876048⟩, ⟨false, 633843243055256⟩), (⟨false, 5698243217364068⟩, ⟨false, 6295092721625708⟩), (⟨false, 26821041350696411⟩, ⟨false, 29027371994162997⟩), (⟨false, 77688533567534344⟩, ⟨false, 82368269248394220⟩), (⟨false, 154707338397417806⟩, ⟨false, 160688525264496229⟩), (⟨false, 224058903885915098⟩, ⟨false, 227985429007746410⟩), (⟨false, 242599879585163100⟩, ⟨false, 243374326634703264⟩), (⟨false, 196686593460985056⟩, ⟨false, 201413235835616376⟩), (⟨false, 122088579915421119⟩, ⟨false, 127619593395843549⟩), (⟨false, 57739898193617640⟩, ⟨false, 61609458880751782⟩), (⟨false, 20480391239616308⟩, ⟨false, 22306873043031577⟩), (⟨false, 5283208928945220⟩, ⟨false, 5873910142992528⟩), (⟨false, 936979361330012⟩, ⟨false, 1063380284507268⟩), (⟨false, 102260732400246⟩, ⟨false, 118466769096312⟩), (⟨false, 5181709883529⟩, ⟨false, 6127591504981⟩)],
    cumHiTbl := [⟨false, 633843243055256⟩, ⟨false, 6928935964680964⟩, ⟨false, 35956307958843961⟩, ⟨false, 118324577207238181⟩, ⟨false, 279013102471734410⟩, ⟨false, 506998531479480820⟩, ⟨false, 749598411064646923⟩, ⟨false, 946285004525638843⟩, ⟨false, 1068373584441062965⟩, ⟨false, 1126113482634682607⟩, ⟨false, 1146593873874299916⟩, ⟨false, 1151877082803245500⟩, ⟨false, 1152814062164575603⟩, ⟨false, 1152916322896975877⟩, ⟨false, 1152921504606859407⟩],
    cdfMidTbl := [⟨⟨false, 596956596503977⟩, ⟨false, 596956596503979⟩⟩, ⟨⟨false, 6587018925372203⟩, ⟨false, 6587018925372233⟩⟩, ⟨⟨false, 34493511019734721⟩, ⟨false, 34493511019734842⟩⟩, ⟨⟨false, 114500106380396145⟩, ⟨false, 114500106380396630⟩⟩, ⟨⟨false, 272195509467880407⟩, ⟨false, 272195509467881893⟩⟩, ⟨⟨false, 498248147370109545⟩, ⟨false, 498248147370113033⟩⟩, ⟨⟨false, 741278987689888056⟩, ⟨false, 741278987689894547⟩⟩, ⟨⟨false, 940352686443549216⟩, ⟨false, 940352686443562571⟩⟩, ⟨⟨false, 1065200944943030733⟩, ⟨false, 1065200944943047091⟩⟩, ⟨⟨false, 1124856622108733351⟩, ⟨false, 1124856622108751711⟩⟩, ⟨⟨false, 1146235373367686439⟩, ⟨false, 1146235373367705800⟩⟩, ⟨⟨false, 1151807361600609187⟩, ⟨false, 1151807361600628912⟩⟩, ⟨⟨false, 1152805775801143574⟩, ⟨false, 1152805775801163481⟩⟩, ⟨⟨false, 1152915868354124250⟩, ⟨false, 1152915868354144185⟩⟩, ⟨⟨false, 1152921504606836627⟩, ⟨false, 1152921504606856563⟩⟩] }

private theorem pc_b0_p41_52_eq :
    pc_b0_p41_52 = buildProbSlabCache spec_b0_p41.n ⟨83, 200⟩ ⟨84, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p41_53 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95148705297945246⟩), (false, ⟨false, 94299163286356449⟩), (false, ⟨false, 93874392280562050⟩), (false, ⟨false, 93662006777664851⟩), (false, ⟨false, 93555814026216251⟩), (false, ⟨false, 93502717650491951⟩), (true, ⟨false, 95148705297945246⟩), (true, ⟨false, 94299163286356449⟩), (true, ⟨false, 93874392280562050⟩), (true, ⟨false, 93662006777664851⟩), (true, ⟨false, 93555814026216251⟩), (true, ⟨false, 93502717650491951⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 22462378], [0, 0, 0, 20856451], [0, 0, 0, 19250524], [0, 0, 0, 17644598], [0, 0, 0, 16038671]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12245069], [0, 0, 0, 11442525], [0, 0, 0, 10639981], [0, 0, 0, 9837436], [0, 0, 0, 9034892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p41_53 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_51 spec_b0_p41 6
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_54 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 32382555], [0, 0, 0, 30051499], [0, 0, 0, 27720444], [0, 0, 0, 25389388], [0, 0, 0, 23058332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8671194], [0, 0, 0, 8106741], [0, 0, 0, 7542289], [0, 0, 0, 6977836], [0, 0, 0, 6413384]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23067345], [0, 0, 0, 20733456], [0, 0, 0, 18399567], [0, 0, 0, 16065678], [0, 0, 0, 13731789]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p41_54 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_52 spec_b0_p41 6
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_55 : SlimCountTreeJ := .split 0 t_b0_p41_53 t_b0_p41_54

private theorem ok_b0_p41_55 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_55 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_51_eq pc_b0_p41_52_eq ok_b0_p41_53 ok_b0_p41_54

private def t_b0_p41_56 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22580747], [0, 0, 0, 19368894], [0, 0, 0, 16157040], [0, 0, 0, 12945187], [0, 0, 0, 9733334]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 33072921], [0, 0, 0, 30739032], [0, 0, 0, 28405143], [0, 0, 0, 26071254], [0, 0, 0, 23737365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16062905], [0, 0, 0, 14468827], [0, 0, 0, 12874749], [0, 0, 0, 11280672], [0, 0, 0, 9686594]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p41_56 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_57 : SlimCountTreeJ := .split 1 t_b0_p41_55 t_b0_p41_56

private theorem ok_b0_p41_57 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨29421, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 800000⟩, lamU := ⟨58842, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_55 ok_b0_p41_56

private def t_b0_p41_58 : SlimCountTreeJ := .split 3 t_b0_p41_50 t_b0_p41_57

private theorem ok_b0_p41_58 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_50 ok_b0_p41_57

private def t_b0_p41_59 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 81633988993059940⟩), (false, ⟨false, 80492201426931914⟩), (false, ⟨false, 79921307643867901⟩), (false, ⟨false, 79635860752335895⟩), (false, ⟨false, 79493137306569892⟩), (false, ⟨false, 79421775583686890⟩), (false, ⟨false, 79386094722245389⟩), (false, ⟨false, 79368254291524639⟩), (true, ⟨false, 63940103703169431⟩), (true, ⟨false, 61656528570913380⟩), (true, ⟨false, 61371081679381373⟩), (true, ⟨false, 61353241248660622⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 21102363], [0, 0, 0, 19968471], [0, 0, 0, 18834580], [0, 0, 0, 17700688], [0, 0, 0, 16566797]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p41_59 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_60 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)))) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 6, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21273329], [0, 0, 0, 20147804], [0, 0, 0, 19022279], [0, 0, 0, 17896753], [0, 0, 0, 16771228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p41_60 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_61 : SlimCountTreeJ := .split 1 t_b0_p41_59 t_b0_p41_60

private theorem ok_b0_p41_61 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_59 ok_b0_p41_60

private def t_b0_p41_62 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11893980], [0, 0, 0, 10247513], [0, 0, 0, 8601046], [0, 0, 0, 6954579], [0, 0, 0, 5308112]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23208601], [0, 0, 0, 21614523], [0, 0, 0, 20020446], [0, 0, 0, 18426368], [0, 0, 0, 16832290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16818458], [0, 0, 0, 14550676], [0, 0, 0, 12282893], [0, 0, 0, 10015110], [0, 0, 0, 7747327]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16820873], [0, 0, 0, 14569822], [0, 0, 0, 12318772], [0, 0, 0, 10067722], [0, 0, 0, 7816671]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_b0_p41_62 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_63 : SlimCountTreeJ := .split 3 t_b0_p41_61 t_b0_p41_62

private theorem ok_b0_p41_63 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_61 ok_b0_p41_62

private def t_b0_p41_64 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20661318], [0, 0, 0, 19527427], [0, 0, 0, 18393535], [0, 0, 0, 17259644], [0, 0, 0, 16125752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15122802], [0, 0, 0, 14299569], [0, 0, 0, 13476335], [0, 0, 0, 12653102], [0, 0, 0, 11829868]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p41_64 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_51 spec_b0_p41 6
      { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_65 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20579843], [0, 0, 0, 19454318], [0, 0, 0, 18328793], [0, 0, 0, 17203268], [0, 0, 0, 16077742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58908546991647161⟩), (false, ⟨false, 56944928758592255⟩), (false, ⟨false, 55963119642064802⟩), (false, ⟨false, 55840393502498870⟩), (false, ⟨false, 55809711967607387⟩), (false, ⟨false, 55794371200161645⟩), (true, ⟨false, 79924253573332699⟩), (true, ⟨false, 78942444456805246⟩), (true, ⟨false, 78911762921913763⟩), (true, ⟨false, 78896422154468021⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 15096831], [0, 0, 0, 14279671], [0, 0, 0, 13462512], [0, 0, 0, 12645352], [0, 0, 0, 11828193]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p41_65 :
    checkJointSubtreeFast sqN_b0_p41 pc_b0_p41_52 spec_b0_p41 6
      { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_66 : SlimCountTreeJ := .split 0 t_b0_p41_64 t_b0_p41_65

private theorem ok_b0_p41_66 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_66 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨82, 200⟩, pU := ⟨83, 200⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨83, 200⟩, pU := ⟨84, 200⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p41_51_eq pc_b0_p41_52_eq ok_b0_p41_64 ok_b0_p41_65

private def t_b0_p41_67 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18557169], [0, 0, 0, 17740009], [0, 0, 0, 16922850], [0, 0, 0, 16105691], [0, 0, 0, 15288531]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward)) .leafJointInward))

private theorem ok_b0_p41_67 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_68 : SlimCountTreeJ := .split 1 t_b0_p41_66 t_b0_p41_67

private theorem ok_b0_p41_68 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨58842, 800000⟩, lamU := ⟨88263, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨88263, 800000⟩, lamU := ⟨117684, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_66 ok_b0_p41_67

private def t_b0_p41_69 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11744011], [0, 0, 0, 10097544], [0, 0, 0, 8451077], [0, 0, 0, 6804610], [0, 0, 0, 5158143]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_b0_p41_69 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_70 : SlimCountTreeJ := .split 3 t_b0_p41_68 t_b0_p41_69

private theorem ok_b0_p41_70 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_68 ok_b0_p41_69

private def t_b0_p41_71 : SlimCountTreeJ := .split 2 t_b0_p41_63 t_b0_p41_70

private theorem ok_b0_p41_71 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_63 ok_b0_p41_70

private def t_b0_p41_72 : SlimCountTreeJ := .split 1 t_b0_p41_58 t_b0_p41_71

private theorem ok_b0_p41_72 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_58 ok_b0_p41_71

private def t_b0_p41_73 : SlimCountTreeJ := .split 3 t_b0_p41_47 t_b0_p41_72

private theorem ok_b0_p41_73 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_47 ok_b0_p41_72

private def t_b0_p41_74 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p41_74 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_74 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_75 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p41_75 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_76 : SlimCountTreeJ := .split 3 t_b0_p41_74 t_b0_p41_75

private theorem ok_b0_p41_76 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_74 ok_b0_p41_75

private def t_b0_p41_77 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p41_77 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_77 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_78 : SlimCountTreeJ := .split 2 t_b0_p41_76 t_b0_p41_77

private theorem ok_b0_p41_78 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_78 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_76 ok_b0_p41_77

private def t_b0_p41_79 : SlimCountTreeJ := .split 1 t_b0_p41_73 t_b0_p41_78

private theorem ok_b0_p41_79 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_73 ok_b0_p41_78

private def t_b0_p41_80 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6848713], [0, 0, 0, 7255329], [0, 0, 0, 9387433], [0, 0, 0, 11519536], [0, 0, 0, 13651640]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p41_80 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_81 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2474559], [0, 0, 0, 2481537], [0, 0, 0, 3156148], [0, 0, 0, 3830759], [0, 0, 0, 4505370]⟩) (.active ⟨[0, 0, 0, 724143], [0, 0, 0, 717165], [0, 0, 0, 42554], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5215166], [0, 0, 0, 5644688], [0, 0, 0, 7192648], [0, 0, 0, 8740609], [0, 0, 0, 10288569]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p41_81 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_82 : SlimCountTreeJ := .split 1 t_b0_p41_80 t_b0_p41_81

private theorem ok_b0_p41_82 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨29421, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 400000⟩, lamU := ⟨58842, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_80 ok_b0_p41_81

private def t_b0_p41_83 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p41_83 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_84 : SlimCountTreeJ := .split 3 t_b0_p41_82 t_b0_p41_83

private theorem ok_b0_p41_84 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_82 ok_b0_p41_83

private def t_b0_p41_85 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p41_85 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_86 : SlimCountTreeJ := .split 1 t_b0_p41_84 t_b0_p41_85

private theorem ok_b0_p41_86 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ } t_b0_p41_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨29421, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨29421, 200000⟩, lamU := ⟨58842, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_84 ok_b0_p41_85

private def t_b0_p41_87 : SlimCountTreeJ := .split 3 t_b0_p41_79 t_b0_p41_86

private theorem ok_b0_p41_87 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 6
      spec_b0_p41.rootBoxShift t_b0_p41_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ }) (rBox := { pL := ⟨41, 100⟩, pU := ⟨42, 100⟩, lamL := ⟨0, 100000⟩, lamU := ⟨29421, 100000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨52131, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p41_79 ok_b0_p41_86

private def t_b0_p41_88 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.ownSingle 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p41_88 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 7
      spec_b0_p41.rootBoxShift t_b0_p41_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_89 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_89 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 8
      spec_b0_p41.rootBoxShift t_b0_p41_89 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_90 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_90 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 9
      spec_b0_p41.rootBoxShift t_b0_p41_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_91 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_91 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 10
      spec_b0_p41.rootBoxShift t_b0_p41_91 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_92 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_92 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 11
      spec_b0_p41.rootBoxShift t_b0_p41_92 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_93 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_93 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 12
      spec_b0_p41.rootBoxShift t_b0_p41_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_94 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_94 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 13
      spec_b0_p41.rootBoxShift t_b0_p41_94 = true := by
  prawitz_kernel_rfl

private def t_b0_p41_95 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p41_95 :
    checkJointSubtreeFast sqN_b0_p41 rc0_b0_p41 spec_b0_p41 14
      spec_b0_p41.rootBoxShift t_b0_p41_95 = true := by
  prawitz_kernel_rfl

private def roots_b0_p41 : List SlimCountTreeJ :=
  [t_b0_p41_1, t_b0_p41_2, t_b0_p41_3, t_b0_p41_4, t_b0_p41_5, t_b0_p41_36, t_b0_p41_87, t_b0_p41_88, t_b0_p41_89, t_b0_p41_90, t_b0_p41_91, t_b0_p41_92, t_b0_p41_93, t_b0_p41_94, t_b0_p41_95]

private theorem roots_b0_p41_ok :
    checkJointCountForestFast spec_b0_p41 roots_b0_p41 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p41_eq rc0_b0_p41_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p41_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p41_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p41_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p41_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p41_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p41_36
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p41_87
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p41_88
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p41_89
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p41_90
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p41_91
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p41_92
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p41_93
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p41_94
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p41_95
    (by decide))))))))))))))))

theorem b0_p41_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p41 P H) :
    Real.sqrt (spec_b0_p41.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p41.n H - gaussianCDF (H / Real.sqrt (spec_b0_p41.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p41_ok

end BerryEsseen.Data.Finite12To14.N14

end
