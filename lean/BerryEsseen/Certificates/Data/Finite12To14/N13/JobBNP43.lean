module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p43 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    lamMax := ⟨413107, 1000000⟩, d0 := ⟨79999, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨498869, 1000000⟩, outer1 := ⟨115057, 200000⟩,
    hMinus := ⟨1708017, 1000000⟩, hPlus := ⟨1708017, 1000000⟩,
    dCap := ⟨289133, 250000⟩,
    bCharge := ⟨2741, 1000000⟩, gCharge := ⟨3605641, 500000⟩, hCharge := ⟨1396481, 500000⟩,
    gapA := ⟨262303, 500000⟩, gapB := ⟨774319, 1000000⟩,
    quads := [
    { a := ⟨false, 167813, 200000⟩, fPlus := ⟨false, 89519, 200000⟩, fMinus := ⟨false, 599719, 1000000⟩, qBudget := ⟨463223, 1000000⟩ },
    { a := ⟨false, 441847, 500000⟩, fPlus := ⟨false, 89519, 200000⟩, fMinus := ⟨false, 599719, 1000000⟩, qBudget := ⟨523463, 1000000⟩ },
    { a := ⟨false, 419687, 500000⟩, fPlus := ⟨false, 22379, 50000⟩, fMinus := ⟨false, 599897, 1000000⟩, qBudget := ⟨463487, 1000000⟩ },
    { a := ⟨false, 884029, 1000000⟩, fPlus := ⟨false, 22379, 50000⟩, fMinus := ⟨false, 599897, 1000000⟩, qBudget := ⟨523739, 1000000⟩ },
    { a := ⟨false, 768319, 1000000⟩, fPlus := ⟨false, 223613, 500000⟩, fMinus := ⟨false, 301969, 500000⟩, qBudget := ⟨469493, 1000000⟩ },
    { a := ⟨false, 40501, 50000⟩, fPlus := ⟨false, 223613, 500000⟩, fMinus := ⟨false, 301969, 500000⟩, qBudget := ⟨265009, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 18161, 500000⟩, ⟨false, 204253, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p43 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p43_eq :
    sqN_bn_p43 = sqrtCheckedF (DInterval.ofNat spec_bn_p43.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p43 : ProbSlabCache :=
  { n := 13, pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    massTbl := [(⟨false, 614107060989763⟩, ⟨false, 772988198764568⟩), (⟨false, 6272664980109710⟩, ⟨false, 7580708826480595⟩), (⟨false, 29571134906231490⟩, ⟨false, 34312682056701594⟩), (⟨false, 85193031515571694⟩, ⟨false, 94911687794268202⟩), (⟨false, 167343454762729960⟩, ⟨false, 179000112945330820⟩), (⟨false, 236671457450146290⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 247941526852536660⟩), (⟨false, 184435852067120940⟩, ⟨false, 194811199669849620⟩), (⟨false, 104351863669554501⟩, ⟨false, 114799456948304700⟩), (⟨false, 43734211869306530⟩, ⟨false, 50110874064736485⟩), (⟨false, 13196990248281840⟩, ⟨false, 15749131848917038⟩), (⟨false, 2715170242469490⟩, ⟨false, 3374813967625152⟩), (⟨false, 341381053877734⟩, ⟨false, 441939924331867⟩), (⟨false, 19810236594795⟩, ⟨false, 26710654767310⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 689333780603214⟩, ⟨false, 689333780603215⟩⟩, ⟨⟨false, 7588771885578734⟩, ⟨false, 7588771885578761⟩⟩, ⟨⟨false, 39460512512102870⟩, ⟨false, 39460512512102975⟩⟩, ⟨⟨false, 129434718351582260⟩, ⟨false, 129434718351582937⟩⟩, ⟨⟨false, 302615158794828210⟩, ⟨false, 302615158794829602⟩⟩, ⟨⟨false, 542615662984316967⟩, ⟨false, 542615662984319646⟩⟩, ⟨⟨false, 788987861975296743⟩, ⟨false, 788987861975301138⟩⟩, ⟨⟨false, 978672652348882107⟩, ⟨false, 978672652348889934⟩⟩, ⟨⟨false, 1088203029091151304⟩, ⟨false, 1088203029091160418⟩⟩, ⟨⟨false, 1135052305278847429⟩, ⟨false, 1135052305278857258⟩⟩, ⟨⟨false, 1149480223963199745⟩, ⟨false, 1149480223963210146⟩⟩, ⟨⟨false, 1152509738666832825⟩, ⟨false, 1152509738666843382⟩⟩, ⟨⟨false, 1152898481704024685⟩, ⟨false, 1152898481704035268⟩⟩, ⟨⟨false, 1152921504606839996⟩, ⟨false, 1152921504606850580⟩⟩] }

private theorem rc0_bn_p43_eq :
    rc0_bn_p43 = buildProbSlabCache spec_bn_p43.n
      spec_bn_p43.rootBoxShift.pL spec_bn_p43.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_1 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 0
      spec_bn_p43.rootBoxShift t_bn_p43_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_2 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 1
      spec_bn_p43.rootBoxShift t_bn_p43_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_3 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 2
      spec_bn_p43.rootBoxShift t_bn_p43_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_4 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 3
      spec_bn_p43.rootBoxShift t_bn_p43_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_5 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 4
      spec_bn_p43.rootBoxShift t_bn_p43_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_6 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p43_6 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_7 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p43_7 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨413107, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_8 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.leafRhoFloor ⟨75476271, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 67661071179124353⟩), (false, ⟨false, 62022648580863990⟩), (false, ⟨false, 59203437281733808⟩), (false, ⟨false, 58498634456951262⟩), (false, ⟨false, 58146233044559989⟩), (false, ⟨false, 57970032338364353⟩), (false, ⟨false, 57881931985266535⟩), (false, ⟨false, 57859906896992080⟩), (true, ⟨false, 82369545871754366⟩), (true, ⟨false, 76731123273494003⟩), (true, ⟨false, 76643022920396184⟩), (true, ⟨false, 76620997832121729⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))) (.split 1 .leafRhoVarEmpty (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p43_8 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_9 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.leafRhoFloor ⟨75476271, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 1 .leafRhoVarEmpty (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_9 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_10 : SlimCountTreeJ := .split 3 t_bn_p43_8 t_bn_p43_9

private theorem ok_bn_p43_10 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_8 ok_bn_p43_9

private def t_bn_p43_11 : SlimCountTreeJ := .split 1 t_bn_p43_7 t_bn_p43_10

private theorem ok_bn_p43_11 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨413107, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 8000000⟩, lamU := ⟨826214, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_7 ok_bn_p43_10

private def t_bn_p43_12 : SlimCountTreeJ := .split 3 t_bn_p43_6 t_bn_p43_11

private theorem ok_bn_p43_12 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_6 ok_bn_p43_11

private def t_bn_p43_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 46571067191896682⟩), (false, ⟨false, 41597718121711293⟩), (false, ⟨false, 40976049487938119⟩), (false, ⟨false, 40665215171051532⟩), (false, ⟨false, 40587506591829885⟩), (false, ⟨false, 40568079447024473⟩), (false, ⟨false, 40558365874621767⟩), (true, ⟨false, 19893396280741556⟩), (true, ⟨false, 19737979122298262⟩), (true, ⟨false, 19660270543076615⟩), (true, ⟨false, 19640843398271203⟩)], [(false, ⟨false, 40511827997465834⟩), (false, ⟨false, 40500193528176851⟩)], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39765148947806940⟩), (false, ⟨false, 36597822082704669⟩), (false, ⟨false, 35014158650153534⟩), (false, ⟨false, 34222326933877966⟩), (false, ⟨false, 33826411075740182⟩), (false, ⟨false, 33628453146671290⟩), (false, ⟨false, 33616080776104484⟩), (true, ⟨false, 12669307460409082⟩), (true, ⟨false, 11085644027857946⟩), (true, ⟨false, 10293812311582378⟩), (true, ⟨false, 9897896453444594⟩), (true, ⟨false, 9699938524375702⟩), (true, ⟨false, 9600959559841256⟩), (true, ⟨false, 9551470077574033⟩), (true, ⟨false, 9526725336440422⟩)], [(false, ⟨false, 33214365369263510⟩), (false, ⟨false, 33113936517553266⟩), (false, ⟨false, 33088829304625705⟩), (false, ⟨false, 33076275698161924⟩), (false, ⟨false, 33069998894930034⟩), (false, ⟨false, 33066860493314089⟩), (false, ⟨false, 33060851864048405⟩), (false, ⟨false, 33057847549415563⟩)], (.ownSingle 10)⟩, [], [], 0, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16687971102836541⟩), (false, ⟨false, 13906642585697117⟩), (false, ⟨false, 13211310456412261⟩), (false, ⟨false, 13124393940251654⟩), (false, ⟨false, 13118961657991616⟩), (true, ⟨false, 40537145643732634⟩), (true, ⟨false, 39841813514447778⟩), (true, ⟨false, 39494147449805350⟩), (true, ⟨false, 39320314417484136⟩), (true, ⟨false, 39233397901323529⟩), (true, ⟨false, 39189939643243225⟩), (true, ⟨false, 39184507360983187⟩)], [(true, ⟨false, 39064700073326256⟩), (true, ⟨false, 39004796429497791⟩), (true, ⟨false, 38974844607583558⟩), (true, ⟨false, 38959868696626442⟩), (true, ⟨false, 38956124718887163⟩)], (.ownSingle 7)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30785126104673350⟩), (false, ⟨false, 27643768533396155⟩), (false, ⟨false, 27251098836986505⟩), (false, ⟨false, 27202015124935298⟩), (false, ⟨false, 27177473268909695⟩), (false, ⟨false, 27165202340896893⟩), (false, ⟨false, 27159066876890492⟩), (true, ⟨false, 6282715142554389⟩), (true, ⟨false, 3141357571277194⟩), (true, ⟨false, 2356018178457895⟩), (true, ⟨false, 1963348482048246⟩), (true, ⟨false, 1767013633843421⟩), (true, ⟨false, 1668846209741009⟩), (true, ⟨false, 1656575281728207⟩)], [(false, ⟨false, 26826984887544050⟩), (false, ⟨false, 26660943892870829⟩), (false, ⟨false, 26577923395534219⟩), (false, ⟨false, 26536413146865914⟩), (false, ⟨false, 26515658022531761⟩), (false, ⟨false, 26505280460364685⟩), (false, ⟨false, 26500091679281147⟩), (false, ⟨false, 26497497288739378⟩), (false, ⟨false, 26496200093468493⟩), (false, ⟨false, 26495551495833051⟩), (false, ⟨false, 26487765790623230⟩), (false, ⟨false, 26485819364320774⟩), (false, ⟨false, 26484846151169546⟩), (false, ⟨false, 26484359544593932⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_13 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_13 = true := by
  prawitz_kernel_rfl

private def pc_bn_p43_14 : ProbSlabCache :=
  { n := 13, pL := ⟨86, 200⟩, pU := ⟨87, 200⟩,
    massTbl := [(⟨false, 689333780603214⟩, ⟨false, 772988198764568⟩), (⟨false, 6899438104975520⟩, ⟨false, 7580708826480595⟩), (⟨false, 31871740626524136⟩, ⟨false, 34312682056701594⟩), (⟨false, 89974205839479390⟩, ⟨false, 94911687794268202⟩), (⟨false, 173180440443245950⟩, ⟨false, 179000112945330820⟩), (⟨false, 240000504189488757⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 246372198990981492⟩), (⟨false, 184435852067120940⟩, ⟨false, 189684790373588796⟩), (⟨false, 104351863669554501⟩, ⟨false, 109530376742270484⟩), (⟨false, 43734211869306530⟩, ⟨false, 46849276187696840⟩), (⟨false, 13196990248281840⟩, ⟨false, 14427918684352888⟩), (⟨false, 2715170242469490⟩, ⟨false, 3029514703633236⟩), (⟨false, 341381053877734⟩, ⟨false, 388743037191886⟩), (⟨false, 19810236594795⟩, ⟨false, 23022902815312⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 730055699942428⟩, ⟨false, 730055699942429⟩⟩, ⟨⟨false, 7963074506861008⟩, ⟨false, 7963074506861035⟩⟩, ⟨⟨false, 41037407201052628⟩, ⟨false, 41037407201052733⟩⟩, ⟨⟨false, 133460982997009462⟩, ⟨false, 133460982997009853⟩⟩, ⟨⟨false, 309554359788865557⟩, ⟨false, 309554359788866663⟩⟩, ⟨⟨false, 551120340110381121⟩, ⟨false, 551120340110383514⟩⟩, ⟨⟨false, 796588267250598045⟩, ⟨false, 796588267250603870⟩⟩, ⟨⟨false, 983662943000630973⟩, ⟨false, 983662943000638514⟩⟩, ⟨⟨false, 1090592190483303588⟩, ⟨false, 1090592190483313703⟩⟩, ⟨⟨false, 1135865709363632613⟩, ⟨false, 1135865709363643443⟩⟩, ⟨⟨false, 1149667152123627217⟩, ⟨false, 1149667152123638333⟩⟩, ⟨⟨false, 1152535773986837905⟩, ⟨false, 1152535773986849177⟩⟩, ⟨⟨false, 1152900143724235441⟩, ⟨false, 1152900143724246739⟩⟩, ⟨⟨false, 1152921504606841261⟩, ⟨false, 1152921504606852560⟩⟩] }

private theorem pc_bn_p43_14_eq :
    pc_bn_p43_14 = buildProbSlabCache spec_bn_p43.n ⟨86, 200⟩ ⟨87, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p43_15 : ProbSlabCache :=
  { n := 13, pL := ⟨87, 200⟩, pU := ⟨88, 200⟩,
    massTbl := [(⟨false, 614107060989763⟩, ⟨false, 689333780603215⟩), (⟨false, 6272664980109710⟩, ⟨false, 6899438104975546⟩), (⟨false, 29571134906231490⟩, ⟨false, 31871740626524214⟩), (⟨false, 85193031515571694⟩, ⟨false, 89974205839479962⟩), (⟨false, 167343454762729960⟩, ⟨false, 173180440443246665⟩), (⟨false, 236671457450146290⟩, ⟨false, 240000504189490044⟩), (⟨false, 246372198990979776⟩, ⟨false, 247941526852536660⟩), (⟨false, 189684790373585364⟩, ⟨false, 194811199669849620⟩), (⟨false, 109530376742269197⟩, ⟨false, 114799456948304700⟩), (⟨false, 46849276187696125⟩, ⟨false, 50110874064736485⟩), (⟨false, 14427918684352316⟩, ⟨false, 15749131848917038⟩), (⟨false, 3029514703633080⟩, ⟨false, 3374813967625152⟩), (⟨false, 388743037191860⟩, ⟨false, 441939924331867⟩), (⟨false, 23022902815311⟩, ⟨false, 26710654767310⟩)],
    cumHiTbl := [⟨false, 689333780603215⟩, ⟨false, 7588771885578761⟩, ⟨false, 39460512512102975⟩, ⟨false, 129434718351582937⟩, ⟨false, 302615158794829602⟩, ⟨false, 542615662984319646⟩, ⟨false, 788987861975301138⟩, ⟨false, 978672652348889934⟩, ⟨false, 1088203029091160418⟩, ⟨false, 1135052305278857258⟩, ⟨false, 1149480223963210146⟩, ⟨false, 1152509738666843382⟩, ⟨false, 1152898481704035268⟩, ⟨false, 1152921504606850580⟩],
    cdfMidTbl := [⟨⟨false, 650717652052223⟩, ⟨false, 650717652052225⟩⟩, ⟨⟨false, 7230196133913586⟩, ⟨false, 7230196133913614⟩⟩, ⟨⟨false, 37934429049266596⟩, ⟨false, 37934429049266780⟩⟩, ⟨⟨false, 125498352548606598⟩, ⟨false, 125498352548607354⟩⟩, ⟨⟨false, 295761537130656443⟩, ⟨false, 295761537130658629⟩⟩, ⟨⟨false, 534129995545525940⟩, ⟨false, 534129995545530700⟩⟩, ⟨⟨false, 781326915383168000⟩, ⟨false, 781326915383176192⟩⟩, ⟨⟨false, 973591186368000332⟩, ⟨false, 973591186368011956⟩⟩, ⟨⟨false, 1085745344442485573⟩, ⟨false, 1085745344442499771⟩⟩, ⟨⟨false, 1134207017684546938⟩, ⟨false, 1134207017684562566⟩⟩, ⟨⟨false, 1149283982693188188⟩, ⟨false, 1149283982693204388⟩⟩, ⟨⟨false, 1152482126785930254⟩, ⟨false, 1152482126785946610⟩⟩, ⟨⟨false, 1152896701020174593⟩, ⟨false, 1152896701020190975⟩⟩, ⟨⟨false, 1152921504606838784⟩, ⟨false, 1152921504606855168⟩⟩] }

private theorem pc_bn_p43_15_eq :
    pc_bn_p43_15 = buildProbSlabCache spec_bn_p43.n ⟨87, 200⟩ ⟨88, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_16 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 54736850482721503⟩), (false, ⟨false, 51905545255594154⟩), (false, ⟨false, 50489892642030479⟩), (false, ⟨false, 49782066335248642⟩), (false, ⟨false, 49428153181857723⟩), (false, ⟨false, 49251196605162264⟩), (false, ⟨false, 49206957460988399⟩), (true, ⟨false, 33975662725528186⟩), (true, ⟨false, 28313052271273488⟩), (true, ⟨false, 25481747044146139⟩), (true, ⟨false, 24066094430582465⟩), (true, ⟨false, 23358268123800628⟩), (true, ⟨false, 23181311547105168⟩), (true, ⟨false, 23137072402931303⟩), (true, ⟨false, 23114952830844370⟩), (true, ⟨false, 23103893044800904⟩)], [(false, ⟨false, 49179178389012036⟩), (false, ⟨false, 49165288853023855⟩), (false, ⟨false, 49158344085029764⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 61280977860623336⟩), (false, ⟨false, 57920977575888668⟩), (false, ⟨false, 56240977433521334⟩), (false, ⟨false, 55400977362337667⟩), (false, ⟨false, 55295977353439708⟩), (false, ⟨false, 55282852352327463⟩), (true, ⟨false, 40320003416816016⟩), (true, ⟨false, 33600002847346680⟩), (true, ⟨false, 30240002562612012⟩), (true, ⟨false, 28560002420244678⟩), (true, ⟨false, 28350002402448761⟩), (true, ⟨false, 28297502397999781⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_16 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_17 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23561250176133077⟩), (false, ⟨false, 11780625088066538⟩), (false, ⟨false, 10308046952058220⟩), (false, ⟨false, 10123974685057180⟩), (false, ⟨false, 10031938551556660⟩), (false, ⟨false, 9985920484806400⟩), (false, ⟨false, 9962911451431270⟩), (false, ⟨false, 9951406934743705⟩), (true, ⟨false, 59752863904439521⟩), (true, ⟨false, 53862551360406251⟩), (true, ⟨false, 50917395088389616⟩), (true, ⟨false, 49444816952381299⟩), (true, ⟨false, 48708527884377140⟩), (true, ⟨false, 48524455617376100⟩), (true, ⟨false, 48432419483875580⟩), (true, ⟨false, 48386401417125320⟩), (true, ⟨false, 48374896900437755⟩)], [(true, ⟨false, 47994169301308651⟩), (true, ⟨false, 47898987401526375⟩), (true, ⟨false, 47851396451635237⟩), (true, ⟨false, 47839498714162452⟩), (true, ⟨false, 47836524279794256⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 30676145840284787⟩), (false, ⟨false, 20578316531094223⟩), (false, ⟨false, 15529401876498941⟩), (false, ⟨false, 13004944549201300⟩), (false, ⟨false, 12847165966245197⟩), (false, ⟨false, 12768276674767145⟩), (false, ⟨false, 12758415513332388⟩), (true, ⟨false, 44044833159277221⟩), (true, ⟨false, 33947003850086657⟩), (true, ⟨false, 28898089195491375⟩), (true, ⟨false, 26373631868193734⟩), (true, ⟨false, 26058074702281528⟩), (true, ⟨false, 25900296119325425⟩), (true, ⟨false, 25821406827847374⟩), (true, ⟨false, 25801684504977861⟩), (true, ⟨false, 25791823343543104⟩)], [(false, ⟨false, 12473674476903796⟩), (false, ⟨false, 12331303958689500⟩), (false, ⟨false, 12295711329135926⟩), (false, ⟨false, 12277915014359139⟩), (false, ⟨false, 12269016856970745⟩), (false, ⟨false, 12264567778276548⟩), (false, ⟨false, 12262343238929450⟩), (false, ⟨false, 12261230969255901⟩), (false, ⟨false, 12260674834419126⟩), (true, ⟨false, 25670407793377665⟩), (true, ⟨false, 25640053905836305⟩), (true, ⟨false, 25624876962065625⟩), (true, ⟨false, 25617288490180285⟩), (true, ⟨false, 25613494254237615⟩), (true, ⟨false, 25611597136266280⟩), (true, ⟨false, 25610648577280613⟩), (true, ⟨false, 25610174297787779⟩), (false, ⟨false, 12232859402973571⟩), (false, ⟨false, 12218951687250794⟩), (false, ⟨false, 12211997829389405⟩), (false, ⟨false, 12208520900458711⟩), (false, ⟨false, 12206782435993364⟩), (false, ⟨false, 12205913203760690⟩), (false, ⟨false, 12205478587644353⟩), (true, ⟨false, 25596416487187062⟩), (true, ⟨false, 25592977034536883⟩), (true, ⟨false, 25591257308211793⟩), (true, ⟨false, 25590397445049248⟩), (true, ⟨false, 25589967513467976⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19473608594108934⟩), (false, ⟨false, 9736804297054467⟩), (false, ⟨false, 4868402148527233⟩), (false, ⟨false, 4716264581385756⟩), (false, ⟨false, 4678230189600387⟩), (true, ⟨false, 55247370405453074⟩), (true, ⟨false, 45510566108398607⟩), (true, ⟨false, 43076365034134990⟩), (true, ⟨false, 41859264497003181⟩), (true, ⟨false, 41707126929861705⟩), (true, ⟨false, 41669092538076336⟩), (true, ⟨false, 41659583940129993⟩)], [(true, ⟨false, 41291720057080877⟩), (true, ⟨false, 41107788115556319⟩), (true, ⟨false, 41015822144794040⟩), (true, ⟨false, 40969839159412900⟩), (true, ⟨false, 40946847666722330⟩), (true, ⟨false, 40935351920377045⟩), (true, ⟨false, 40929604047204403⟩), (true, ⟨false, 40926730110618082⟩), (true, ⟨false, 40925293142324921⟩), (true, ⟨false, 40844800465278346⟩), (true, ⟨false, 40804554126755058⟩), (true, ⟨false, 40784430957493414⟩), (true, ⟨false, 40779400165178003⟩), (true, ⟨false, 40776884769020297⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_18 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_19 : SlimCountTreeJ := .split 1 t_bn_p43_17 t_bn_p43_18

private theorem ok_bn_p43_19 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_17 ok_bn_p43_18

private def t_bn_p43_20 : SlimCountTreeJ := .split 2 t_bn_p43_16 t_bn_p43_19

private theorem ok_bn_p43_20 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_16 ok_bn_p43_19

private def t_bn_p43_21 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33355184490745524⟩), (false, ⟨false, 32590161905397223⟩), (false, ⟨false, 32494534082228685⟩), (false, ⟨false, 32470627126436550⟩), (true, ⟨false, 12240361365572805⟩), (true, ⟨false, 9180271024179603⟩), (true, ⟨false, 8415248438831302⟩), (true, ⟨false, 8367434527247033⟩), (true, ⟨false, 8355481049350965⟩)], [(false, ⟨false, 32115758251397055⟩), (false, ⟨false, 31938323813877307⟩), (false, ⟨false, 31893965204497370⟩), (false, ⟨false, 31882875552152385⟩), (false, ⟨false, 31880103139066139⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 54476220035325714⟩), (false, ⟨false, 48915987216966881⟩), (false, ⟨false, 48568472665819454⟩), (false, ⟨false, 48394715390245740⟩), (false, ⟨false, 48307836752458883⟩), (false, ⟨false, 48264397433565455⟩), (false, ⟨false, 48242677774118741⟩), (true, ⟨false, 22240931273435330⟩), (true, ⟨false, 22067173997861616⟩), (true, ⟨false, 22023734678968187⟩), (true, ⟨false, 22002015019521473⟩), (true, ⟨false, 21991155189798116⟩)], [(false, ⟨false, 48136709591896295⟩), (false, ⟨false, 48123463569118489⟩), (false, ⟨false, 48116840557729586⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 42802614683080668⟩), (false, ⟨false, 39235730126157279⟩), (false, ⟨false, 37452287847695584⟩), (false, ⟨false, 36560566708464737⟩), (false, ⟨false, 36114706138849313⟩), (false, ⟨false, 35891775854041601⟩), (false, ⟨false, 35780310711637745⟩), (false, ⟨false, 35766377568837263⟩), (true, ⟨false, 61811473268556052⟩), (true, ⟨false, 60028030990094357⟩), (true, ⟨false, 59136309850863510⟩), (true, ⟨false, 58690449281248086⟩), (true, ⟨false, 58467518996440374⟩), (true, ⟨false, 58439652710839410⟩), (true, ⟨false, 58425719568038928⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 16714334948869474⟩), (false, ⟨false, 13928612457391228⟩), (false, ⟨false, 13580397145956447⟩), (false, ⟨false, 13406289490239056⟩), (false, ⟨false, 13319235662380361⟩), (false, ⟨false, 13308353933898024⟩), (false, ⟨false, 13302913069656855⟩), (true, ⟨false, 40024100873361838⟩), (true, ⟨false, 39327670250492276⟩), (true, ⟨false, 38979454939057495⟩), (true, ⟨false, 38892401111198800⟩), (true, ⟨false, 38886960246957631⟩)], [(true, ⟨false, 38765263416313371⟩), (true, ⟨false, 38704415000991241⟩), (true, ⟨false, 38673990793330176⟩), (true, ⟨false, 38670187767372542⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 24157374878266747⟩), (false, ⟨false, 20131145731888956⟩), (false, ⟨false, 19879506410240344⟩), (false, ⟨false, 19848051495034267⟩), (false, ⟨false, 19832324037431229⟩), (true, ⟨false, 47467140802759111⟩), (true, ⟨false, 46460583516164663⟩), (true, ⟨false, 46208944194516051⟩), (true, ⟨false, 46083124533691745⟩), (true, ⟨false, 46067397076088706⟩)], [(true, ⟨false, 45889603082716859⟩), (true, ⟨false, 45800706086030936⟩), (true, ⟨false, 45778481836859455⟩), (true, ⟨false, 45767369712273714⟩), (true, ⟨false, 45761813649980844⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p43_21 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_22 : SlimCountTreeJ := .split 0 t_bn_p43_20 t_bn_p43_21

private theorem ok_bn_p43_22 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_22 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_20 ok_bn_p43_21

private def t_bn_p43_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p43_23 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_24 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p43_24 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_25 : SlimCountTreeJ := .split 1 t_bn_p43_23 t_bn_p43_24

private theorem ok_bn_p43_25 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_23 ok_bn_p43_24

private def t_bn_p43_26 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p43_26 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_27 : SlimCountTreeJ := .split 2 t_bn_p43_25 t_bn_p43_26

private theorem ok_bn_p43_27 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_25 ok_bn_p43_26

private def t_bn_p43_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57305066471267405⟩), (false, ⟨false, 44506573474268398⟩), (false, ⟨false, 38107326975768894⟩), (false, ⟨false, 37307421163456456⟩), (false, ⟨false, 37107444710378346⟩), (false, ⟨false, 37007456483839291⟩), (true, ⟨false, 25596985993998014⟩), (true, ⟨false, 12798492996999007⟩), (true, ⟨false, 6399246498499503⟩), (true, ⟨false, 4799434873874627⟩), (true, ⟨false, 3999529061562189⟩), (true, ⟨false, 3599576155405970⟩), (true, ⟨false, 3499587928866915⟩), (true, ⟨false, 3449593815597387⟩), (true, ⟨false, 3437095287280005⟩)], [(false, ⟨false, 36345034483018053⟩), (false, ⟨false, 36013823482607434⟩), (false, ⟨false, 35931020732504779⟩), (false, ⟨false, 35889619357453452⟩), (false, ⟨false, 35868918669927788⟩), (false, ⟨false, 35858568326164956⟩), (false, ⟨false, 35853393154283540⟩), (false, ⟨false, 35850805568342832⟩), (false, ⟨false, 35849511775372478⟩), (false, ⟨false, 35841423042368370⟩), (false, ⟨false, 35837378675866316⟩), (false, ⟨false, 35835356492615289⟩), (false, ⟨false, 35834345400989775⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53553554487681890⟩), (false, ⟨false, 45449845945306316⟩), (false, ⟨false, 41397991674118529⟩), (false, ⟨false, 40385028106321582⟩), (false, ⟨false, 40258407660346963⟩), (false, ⟨false, 40195097437359654⟩), (false, ⟨false, 40163442325865999⟩), (false, ⟨false, 40147614770119172⟩), (true, ⟨false, 44203120568185208⟩), (true, ⟨false, 36099412025809634⟩), (true, ⟨false, 32047557754621847⟩), (true, ⟨false, 30021630619027953⟩), (true, ⟨false, 29008667051231006⟩), (true, ⟨false, 28502185267332533⟩), (true, ⟨false, 28248944375383296⟩), (true, ⟨false, 28122323929408678⟩), (true, ⟨false, 28090668817915023⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p43_28 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_29 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩))))

private theorem ok_bn_p43_29 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_30 : SlimCountTreeJ := .split 2 t_bn_p43_28 t_bn_p43_29

private theorem ok_bn_p43_30 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_28 ok_bn_p43_29

private def t_bn_p43_31 : SlimCountTreeJ := .split 0 t_bn_p43_27 t_bn_p43_30

private theorem ok_bn_p43_31 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_31 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_27 ok_bn_p43_30

private def t_bn_p43_32 : SlimCountTreeJ := .split 3 t_bn_p43_22 t_bn_p43_31

private theorem ok_bn_p43_32 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_22 ok_bn_p43_31

private def t_bn_p43_33 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 47748120207862745⟩), (false, ⟨false, 43912388629305792⟩), (false, ⟨false, 42953455734666554⟩), (false, ⟨false, 42473989287346935⟩), (false, ⟨false, 42414055981431982⟩), (false, ⟨false, 42384089328474506⟩), (false, ⟨false, 42369106001995768⟩), (true, ⟨false, 15342926314227809⟩), (true, ⟨false, 13425060524949332⟩), (true, ⟨false, 13185327301289522⟩), (true, ⟨false, 13155360648332045⟩), (true, ⟨false, 13140377321853307⟩), (true, ⟨false, 13132885658613938⟩)], [(false, ⟨false, 41818000524949682⟩), (false, ⟨false, 41749112340318921⟩), (false, ⟨false, 41714668248003540⟩), (false, ⟨false, 41697446201845850⟩), (false, ⟨false, 41688835178767005⟩), (false, ⟨false, 41684529667227582⟩), (false, ⟨false, 41667976152646813⟩), (false, ⟨false, 41663837774001621⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 47506133556098794⟩), (false, ⟨false, 43780741485812080⟩), (false, ⟨false, 41918045450668723⟩), (false, ⟨false, 41452371441882883⟩), (false, ⟨false, 41219534437489963⟩), (false, ⟨false, 41190429811940848⟩), (true, ⟨false, 14901568281146856⟩), (true, ⟨false, 13038872246003499⟩), (true, ⟨false, 12107524228431820⟩), (true, ⟨false, 11991105726235360⟩), (true, ⟨false, 11932896475137130⟩), (true, ⟨false, 11903791849588015⟩), (true, ⟨false, 11889239536813457⟩), (true, ⟨false, 11881963380426178⟩)], [(false, ⟨false, 40689284540767024⟩), (false, ⟨false, 40563998222973568⟩), (false, ⟨false, 40501355064076840⟩), (false, ⟨false, 40470033484628476⟩), (false, ⟨false, 40454372694904294⟩), (false, ⟨false, 40446542300042203⟩), (false, ⟨false, 40442627102611157⟩)], (.coupledZero 11)⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36718265109577797⟩), (false, ⟨false, 32926782039001439⟩), (false, ⟨false, 31978911271357349⟩), (false, ⟨false, 31504975887535304⟩), (false, ⟨false, 31268008195624282⟩), (false, ⟨false, 31238387234135404⟩), (true, ⟨false, 7582966141152715⟩), (true, ⟨false, 3791483070576357⟩), (true, ⟨false, 1895741535288178⟩), (true, ⟨false, 1421806151466133⟩), (true, ⟨false, 1303322305510622⟩), (true, ⟨false, 1295917065138402⟩), (true, ⟨false, 1292214444952292⟩)], [(false, ⟨false, 30712615167707823⟩), (false, ⟨false, 30449729134494033⟩), (false, ⟨false, 30318286117887138⟩), (false, ⟨false, 30252564609583690⟩), (false, ⟨false, 30219703855431966⟩), (false, ⟨false, 30203273478356104⟩), (false, ⟨false, 30195058289818173⟩), (false, ⟨false, 30190950695549208⟩), (false, ⟨false, 30188896898414725⟩), (false, ⟨false, 30187869999847484⟩), (false, ⟨false, 30187356550563863⟩), (true, ⟨false, 1130687639333255⟩), (true, ⟨false, 1049924236523737⟩), (true, ⟨false, 1009542535118978⟩), (true, ⟨false, 999447109767788⟩), (true, ⟨false, 994399397092193⟩), (true, ⟨false, 993137468923294⟩), (true, ⟨false, 992506504838844⟩), (false, ⟨false, 30154479751122026⟩), (false, ⟨false, 30146260551261566⟩), (false, ⟨false, 30142150951331336⟩), (false, ⟨false, 30140096151366221⟩), (false, ⟨false, 30139068751383664⟩), (false, ⟨false, 30138555051392385⟩), (false, ⟨false, 30138298201396746⟩), (true, ⟨false, 976998590700737⟩), (true, ⟨false, 973121612166210⟩), (true, ⟨false, 972636989849394⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_33 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 48876330656159792⟩), (false, ⟨false, 36805030696340411⟩), (false, ⟨false, 30769380716430721⟩), (false, ⟨false, 27751555726475876⟩), (false, ⟨false, 26242643231498453⟩), (false, ⟨false, 25865415107754097⟩), (false, ⟨false, 25818261592286052⟩), (false, ⟨false, 25806473213419041⟩), (true, ⟨false, 38341572654307425⟩), (true, ⟨false, 26270272694488044⟩), (true, ⟨false, 20234622714578354⟩), (true, ⟨false, 17216797724623509⟩), (true, ⟨false, 15707885229646086⟩), (true, ⟨false, 15330657105901730⟩), (true, ⟨false, 15142043044029552⟩), (true, ⟨false, 15047736013093463⟩), (true, ⟨false, 15024159255359441⟩), (true, ⟨false, 15012370876492430⟩)], [(false, ⟨false, 25270101974970036⟩), (false, ⟨false, 25001916355745533⟩), (false, ⟨false, 24867823546133282⟩), (false, ⟨false, 24800777141327156⟩), (false, ⟨false, 24767253938924093⟩), (false, ⟨false, 24750492337722562⟩), (false, ⟨false, 24742111537121796⟩), (false, ⟨false, 24737921136821413⟩), (false, ⟨false, 24735825936671222⟩), (false, ⟨false, 24734778336596126⟩), (false, ⟨false, 24734254536558578⟩), (false, ⟨false, 24733992636539804⟩), (true, ⟨false, 14605671805580547⟩), (true, ⟨false, 14402322270124605⟩), (true, ⟨false, 14300647502396634⟩), (true, ⟨false, 14249810118532649⟩), (true, ⟨false, 14224391426600656⟩), (true, ⟨false, 14211682080634660⟩), (true, ⟨false, 14205327407651662⟩), (true, ⟨false, 14202150071160163⟩), (true, ⟨false, 14200561402914413⟩), (true, ⟨false, 14199767068791538⟩), (true, ⟨false, 14199369901730101⟩), (true, ⟨false, 14199171318199382⟩), (false, ⟨false, 24733861686530417⟩), (false, ⟨false, 24733796211525724⟩), (false, ⟨false, 24733763474023377⟩), (false, ⟨false, 24733747105272204⟩), (false, ⟨false, 24733738920896617⟩), (false, ⟨false, 24733734828708824⟩), (false, ⟨false, 24733732782614927⟩), (false, ⟨false, 24733731759567979⟩), (false, ⟨false, 24733731248044505⟩), (false, ⟨false, 24733730992282768⟩), (false, ⟨false, 24733730864401899⟩), (false, ⟨false, 24733730800461465⟩), (true, ⟨false, 14199072026434023⟩), (true, ⟨false, 14199022380551343⟩), (true, ⟨false, 14198997557610003⟩), (true, ⟨false, 14198985146139333⟩), (true, ⟨false, 14198978940403998⟩), (true, ⟨false, 14198975837536331⟩), (true, ⟨false, 14198974286102497⟩), (true, ⟨false, 14198973510385580⟩), (true, ⟨false, 14198973122527122⟩), (true, ⟨false, 14198972928597893⟩), (true, ⟨false, 14198972831633278⟩), (true, ⟨false, 14198972783150971⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68175342325229698⟩), (false, ⟨false, 52637969215005621⟩), (false, ⟨false, 50695797576227611⟩), (false, ⟨false, 49724711756838606⟩), (false, ⟨false, 49239168847144103⟩), (false, ⟨false, 49117783119720477⟩), (false, ⟨false, 49087436687864570⟩), (true, ⟨false, 31074746220448154⟩), (true, ⟨false, 15537373110224077⟩), (true, ⟨false, 11653029832668057⟩), (true, ⟨false, 9710858193890047⟩), (true, ⟨false, 8739772374501042⟩), (true, ⟨false, 8254229464806540⟩), (true, ⟨false, 8011458009959289⟩), (true, ⟨false, 7981111578103382⟩), (true, ⟨false, 7965938362175429⟩)], [(false, ⟨false, 48712847919643225⟩), (false, ⟨false, 48525553535532552⟩), (false, ⟨false, 48431906343477216⟩), (false, ⟨false, 48385082747449548⟩), (false, ⟨false, 48361670949435714⟩), (false, ⟨false, 48349965050428797⟩), (false, ⟨false, 48344112100925338⟩), (false, ⟨false, 48341185626173609⟩), (false, ⟨false, 48253368520537733⟩), (false, ⟨false, 48209459967719795⟩), (false, ⟨false, 48198482829515310⟩), (false, ⟨false, 48192994260413068⟩), (false, ⟨false, 48190249975861947⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1474852], [0, 0, 0, 2045403], [0, 0, 0, 2615954], [0, 0, 0, 3186506], [0, 0, 0, 3660169]⟩) (.active ⟨[0, 0, 0, 1645323], [0, 0, 0, 1074772], [0, 0, 0, 504220], [0, 0, 15936, 0], [0, 0, 153012, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 52043591636269958⟩), (false, ⟨false, 38507200766211638⟩), (false, ⟨false, 31739005331182478⟩), (false, ⟨false, 30892980901803833⟩), (false, ⟨false, 30787227848131502⟩), (false, ⟨false, 30774008716422460⟩), (true, ⟨false, 41271754474785303⟩), (true, ⟨false, 27735363604726983⟩), (true, ⟨false, 20967168169697823⟩), (true, ⟨false, 19275119310940533⟩), (true, ⟨false, 18852107096251210⟩), (true, ⟨false, 18799230569415044⟩)], [(false, ⟨false, 30683333734855754⟩), (false, ⟨false, 30660664989464077⟩), (false, ⟨false, 30649330616768239⟩), (false, ⟨false, 30643663430420320⟩), (false, ⟨false, 30640829837246360⟩), (false, ⟨false, 30639413040659380⟩), (false, ⟨false, 30633877295401073⟩), (false, ⟨false, 30631109422771919⟩), (false, ⟨false, 30629725486457342⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_34 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49063182446932235⟩), (false, ⟨false, 37108481790655372⟩), (false, ⟨false, 31131131462516941⟩), (false, ⟨false, 28142456298447725⟩), (false, ⟨false, 26648118716413117⟩), (false, ⟨false, 25900949925395813⟩), (false, ⟨false, 25527365529887161⟩), (false, ⟨false, 25340573332132835⟩), (false, ⟨false, 25247177233255672⟩), (false, ⟨false, 25200479183817091⟩), (false, ⟨false, 25177130159097800⟩), (false, ⟨false, 25165455646738155⟩), (true, ⟨false, 37788577011648579⟩), (true, ⟨false, 25833876355371716⟩), (true, ⟨false, 19856526027233285⟩), (true, ⟨false, 16867850863164069⟩), (true, ⟨false, 15373513281129461⟩), (true, ⟨false, 14626344490112157⟩), (true, ⟨false, 14252760094603505⟩), (true, ⟨false, 14065967896849179⟩), (true, ⟨false, 13972571797972016⟩), (true, ⟨false, 13925873748533435⟩), (true, ⟨false, 13902524723814144⟩), (true, ⟨false, 13890850211454499⟩)], [(false, ⟨false, 25159618390558332⟩), (false, ⟨false, 25156699762468421⟩), (false, ⟨false, 25155240448423465⟩), (false, ⟨false, 25154510791400987⟩), (false, ⟨false, 25154145962889748⟩), (false, ⟨false, 25153963548634129⟩), (false, ⟨false, 25153872341506319⟩), (false, ⟨false, 25153826737942414⟩), (false, ⟨false, 25153803936160462⟩), (false, ⟨false, 25153792535269486⟩), (false, ⟨false, 25153786834823998⟩), (false, ⟨false, 25153783984601254⟩), (true, ⟨false, 13885012955274676⟩), (true, ⟨false, 13882094327184765⟩), (true, ⟨false, 13880635013139809⟩), (true, ⟨false, 13879905356117331⟩), (true, ⟨false, 13879540527606092⟩), (true, ⟨false, 13879358113350473⟩), (true, ⟨false, 13879266906222663⟩), (true, ⟨false, 13879221302658758⟩), (true, ⟨false, 13879198500876806⟩), (true, ⟨false, 13879187099985830⟩), (true, ⟨false, 13879181399540342⟩), (true, ⟨false, 13879178549317598⟩), (false, ⟨false, 25153782559489882⟩), (false, ⟨false, 25153781846934196⟩), (false, ⟨false, 25153781490656353⟩), (false, ⟨false, 25153781312517431⟩), (false, ⟨false, 25153781223447970⟩), (false, ⟨false, 25153781178913240⟩), (false, ⟨false, 25153781156645875⟩), (false, ⟨false, 25153781145512192⟩), (false, ⟨false, 25153781139945351⟩), (false, ⟨false, 25153781137161930⟩), (false, ⟨false, 25153781135770220⟩), (false, ⟨false, 25153781135074365⟩), (true, ⟨false, 13879177124206226⟩), (true, ⟨false, 13879176411650540⟩), (true, ⟨false, 13879176055372697⟩), (true, ⟨false, 13879175877233775⟩), (true, ⟨false, 13879175788164314⟩), (true, ⟨false, 13879175743629584⟩), (true, ⟨false, 13879175721362219⟩), (true, ⟨false, 13879175710228536⟩), (true, ⟨false, 13879175704661695⟩), (true, ⟨false, 13879175701878274⟩), (true, ⟨false, 13879175700486564⟩), (true, ⟨false, 13879175699790709⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_35 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_36 : SlimCountTreeJ := .split 0 t_bn_p43_34 t_bn_p43_35

private theorem ok_bn_p43_36 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_36 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_34 ok_bn_p43_35

private def t_bn_p43_37 : SlimCountTreeJ := .split 3 t_bn_p43_33 t_bn_p43_36

private theorem ok_bn_p43_37 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_33 ok_bn_p43_36

private def t_bn_p43_38 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_38 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_39 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35593411604695199⟩), (false, ⟨false, 23980138486477855⟩), (false, ⟨false, 18173501927369183⟩), (false, ⟨false, 16721842787592015⟩), (false, ⟨false, 16676478439473978⟩), (false, ⟨false, 16653796265414960⟩), (false, ⟨false, 16642455178385451⟩), (true, ⟨false, 51624491705772018⟩), (true, ⟨false, 40011218587554674⟩), (true, ⟨false, 34204582028446002⟩), (true, ⟨false, 32752922888668834⟩), (true, ⟨false, 32390008103724542⟩), (true, ⟨false, 32208550711252396⟩), (true, ⟨false, 32163186363134359⟩), (true, ⟨false, 32140504189075341⟩)], [(false, ⟨false, 16508842996819046⟩), (false, ⟨false, 16442036906035844⟩), (false, ⟨false, 16408633860644243⟩), (false, ⟨false, 16391932337948442⟩), (false, ⟨false, 16383581576600542⟩), (false, ⟨false, 16379406195926592⟩), (false, ⟨false, 16377318505589617⟩), (false, ⟨false, 16376274660421129⟩), (false, ⟨false, 16368443782897377⟩), (false, ⟨false, 16364528344135501⟩), (false, ⟨false, 16362570624754563⟩), (false, ⟨false, 16361591765064094⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37856045249598961⟩), (false, ⟨false, 25634796589989278⟩), (false, ⟨false, 19524172260184436⟩), (false, ⟨false, 16468860095282015⟩), (false, ⟨false, 16086946074669212⟩), (false, ⟨false, 15895989064362811⟩), (false, ⟨false, 15848249811786210⟩), (false, ⟨false, 15824380185497910⟩), (true, ⟨false, 55564714089169434⟩), (true, ⟨false, 43343465429559751⟩), (true, ⟨false, 37232841099754909⟩), (true, ⟨false, 34177528934852488⟩), (true, ⟨false, 33413700893626883⟩), (true, ⟨false, 33222743883320481⟩), (true, ⟨false, 33127265378167280⟩)], [(false, ⟨false, 15523026153608120⟩), (false, ⟨false, 15372349137663225⟩), (false, ⟨false, 15297010629690778⟩), (false, ⟨false, 15259341375704554⟩), (false, ⟨false, 15240506748711442⟩), (false, ⟨false, 15231089435214886⟩), (false, ⟨false, 15226380778466608⟩), (false, ⟨false, 15224026450092469⟩), (false, ⟨false, 15222849285905400⟩), (false, ⟨false, 15222260703811865⟩), (true, ⟨false, 32876634302140128⟩), (true, ⟨false, 32751318764126552⟩), (true, ⟨false, 32719989879623158⟩), (true, ⟨false, 32704325437371461⟩), (true, ⟨false, 32696493216245612⟩), (true, ⟨false, 32692577105682688⟩), (true, ⟨false, 32690619050401226⟩), (true, ⟨false, 32689640022760495⟩), (true, ⟨false, 32689150508940129⟩), (false, ⟨false, 14996171607132831⟩), (false, ⟨false, 14883127058793314⟩), (false, ⟨false, 14854865921708434⟩), (false, ⟨false, 14840735353165994⟩), (false, ⟨false, 14833670068894774⟩), (false, ⟨false, 14830137426759164⟩), (false, ⟨false, 14828371105691359⟩), (false, ⟨false, 14827487945157457⟩), (false, ⟨false, 14827046364890506⟩), (true, ⟨false, 32591217150253250⟩), (true, ⟨false, 32542250470909810⟩), (true, ⟨false, 32517767131238090⟩), (true, ⟨false, 32505525461402230⟩), (true, ⟨false, 32499404626484300⟩), (true, ⟨false, 32497874417754817⟩), (true, ⟨false, 32497109313390076⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 38701402794897294⟩), (false, ⟨false, 25593403871486976⟩), (false, ⟨false, 22316404140634396⟩), (false, ⟨false, 21497154207921251⟩), (false, ⟨false, 21087529241564678⟩), (false, ⟨false, 20985122999975535⟩), (false, ⟨false, 20933919879180963⟩), (false, ⟨false, 20921119098982320⟩), (true, ⟨false, 54613943316157967⟩), (true, ⟨false, 41505944392747649⟩), (true, ⟨false, 38228944661895069⟩), (true, ⟨false, 36590444796468779⟩), (true, ⟨false, 36385632313290492⟩), (true, ⟨false, 36283226071701349⟩), (true, ⟨false, 36232022950906777⟩), (true, ⟨false, 36219222170708134⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19394002698570337⟩), (false, ⟨false, 9697001349285168⟩), (false, ⟨false, 4848500674642584⟩), (false, ⟨false, 2424250337321292⟩), (false, ⟨false, 1212125168660646⟩), (false, ⟨false, 1193185712900323⟩), (true, ⟨false, 68710918898992124⟩), (true, ⟨false, 59013917549706955⟩), (true, ⟨false, 54165416875064371⟩), (true, ⟨false, 51741166537743079⟩), (true, ⟨false, 51135103953412756⟩), (true, ⟨false, 50983588307330175⟩), (true, ⟨false, 50907830484288884⟩), (true, ⟨false, 50888891028528561⟩)], [(false, ⟨false, 596592856450161⟩), (false, ⟨false, 298296428225080⟩), (false, ⟨false, 149148214112540⟩), (false, ⟨false, 74574107056270⟩), (false, ⟨false, 37287053528135⟩), (false, ⟨false, 18643526764067⟩), (false, ⟨false, 9321763382033⟩), (false, ⟨false, 4660881691016⟩), (false, ⟨false, 2330440845508⟩), (false, ⟨false, 1165220422754⟩), (false, ⟨false, 582610211377⟩), (false, ⟨false, 291305105688⟩), (true, ⟨false, 50102903614475174⟩), (true, ⟨false, 49709909907448480⟩), (true, ⟨false, 49513413053935133⟩), (true, ⟨false, 49415164627178460⟩), (true, ⟨false, 49366040413800123⟩), (true, ⟨false, 49341478307110955⟩), (true, ⟨false, 49329197253766371⟩), (true, ⟨false, 49323056727094079⟩), (true, ⟨false, 49319986463757933⟩), (true, ⟨false, 49318451332089860⟩), (true, ⟨false, 49317683766255823⟩), (true, ⟨false, 49317299983338805⟩), (false, ⟨false, 145652552844⟩), (false, ⟨false, 72826276422⟩), (false, ⟨false, 36413138211⟩), (false, ⟨false, 18206569105⟩), (false, ⟨false, 9103284552⟩), (false, ⟨false, 4551642276⟩), (false, ⟨false, 2275821138⟩), (false, ⟨false, 1137910569⟩), (false, ⟨false, 568955284⟩), (false, ⟨false, 284477642⟩), (false, ⟨false, 142238821⟩), (false, ⟨false, 71119410⟩), (true, ⟨false, 49317108091880296⟩), (true, ⟨false, 49317012146151041⟩), (true, ⟨false, 49316964173286414⟩), (true, ⟨false, 49316940186854100⟩), (true, ⟨false, 49316928193637943⟩), (true, ⟨false, 49316922197029865⟩), (true, ⟨false, 49316919198725826⟩), (true, ⟨false, 49316917699573806⟩), (true, ⟨false, 49316916949997796⟩), (true, ⟨false, 49316916575209791⟩), (true, ⟨false, 49316916387815789⟩), (true, ⟨false, 49316916294118788⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_39 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35835149313790177⟩), (false, ⟨false, 24206019940489715⟩), (false, ⟨false, 18391455253839484⟩), (false, ⟨false, 17664634668008205⟩), (false, ⟨false, 17301224375092565⟩), (false, ⟨false, 17119519228634745⟩), (false, ⟨false, 17028666655405835⟩), (false, ⟨false, 16983240368791380⟩), (false, ⟨false, 16960527225484153⟩), (true, ⟨false, 51016610144790636⟩), (true, ⟨false, 39387480771490174⟩), (true, ⟨false, 33572916084839943⟩), (true, ⟨false, 32119274913177385⟩), (true, ⟨false, 31755864620261745⟩), (true, ⟨false, 31665012047032835⟩), (true, ⟨false, 31653655475379221⟩)], [(false, ⟨false, 16823538579912437⟩), (false, ⟨false, 16789291418519508⟩), (false, ⟨false, 16772167837823043⟩), (false, ⟨false, 16767886942648927⟩), (false, ⟨false, 16765746495061869⟩), (false, ⟨false, 16764676271268340⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_40 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_41 : SlimCountTreeJ := .split 0 t_bn_p43_39 t_bn_p43_40

private theorem ok_bn_p43_41 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_41 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_39 ok_bn_p43_40

private def t_bn_p43_42 : SlimCountTreeJ := .split 3 t_bn_p43_38 t_bn_p43_41

private theorem ok_bn_p43_42 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_38 ok_bn_p43_41

private def t_bn_p43_43 : SlimCountTreeJ := .split 2 t_bn_p43_37 t_bn_p43_42

private theorem ok_bn_p43_43 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_37 ok_bn_p43_42

private def t_bn_p43_44 : SlimCountTreeJ := .split 1 t_bn_p43_32 t_bn_p43_43

private theorem ok_bn_p43_44 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_32 ok_bn_p43_43

private def t_bn_p43_45 : SlimCountTreeJ := .split 3 t_bn_p43_13 t_bn_p43_44

private theorem ok_bn_p43_45 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_13 ok_bn_p43_44

private def t_bn_p43_46 : SlimCountTreeJ := .split 1 t_bn_p43_12 t_bn_p43_45

private theorem ok_bn_p43_46 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_12 ok_bn_p43_45

private def t_bn_p43_47 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.leafRhoFloor ⟨75476271, 1000000000⟩ ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 6, true⟩) (.leafRhoFloor ⟨81143097, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p43_47 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_48 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_48 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_48 = true := by
  prawitz_kernel_rfl

private def pc_bn_p43_49 : ProbSlabCache :=
  { n := 13, pL := ⟨172, 400⟩, pU := ⟨173, 400⟩,
    massTbl := [(⟨false, 730055699942428⟩, ⟨false, 772988198764568⟩), (⟨false, 7233018806918580⟩, ⟨false, 7580708826480595⟩), (⟨false, 33074332694191620⟩, ⟨false, 34312682056701594⟩), (⟨false, 92423575795956834⟩, ⟨false, 94911687794268202⟩), (⟨false, 176093376791856095⟩, ⟨false, 179000112945330820⟩), (⟨false, 241565980321515564⟩, ⟨false, 243063311262606549⟩), (⟨false, 244484734135486416⟩, ⟨false, 245467927140220356⟩), (⟨false, 184435852067120940⟩, ⟨false, 187074675750034644⟩), (⟨false, 104351863669554501⟩, ⟨false, 106929247482675189⟩), (⟨false, 43734211869306530⟩, ⟨false, 45273518880329740⟩), (⟨false, 13196990248281840⟩, ⟨false, 13801442759994890⟩), (⟨false, 2715170242469490⟩, ⟨false, 2868621863210844⟩), (⟨false, 341381053877734⟩, ⟨false, 364369737397562⟩), (⟨false, 19810236594795⟩, ⟨false, 21360882605821⟩)],
    cumHiTbl := [⟨false, 772988198764568⟩, ⟨false, 8353697025245163⟩, ⟨false, 42666379081946757⟩, ⟨false, 137578066876214959⟩, ⟨false, 316578179821545779⟩, ⟨false, 559641491084152328⟩, ⟨false, 804126225219640460⟩, ⟨false, 988562077286763116⟩, ⟨false, 1092913940956320191⟩, ⟨false, 1136648152825627436⟩, ⟨false, 1149845143073909848⟩, ⟨false, 1152560313316379416⟩, ⟨false, 1152901694370257176⟩, ⟨false, 1152921504606851972⟩],
    cdfMidTbl := [⟨⟨false, 751238895478733⟩, ⟨false, 751238895478735⟩⟩, ⟨⟨false, 8156308008054816⟩, ⟨false, 8156308008054831⟩⟩, ⟨⟨false, 41845303750983342⟩, ⟨false, 41845303750983435⟩⟩, ⟨⟨false, 135508116091213332⟩, ⟨false, 135508116091213711⟩⟩, ⟨⟨false, 313055754868022347⟩, ⟨false, 313055754868023441⟩⟩, ⟨⟨false, 555379015704063589⟩, ⟨false, 555379015704065970⟩⟩, ⟨⟨false, 800365169516324593⟩, ⟨false, 800365169516328690⟩⟩, ⟨⟨false, 986123901527817805⟩, ⟨false, 986123901527825334⟩⟩, ⟨⟨false, 1091761422204683125⟩, ⟨false, 1091761422204693228⟩⟩, ⟨⟨false, 1136260744101531515⟩, ⟨false, 1136260744101542333⟩⟩, ⟨⟨false, 1149757241731784295⟩, ⟨false, 1149757241731795399⟩⟩, ⟨⟨false, 1152548225757221175⟩, ⟨false, 1152548225757232357⟩⟩, ⟨⟨false, 1152900932529666488⟩, ⟨false, 1152900932529677696⟩⟩, ⟨⟨false, 1152921504606842081⟩, ⟨false, 1152921504606853290⟩⟩] }

private theorem pc_bn_p43_49_eq :
    pc_bn_p43_49 = buildProbSlabCache spec_bn_p43.n ⟨172, 400⟩ ⟨173, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p43_50 : ProbSlabCache :=
  { n := 13, pL := ⟨173, 400⟩, pU := ⟨174, 400⟩,
    massTbl := [(⟨false, 689333780603214⟩, ⟨false, 730055699942429⟩), (⟨false, 6899438104975520⟩, ⟨false, 7233018806918606⟩), (⟨false, 31871740626524136⟩, ⟨false, 33074332694191698⟩), (⟨false, 89974205839479390⟩, ⟨false, 92423575795957120⟩), (⟨false, 173180440443245950⟩, ⟨false, 176093376791856810⟩), (⟨false, 240000504189488757⟩, ⟨false, 241565980321516851⟩), (⟨false, 245467927140216924⟩, ⟨false, 246372198990981492⟩), (⟨false, 187074675750032928⟩, ⟨false, 189684790373588796⟩), (⟨false, 106929247482672615⟩, ⟨false, 109530376742270484⟩), (⟨false, 45273518880329025⟩, ⟨false, 46849276187696840⟩), (⟨false, 13801442759994604⟩, ⟨false, 14427918684352888⟩), (⟨false, 2868621863210688⟩, ⟨false, 3029514703633236⟩), (⟨false, 364369737397536⟩, ⟨false, 388743037191886⟩), (⟨false, 21360882605820⟩, ⟨false, 23022902815312⟩)],
    cumHiTbl := [⟨false, 730055699942429⟩, ⟨false, 7963074506861035⟩, ⟨false, 41037407201052733⟩, ⟨false, 133460982997009853⟩, ⟨false, 309554359788866663⟩, ⟨false, 551120340110383514⟩, ⟨false, 796588267250603870⟩, ⟨false, 983662943000638514⟩, ⟨false, 1090592190483313703⟩, ⟨false, 1135865709363643443⟩, ⟨false, 1149667152123638333⟩, ⟨false, 1152535773986849177⟩, ⟨false, 1152900143724246739⟩, ⟨false, 1152921504606852560⟩],
    cdfMidTbl := [⟨⟨false, 709425075551789⟩, ⟨false, 709425075551791⟩⟩, ⟨⟨false, 7773920695450506⟩, ⟨false, 7773920695450534⟩⟩, ⟨⟨false, 40242529703461812⟩, ⟨false, 40242529703461996⟩⟩, ⟨⟨false, 131436555151275672⟩, ⟨false, 131436555151276428⟩⟩, ⟨⟨false, 306074120440411907⟩, ⟨false, 306074120440413378⟩⟩, ⟨⟨false, 546865783309274012⟩, ⟨false, 546865783309276770⟩⟩, ⟨⟨false, 792795752449802828⟩, ⟨false, 792795752449807302⟩⟩, ⟨⟨false, 981179194594977104⟩, ⟨false, 981179194594983294⟩⟩, ⟨⟨false, 1089406105893611375⟩, ⟨false, 1089406105893618852⟩⟩, ⟨⟨false, 1135462934714590065⟩, ⟨false, 1135462934714598257⟩⟩, ⟨⟨false, 1149574828401900913⟩, ⟨false, 1149574828401909391⟩⟩, ⟨⟨false, 1152522948275168131⟩, ⟨false, 1152522948275176687⟩⟩, ⟨⟨false, 1152899327081652201⟩, ⟨false, 1152899327081660783⟩⟩, ⟨⟨false, 1152921504606843231⟩, ⟨false, 1152921504606851814⟩⟩] }

private theorem pc_bn_p43_50_eq :
    pc_bn_p43_50 = buildProbSlabCache spec_bn_p43.n ⟨173, 400⟩ ⟨174, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p43_51 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_51 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_49 spec_bn_p43 5
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_52 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩)))

private theorem ok_bn_p43_52 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_49 spec_bn_p43 5
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_53 : SlimCountTreeJ := .split 3 t_bn_p43_51 t_bn_p43_52

private theorem ok_bn_p43_53 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_49 spec_bn_p43 5
      { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_51 ok_bn_p43_52

private def t_bn_p43_54 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p43_54 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_50 spec_bn_p43 5
      { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_55 : SlimCountTreeJ := .split 0 t_bn_p43_53 t_bn_p43_54

private theorem ok_bn_p43_55 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_55 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨172, 400⟩, pU := ⟨173, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨173, 400⟩, pU := ⟨174, 400⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_49_eq pc_bn_p43_50_eq ok_bn_p43_53 ok_bn_p43_54

private def t_bn_p43_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩))

private theorem ok_bn_p43_56 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_57 : SlimCountTreeJ := .split 3 t_bn_p43_55 t_bn_p43_56

private theorem ok_bn_p43_57 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_55 ok_bn_p43_56

private def t_bn_p43_58 : SlimCountTreeJ := .split 1 t_bn_p43_48 t_bn_p43_57

private theorem ok_bn_p43_58 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_48 ok_bn_p43_57

private def t_bn_p43_59 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71844176971533120⟩), (false, ⟨false, 65857162223905360⟩), (false, ⟨false, 65108785380451890⟩), (false, ⟨false, 64734596958725155⟩), (false, ⟨false, 64641049853293471⟩), (false, ⟨false, 64617663076935550⟩), (true, ⟨false, 95971919457070749⟩), (true, ⟨false, 95784825246207381⟩), (true, ⟨false, 95691278140775697⟩), (true, ⟨false, 95644504588059855⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68594965295196954⟩), (false, ⟨false, 62878718187263874⟩), (false, ⟨false, 62164187298772239⟩), (false, ⟨false, 61806921854526421⟩), (false, ⟨false, 61628289132403512⟩), (false, ⟨false, 61538972771342058⟩), (true, ⟨false, 92444139836093047⟩), (true, ⟨false, 92086874391847229⟩), (true, ⟨false, 92042216211316501⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56542614611348862⟩), (false, ⟨false, 53658277186549051⟩), (false, ⟨false, 52216108474149146⟩), (false, ⟨false, 51855566296049169⟩), (false, ⟨false, 51765430751524175⟩), (true, ⟨false, 70277141282334592⟩), (true, ⟨false, 67392803857534781⟩), (true, ⟨false, 66671719501334828⟩), (true, ⟨false, 66311177323234852⟩), (true, ⟨false, 66130906234184864⟩), (true, ⟨false, 66040770689659870⟩), (true, ⟨false, 65995702917397373⟩)], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55134988398996901⟩), (false, ⟨false, 52344082075428573⟩), (false, ⟨false, 50948628913644409⟩), (false, ⟨false, 50250902332752327⟩), (false, ⟨false, 49902039042306286⟩), (false, ⟨false, 49727607397083265⟩), (false, ⟨false, 49640391574471755⟩), (true, ⟨false, 68503675717989335⟩), (true, ⟨false, 65712769394421007⟩), (true, ⟨false, 64317316232636843⟩), (true, ⟨false, 63619589651744761⟩), (true, ⟨false, 63532373829133250⟩), (true, ⟨false, 63488765917827495⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p43_59 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_60 : SlimCountTreeJ := .split 2 t_bn_p43_58 t_bn_p43_59

private theorem ok_bn_p43_60 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_58 ok_bn_p43_59

private def t_bn_p43_61 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_61 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 3 (.split 3 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_62 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_63 : SlimCountTreeJ := .split 1 t_bn_p43_61 t_bn_p43_62

private theorem ok_bn_p43_63 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_61 ok_bn_p43_62

private def t_bn_p43_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65074757993281623⟩), (false, ⟨false, 59651861493841487⟩), (false, ⟨false, 58973999431411470⟩), (false, ⟨false, 58804533915803965⟩), (false, ⟨false, 58762167536902089⟩), (true, ⟨false, 99230316916654258⟩), (true, ⟨false, 93807420417214122⟩), (true, ⟨false, 91095972167494054⟩), (true, ⟨false, 89740248042634020⟩), (true, ⟨false, 89062385980204003⟩), (true, ⟨false, 88723454948988995⟩), (true, ⟨false, 88553989433381491⟩), (true, ⟨false, 88511623054479615⟩), (true, ⟨false, 88490439865028677⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68788491119773397⟩), (false, ⟨false, 63056116859792280⟩), (false, ⟨false, 62339570077294640⟩), (false, ⟨false, 61981296686045820⟩), (false, ⟨false, 61891728338233615⟩), (false, ⟨false, 61846944164327512⟩), (true, ⟨false, 92098257044265761⟩), (true, ⟨false, 91919120348641351⟩), (true, ⟨false, 91874336174735248⟩)], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p43_64 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_65 : SlimCountTreeJ := .split 2 t_bn_p43_63 t_bn_p43_64

private theorem ok_bn_p43_65 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_63 ok_bn_p43_64

private def t_bn_p43_66 : SlimCountTreeJ := .split 0 t_bn_p43_60 t_bn_p43_65

private theorem ok_bn_p43_66 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_66 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_60 ok_bn_p43_65

private def t_bn_p43_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 89339423050546609⟩), (false, ⟨false, 81894471129667725⟩), (false, ⟨false, 80963852139557864⟩), (false, ⟨false, 80847524765794131⟩), (false, ⟨false, 80789361078912265⟩), (false, ⟨false, 80760279235471332⟩), (true, ⟨false, 108569033684881711⟩), (true, ⟨false, 107638414694771850⟩), (true, ⟨false, 107173105199716920⟩), (true, ⟨false, 106940450452189455⟩), (true, ⟨false, 106824123078425722⟩), (true, ⟨false, 106795041234984789⟩)], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p43_67 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_68 : SlimCountTreeJ := .split 3 t_bn_p43_66 t_bn_p43_67

private theorem ok_bn_p43_68 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_66 ok_bn_p43_67

private def t_bn_p43_69 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 249959], [0, 0, 287977], [0, 0, 325996], [0, 0, 288968], [0, 0, 228645]⟩)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55007020418809446⟩), (false, ⟨false, 41029365569821104⟩), (false, ⟨false, 34040538145326933⟩), (false, ⟨false, 32293331289203390⟩), (false, ⟨false, 31419727861141618⟩), (false, ⟨false, 30982926147110732⟩), (false, ⟨false, 30873725718603010⟩), (false, ⟨false, 30860075665039544⟩), (true, ⟨false, 43337530160534402⟩), (true, ⟨false, 29359875311546060⟩), (true, ⟨false, 22371047887051889⟩), (true, ⟨false, 18876634174804803⟩), (true, ⟨false, 18439832460773917⟩), (true, ⟨false, 18385232246520056⟩), (true, ⟨false, 18357932139393125⟩), (true, ⟨false, 18344282085829660⟩)], [(false, ⟨false, 30622052856026620⟩), (false, ⟨false, 30503041451520158⟩), (false, ⟨false, 30443535749266927⟩), (false, ⟨false, 30413782898140311⟩), (false, ⟨false, 30398906472577003⟩), (false, ⟨false, 30391468259795349⟩), (false, ⟨false, 30387749153404522⟩), (false, ⟨false, 30385889600209109⟩), (false, ⟨false, 30384959823611402⟩), (false, ⟨false, 30332877806380485⟩), (false, ⟨false, 30306836797765027⟩), (false, ⟨false, 30293816293457298⟩), (false, ⟨false, 30287306041303433⟩), (false, ⟨false, 30284050915226501⟩), (false, ⟨false, 30282423352188035⟩), (false, ⟨false, 30281609570668802⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 989583], [0, 0, 0, 713906], [0, 0, 0, 438230], [0, 0, 0, 162554], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 2112689], [0, 0, 0, 2388365], [0, 0, 0, 2664041], [0, 0, 0, 2939717], [0, 0, 0, 3215393]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73368413362727150⟩), (false, ⟨false, 58171827571962791⟩), (false, ⟨false, 50573534676580612⟩), (false, ⟨false, 49623748064657839⟩), (false, ⟨false, 49148854758696453⟩), (false, ⟨false, 48911408105715760⟩), (true, ⟨false, 30393171581528717⟩), (true, ⟨false, 15196585790764358⟩), (true, ⟨false, 7598292895382179⟩), (true, ⟨false, 3799146447691089⟩), (true, ⟨false, 3680423121200742⟩), (true, ⟨false, 3621061457955568⟩), (true, ⟨false, 3606221042144274⟩)], [(false, ⟨false, 48169387315151094⟩), (false, ⟨false, 47798376919868761⟩), (false, ⟨false, 47612871722227594⟩), (false, ⟨false, 47520119123407011⟩), (false, ⟨false, 47473742823996719⟩), (false, ⟨false, 47450554674291573⟩), (false, ⟨false, 47438960599439000⟩), (false, ⟨false, 47433163562012714⟩), (false, ⟨false, 47430265043299571⟩), (false, ⟨false, 47428815783942999⟩), (false, ⟨false, 47150467408771463⟩), (false, ⟨false, 47011293221185695⟩), (false, ⟨false, 46941706127392811⟩), (false, ⟨false, 46906912580496369⟩), (false, ⟨false, 46889515807048148⟩), (false, ⟨false, 46880817420324038⟩), (false, ⟨false, 46876468226961983⟩), (false, ⟨false, 46874293630280955⟩), (false, ⟨false, 46873206331940441⟩), (true, ⟨false, 3602699341907804⟩), (true, ⟨false, 3600938491789569⟩), (true, ⟨false, 3600058066730452⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57986387032457113⟩), (false, ⟨false, 43318274109961367⟩), (false, ⟨false, 35984217648713494⟩), (false, ⟨false, 35525839119885501⟩), (false, ⟨false, 35411244487678503⟩), (true, ⟨false, 45775197911798753⟩), (true, ⟨false, 31107084989303007⟩), (true, ⟨false, 23773028528055134⟩), (true, ⟨false, 21939514412743165⟩), (true, ⟨false, 21824919780536167⟩), (true, ⟨false, 21767622464432668⟩), (true, ⟨false, 21738973806380918⟩), (true, ⟨false, 21724649477355043⟩)], [(false, ⟨false, 35199960634546850⟩), (false, ⟨false, 35147139671263936⟩), (false, ⟨false, 35120729189622479⟩), (false, ⟨false, 35107523948801751⟩), (false, ⟨false, 35100921328391387⟩), (false, ⟨false, 35097620018186205⟩), (false, ⟨false, 35095969363083614⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_69 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_70 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55108140855452686⟩), (false, ⟨false, 40130960994915598⟩), (false, ⟨false, 38258813512348462⟩), (false, ⟨false, 37322739771064894⟩), (false, ⟨false, 36854702900423110⟩), (false, ⟨false, 36737693682762664⟩), (false, ⟨false, 36708441378347552⟩), (false, ⟨false, 36693815226139996⟩), (true, ⟨false, 43833535420169030⟩), (true, ⟨false, 28856355559631942⟩), (true, ⟨false, 25112060594497670⟩), (true, ⟨false, 24175986853214102⟩), (true, ⟨false, 23707949982572318⟩), (true, ⟨false, 23473931547251426⟩), (true, ⟨false, 23415426938421203⟩), (true, ⟨false, 23400800786213647⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_70 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_71 : SlimCountTreeJ := .split 0 t_bn_p43_69 t_bn_p43_70

private theorem ok_bn_p43_71 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_71 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_69 ok_bn_p43_70

private def t_bn_p43_72 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73368413362727150⟩), (false, ⟨false, 58171827571962791⟩), (false, ⟨false, 50573534676580612⟩), (false, ⟨false, 49623748064657839⟩), (false, ⟨false, 49148854758696453⟩), (false, ⟨false, 48911408105715760⟩), (true, ⟨false, 30393171581528717⟩), (true, ⟨false, 15196585790764358⟩), (true, ⟨false, 7598292895382179⟩), (true, ⟨false, 3799146447691089⟩), (true, ⟨false, 3680423121200742⟩), (true, ⟨false, 3621061457955568⟩), (true, ⟨false, 3606221042144274⟩)], [(false, ⟨false, 48169387315151094⟩), (false, ⟨false, 47798376919868761⟩), (false, ⟨false, 47612871722227594⟩), (false, ⟨false, 47520119123407011⟩), (false, ⟨false, 47473742823996719⟩), (false, ⟨false, 47450554674291573⟩), (false, ⟨false, 47438960599439000⟩), (false, ⟨false, 47433163562012714⟩), (false, ⟨false, 47430265043299571⟩), (false, ⟨false, 47428815783942999⟩), (false, ⟨false, 47150467408771463⟩), (false, ⟨false, 47011293221185695⟩), (false, ⟨false, 46941706127392811⟩), (false, ⟨false, 46906912580496369⟩), (false, ⟨false, 46889515807048148⟩), (false, ⟨false, 46880817420324038⟩), (false, ⟨false, 46876468226961983⟩), (false, ⟨false, 46874293630280955⟩), (false, ⟨false, 46873206331940441⟩), (true, ⟨false, 3602699341907804⟩), (true, ⟨false, 3600938491789569⟩), (true, ⟨false, 3600058066730452⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57986387032457113⟩), (false, ⟨false, 43318274109961367⟩), (false, ⟨false, 35984217648713494⟩), (false, ⟨false, 35525839119885501⟩), (false, ⟨false, 35411244487678503⟩), (true, ⟨false, 45775197911798753⟩), (true, ⟨false, 31107084989303007⟩), (true, ⟨false, 23773028528055134⟩), (true, ⟨false, 21939514412743165⟩), (true, ⟨false, 21824919780536167⟩), (true, ⟨false, 21767622464432668⟩), (true, ⟨false, 21738973806380918⟩), (true, ⟨false, 21724649477355043⟩)], [(false, ⟨false, 35199960634546850⟩), (false, ⟨false, 35147139671263936⟩), (false, ⟨false, 35120729189622479⟩), (false, ⟨false, 35107523948801751⟩), (false, ⟨false, 35100921328391387⟩), (false, ⟨false, 35097620018186205⟩), (false, ⟨false, 35095969363083614⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73732266698446745⟩), (false, ⟨false, 58717607575542184⟩), (false, ⟨false, 51210278014089904⟩), (false, ⟨false, 49333445623726834⟩), (false, ⟨false, 48395029428545299⟩), (false, ⟨false, 47925821330954531⟩), (false, ⟨false, 47691217282159147⟩), (false, ⟨false, 47632566269960301⟩), (false, ⟨false, 47603240763860878⟩), (false, ⟨false, 47588578010811166⟩), (true, ⟨false, 30029318245809121⟩), (true, ⟨false, 15014659122904560⟩), (true, ⟨false, 7507329561452280⟩), (true, ⟨false, 3753664780726140⟩), (true, ⟨false, 2815248585544605⟩), (true, ⟨false, 2346040487953837⟩), (true, ⟨false, 2331377734904125⟩)], [(false, ⟨false, 46617170621267780⟩), (false, ⟨false, 46131466926496087⟩), (false, ⟨false, 45888615079110241⟩), (false, ⟨false, 45767189155417318⟩), (false, ⟨false, 45706476193570856⟩), (false, ⟨false, 45676119712647625⟩), (false, ⟨false, 45660941472186010⟩), (false, ⟨false, 45653352351955202⟩), (false, ⟨false, 45649557791839798⟩), (false, ⟨false, 45647660511782096⟩), (false, ⟨false, 45646711871753245⟩), (true, ⟨false, 1748533301178093⟩), (true, ⟨false, 1457111084315077⟩), (true, ⟨false, 1454834348245834⟩), (true, ⟨false, 1453695980211213⟩), (true, ⟨false, 1453126796193902⟩), (false, ⟨false, 45403741444363792⟩), (false, ⟨false, 45282256230669065⟩), (false, ⟨false, 45221513623821702⟩), (false, ⟨false, 45191142320398020⟩), (false, ⟨false, 45175956668686179⟩), (false, ⟨false, 45168363842830259⟩), (false, ⟨false, 45164567429902299⟩), (false, ⟨false, 45162669223438319⟩), (false, ⟨false, 45161720120206329⟩), (false, ⟨false, 45161245568590334⟩), (true, ⟨false, 1271485946669664⟩), (true, ⟨false, 1248780840479134⟩), (true, ⟨false, 1243104563931501⟩), (true, ⟨false, 1241685494794593⟩), (true, ⟨false, 1241330727510366⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58413314538863565⟩), (false, ⟨false, 43774306753644323⟩), (false, ⟨false, 36454802861034702⟩), (false, ⟨false, 35539864874458499⟩), (false, ⟨false, 35311130377814448⟩), (false, ⟨false, 35253946753653435⟩), (true, ⟨false, 45348270405392302⟩), (true, ⟨false, 30709262620173060⟩), (true, ⟨false, 23389758727563439⟩), (true, ⟨false, 21559882754411034⟩), (true, ⟨false, 21102413761122932⟩), (true, ⟨false, 20988046512800906⟩), (true, ⟨false, 20930862888639893⟩), (true, ⟨false, 20902271076559387⟩)], [(false, ⟨false, 35062739010365048⟩), (false, ⟨false, 34967135138720855⟩), (false, ⟨false, 34919333202898758⟩), (false, ⟨false, 34895432234987710⟩), (false, ⟨false, 34883481751032186⟩), (false, ⟨false, 34877506509054424⟩), (false, ⟨false, 34874518888065543⟩), (false, ⟨false, 34873025077571102⟩), (false, ⟨false, 34850612084957250⟩), (false, ⟨false, 34839405588650324⟩), (false, ⟨false, 34833802340496861⟩), (false, ⟨false, 34831000716420129⟩), (false, ⟨false, 34829599904381763⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_72 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_72 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_73 : SlimCountTreeJ := .split 3 t_bn_p43_71 t_bn_p43_72

private theorem ok_bn_p43_73 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_71 ok_bn_p43_72

private def t_bn_p43_74 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3516832], [0, 0, 0, 3046540], [0, 0, 0, 2576249], [0, 0, 0, 2105958], [0, 0, 0, 1635666]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 73635], [0, 0, 0, 543926], [0, 0, 0, 1014217], [0, 0, 0, 1484509]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3576185], [0, 0, 0, 3105893], [0, 0, 0, 2635602], [0, 0, 0, 2165310], [0, 0, 0, 1695019]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 466669], [0, 0, 0, 936961], [0, 0, 0, 1407252]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3528009], [0, 0, 0, 3063458], [0, 0, 0, 2598907], [0, 0, 0, 2134357], [0, 0, 0, 1669806]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 50726], [0, 0, 0, 515276], [0, 0, 0, 979827], [0, 0, 0, 1444378]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 1219731], [0, 0, 0, 862858], [0, 0, 0, 505984], [0, 0, 0, 149111], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1882540], [0, 0, 0, 2239414], [0, 0, 0, 2596287], [0, 0, 0, 2953160], [0, 0, 0, 3310034]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1631454], [0, 0, 0, 1166903], [0, 0, 0, 702352], [0, 0, 0, 237802], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1464883], [0, 0, 0, 1929434], [0, 0, 0, 2393985], [0, 0, 0, 2858535], [0, 0, 0, 3323086]⟩))⟩, [], [4], 7, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [3], 5, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42604360702187076⟩), (false, ⟨false, 28464720647959942⟩), (false, ⟨false, 24929810634403158⟩), (false, ⟨false, 24046083131013962⟩), (false, ⟨false, 23990850162052137⟩), (false, ⟨false, 23977041919811680⟩), (true, ⟨false, 61157224242068791⟩), (true, ⟨false, 47017584187841657⟩), (true, ⟨false, 43482674174284873⟩), (true, ⟨false, 42598946670895677⟩), (true, ⟨false, 42157082919201079⟩), (true, ⟨false, 41936151043353780⟩), (true, ⟨false, 41825685105430130⟩), (true, ⟨false, 41798068620949217⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3906896], [0, 0, 0, 2975110], [0, 0, 0, 2043323], [0, 0, 0, 1111537], [0, 0, 0, 179750]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 86041], [0, 0, 0, 1017828], [0, 0, 0, 1949614], [0, 0, 0, 2881401]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 24058399999663145⟩), (false, ⟨false, 12029199999831572⟩), (false, ⟨false, 9021899999873679⟩), (false, ⟨false, 8270074999884205⟩), (false, ⟨false, 7894162499889468⟩), (false, ⟨false, 7706206249892100⟩), (false, ⟨false, 7659217187392758⟩), (false, ⟨false, 7635722656143087⟩), (true, ⟨false, 73375316200084932⟩), (true, ⟨false, 61346116200253359⟩), (true, ⟨false, 59842466200274412⟩), (true, ⟨false, 59466553700279675⟩), (true, ⟨false, 59278597450282307⟩), (true, ⟨false, 59184619325283623⟩), (true, ⟨false, 59137630262784281⟩), (true, ⟨false, 59125882997159445⟩)], [(true, ⟨false, 58512822572363341⟩), (true, ⟨false, 58206292359965289⟩), (true, ⟨false, 58053027253766263⟩), (true, ⟨false, 57976394700666750⟩), (true, ⟨false, 57938078424116993⟩), (true, ⟨false, 57918920285842115⟩), (true, ⟨false, 57909341216704676⟩), (true, ⟨false, 57904551682135956⟩), (true, ⟨false, 57902156914851596⟩), (true, ⟨false, 57835084721770113⟩), (true, ⟨false, 57801548625229371⟩), (true, ⟨false, 57784780576959000⟩), (true, ⟨false, 57776396552823815⟩), (true, ⟨false, 57772204540756222⟩), (true, ⟨false, 57770108534722426⟩)], (.ownSingle 5)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27222334371917040⟩), (false, ⟨false, 13611167185958520⟩), (false, ⟨false, 12760469236836112⟩), (false, ⟨false, 12335120262274908⟩), (false, ⟨false, 12122445774994306⟩), (false, ⟨false, 12069277153174155⟩), (false, ⟨false, 12055984997719117⟩), (true, ⟨false, 76539250572338827⟩), (true, ⟨false, 69733666979359567⟩), (true, ⟨false, 66330875182869937⟩), (true, ⟨false, 64629479284625122⟩), (true, ⟨false, 64576310662804971⟩), (true, ⟨false, 64549726351894896⟩)], [(true, ⟨false, 64073701034661361⟩), (true, ⟨false, 63835688376044593⟩), (true, ⟨false, 63716682046736209⟩), (true, ⟨false, 63657178882082017⟩), (true, ⟨false, 63627427299754921⟩), (true, ⟨false, 63619989404173147⟩)], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))))

private theorem ok_bn_p43_74 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_74 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_75 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 41698787895735606⟩), (false, ⟨false, 27144877530639692⟩), (false, ⟨false, 26235258132821197⟩), (false, ⟨false, 25780448433911949⟩), (false, ⟨false, 25666746009184637⟩), (false, ⟨false, 25609894796820981⟩), (false, ⟨false, 25581469190639153⟩), (false, ⟨false, 25567256387548239⟩), (true, ⟨false, 57182550322247432⟩), (true, ⟨false, 42628639957151518⟩), (true, ⟨false, 40809401161514528⟩), (true, ⟨false, 40581996312059904⟩), (true, ⟨false, 40553570705878076⟩), (true, ⟨false, 40539357902787162⟩)], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupled 15 ⟨[0, 0, 194445], [0, 0, 223088], [0, 0, 251730], [0, 0, 215333], [0, 0, 171251]⟩)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1666104], [0, 0, 0, 1211924], [0, 0, 0, 757744], [0, 0, 0, 303564], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1419088], [0, 0, 0, 1873268], [0, 0, 0, 2327448], [0, 0, 0, 2781628], [0, 0, 0, 3235809]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 39809568126590316⟩), (false, ⟨false, 27188608805401428⟩), (false, ⟨false, 20878129144806984⟩), (false, ⟨false, 19300509229658373⟩), (false, ⟨false, 19103306740264796⟩), (false, ⟨false, 19078656429090599⟩), (false, ⟨false, 19066331273503500⟩), (true, ⟨false, 57382428312285414⟩), (true, ⟨false, 44761468991096526⟩), (true, ⟨false, 38450989330502082⟩), (true, ⟨false, 36873369415353471⟩), (true, ⟨false, 36478964436566318⟩), (true, ⟨false, 36281761947172741⟩), (true, ⟨false, 36183160702475953⟩), (true, ⟨false, 36133860080127559⟩), (true, ⟨false, 36109209768953362⟩)], [(false, ⟨false, 18785163661672815⟩), (false, ⟨false, 18644579855757472⟩), (false, ⟨false, 18574287952799801⟩), (false, ⟨false, 18556714977060383⟩), (false, ⟨false, 18547928489190674⟩), (false, ⟨false, 18543535245255819⟩), (false, ⟨false, 18541338623288392⟩), (false, ⟨false, 18540240312304678⟩), (false, ⟨false, 18536360829074119⟩), (false, ⟨false, 18534421087458839⟩), (false, ⟨false, 18533451216651199⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 19794319755153552⟩), (false, ⟨false, 9897159877576776⟩), (false, ⟨false, 4948579938788388⟩), (false, ⟨false, 2474289969394194⟩), (false, ⟨false, 2319646846307056⟩), (false, ⟨false, 2280986065535271⟩), (false, ⟨false, 2271320870342325⟩), (true, ⟨false, 68005084260015012⟩), (true, ⟨false, 58107924382438236⟩), (true, ⟨false, 53159344443649848⟩), (true, ⟨false, 51922199458952751⟩), (true, ⟨false, 51303626966604202⟩), (true, ⟨false, 51226305405060633⟩)], [(false, ⟨false, 1703490652756743⟩), (false, ⟨false, 1561533098360347⟩), (false, ⟨false, 1526043709761248⟩), (false, ⟨false, 1508299015461698⟩), (false, ⟨false, 1503862841886810⟩), (false, ⟨false, 1501644755099366⟩), (false, ⟨false, 1500535711705644⟩), (true, ⟨false, 50472420180010839⟩), (true, ⟨false, 50095477567485942⟩), (true, ⟨false, 49907006261223494⟩), (true, ⟨false, 49812770608092270⟩), (true, ⟨false, 49765652781526658⟩), (true, ⟨false, 49742093868243852⟩), (true, ⟨false, 49730314411602449⟩), (true, ⟨false, 49724424683281747⟩), (true, ⟨false, 49721479819121396⟩), (true, ⟨false, 49720007387041221⟩), (true, ⟨false, 49719271171001133⟩), (false, ⟨false, 1125401783779233⟩), (false, ⟨false, 1119540316155382⟩), (false, ⟨false, 1116609582343457⟩), (false, ⟨false, 1115876898890475⟩), (true, ⟨false, 49530707837733673⟩), (true, ⟨false, 49436426171099943⟩), (true, ⟨false, 49389285337783078⟩), (true, ⟨false, 49365714921124646⟩), (true, ⟨false, 49353929712795430⟩), (true, ⟨false, 49348037108630822⟩), (true, ⟨false, 49345090806548518⟩), (true, ⟨false, 49343617655507366⟩), (true, ⟨false, 49342881079986790⟩), (true, ⟨false, 49342512792226502⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 24490615967007135⟩), (false, ⟨false, 12245307983503567⟩), (false, ⟨false, 9183980987627675⟩), (false, ⟨false, 8801315113143188⟩), (false, ⟨false, 8777398495987907⟩), (true, ⟨false, 72701380471868595⟩), (true, ⟨false, 60456072488365027⟩), (true, ⟨false, 59690740739396054⟩), (true, ⟨false, 59499407802153810⟩), (true, ⟨false, 59475491184998529⟩)], [(true, ⟨false, 58771445767489962⟩), (true, ⟨false, 58419423058735678⟩), (true, ⟨false, 58331417381547107⟩), (true, ⟨false, 58287414542952821⟩), (true, ⟨false, 58276413833304249⟩), (true, ⟨false, 58273663655892106⟩)], (.ownSingle 5)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_75 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_76 : SlimCountTreeJ := .split 0 t_bn_p43_74 t_bn_p43_75

private theorem ok_bn_p43_76 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_76 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_74 ok_bn_p43_75

private def t_bn_p43_77 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42604360702187076⟩), (false, ⟨false, 28464720647959942⟩), (false, ⟨false, 24929810634403158⟩), (false, ⟨false, 24046083131013962⟩), (false, ⟨false, 23990850162052137⟩), (false, ⟨false, 23977041919811680⟩), (true, ⟨false, 61157224242068791⟩), (true, ⟨false, 47017584187841657⟩), (true, ⟨false, 43482674174284873⟩), (true, ⟨false, 42598946670895677⟩), (true, ⟨false, 42157082919201079⟩), (true, ⟨false, 41936151043353780⟩), (true, ⟨false, 41825685105430130⟩), (true, ⟨false, 41798068620949217⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_77 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_78 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43094362379280384⟩), (false, ⟨false, 28831005931746462⟩), (false, ⟨false, 25265166819862981⟩), (false, ⟨false, 24819436930877546⟩), (false, ⟨false, 24708004458631187⟩), (true, ⟨false, 60667222564975482⟩), (true, ⟨false, 46403866117441560⟩), (true, ⟨false, 42838027005558079⟩), (true, ⟨false, 41946567227587209⟩), (true, ⟨false, 41723702283094491⟩), (true, ⟨false, 41667986046971311⟩), (true, ⟨false, 41640127928909721⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_78 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_79 : SlimCountTreeJ := .split 0 t_bn_p43_77 t_bn_p43_78

private theorem ok_bn_p43_79 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_79 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_77 ok_bn_p43_78

private def t_bn_p43_80 : SlimCountTreeJ := .split 3 t_bn_p43_76 t_bn_p43_79

private theorem ok_bn_p43_80 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_76 ok_bn_p43_79

private def t_bn_p43_81 : SlimCountTreeJ := .split 2 t_bn_p43_73 t_bn_p43_80

private theorem ok_bn_p43_81 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_73 ok_bn_p43_80

private def t_bn_p43_82 : SlimCountTreeJ := .split 1 t_bn_p43_68 t_bn_p43_81

private theorem ok_bn_p43_82 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_68 ok_bn_p43_81

private def t_bn_p43_83 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_83 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_83 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_84 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4, 6], 5, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p43_84 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_85 : SlimCountTreeJ := .split 1 t_bn_p43_83 t_bn_p43_84

private theorem ok_bn_p43_85 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_83 ok_bn_p43_84

private def t_bn_p43_86 : SlimCountTreeJ := .split 3 t_bn_p43_82 t_bn_p43_85

private theorem ok_bn_p43_86 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_82 ok_bn_p43_85

private def t_bn_p43_87 : SlimCountTreeJ := .split 1 t_bn_p43_47 t_bn_p43_86

private theorem ok_bn_p43_87 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_47 ok_bn_p43_86

private def t_bn_p43_88 : SlimCountTreeJ := .split 3 t_bn_p43_46 t_bn_p43_87

private theorem ok_bn_p43_88 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_46 ok_bn_p43_87

private def t_bn_p43_89 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_89 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_89 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_90 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46891920130257192⟩), (false, ⟨false, 44445668521331213⟩), (false, ⟨false, 43834105619099718⟩), (false, ⟨false, 43528324167983971⟩), (false, ⟨false, 43451878805205034⟩), (false, ⟨false, 43413656123815565⟩), (false, ⟨false, 43394544783120831⟩), (false, ⟨false, 43384989112773464⟩), (false, ⟨false, 43380211277599780⟩), (true, ⟨false, 9785006435703914⟩), (true, ⟨false, 8561880631240924⟩), (true, ⟨false, 7950317729009429⟩), (true, ⟨false, 7644536277893682⟩), (true, ⟨false, 7491645552335808⟩), (true, ⟨false, 7453422870946339⟩), (true, ⟨false, 7434311530251605⟩), (true, ⟨false, 7424755859904238⟩), (true, ⟨false, 7419978024730554⟩)], [(false, ⟨false, 43031280002571703⟩), (false, ⟨false, 42856814365057664⟩), (false, ⟨false, 42769581546300645⟩), (false, ⟨false, 42725965136922135⟩), (false, ⟨false, 42704156932232880⟩), (false, ⟨false, 42693252829888253⟩), (false, ⟨false, 42687800778715939⟩), (false, ⟨false, 42685074753129782⟩), (false, ⟨false, 42682518438609169⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 58424110723029172⟩), (false, ⟨false, 56582154351228258⟩), (false, ⟨false, 56121665258278029⟩), (false, ⟨false, 56064104121659250⟩), (false, ⟨false, 56049713837504555⟩), (true, ⟨false, 14735650974407307⟩), (true, ⟨false, 13814672788506850⟩), (true, ⟨false, 13699550515269292⟩), (true, ⟨false, 13685160231114597⟩), (true, ⟨false, 13677965089037249⟩)], [(false, ⟨false, 55433180100751856⟩), (false, ⟨false, 55279046666563681⟩), (false, ⟨false, 55201979949469594⟩), (false, ⟨false, 55182713270196072⟩), (false, ⟨false, 55173079930559311⟩), (false, ⟨false, 55168263260740930⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56897549838977868⟩), (false, ⟨false, 52924778350454701⟩), (false, ⟨false, 52676480132422003⟩), (false, ⟨false, 52552331023405654⟩), (false, ⟨false, 52536812384778610⟩), (false, ⟨false, 52529053065465088⟩), (true, ⟨false, 15891085954092669⟩), (true, ⟨false, 14897893081961877⟩), (true, ⟨false, 14401296645896481⟩), (true, ⟨false, 14152998427863783⟩), (true, ⟨false, 14028849318847434⟩), (true, ⟨false, 13966774764339259⟩), (true, ⟨false, 13935737487085172⟩)], [(false, ⟨false, 51920673935539268⟩), (false, ⟨false, 51768579153057813⟩), (false, ⟨false, 51692531761817085⟩), (false, ⟨false, 51654508066196721⟩), (false, ⟨false, 51635496218386539⟩), (false, ⟨false, 51625990294481448⟩), (false, ⟨false, 51621237332528903⟩), (false, ⟨false, 51603112023520416⟩), (false, ⟨false, 51594049369016173⟩), (false, ⟨false, 51589518041764051⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward))

private theorem ok_bn_p43_90 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_91 : SlimCountTreeJ := .split 3 t_bn_p43_89 t_bn_p43_90

private theorem ok_bn_p43_91 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_91 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_89 ok_bn_p43_90

private def t_bn_p43_92 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_92 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_93 : SlimCountTreeJ := .split 1 t_bn_p43_91 t_bn_p43_92

private theorem ok_bn_p43_93 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_91 ok_bn_p43_92

private def t_bn_p43_94 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_94 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_95 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_95 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_96 : SlimCountTreeJ := .split 3 t_bn_p43_94 t_bn_p43_95

private theorem ok_bn_p43_96 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_94 ok_bn_p43_95

private def t_bn_p43_97 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_97 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_98 : SlimCountTreeJ := .split 1 t_bn_p43_96 t_bn_p43_97

private theorem ok_bn_p43_98 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_96 ok_bn_p43_97

private def t_bn_p43_99 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_bn_p43_99 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_100 : SlimCountTreeJ := .split 2 t_bn_p43_98 t_bn_p43_99

private theorem ok_bn_p43_100 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_98 ok_bn_p43_99

private def t_bn_p43_101 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_101 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_102 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_102 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_103 : SlimCountTreeJ := .split 3 t_bn_p43_101 t_bn_p43_102

private theorem ok_bn_p43_103 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_101 ok_bn_p43_102

private def t_bn_p43_104 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_104 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_105 : SlimCountTreeJ := .split 1 t_bn_p43_103 t_bn_p43_104

private theorem ok_bn_p43_105 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_105 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_103 ok_bn_p43_104

private def t_bn_p43_106 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_bn_p43_106 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_106 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_107 : SlimCountTreeJ := .split 2 t_bn_p43_105 t_bn_p43_106

private theorem ok_bn_p43_107 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_105 ok_bn_p43_106

private def t_bn_p43_108 : SlimCountTreeJ := .split 3 t_bn_p43_100 t_bn_p43_107

private theorem ok_bn_p43_108 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_108 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_100 ok_bn_p43_107

private def t_bn_p43_109 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_109 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_109 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_110 : SlimCountTreeJ := .split 1 t_bn_p43_108 t_bn_p43_109

private theorem ok_bn_p43_110 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_108 ok_bn_p43_109

private def t_bn_p43_111 : SlimCountTreeJ := .split 3 t_bn_p43_93 t_bn_p43_110

private theorem ok_bn_p43_111 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_111 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_93 ok_bn_p43_110

private def t_bn_p43_112 : SlimCountTreeJ := .split 1 t_bn_p43_88 t_bn_p43_111

private theorem ok_bn_p43_112 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 5
      spec_bn_p43.rootBoxShift t_bn_p43_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_88 ok_bn_p43_111

private def t_bn_p43_113 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_bn_p43_113 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_114 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 138046901431140240⟩), (false, ⟨false, 128186408471773080⟩), (false, ⟨false, 125721285231931290⟩), (false, ⟨false, 125682767681308762⟩), (true, ⟨false, 138046901431140240⟩), (true, ⟨false, 128186408471773080⟩), (true, ⟨false, 125721285231931290⟩), (true, ⟨false, 125682767681308762⟩)], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))) (.split 1 .leafRhoVarEmpty (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))) (.leafRhoFloor ⟨75476271, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p43_114 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_114 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_115 : SlimCountTreeJ := .split 3 t_bn_p43_113 t_bn_p43_114

private theorem ok_bn_p43_115 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_115 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_113 ok_bn_p43_114

private def t_bn_p43_116 : SlimCountTreeJ :=
  (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p43_116 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_117 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_117 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_118 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p43_118 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_119 : SlimCountTreeJ := .split 0 t_bn_p43_117 t_bn_p43_118

private theorem ok_bn_p43_119 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_119 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_117 ok_bn_p43_118

private def t_bn_p43_120 : SlimCountTreeJ := .split 3 t_bn_p43_116 t_bn_p43_119

private theorem ok_bn_p43_120 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_116 ok_bn_p43_119

private def t_bn_p43_121 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73368413362727150⟩), (false, ⟨false, 58171827571962791⟩), (false, ⟨false, 50573534676580612⟩), (false, ⟨false, 49623748064657839⟩), (false, ⟨false, 49148854758696453⟩), (false, ⟨false, 48911408105715760⟩), (true, ⟨false, 30393171581528717⟩), (true, ⟨false, 15196585790764358⟩), (true, ⟨false, 7598292895382179⟩), (true, ⟨false, 3799146447691089⟩), (true, ⟨false, 3680423121200742⟩), (true, ⟨false, 3621061457955568⟩), (true, ⟨false, 3606221042144274⟩)], [(false, ⟨false, 48169387315151094⟩), (false, ⟨false, 47798376919868761⟩), (false, ⟨false, 47612871722227594⟩), (false, ⟨false, 47520119123407011⟩), (false, ⟨false, 47473742823996719⟩), (false, ⟨false, 47450554674291573⟩), (false, ⟨false, 47438960599439000⟩), (false, ⟨false, 47433163562012714⟩), (false, ⟨false, 47430265043299571⟩), (false, ⟨false, 47428815783942999⟩), (false, ⟨false, 47150467408771463⟩), (false, ⟨false, 47011293221185695⟩), (false, ⟨false, 46941706127392811⟩), (false, ⟨false, 46906912580496369⟩), (false, ⟨false, 46889515807048148⟩), (false, ⟨false, 46880817420324038⟩), (false, ⟨false, 46876468226961983⟩), (false, ⟨false, 46874293630280955⟩), (false, ⟨false, 46873206331940441⟩), (true, ⟨false, 3602699341907804⟩), (true, ⟨false, 3600938491789569⟩), (true, ⟨false, 3600058066730452⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57986387032457113⟩), (false, ⟨false, 43318274109961367⟩), (false, ⟨false, 35984217648713494⟩), (false, ⟨false, 35525839119885501⟩), (false, ⟨false, 35411244487678503⟩), (true, ⟨false, 45775197911798753⟩), (true, ⟨false, 31107084989303007⟩), (true, ⟨false, 23773028528055134⟩), (true, ⟨false, 21939514412743165⟩), (true, ⟨false, 21824919780536167⟩), (true, ⟨false, 21767622464432668⟩), (true, ⟨false, 21738973806380918⟩), (true, ⟨false, 21724649477355043⟩)], [(false, ⟨false, 35199960634546850⟩), (false, ⟨false, 35147139671263936⟩), (false, ⟨false, 35120729189622479⟩), (false, ⟨false, 35107523948801751⟩), (false, ⟨false, 35100921328391387⟩), (false, ⟨false, 35097620018186205⟩), (false, ⟨false, 35095969363083614⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73732266698446745⟩), (false, ⟨false, 58717607575542184⟩), (false, ⟨false, 51210278014089904⟩), (false, ⟨false, 49333445623726834⟩), (false, ⟨false, 48395029428545299⟩), (false, ⟨false, 47925821330954531⟩), (false, ⟨false, 47691217282159147⟩), (false, ⟨false, 47632566269960301⟩), (false, ⟨false, 47603240763860878⟩), (false, ⟨false, 47588578010811166⟩), (true, ⟨false, 30029318245809121⟩), (true, ⟨false, 15014659122904560⟩), (true, ⟨false, 7507329561452280⟩), (true, ⟨false, 3753664780726140⟩), (true, ⟨false, 2815248585544605⟩), (true, ⟨false, 2346040487953837⟩), (true, ⟨false, 2331377734904125⟩)], [(false, ⟨false, 46617170621267780⟩), (false, ⟨false, 46131466926496087⟩), (false, ⟨false, 45888615079110241⟩), (false, ⟨false, 45767189155417318⟩), (false, ⟨false, 45706476193570856⟩), (false, ⟨false, 45676119712647625⟩), (false, ⟨false, 45660941472186010⟩), (false, ⟨false, 45653352351955202⟩), (false, ⟨false, 45649557791839798⟩), (false, ⟨false, 45647660511782096⟩), (false, ⟨false, 45646711871753245⟩), (true, ⟨false, 1748533301178093⟩), (true, ⟨false, 1457111084315077⟩), (true, ⟨false, 1454834348245834⟩), (true, ⟨false, 1453695980211213⟩), (true, ⟨false, 1453126796193902⟩), (false, ⟨false, 45403741444363792⟩), (false, ⟨false, 45282256230669065⟩), (false, ⟨false, 45221513623821702⟩), (false, ⟨false, 45191142320398020⟩), (false, ⟨false, 45175956668686179⟩), (false, ⟨false, 45168363842830259⟩), (false, ⟨false, 45164567429902299⟩), (false, ⟨false, 45162669223438319⟩), (false, ⟨false, 45161720120206329⟩), (false, ⟨false, 45161245568590334⟩), (true, ⟨false, 1271485946669664⟩), (true, ⟨false, 1248780840479134⟩), (true, ⟨false, 1243104563931501⟩), (true, ⟨false, 1241685494794593⟩), (true, ⟨false, 1241330727510366⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58413314538863565⟩), (false, ⟨false, 43774306753644323⟩), (false, ⟨false, 36454802861034702⟩), (false, ⟨false, 35539864874458499⟩), (false, ⟨false, 35311130377814448⟩), (false, ⟨false, 35253946753653435⟩), (true, ⟨false, 45348270405392302⟩), (true, ⟨false, 30709262620173060⟩), (true, ⟨false, 23389758727563439⟩), (true, ⟨false, 21559882754411034⟩), (true, ⟨false, 21102413761122932⟩), (true, ⟨false, 20988046512800906⟩), (true, ⟨false, 20930862888639893⟩), (true, ⟨false, 20902271076559387⟩)], [(false, ⟨false, 35062739010365048⟩), (false, ⟨false, 34967135138720855⟩), (false, ⟨false, 34919333202898758⟩), (false, ⟨false, 34895432234987710⟩), (false, ⟨false, 34883481751032186⟩), (false, ⟨false, 34877506509054424⟩), (false, ⟨false, 34874518888065543⟩), (false, ⟨false, 34873025077571102⟩), (false, ⟨false, 34850612084957250⟩), (false, ⟨false, 34839405588650324⟩), (false, ⟨false, 34833802340496861⟩), (false, ⟨false, 34831000716420129⟩), (false, ⟨false, 34829599904381763⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_121 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_122 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 60421005752964209⟩), (false, ⟨false, 51506622590282971⟩), (false, ⟨false, 47049431008942352⟩), (false, ⟨false, 45935133113607197⟩), (false, ⟨false, 45656558639773408⟩), (false, ⟨false, 45621736830544184⟩), (true, ⟨false, 50021632698394209⟩), (true, ⟨false, 32192866373031734⟩), (true, ⟨false, 31914291899197945⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59711379167880973⟩), (false, ⟨false, 51026236849949059⟩), (false, ⟨false, 46683665690983102⟩), (false, ⟨false, 44512380111500124⟩), (false, ⟨false, 44240969414064751⟩), (false, ⟨false, 44105264065347065⟩), (false, ⟨false, 44037411390988222⟩), (true, ⟨false, 48939542006396318⟩), (true, ⟨false, 31569257370532491⟩), (true, ⟨false, 30483614580791001⟩), (true, ⟨false, 30347909232073314⟩), (true, ⟨false, 30280056557714471⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 70931203756177676⟩), (false, ⟨false, 56953222768688054⟩), (false, ⟨false, 49964232274943243⟩), (false, ⟨false, 46469737028070838⟩), (false, ⟨false, 44722489404634635⟩), (false, ⟨false, 43848865592916534⟩), (false, ⟨false, 43630459639987008⟩), (false, ⟨false, 43521256663522245⟩), (false, ⟨false, 43466655175289864⟩), (false, ⟨false, 43439354431173673⟩), (true, ⟨false, 27955961974979243⟩), (true, ⟨false, 13977980987489621⟩), (true, ⟨false, 6988990493744810⟩), (true, ⟨false, 3494495246872405⟩), (true, ⟨false, 1747247623436202⟩), (true, ⟨false, 873623811718101⟩), (true, ⟨false, 436811905859050⟩), (true, ⟨false, 327608929394287⟩), (true, ⟨false, 273007441161906⟩), (true, ⟨false, 259357069103810⟩)], [(false, ⟨false, 43207298106186053⟩), (false, ⟨false, 43091269943692243⟩), (false, ⟨false, 43033255862445338⟩), (false, ⟨false, 43004248821821885⟩), (false, ⟨false, 42989745301510159⟩), (false, ⟨false, 42982493541354296⟩), (false, ⟨false, 42978867661276364⟩), (false, ⟨false, 42977054721237398⟩), (false, ⟨false, 42976148251217915⟩), (false, ⟨false, 42975695016208174⟩), (false, ⟨false, 42975468398703303⟩), (false, ⟨false, 42975355089950868⟩), (true, ⟨false, 129678534551905⟩), (true, ⟨false, 64839267275952⟩), (true, ⟨false, 32419633637976⟩), (true, ⟨false, 16209816818988⟩), (true, ⟨false, 8104908409494⟩), (true, ⟨false, 4052454204747⟩), (true, ⟨false, 2026227102373⟩), (true, ⟨false, 1013113551186⟩), (true, ⟨false, 506556775593⟩), (true, ⟨false, 253278387796⟩), (true, ⟨false, 126639193898⟩), (true, ⟨false, 63319596949⟩), (false, ⟨false, 42975298435574650⟩), (false, ⟨false, 42975270108386541⟩), (false, ⟨false, 42975255944792487⟩), (false, ⟨false, 42975248862995460⟩), (false, ⟨false, 42975245322096946⟩), (false, ⟨false, 42975243551647689⟩), (false, ⟨false, 42975242666423061⟩), (false, ⟨false, 42975242223810747⟩), (false, ⟨false, 42975242002504590⟩), (false, ⟨false, 42975241891851511⟩), (false, ⟨false, 42975241836524972⟩), (false, ⟨false, 42975241808861702⟩), (true, ⟨false, 31659798474⟩), (true, ⟨false, 15829899237⟩), (true, ⟨false, 7914949618⟩), (true, ⟨false, 3957474809⟩), (true, ⟨false, 1978737404⟩), (true, ⟨false, 989368702⟩), (true, ⟨false, 494684351⟩), (true, ⟨false, 247342175⟩), (true, ⟨false, 123671087⟩), (true, ⟨false, 61835543⟩), (true, ⟨false, 30917771⟩), (true, ⟨false, 15458885⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 55549177425907639⟩), (false, ⟨false, 42099669306686630⟩), (false, ⟨false, 35374915247076125⟩), (false, ⟨false, 32012538217270873⟩), (false, ⟨false, 31171943959819560⟩), (false, ⟨false, 30751646831093903⟩), (false, ⟨false, 30541498266731075⟩), (false, ⟨false, 30436423984549661⟩), (false, ⟨false, 30383886843458954⟩), (false, ⟨false, 30357618272913600⟩), (true, ⟨false, 43337988305249279⟩), (true, ⟨false, 29888480186028270⟩), (true, ⟨false, 23163726126417765⟩), (true, ⟨false, 19801349096612513⟩), (true, ⟨false, 18120160581709887⟩), (true, ⟨false, 17910012017347058⟩), (true, ⟨false, 17804937735165644⟩), (true, ⟨false, 17752400594074937⟩), (true, ⟨false, 17726132023529583⟩)], [(false, ⟨false, 29503889730189610⟩), (false, ⟨false, 29077025458827615⟩), (false, ⟨false, 28863593323146618⟩), (false, ⟨false, 28756877255306119⟩), (false, ⟨false, 28703519221385870⟩), (false, ⟨false, 28676840204425745⟩), (false, ⟨false, 28663500695945683⟩), (false, ⟨false, 28656830941705652⟩), (false, ⟨false, 28653496064585636⟩), (false, ⟨false, 28651828626025628⟩), (false, ⟨false, 28650994906745624⟩), (false, ⟨false, 28650578047105622⟩), (true, ⟨false, 17082552045168422⟩), (true, ⟨false, 16760762055987841⟩), (true, ⟨false, 16599867061397551⟩), (true, ⟨false, 16519419564102406⟩), (true, ⟨false, 16479195815454833⟩), (true, ⟨false, 16459083941131047⟩), (true, ⟨false, 16449028003969154⟩), (true, ⟨false, 16444000035388207⟩), (true, ⟨false, 16441486051097734⟩), (true, ⟨false, 16440229058952497⟩), (true, ⟨false, 16439600562879879⟩), (true, ⟨false, 16439286314843570⟩), (false, ⟨false, 28650369617285621⟩), (false, ⟨false, 28650265402375621⟩), (false, ⟨false, 28650213294920621⟩), (false, ⟨false, 28650187241193121⟩), (false, ⟨false, 28650174214329371⟩), (false, ⟨false, 28650167700897496⟩), (false, ⟨false, 28650164444181558⟩), (false, ⟨false, 28650162815823589⟩), (false, ⟨false, 28650162001644605⟩), (false, ⟨false, 28650161594555113⟩), (false, ⟨false, 28650161391010367⟩), (false, ⟨false, 28650161289237994⟩), (true, ⟨false, 16439129190825415⟩), (true, ⟨false, 16439050628816338⟩), (true, ⟨false, 16439011347811799⟩), (true, ⟨false, 16438991707309530⟩), (true, ⟨false, 16438981887058395⟩), (true, ⟨false, 16438976976932828⟩), (true, ⟨false, 16438974521870044⟩), (true, ⟨false, 16438973294338652⟩), (true, ⟨false, 16438972680572956⟩), (true, ⟨false, 16438972373690108⟩), (true, ⟨false, 16438972220248684⟩), (true, ⟨false, 16438972143527972⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58668665236233910⟩), (false, ⟨false, 50289944210770060⟩), (false, ⟨false, 46100583698038135⟩), (false, ⟨false, 44005903441672172⟩), (false, ⟨false, 42958563313489191⟩), (false, ⟨false, 42696728281443445⟩), (true, ⟨false, 47394059800950254⟩), (true, ⟨false, 30636617750022554⟩), (true, ⟨false, 29589277621839572⟩), (true, ⟨false, 29065607557748081⟩), (true, ⟨false, 28803772525702336⟩), (true, ⟨false, 28738313767690899⟩), (true, ⟨false, 28705584388685181⟩), (true, ⟨false, 28689219699182322⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56409658029785210⟩), (false, ⟨false, 42772478499105146⟩), (false, ⟨false, 35953888733765114⟩), (false, ⟨false, 32544593851095098⟩), (false, ⟨false, 31692270130427594⟩), (false, ⟨false, 31266108270093842⟩), (false, ⟨false, 31159567805010404⟩), (false, ⟨false, 31132932688739544⟩), (true, ⟨false, 43344613896313947⟩), (true, ⟨false, 29707434365633883⟩), (true, ⟨false, 22888844600293851⟩), (true, ⟨false, 19479549717623835⟩), (true, ⟨false, 17774902276288827⟩), (true, ⟨false, 17668361811205389⟩), (true, ⟨false, 17615091578663670⟩), (true, ⟨false, 17601774020528240⟩)], [(false, ⟨false, 30134115828582313⟩), (false, ⟨false, 29884411613543005⟩), (false, ⟨false, 29759559506023351⟩), (false, ⟨false, 29697133452263524⟩), (false, ⟨false, 29665920425383610⟩), (false, ⟨false, 29650313911943653⟩), (false, ⟨false, 29642510655223675⟩), (false, ⟨false, 29638609026863686⟩), (false, ⟨false, 29636658212683691⟩), (false, ⟨false, 29635682805593694⟩), (false, ⟨false, 29635195102048695⟩), (true, ⟨false, 16836014427741029⟩), (true, ⟨false, 16453134631347424⟩), (true, ⟨false, 16261694733150621⟩), (true, ⟨false, 16165974784052220⟩), (true, ⟨false, 16118114809503019⟩), (true, ⟨false, 16094184822228419⟩), (true, ⟨false, 16082219828591119⟩), (true, ⟨false, 16076237331772469⟩), (true, ⟨false, 16073246083363144⟩), (true, ⟨false, 16071750459158481⟩), (true, ⟨false, 16071002647056150⟩), (true, ⟨false, 16070628741004984⟩), (false, ⟨false, 29385247035236888⟩), (false, ⟨false, 29260273001830985⟩), (false, ⟨false, 29197785985128033⟩), (false, ⟨false, 29166542476776557⟩), (false, ⟨false, 29150920722600819⟩), (false, ⟨false, 29143109845512950⟩), (false, ⟨false, 29139204406969016⟩), (false, ⟨false, 29137251687697049⟩), (false, ⟨false, 29136275328061065⟩), (false, ⟨false, 29135787148243073⟩), (false, ⟨false, 29135543058334077⟩), (false, ⟨false, 29135421013379579⟩), (true, ⟨false, 16070441787979401⟩), (true, ⟨false, 16070348311466610⟩), (true, ⟨false, 16070301573210214⟩), (true, ⟨false, 16070278204082016⟩), (true, ⟨false, 16070266519517917⟩), (true, ⟨false, 16070260677235868⟩), (true, ⟨false, 16070257756094843⟩), (true, ⟨false, 16070256295524331⟩), (true, ⟨false, 16070255565239075⟩), (true, ⟨false, 16070255200096447⟩), (true, ⟨false, 16070255017525133⟩), (true, ⟨false, 16070254926239476⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_122 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_123 : SlimCountTreeJ := .split 3 t_bn_p43_121 t_bn_p43_122

private theorem ok_bn_p43_123 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_121 ok_bn_p43_122

private def t_bn_p43_124 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42604360702187076⟩), (false, ⟨false, 28464720647959942⟩), (false, ⟨false, 24929810634403158⟩), (false, ⟨false, 24046083131013962⟩), (false, ⟨false, 23990850162052137⟩), (false, ⟨false, 23977041919811680⟩), (true, ⟨false, 61157224242068791⟩), (true, ⟨false, 47017584187841657⟩), (true, ⟨false, 43482674174284873⟩), (true, ⟨false, 42598946670895677⟩), (true, ⟨false, 42157082919201079⟩), (true, ⟨false, 41936151043353780⟩), (true, ⟨false, 41825685105430130⟩), (true, ⟨false, 41798068620949217⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25042824436166230⟩), (false, ⟨false, 12521412218083115⟩), (false, ⟨false, 9391059163562336⟩), (false, ⟨false, 9195412097654787⟩), (false, ⟨false, 9097588564701012⟩), (false, ⟨false, 9048676798224125⟩), (false, ⟨false, 9024220914985681⟩), (false, ⟨false, 9011992973366459⟩), (true, ⟨false, 74359740636588017⟩), (true, ⟨false, 61838328418504902⟩), (true, ⟨false, 61055740154874707⟩), (true, ⟨false, 60860093088967158⟩), (true, ⟨false, 60835637205728714⟩), (true, ⟨false, 60823409264109492⟩)], [(true, ⟨false, 60104253447629010⟩), (true, ⟨false, 59744675539388769⟩), (true, ⟨false, 59654781062328708⟩), (true, ⟨false, 59609833823798678⟩), (true, ⟨false, 59587360204533663⟩), (true, ⟨false, 59581741799717409⟩)], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p43_124 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_125 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 43094362379280384⟩), (false, ⟨false, 28831005931746462⟩), (false, ⟨false, 25265166819862981⟩), (false, ⟨false, 24819436930877546⟩), (false, ⟨false, 24708004458631187⟩), (true, ⟨false, 60667222564975482⟩), (true, ⟨false, 46403866117441560⟩), (true, ⟨false, 42838027005558079⟩), (true, ⟨false, 41946567227587209⟩), (true, ⟨false, 41723702283094491⟩), (true, ⟨false, 41667986046971311⟩), (true, ⟨false, 41640127928909721⟩)], [], (.ownSingle 10)⟩, [], [4], 1, true⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23171325832987988⟩), (false, ⟨false, 11585662916493994⟩), (false, ⟨false, 5792831458246997⟩), (false, ⟨false, 5068727525966122⟩), (false, ⟨false, 4706675559825684⟩), (false, ⟨false, 4661419064058129⟩), (false, ⟨false, 4638790816174351⟩), (false, ⟨false, 4627476692232462⟩), (true, ⟨false, 74825716373910982⟩), (true, ⟨false, 63240053457416988⟩), (true, ⟨false, 60343637728293489⟩), (true, ⟨false, 58895429863731740⟩), (true, ⟨false, 58171325931450865⟩), (true, ⟨false, 57809273965310428⟩), (true, ⟨false, 57764017469542873⟩)], [(true, ⟨false, 57000314103465388⟩), (true, ⟨false, 56618462420426645⟩), (true, ⟨false, 56427536578907274⟩), (true, ⟨false, 56332073658147588⟩), (true, ⟨false, 56308207927957666⟩), (true, ⟨false, 56296275062862705⟩), (true, ⟨false, 56290308630315225⟩), (true, ⟨false, 56287325414041485⟩), (true, ⟨false, 56285833805904615⟩), (false, ⟨false, 4482868045600197⟩), (false, ⟨false, 4410563722284065⟩), (false, ⟨false, 4408304212180435⟩), (true, ⟨false, 56281310912091156⟩), (true, ⟨false, 56280180188637791⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p43_125 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_126 : SlimCountTreeJ := .split 0 t_bn_p43_124 t_bn_p43_125

private theorem ok_bn_p43_126 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_126 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_124 ok_bn_p43_125

private def t_bn_p43_127 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p43_127 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_128 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42815640582581137⟩), (false, ⟨false, 28170747971498757⟩), (false, ⟨false, 24509524818728162⟩), (false, ⟨false, 24280698371679999⟩), (true, ⟨false, 60054226147280201⟩), (true, ⟨false, 45409333536197821⟩), (true, ⟨false, 41748110383427226⟩), (true, ⟨false, 41290457489330901⟩), (true, ⟨false, 41061631042282739⟩), (true, ⟨false, 40947217818758658⟩), (true, ⟨false, 40890011206996617⟩), (true, ⟨false, 40875709554056107⟩)], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_128 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_129 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_129 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_130 : SlimCountTreeJ := .split 2 t_bn_p43_128 t_bn_p43_129

private theorem ok_bn_p43_130 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_128 ok_bn_p43_129

private def t_bn_p43_131 : SlimCountTreeJ := .split 3 t_bn_p43_127 t_bn_p43_130

private theorem ok_bn_p43_131 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_127 ok_bn_p43_130

private def t_bn_p43_132 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 40167151095637602⟩), (false, ⟨false, 27246115844685205⟩), (false, ⟨false, 20785598219209007⟩), (false, ⟨false, 19978033516024482⟩), (false, ⟨false, 19877087928126416⟩), (false, ⟨false, 19826615134177383⟩), (false, ⟨false, 19801378737202866⟩), (true, ⟨false, 58720014635519317⟩), (true, ⟨false, 45798979384566920⟩), (true, ⟨false, 39338461759090722⟩), (true, ⟨false, 37723332352721672⟩), (true, ⟨false, 37698095955747155⟩)], [(false, ⟨false, 19630244420219426⟩), (false, ⟨false, 19544677261727706⟩), (false, ⟨false, 19523285472104776⟩), (false, ⟨false, 19512589577293311⟩), (false, ⟨false, 19507241629887578⟩), (false, ⟨false, 19504567656184712⟩), (false, ⟨false, 19503230669333279⟩), (false, ⟨false, 19493117094966871⟩), (false, ⟨false, 19490588701375269⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 22710690932375916⟩), (false, ⟨false, 11355345466187958⟩), (false, ⟨false, 8516509099640968⟩), (false, ⟨false, 7097090916367473⟩), (false, ⟨false, 6387381824730726⟩), (false, ⟨false, 6032527278912352⟩), (false, ⟨false, 5855100006003165⟩), (false, ⟨false, 5766386369548572⟩), (true, ⟨false, 72027607132797703⟩), (true, ⟨false, 60672261666609745⟩), (true, ⟨false, 57833425300062755⟩), (true, ⟨false, 57123716208426007⟩), (true, ⟨false, 56946288935516820⟩), (true, ⟨false, 56857575299062226⟩), (true, ⟨false, 56813218480834929⟩), (true, ⟨false, 56791040071721281⟩), (true, ⟨false, 56779950867164457⟩)], [(true, ⟨false, 55847071533821623⟩), (true, ⟨false, 55380631867150206⟩), (true, ⟨false, 55264021950482351⟩), (true, ⟨false, 55205716992148424⟩), (true, ⟨false, 55191140752564942⟩), (true, ⟨false, 55187496692669071⟩), (true, ⟨false, 55185674662721136⟩), (false, ⟨false, 5676286582524375⟩), (false, ⟨false, 5631236689012277⟩), (false, ⟨false, 5608711742256228⟩), (false, ⟨false, 5603080505567215⟩), (true, ⟨false, 55184241860362176⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 24403462665909089⟩), (false, ⟨false, 12201731332954544⟩), (false, ⟨false, 9151298499715908⟩), (false, ⟨false, 7626082083096590⟩), (false, ⟨false, 6863473874786931⟩), (false, ⟨false, 6482169770632101⟩), (false, ⟨false, 6291517718554686⟩), (false, ⟨false, 6196191692515979⟩), (false, ⟨false, 6172360186006302⟩), (true, ⟨false, 74483703065247830⟩), (true, ⟨false, 62281971732293285⟩), (true, ⟨false, 59231538899054649⟩), (true, ⟨false, 58468930690744990⟩), (true, ⟨false, 58087626586590160⟩), (true, ⟨false, 58039963573570806⟩), (true, ⟨false, 58028047820315967⟩)], [(true, ⟨false, 57531309856504890⟩), (true, ⟨false, 57282940874599351⟩), (true, ⟨false, 57158756383646582⟩), (true, ⟨false, 57096664138170197⟩), (true, ⟨false, 57065618015432005⟩), (true, ⟨false, 57050094954062909⟩), (true, ⟨false, 57042333423378361⟩), (true, ⟨false, 57038452658036087⟩), (true, ⟨false, 57036512275364950⟩), (true, ⟨false, 56927820527302040⟩), (true, ⟨false, 56900647590286312⟩), (true, ⟨false, 56887061121778448⟩), (true, ⟨false, 56880267887524516⟩), (true, ⟨false, 56876871270397550⟩), (true, ⟨false, 56875172961834067⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 23885973048190237⟩), (false, ⟨false, 11942986524095118⟩), (false, ⟨false, 8957239893071338⟩), (false, ⟨false, 7464366577559448⟩), (false, ⟨false, 7091148248681475⟩), (false, ⟨false, 6904539084242489⟩), (false, ⟨false, 6811234502022996⟩), (false, ⟨false, 6764582210913249⟩), (false, ⟨false, 6752919138135812⟩), (true, ⟨false, 73202889248612024⟩), (true, ⟨false, 61259902724516905⟩), (true, ⟨false, 58274156093493125⟩), (true, ⟨false, 58087546929054138⟩), (true, ⟨false, 58040894637944391⟩), (true, ⟨false, 58029231565166954⟩)], [(true, ⟨false, 56940192144573808⟩), (true, ⟨false, 56667932289425521⟩), (true, ⟨false, 56599867325638449⟩), (true, ⟨false, 56582851084691681⟩), (true, ⟨false, 56574342964218297⟩), (true, ⟨false, 56572215934099951⟩), (true, ⟨false, 56570444620688408⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_132 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_132 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_133 : SlimCountTreeJ := .split 1 t_bn_p43_131 t_bn_p43_132

private theorem ok_bn_p43_133 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_133 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_131 ok_bn_p43_132

private def t_bn_p43_134 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p43_134 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_135 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 40138732574131653⟩), (false, ⟨false, 26889473501735372⟩), (false, ⟨false, 20264843965537232⟩), (false, ⟨false, 19850804619524848⟩), (true, ⟨false, 56912808536186130⟩), (true, ⟨false, 43663549463789849⟩), (true, ⟨false, 37038919927591709⟩), (true, ⟨false, 36210841235566941⟩), (true, ⟨false, 36107331399063845⟩), (true, ⟨false, 36055576480812297⟩), (true, ⟨false, 36042637751249410⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 41753679378098295⟩), (false, ⟨false, 27696946903718693⟩), (false, ⟨false, 24182763785123792⟩), (false, ⟨false, 23304218005475067⟩), (false, ⟨false, 22864945115650704⟩), (false, ⟨false, 22645308670738523⟩), (false, ⟨false, 22535490448282432⟩), (true, ⟨false, 58527755340152772⟩), (true, ⟨false, 44471022865773170⟩), (true, ⟨false, 40956839747178269⟩), (true, ⟨false, 39199748187880819⟩), (true, ⟨false, 38760475298056456⟩), (true, ⟨false, 38705566186828410⟩), (true, ⟨false, 38691838909021398⟩)], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 40293893998050901⟩), (false, ⟨false, 27025282907675480⟩), (false, ⟨false, 20390977362487770⟩), (false, ⟨false, 20183655314200654⟩), (false, ⟨false, 20079994290057096⟩), (false, ⟨false, 20028163777985317⟩), (false, ⟨false, 20015206149967372⟩), (true, ⟨false, 56608769528789695⟩), (true, ⟨false, 43340158438414274⟩), (true, ⟨false, 36705852893226564⟩), (true, ⟨false, 35876564700078100⟩), (true, ⟨false, 35824734188006321⟩), (true, ⟨false, 35798818931970431⟩), (true, ⟨false, 35785861303952486⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_135 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_136 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p43_136 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_137 : SlimCountTreeJ := .split 2 t_bn_p43_135 t_bn_p43_136

private theorem ok_bn_p43_137 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_137 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_135 ok_bn_p43_136

private def t_bn_p43_138 : SlimCountTreeJ := .split 3 t_bn_p43_134 t_bn_p43_137

private theorem ok_bn_p43_138 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_138 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_134 ok_bn_p43_137

private def t_bn_p43_139 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41090705870202029⟩), (false, ⟨false, 27829177677207285⟩), (false, ⟨false, 24513795628958599⟩), (false, ⟨false, 22856104604834256⟩), (false, ⟨false, 22027259092772084⟩), (false, ⟨false, 21612836336740998⟩), (false, ⟨false, 21405624958725455⟩), (false, ⟨false, 21353822114221569⟩), (false, ⟨false, 21340871403095597⟩), (true, ⟨false, 58663566055897127⟩), (true, ⟨false, 45402037862902383⟩), (true, ⟨false, 38771273766405011⟩), (true, ⟨false, 38356851010373925⟩), (true, ⟨false, 38305048165870039⟩), (true, ⟨false, 38292097454744067⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 22913681357906370⟩), (false, ⟨false, 11456840678953185⟩), (false, ⟨false, 5728420339476592⟩), (false, ⟨false, 5683667055574431⟩), (false, ⟨false, 5672478734598890⟩), (true, ⟨false, 71671637336231260⟩), (true, ⟨false, 60214796657278075⟩), (true, ⟨false, 57350586487539778⟩), (true, ⟨false, 56634533945105204⟩), (true, ⟨false, 56276507673887917⟩), (true, ⟨false, 56187001106083595⟩), (true, ⟨false, 56142247822181434⟩), (true, ⟨false, 56131059501205893⟩)], [(true, ⟨false, 55209421560845767⟩), (true, ⟨false, 54748602590665704⟩), (true, ⟨false, 54633397848120688⟩), (true, ⟨false, 54604596662484434⟩), (true, ⟨false, 54590196069666307⟩), (true, ⟨false, 54582995773257243⟩), (true, ⟨false, 54579395625052711⟩), (true, ⟨false, 54577595550950445⟩), (false, ⟨false, 5583846254370782⟩), (false, ⟨false, 5561688134313755⟩), (false, ⟨false, 5558918369306626⟩), (false, ⟨false, 5557533486803062⟩), (true, ⟨false, 54574753930065373⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 21150098696789296⟩), (false, ⟨false, 10575049348394648⟩), (false, ⟨false, 5287524674197324⟩), (false, ⟨false, 2643762337098662⟩), (false, ⟨false, 1982821752823996⟩), (false, ⟨false, 1900204179789662⟩), (false, ⟨false, 1858895393272495⟩), (false, ⟨false, 1838241000013912⟩), (true, ⟨false, 72804489237712290⟩), (true, ⟨false, 62229439889317642⟩), (true, ⟨false, 56941915215120318⟩), (true, ⟨false, 54298152878021656⟩), (true, ⟨false, 54132917731952989⟩), (true, ⟨false, 54112263338694405⟩)], [(false, ⟨false, 1378680750010434⟩), (false, ⟨false, 1148900625008695⟩), (false, ⟨false, 1091455593758260⟩), (false, ⟨false, 1077094335945651⟩), (false, ⟨false, 1069913707039346⟩), (false, ⟨false, 1066323392586194⟩), (false, ⟨false, 1064528235359618⟩), (true, ⟨false, 52883326939808699⟩), (true, ⟨false, 52576092840087272⟩), (true, ⟨false, 52422475790226559⟩), (true, ⟨false, 52345667265296202⟩), (true, ⟨false, 52307263002831024⟩), (true, ⟨false, 52288060871598435⟩), (true, ⟨false, 52278459805982140⟩), (true, ⟨false, 52273659273173993⟩), (true, ⟨false, 52271259006769919⟩), (true, ⟨false, 52270058873567882⟩), (true, ⟨false, 52269458806966864⟩), (false, ⟨false, 798396176519713⟩), (false, ⟨false, 665330147099761⟩), (false, ⟨false, 598797132389785⟩), (false, ⟨false, 582163878712291⟩), (false, ⟨false, 573847251873544⟩), (false, ⟨false, 571768095163857⟩), (false, ⟨false, 570728516809013⟩), (true, ⟨false, 52259848365309928⟩), (true, ⟨false, 52255043144481460⟩), (true, ⟨false, 52252640534067226⟩), (true, ⟨false, 52251439228860109⟩), (true, ⟨false, 52250838576256551⟩), (true, ⟨false, 52250538249954772⟩), (true, ⟨false, 52250388086803882⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 23144725607099507⟩), (false, ⟨false, 11572362803549753⟩), (false, ⟨false, 8679272102662314⟩), (false, ⟨false, 7232726752218595⟩), (false, ⟨false, 7051908583413130⟩), (false, ⟨false, 6961499499010397⟩), (false, ⟨false, 6916294956809031⟩), (false, ⟨false, 6904993821258689⟩), (true, ⟨false, 71355490111960967⟩), (true, ⟨false, 59783127308411213⟩), (true, ⟨false, 58336581957967493⟩), (true, ⟨false, 57613309282745633⟩), (true, ⟨false, 57251672945134703⟩), (true, ⟨false, 57161263860731970⟩), (true, ⟨false, 57149962725181628⟩)], [(true, ⟨false, 56591262836411617⟩), (true, ⟨false, 56311912892026612⟩), (true, ⟨false, 56172237919834109⟩), (true, ⟨false, 56102400433737858⟩), (true, ⟨false, 56067481690689732⟩), (true, ⟨false, 56050022319165669⟩), (true, ⟨false, 56041292633403638⟩), (true, ⟨false, 56036927790522622⟩), (true, ⟨false, 56034745369082114⟩), (true, ⟨false, 55912495668078666⟩), (true, ⟨false, 55851370817576942⟩), (true, ⟨false, 55820808392326080⟩), (true, ⟨false, 55805527179700649⟩), (true, ⟨false, 55797886573387933⟩), (true, ⟨false, 55794066270231575⟩), (true, ⟨false, 55792156118653396⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p43_139 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_140 : SlimCountTreeJ := .split 1 t_bn_p43_138 t_bn_p43_139

private theorem ok_bn_p43_140 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_138 ok_bn_p43_139

private def t_bn_p43_141 : SlimCountTreeJ := .split 0 t_bn_p43_133 t_bn_p43_140

private theorem ok_bn_p43_141 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_141 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_133 ok_bn_p43_140

private def t_bn_p43_142 : SlimCountTreeJ := .split 3 t_bn_p43_126 t_bn_p43_141

private theorem ok_bn_p43_142 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_126 ok_bn_p43_141

private def t_bn_p43_143 : SlimCountTreeJ := .split 2 t_bn_p43_123 t_bn_p43_142

private theorem ok_bn_p43_143 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_123 ok_bn_p43_142

private def t_bn_p43_144 : SlimCountTreeJ := .split 1 t_bn_p43_120 t_bn_p43_143

private theorem ok_bn_p43_144 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_120 ok_bn_p43_143

private def t_bn_p43_145 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_145 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_146 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p43_146 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_147 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54723052127373724⟩), (false, ⟨false, 49181822588270995⟩), (false, ⟨false, 49095240876722514⟩), (false, ⟨false, 49051950020948274⟩), (true, ⟨false, 68457578798359454⟩), (true, ⟨false, 65686964028808089⟩), (true, ⟨false, 64301656644032407⟩), (true, ⟨false, 63609002951644566⟩), (true, ⟨false, 63262676105450645⟩), (true, ⟨false, 63176094393902165⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9983123], [0, 0, 0, 9549701], [0, 0, 0, 9116278], [0, 0, 0, 8682856], [0, 0, 0, 8249434]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38802656543619598⟩), (false, ⟨false, 29101992407714698⟩), (false, ⟨false, 28950419530591183⟩), (false, ⟨false, 28874633092029426⟩), (false, ⟨false, 28855686482388986⟩), (true, ⟨false, 78613431644756683⟩), (true, ⟨false, 76188265610780458⟩), (true, ⟨false, 74975682593792345⟩), (true, ⟨false, 74824109716668831⟩), (true, ⟨false, 74748323278107074⟩), (true, ⟨false, 74710430058826195⟩), (true, ⟨false, 74691483449185756⟩)], [(true, ⟨false, 74682967651249220⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 10289781], [0, 0, 0, 9856358], [0, 0, 0, 9422936], [0, 0, 0, 8989514], [0, 0, 0, 8556091]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43505761848126973⟩), (false, ⟨false, 38067541617111101⟩), (false, ⟨false, 37387764088234117⟩), (false, ⟨false, 37047875323795625⟩), (false, ⟨false, 36877930941576379⟩), (false, ⟨false, 36792958750466756⟩), (false, ⟨false, 36750472654911944⟩), (true, ⟨false, 101172594787717956⟩), (true, ⟨false, 90296154325686212⟩), (true, ⟨false, 84857934094670340⟩), (true, ⟨false, 82138823979162404⟩), (true, ⟨false, 80779268921408436⟩), (true, ⟨false, 80099491392531452⟩), (true, ⟨false, 79759602628092960⟩), (true, ⟨false, 79589658245873714⟩)], [], (.coupledZero 15)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p43_147 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_148 : SlimCountTreeJ := .split 1 t_bn_p43_146 t_bn_p43_147

private theorem ok_bn_p43_148 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_146 ok_bn_p43_147

private def t_bn_p43_149 : SlimCountTreeJ := .split 2 t_bn_p43_145 t_bn_p43_148

private theorem ok_bn_p43_149 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_149 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_145 ok_bn_p43_148

private def t_bn_p43_150 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p43_150 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_151 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p43_151 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_152 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43188987509954137⟩), (false, ⟨false, 37790364071209869⟩), (false, ⟨false, 37115536141366835⟩), (false, ⟨false, 36778122176445318⟩), (false, ⟨false, 36609415193984560⟩), (false, ⟨false, 36525061702754181⟩), (false, ⟨false, 36482884957138991⟩), (true, ⟨false, 100286042804160134⟩), (true, ⟨false, 89488795926671599⟩), (true, ⟨false, 84090172487927332⟩), (true, ⟨false, 81390860768555198⟩), (true, ⟨false, 80041204908869131⟩), (true, ⟨false, 79366376979026098⟩), (true, ⟨false, 79028963014104581⟩), (true, ⟨false, 78944609522874202⟩), (true, ⟨false, 78923521150066607⟩)], [(true, ⟨false, 78912920329849117⟩)], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7102182], [0, 0, 0, 6935814], [0, 0, 0, 6769446], [0, 0, 0, 6603078], [0, 0, 0, 6436710]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p43_152 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_153 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p43_153 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_154 : SlimCountTreeJ := .split 3 t_bn_p43_152 t_bn_p43_153

private theorem ok_bn_p43_154 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_152 ok_bn_p43_153

private def t_bn_p43_155 : SlimCountTreeJ := .split 1 t_bn_p43_151 t_bn_p43_154

private theorem ok_bn_p43_155 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1652428, 16000000⟩, lamU := ⟨2065535, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2065535, 16000000⟩, lamU := ⟨2478642, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_151 ok_bn_p43_154

private def t_bn_p43_156 : SlimCountTreeJ := .split 2 t_bn_p43_150 t_bn_p43_155

private theorem ok_bn_p43_156 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_156 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_150 ok_bn_p43_155

private def t_bn_p43_157 : SlimCountTreeJ := .split 0 t_bn_p43_149 t_bn_p43_156

private theorem ok_bn_p43_157 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_157 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_149 ok_bn_p43_156

private def t_bn_p43_158 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p43_158 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_159 : SlimCountTreeJ := .split 3 t_bn_p43_157 t_bn_p43_158

private theorem ok_bn_p43_159 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_157 ok_bn_p43_158

private def t_bn_p43_160 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71548850878752012⟩), (false, ⟨false, 57262046329975222⟩), (false, ⟨false, 50118644055586827⟩), (false, ⟨false, 46546942918392630⟩), (false, ⟨false, 45654017634094080⟩), (false, ⟨false, 45207554991944805⟩), (false, ⟨false, 44984323670870168⟩), (false, ⟨false, 44928515840601508⟩), (false, ⟨false, 44900611925467178⟩), (false, ⟨false, 44886659967900013⟩), (true, ⟨false, 28573609097553579⟩), (true, ⟨false, 14286804548776789⟩), (true, ⟨false, 7143402274388394⟩), (true, ⟨false, 3571701137194197⟩), (true, ⟨false, 1785850568597098⟩), (true, ⟨false, 1339387926447823⟩), (true, ⟨false, 1116156605373186⟩), (true, ⟨false, 1102204647806021⟩)], [(false, ⟨false, 43930950874549223⟩), (false, ⟨false, 43453096327873828⟩), (false, ⟨false, 43214169054536130⟩), (false, ⟨false, 43094705417867281⟩), (false, ⟨false, 43034973599532857⟩), (false, ⟨false, 43005107690365645⟩), (false, ⟨false, 42990174735782039⟩), (false, ⟨false, 42982708258490236⟩), (false, ⟨false, 42978975019844334⟩), (false, ⟨false, 42977108400521383⟩), (false, ⟨false, 42976175090859908⟩), (false, ⟨false, 42975708436029170⟩), (true, ⟨false, 551102323903010⟩), (true, ⟨false, 275551161951505⟩), (true, ⟨false, 137775580975752⟩), (true, ⟨false, 68887790487876⟩), (true, ⟨false, 34443895243938⟩), (true, ⟨false, 17221947621969⟩), (true, ⟨false, 8610973810984⟩), (true, ⟨false, 4305486905492⟩), (true, ⟨false, 2152743452746⟩), (true, ⟨false, 1076371726373⟩), (true, ⟨false, 538185863186⟩), (true, ⟨false, 269092931593⟩), (false, ⟨false, 42975475108613801⟩), (false, ⟨false, 42975358444906117⟩), (false, ⟨false, 42975300113052275⟩), (false, ⟨false, 42975270947125354⟩), (false, ⟨false, 42975256364161893⟩), (false, ⟨false, 42975249072680163⟩), (false, ⟨false, 42975245426939298⟩), (false, ⟨false, 42975243604068865⟩), (false, ⟨false, 42975242692633649⟩), (false, ⟨false, 42975242236916041⟩), (false, ⟨false, 42975242009057237⟩), (false, ⟨false, 42975241895127835⟩), (true, ⟨false, 134546465796⟩), (true, ⟨false, 67273232898⟩), (true, ⟨false, 33636616449⟩), (true, ⟨false, 16818308224⟩), (true, ⟨false, 8409154112⟩), (true, ⟨false, 4204577056⟩), (true, ⟨false, 2102288528⟩), (true, ⟨false, 1051144264⟩), (true, ⟨false, 525572132⟩), (true, ⟨false, 262786066⟩), (true, ⟨false, 131393033⟩), (true, ⟨false, 65696516⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56166824548481975⟩), (false, ⟨false, 42408492867973798⟩), (false, ⟨false, 35529327027719709⟩), (false, ⟨false, 32089744107592665⟩), (false, ⟨false, 31874770175084724⟩), (false, ⟨false, 31767283208830754⟩), (false, ⟨false, 31713539725703769⟩), (true, ⟨false, 43955635427823615⟩), (true, ⟨false, 30197303747315438⟩), (true, ⟨false, 23318137907061349⟩), (true, ⟨false, 19878554986934305⟩), (true, ⟨false, 19018659256902544⟩), (true, ⟨false, 18803685324394603⟩), (true, ⟨false, 18776813582831110⟩), (true, ⟨false, 18763377712049364⟩)], [(false, ⟨false, 30947695091144232⟩), (false, ⟨false, 30564772773864463⟩), (false, ⟨false, 30373311615224579⟩), (false, ⟨false, 30325446325564608⟩), (false, ⟨false, 30301513680734622⟩), (false, ⟨false, 30289547358319629⟩), (false, ⟨false, 30283564197112133⟩), (false, ⟨false, 30280572616508385⟩), (false, ⟨false, 30279076826206511⟩), (false, ⟨false, 30278328931055574⟩), (true, ⟨false, 18182276300738838⟩), (true, ⟨false, 18037000947911206⟩), (true, ⟨false, 17964363271497390⟩), (true, ⟨false, 17928044433290482⟩), (true, ⟨false, 17909885014187028⟩), (true, ⟨false, 17900805304635301⟩), (true, ⟨false, 17896265449859438⟩), (true, ⟨false, 17893995522471506⟩), (true, ⟨false, 17892860558777540⟩), (true, ⟨false, 17892293076930557⟩), (false, ⟨false, 30176568447081201⟩), (false, ⟨false, 30125688205094015⟩), (false, ⟨false, 30100248084100422⟩), (false, ⟨false, 30087528023603625⟩), (false, ⟨false, 30081167993355227⟩), (false, ⟨false, 30077987978231028⟩), (false, ⟨false, 30076397970668928⟩), (false, ⟨false, 30075602966887878⟩), (false, ⟨false, 30075205464997353⟩), (true, ⟨false, 17801460513797851⟩), (true, ⟨false, 17778752373014674⟩), (true, ⟨false, 17767398302623086⟩), (true, ⟨false, 17761721267427292⟩), (true, ⟨false, 17758882749829395⟩), (true, ⟨false, 17757463491030446⟩), (true, ⟨false, 17756753861630972⟩), (true, ⟨false, 17756399046931235⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60799459739931272⟩), (false, ⟨false, 51888040088543081⟩), (false, ⟨false, 47432330262848986⟩), (false, ⟨false, 46318402806425462⟩), (false, ⟨false, 46283592573412226⟩), (true, ⟨false, 49524854304647616⟩), (true, ⟨false, 40613434653259425⟩), (true, ⟨false, 36157724827565330⟩), (true, ⟨false, 33929869914718282⟩), (true, ⟨false, 32815942458294758⟩), (true, ⟨false, 32258978730082996⟩), (true, ⟨false, 31980496865977115⟩), (true, ⟨false, 31841255933924175⟩), (true, ⟨false, 31823850817417557⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56593752054888427⟩), (false, ⟨false, 42864525511656754⟩), (false, ⟨false, 35999912240040918⟩), (false, ⟨false, 32567605604233000⟩), (false, ⟨false, 31709528945281020⟩), (false, ⟨false, 31602269362912022⟩), (false, ⟨false, 31548639571727523⟩), (false, ⟨false, 31535232123931398⟩), (true, ⟨false, 43528707921417164⟩), (true, ⟨false, 29799481378185491⟩), (true, ⟨false, 22934868106569655⟩), (true, ⟨false, 19502561470761737⟩), (true, ⟨false, 18644484811809757⟩), (true, ⟨false, 18215446482333767⟩), (true, ⟨false, 18000927317595772⟩), (true, ⟨false, 17947297526411273⟩), (true, ⟨false, 17920482630819024⟩)], [(false, ⟨false, 30935248835054819⟩), (false, ⟨false, 30635257190616529⟩), (false, ⟨false, 30485261368397384⟩), (false, ⟨false, 30410263457287812⟩), (false, ⟨false, 30372764501733026⟩), (false, ⟨false, 30354015023955633⟩), (false, ⟨false, 30344640285066936⟩), (false, ⟨false, 30339952915622588⟩), (false, ⟨false, 30337609230900414⟩), (false, ⟨false, 30336437388539327⟩), (false, ⟨false, 30335851467358783⟩), (true, ⟨false, 16995368732886421⟩), (true, ⟨false, 16879729495644845⟩), (true, ⟨false, 16821909877024057⟩), (true, ⟨false, 16793000067713663⟩), (true, ⟨false, 16778545163058466⟩), (true, ⟨false, 16771317710730868⟩), (true, ⟨false, 16767703984567069⟩), (true, ⟨false, 16765897121485169⟩), (true, ⟨false, 16764993689944219⟩), (true, ⟨false, 16764541974173744⟩), (false, ⟨false, 30035713342625357⟩), (false, ⟨false, 29885644280258644⟩), (false, ⟨false, 29810609749075288⟩), (false, ⟨false, 29773092483483610⟩), (false, ⟨false, 29754333850687771⟩), (false, ⟨false, 29744954534289851⟩), (false, ⟨false, 29740264876090891⟩), (false, ⟨false, 29737920046991411⟩), (false, ⟨false, 29736747632441671⟩), (false, ⟨false, 29736161425166801⟩), (false, ⟨false, 29735868321529366⟩), (true, ⟨false, 16590970189368762⟩), (true, ⟨false, 16504184296966271⟩), (true, ⟨false, 16460791350765026⟩), (true, ⟨false, 16439094877664403⟩), (true, ⟨false, 16428246641114092⟩), (true, ⟨false, 16422822522838936⟩), (true, ⟨false, 16420110463701358⟩), (true, ⟨false, 16418754434132569⟩), (true, ⟨false, 16418076419348175⟩), (true, ⟨false, 16417737411955978⟩), (true, ⟨false, 16417567908259879⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p43_160 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_161 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [3], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))))

private theorem ok_bn_p43_161 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_162 : SlimCountTreeJ := .split 3 t_bn_p43_160 t_bn_p43_161

private theorem ok_bn_p43_162 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_162 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_160 ok_bn_p43_161

private def t_bn_p43_163 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 47618969156123243⟩), (false, ⟨false, 38820874633582257⟩), (false, ⟨false, 34421827372311764⟩), (false, ⟨false, 33871946464652952⟩), (false, ⟨false, 33734476237738249⟩), (true, ⟨false, 64032576294896142⟩), (true, ⟨false, 55234481772355156⟩), (true, ⟨false, 50835434511084663⟩), (true, ⟨false, 49735672695767040⟩), (true, ⟨false, 49718488917402702⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44089166937046007⟩), (false, ⟨false, 28751357433712801⟩), (false, ⟨false, 26834131245796150⟩), (false, ⟨false, 26354824698816987⟩), (false, ⟨false, 26294911380444591⟩), (false, ⟨false, 26279933050851492⟩), (true, ⟨false, 61797835776616480⟩), (true, ⟨false, 46460026273283274⟩), (true, ⟨false, 44542800085366623⟩), (true, ⟨false, 43584186991408297⟩), (true, ⟨false, 43344533717918715⟩), (true, ⟨false, 43329555388325616⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 47702286013422861⟩), (false, ⟨false, 38909410807901283⟩), (false, ⟨false, 34512973205140494⟩), (false, ⟨false, 33963418504795395⟩), (false, ⟨false, 33894724167252257⟩), (false, ⟨false, 33860376998480688⟩), (true, ⟨false, 63679443654215311⟩), (true, ⟨false, 54886568448693733⟩), (true, ⟨false, 50490130845932944⟩), (true, ⟨false, 49940576145587845⟩), (true, ⟨false, 49665798795415296⟩), (true, ⟨false, 49528410120329021⟩), (true, ⟨false, 49459715782785884⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44185591382818110⟩), (false, ⟨false, 28855723371617243⟩), (false, ⟨false, 26939489870217134⟩), (false, ⟨false, 26460431494867107⟩), (false, ⟨false, 26445460920637418⟩), (true, ⟨false, 61424176947517174⟩), (true, ⟨false, 46094308936316307⟩), (true, ⟨false, 44178075434916198⟩), (true, ⟨false, 43219958684216144⟩), (true, ⟨false, 43100194090378637⟩), (true, ⟨false, 43070252941919260⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34195624071960543⟩), (false, ⟨false, 25646718053970407⟩), (false, ⟨false, 23509491549472873⟩), (false, ⟨false, 22440878297224106⟩), (false, ⟨false, 21906571671099722⟩), (false, ⟨false, 21639418358037530⟩), (false, ⟨false, 21505841701506434⟩), (false, ⟨false, 21439053373240886⟩), (true, ⟨false, 77455921379058842⟩), (true, ⟨false, 73181468370063774⟩), (true, ⟨false, 71044241865566240⟩), (true, ⟨false, 69975628613317473⟩), (true, ⟨false, 69708475300255281⟩), (true, ⟨false, 69574898643724185⟩), (true, ⟨false, 69541504479591411⟩), (true, ⟨false, 69524807397525024⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 7984101], [0, 0, 0, 7649293], [0, 0, 0, 7314484], [0, 0, 0, 6979676], [0, 0, 0, 6644867]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29601838779368691⟩), (false, ⟨false, 14800919389684345⟩), (false, ⟨false, 14338390658756709⟩), (false, ⟨false, 14222758476024800⟩), (false, ⟨false, 14164942384658845⟩), (true, ⟨false, 76285163934293797⟩), (true, ⟨false, 68884704239451624⟩), (true, ⟨false, 65184474392030537⟩), (true, ⟨false, 64259416930175265⟩)], [(true, ⟨false, 64122103713181123⟩), (true, ⟨false, 64053447104684052⟩), (true, ⟨false, 64036282952559784⟩), (true, ⟨false, 64027700876497650⟩), (true, ⟨false, 64023409838466583⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8021165], [0, 0, 0, 7686356], [0, 0, 0, 7351548], [0, 0, 0, 7016739], [0, 0, 0, 6681931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 36943760260580261⟩), (false, ⟨false, 21604576428124267⟩), (false, ⟨false, 13934984511896270⟩), (false, ⟨false, 10100188553782271⟩), (false, ⟨false, 9620839059018021⟩), (false, ⟨false, 9381164311635896⟩), (false, ⟨false, 9351204968213130⟩), (false, ⟨false, 9336225296501747⟩), (true, ⟨false, 73440281913105488⟩), (true, ⟨false, 58101098080649494⟩), (true, ⟨false, 50431506164421497⟩), (true, ⟨false, 46596710206307498⟩), (true, ⟨false, 46117360711543248⟩), (true, ⟨false, 45877685964161123⟩), (true, ⟨false, 45757848590470060⟩), (true, ⟨false, 45697929903624529⟩), (true, ⟨false, 45682950231913146⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9223108], [0, 0, 0, 9006780], [0, 0, 0, 8790451], [0, 0, 0, 8574122], [0, 0, 0, 8357794]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7162877], [0, 0, 0, 6995768], [0, 0, 0, 6828660], [0, 0, 0, 6661551], [0, 0, 0, 6494442]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p43_163 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_164 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 6459133], [0, 0, 0, 6125292], [0, 0, 0, 5791451], [0, 0, 0, 5457610], [0, 0, 0, 5123769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p43_164 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_165 : SlimCountTreeJ := .split 3 t_bn_p43_163 t_bn_p43_164

private theorem ok_bn_p43_165 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_163 ok_bn_p43_164

private def t_bn_p43_166 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40784798218211938⟩), (false, ⟨false, 27554939405972373⟩), (false, ⟨false, 20940009999852591⟩), (false, ⟨false, 20888330863867280⟩), (true, ⟨false, 59337661758093653⟩), (true, ⟨false, 46107802945854088⟩), (true, ⟨false, 39492873539734306⟩), (true, ⟨false, 39079440451851819⟩), (true, ⟨false, 38872723907910576⟩), (true, ⟨false, 38769365635939954⟩), (true, ⟨false, 38743526067947298⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 25117235293489885⟩), (false, ⟨false, 12558617646744942⟩), (false, ⟨false, 9418963235058706⟩), (false, ⟨false, 8634049632137147⟩), (false, ⟨false, 8241592830676367⟩), (false, ⟨false, 8192535730493769⟩), (false, ⟨false, 8168007180402470⟩), (false, ⟨false, 8155742905356821⟩), (true, ⟨false, 75005224682815706⟩), (true, ⟨false, 62446607036070763⟩), (true, ⟨false, 60876779830227645⟩), (true, ⟨false, 60484323028766865⟩), (true, ⟨false, 60386208828401670⟩), (true, ⟨false, 60337151728219072⟩), (true, ⟨false, 60324887453173422⟩)], [(true, ⟨false, 59672581324182946⟩), (true, ⟨false, 59346428259687708⟩), (true, ⟨false, 59183351727440089⟩), (true, ⟨false, 59101813461316280⟩), (true, ⟨false, 59061044328254375⟩), (true, ⟨false, 59040659761723423⟩), (true, ⟨false, 59030467478457947⟩), (true, ⟨false, 59025371336825209⟩), (true, ⟨false, 59022823266008840⟩), (true, ⟨false, 59004981793593443⟩), (true, ⟨false, 58996061057385744⟩)], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25260416849782257⟩), (false, ⟨false, 12630208424891128⟩), (false, ⟨false, 9472656318668346⟩), (false, ⟨false, 8683268292112650⟩), (false, ⟨false, 8658599916282784⟩), (true, ⟨false, 74577333050204044⟩), (true, ⟨false, 61947124625312915⟩), (true, ⟨false, 61157736598757219⟩), (true, ⟨false, 60763042585479371⟩), (true, ⟨false, 60565695578840447⟩), (true, ⟨false, 60467022075520985⟩), (true, ⟨false, 60417685323861254⟩), (true, ⟨false, 60405351135946321⟩)], [(true, ⟨false, 59712323952476037⟩), (true, ⟨false, 59365810360740895⟩), (true, ⟨false, 59279181962807109⟩), (true, ⟨false, 59235867763840216⟩), (true, ⟨false, 59214210664356770⟩), (true, ⟨false, 59203382114615047⟩), (true, ⟨false, 59197967839744185⟩), (true, ⟨false, 59195260702308754⟩), (true, ⟨false, 59175967060703506⟩), (true, ⟨false, 59166320239900882⟩), (true, ⟨false, 59161496829499570⟩), (true, ⟨false, 59159085124298914⟩)], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 25402771887941902⟩), (false, ⟨false, 12701385943970951⟩), (false, ⟨false, 9526039457978213⟩), (false, ⟨false, 9513635760767303⟩), (true, ⟨false, 74719688088363689⟩), (true, ⟨false, 62018302144392738⟩), (true, ⟨false, 61621383833643645⟩), (true, ⟨false, 61522154255956372⟩), (true, ⟨false, 61472539467112735⟩), (true, ⟨false, 61447732072690917⟩), (true, ⟨false, 61435328375480008⟩)], [(true, ⟨false, 60677927614538869⟩), (true, ⟨false, 60488577424303584⟩), (true, ⟨false, 60393902329185941⟩), (true, ⟨false, 60346564781627120⟩), (true, ⟨false, 60322896007847709⟩), (true, ⟨false, 60311061620958004⟩), (true, ⟨false, 60305144427513151⟩), (true, ⟨false, 60302185830790725⟩), (true, ⟨false, 60280730226043910⟩), (true, ⟨false, 60270002423670503⟩), (true, ⟨false, 60264638522483799⟩), (true, ⟨false, 60261956571890447⟩)], (.ownSingle 9)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p43_166 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_167 : SlimCountTreeJ := .split 1 t_bn_p43_165 t_bn_p43_166

private theorem ok_bn_p43_167 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_14 spec_bn_p43 6
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_165 ok_bn_p43_166

private def t_bn_p43_168 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 47389207502354766⟩), (false, ⟨false, 38701127389279238⟩), (false, ⟨false, 34357087332741474⟩), (false, ⟨false, 33814082325674253⟩), (false, ⟨false, 33542579822140643⟩), (false, ⟨false, 33406828570373838⟩), (false, ⟨false, 33338952944490435⟩), (true, ⟨false, 62935106542224122⟩), (true, ⟨false, 54247026429148594⟩), (true, ⟨false, 49902986372610830⟩), (true, ⟨false, 48816976358476389⟩), (true, ⟨false, 48545473854942778⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43886070134569699⟩), (false, ⟨false, 28763142281954395⟩), (false, ⟨false, 26872776300377482⟩), (false, ⟨false, 25927593309589025⟩), (true, ⟨false, 60660146096624176⟩), (true, ⟨false, 45537218244008872⟩), (true, ⟨false, 43646852262431959⟩), (true, ⟨false, 42701669271643502⟩), (true, ⟨false, 42229077776249274⟩), (true, ⟨false, 42170003839324995⟩), (true, ⟨false, 42140466870862856⟩), (true, ⟨false, 42125698386631786⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 45411287263070181⟩), (false, ⟨false, 37244700482299554⟩), (false, ⟨false, 33161407091914241⟩), (false, ⟨false, 31119760396721584⟩), (false, ⟨false, 30609348722923420⟩), (false, ⟨false, 30354142886024338⟩), (false, ⟨false, 30226539967574797⟩), (false, ⟨false, 30210589602768604⟩), (true, ⟨false, 60530871791019440⟩), (true, ⟨false, 52364285010248813⟩), (true, ⟨false, 48280991619863500⟩), (true, ⟨false, 46239344924670843⟩), (true, ⟨false, 45218521577074515⟩), (true, ⟨false, 44963315740175433⟩), (true, ⟨false, 44931415010563047⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 43186789396810191⟩), (false, ⟨false, 28471730607055125⟩), (false, ⟨false, 24792965909616358⟩), (false, ⟨false, 24735485211218877⟩), (true, ⟨false, 59501664927548985⟩), (true, ⟨false, 44786606137793919⟩), (true, ⟨false, 41107841440355152⟩), (true, ⟨false, 40647995853175306⟩), (true, ⟨false, 40533034456380344⟩), (true, ⟨false, 40504294107181603⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p43_168 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_168 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_169 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 36302514000841476⟩), (false, ⟨false, 21310478762933900⟩), (false, ⟨false, 13814461143980112⟩), (false, ⟨false, 10066452334503218⟩), (false, ⟨false, 9129450132133994⟩), (false, ⟨false, 8660949030949382⟩), (false, ⟨false, 8543823755653229⟩), (false, ⟨false, 8485261118005152⟩), (false, ⟨false, 8455979799181114⟩), (false, ⟨false, 8441339139769095⟩), (true, ⟨false, 72258249610698167⟩), (true, ⟨false, 57266214372790591⟩), (true, ⟨false, 49770196753836803⟩), (true, ⟨false, 46022187944359909⟩), (true, ⟨false, 45085185741990685⟩), (true, ⟨false, 44616684640806073⟩), (true, ⟨false, 44382434090213767⟩), (true, ⟨false, 44265308814917614⟩), (true, ⟨false, 44236027496093576⟩)], [(false, ⟨false, 8308658163847671⟩), (false, ⟨false, 8275487919867315⟩), (false, ⟨false, 8258902797877137⟩), (false, ⟨false, 8250610236882048⟩), (false, ⟨false, 8246463956384503⟩), (false, ⟨false, 8244390816135731⟩), (false, ⟨false, 8243354246011345⟩), (false, ⟨false, 8242835960949152⟩), (false, ⟨false, 8227801645043504⟩), (false, ⟨false, 8224043066067092⟩), (false, ⟨false, 8223103421322989⟩), (false, ⟨false, 8222633598950937⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9232403], [0, 0, 0, 9016522], [0, 0, 0, 8800641], [0, 0, 0, 8584759], [0, 0, 0, 8368878]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7169999], [0, 0, 0, 7003236], [0, 0, 0, 6836473], [0, 0, 0, 6669710], [0, 0, 0, 6502947]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35258921061089027⟩), (false, ⟨false, 20815695565541431⟩), (false, ⟨false, 13594082817767633⟩), (false, ⟨false, 9983276443880734⟩), (false, ⟨false, 8177873256937284⟩), (false, ⟨false, 7275171663465559⟩), (false, ⟨false, 6823820866729697⟩), (false, ⟨false, 6710983167545731⟩), (false, ⟨false, 6654564317953748⟩), (false, ⟨false, 6640459605555752⟩), (true, ⟨false, 70683237993000594⟩), (true, ⟨false, 56240012497452998⟩), (true, ⟨false, 49018399749679200⟩), (true, ⟨false, 45407593375792301⟩), (true, ⟨false, 43602190188848851⟩), (true, ⟨false, 42699488595377126⟩), (true, ⟨false, 42248137798641264⟩), (true, ⟨false, 42022462400273333⟩)], [(false, ⟨false, 6506464837774793⟩), (false, ⟨false, 6439467453884314⟩), (false, ⟨false, 6405968761939074⟩), (false, ⟨false, 6389219415966454⟩), (false, ⟨false, 6380844742980144⟩), (false, ⟨false, 6376657406486989⟩), (false, ⟨false, 6374563738240412⟩), (false, ⟨false, 6373516904117123⟩), (false, ⟨false, 6372993487055479⟩), (false, ⟨false, 6372731778524657⟩), (false, ⟨false, 6372600924259246⟩), (false, ⟨false, 6372535497126540⟩), (true, ⟨false, 41909624701089367⟩), (true, ⟨false, 41853205851497384⟩), (true, ⟨false, 41824996426701393⟩), (true, ⟨false, 41810891714303397⟩), (true, ⟨false, 41803839358104399⟩), (true, ⟨false, 41800313180004900⟩), (true, ⟨false, 41798550090955151⟩), (true, ⟨false, 41797668546430276⟩), (true, ⟨false, 41797227774167839⟩), (true, ⟨false, 41797007388036620⟩), (true, ⟨false, 41796897194971011⟩), (true, ⟨false, 41796842098438206⟩), (false, ⟨false, 6372502783560187⟩), (false, ⟨false, 6372486426777011⟩), (false, ⟨false, 6372478248385423⟩), (false, ⟨false, 6372474159189629⟩), (false, ⟨false, 6372472114591732⟩), (false, ⟨false, 6372471092292783⟩), (false, ⟨false, 6372470581143309⟩), (false, ⟨false, 6372470325568572⟩), (false, ⟨false, 6372470197781203⟩), (false, ⟨false, 6372470133887519⟩), (false, ⟨false, 6372470101940677⟩), (false, ⟨false, 6372470085967256⟩), (true, ⟨false, 41796814550171804⟩), (true, ⟨false, 41796800776038603⟩), (true, ⟨false, 41796793888972002⟩), (true, ⟨false, 41796790445438702⟩), (true, ⟨false, 41796788723672052⟩), (true, ⟨false, 41796787862788727⟩), (true, ⟨false, 41796787432347064⟩), (true, ⟨false, 41796787217126233⟩), (true, ⟨false, 41796787109515817⟩), (true, ⟨false, 41796787055710609⟩), (true, ⟨false, 41796787028808005⟩), (true, ⟨false, 41796787015356703⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28589620442599992⟩), (false, ⟨false, 14294810221299996⟩), (false, ⟨false, 7147405110649998⟩), (false, ⟨false, 3573702555324999⟩), (false, ⟨false, 3126989735909374⟩), (false, ⟨false, 2903633326201561⟩), (false, ⟨false, 2889673550594822⟩), (true, ⟨false, 77352538611489630⟩), (true, ⟨false, 63057728390189634⟩), (true, ⟨false, 55910323279539636⟩), (true, ⟨false, 54123472001877136⟩), (true, ⟨false, 53230046363045886⟩), (true, ⟨false, 52783333543630261⟩), (true, ⟨false, 52671655338776355⟩), (true, ⟨false, 52615816236349402⟩), (true, ⟨false, 52587896685135925⟩), (true, ⟨false, 52573936909529187⟩)], [(true, ⟨false, 52097559566949243⟩), (true, ⟨false, 51978465231304257⟩), (true, ⟨false, 51918918063481764⟩), (true, ⟨false, 51889144479570517⟩), (true, ⟨false, 51881701083592705⟩), (true, ⟨false, 51877979385603799⟩), (true, ⟨false, 51876118536609346⟩), (true, ⟨false, 51875188112112120⟩), (true, ⟨false, 51872148785995691⟩), (true, ⟨false, 51871388954466584⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 33336407959890774⟩), (false, ⟨false, 25002305969918080⟩), (false, ⟨false, 22918780472424906⟩), (false, ⟨false, 21877017723678319⟩), (false, ⟨false, 21356136349305026⟩), (false, ⟨false, 21095695662118379⟩), (false, ⟨false, 20965475318525056⟩), (false, ⟨false, 20949197775575890⟩), (true, ⟨false, 75133194961796176⟩), (true, ⟨false, 70966143966809829⟩), (true, ⟨false, 68882618469316655⟩), (true, ⟨false, 67840855720570068⟩), (true, ⟨false, 67710635376976744⟩), (true, ⟨false, 67645525205180082⟩), (true, ⟨false, 67612970119281751⟩), (true, ⟨false, 67596692576332586⟩)], [(true, ⟨false, 67590393771260704⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9487767], [0, 0, 0, 9272397], [0, 0, 0, 9057028], [0, 0, 0, 8841658], [0, 0, 0, 8626288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28790566651150447⟩), (false, ⟨false, 14395283325575223⟩), (false, ⟨false, 13945430721650997⟩), (false, ⟨false, 13832967570669940⟩), (false, ⟨false, 13804851782924676⟩), (true, ⟨false, 73897887673208730⟩), (true, ⟨false, 66700246010421118⟩), (true, ⟨false, 63101425179027312⟩), (true, ⟨false, 62651572575103086⟩), (true, ⟨false, 62426646273140973⟩), (true, ⟨false, 62370414697650444⟩), (true, ⟨false, 62342298909905180⟩), (true, ⟨false, 62328241016032548⟩)], [(true, ⟨false, 62193702578579624⟩), (true, ⟨false, 62160067969216393⟩), (true, ⟨false, 62143250664534777⟩), (true, ⟨false, 62134842012193969⟩), (true, ⟨false, 62130637686023565⟩), (true, ⟨false, 62126481602853651⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9535199], [0, 0, 0, 9319829], [0, 0, 0, 9104459], [0, 0, 0, 8889090], [0, 0, 0, 8673720]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_bn_p43_169 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_170 : SlimCountTreeJ := .split 2 t_bn_p43_168 t_bn_p43_169

private theorem ok_bn_p43_170 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_168 ok_bn_p43_169

private def t_bn_p43_171 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48235042310009463⟩), (false, ⟨false, 39320504374304410⟩), (false, ⟨false, 37091869890378147⟩), (false, ⟨false, 36534711269396581⟩), (false, ⟨false, 36465066441773885⟩), (false, ⟨false, 36430244027962537⟩), (false, ⟨false, 36412832821056863⟩), (true, ⟨false, 63416503141009922⟩), (true, ⟨false, 54501965205304869⟩), (true, ⟨false, 52273330721378606⟩), (true, ⟨false, 51716172100397040⟩), (true, ⟨false, 51437592789906257⟩), (true, ⟨false, 51367947962283561⟩), (true, ⟨false, 51350536755377887⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34769725531467990⟩), (false, ⟨false, 26077294148600992⟩), (false, ⟨false, 23904186302884242⟩), (false, ⟨false, 23768367062526945⟩), (false, ⟨false, 23734412252437620⟩), (false, ⟨false, 23717434847392958⟩), (true, ⟨false, 76881819919551395⟩), (true, ⟨false, 72535604228117896⟩), (true, ⟨false, 71449050305259521⟩), (true, ⟨false, 71177411824544927⟩), (true, ⟨false, 71041592584187630⟩), (true, ⟨false, 70973682964008981⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 8619477], [0, 0, 0, 8187714], [0, 0, 0, 7755952], [0, 0, 0, 7324189], [0, 0, 0, 6892427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34843110665211306⟩), (false, ⟨false, 26132332998908479⟩), (false, ⟨false, 25043485790620625⟩), (false, ⟨false, 24499062186476698⟩), (false, ⟨false, 24226850384404735⟩), (false, ⟨false, 24090744483368753⟩), (false, ⟨false, 24022691532850762⟩), (true, ⟨false, 76480637762495874⟩), (true, ⟨false, 72125248929344460⟩), (true, ⟨false, 71036401721056606⟩), (true, ⟨false, 70900295820020624⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6659727], [0, 0, 0, 6326991], [0, 0, 0, 5994256], [0, 0, 0, 5661520], [0, 0, 0, 5328784]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p43_171 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_172 : SlimCountTreeJ := .split 3 t_bn_p43_170 t_bn_p43_171

private theorem ok_bn_p43_172 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_172 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_170 ok_bn_p43_171

private def t_bn_p43_173 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41274799895305246⟩), (false, ⟨false, 27921224689758893⟩), (false, ⟨false, 24582830888372305⟩), (false, ⟨false, 22913633987679011⟩), (false, ⟨false, 22079035537332364⟩), (false, ⟨false, 21661736312159040⟩), (true, ⟨false, 58847660081000344⟩), (true, ⟨false, 45494084875453991⟩), (true, ⟨false, 38817297272680815⟩), (true, ⟨false, 38608647660094153⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 25005085996423885⟩), (false, ⟨false, 12502542998211942⟩), (false, ⟨false, 9376907248658956⟩), (false, ⟨false, 8595498311270709⟩), (false, ⟨false, 8571079281977326⟩), (true, ⟨false, 73763041974748775⟩), (true, ⟨false, 61260498976536832⟩), (true, ⟨false, 60479090039148585⟩), (true, ⟨false, 60088385570454462⟩), (true, ⟨false, 59893033336107400⟩), (true, ⟨false, 59795357218933869⟩), (true, ⟨false, 59770938189640486⟩), (true, ⟨false, 59758728674993795⟩)], [(true, ⟨false, 59071180381451988⟩), (true, ⟨false, 58727406234681084⟩), (true, ⟨false, 58641462697988358⟩), (true, ⟨false, 58598490929641995⟩), (true, ⟨false, 58577005045468813⟩), (true, ⟨false, 58566262103382222⟩), (true, ⟨false, 58560890632338927⟩), (true, ⟨false, 58558204896817279⟩), (true, ⟨false, 58539063785648348⟩), (true, ⟨false, 58529493230063883⟩)], (.ownSingle 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24348296801972794⟩), (false, ⟨false, 12174148400986397⟩), (false, ⟨false, 9130611300739797⟩), (false, ⟨false, 8369727025678147⟩), (false, ⟨false, 7989284888147322⟩), (false, ⟨false, 7894174353764615⟩), (false, ⟨false, 7882285536966776⟩), (true, ⟨false, 72559061306834254⟩), (true, ⟨false, 60384912905847857⟩), (true, ⟨false, 58863144355724557⟩), (true, ⟨false, 58482702218193732⟩), (true, ⟨false, 58387591683811025⟩), (true, ⟨false, 58375702867013186⟩)], [(true, ⟨false, 57740394219378703⟩), (true, ⟨false, 57422739895561461⟩), (true, ⟨false, 57263912733652840⟩), (true, ⟨false, 57184499152698530⟩), (true, ⟨false, 57144792362221375⟩), (true, ⟨false, 57124938966982797⟩), (true, ⟨false, 57115012269363508⟩), (true, ⟨false, 57110048920553864⟩), (true, ⟨false, 57107567246149042⟩), (true, ⟨false, 57105395175167282⟩)], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 25955847735722065⟩), (false, ⟨false, 12977923867861032⟩), (false, ⟨false, 11355683384378403⟩), (false, ⟨false, 10950123263507745⟩), (false, ⟨false, 10848733233290080⟩), (false, ⟨false, 10823385725735664⟩), (true, ⟨false, 74166612240583525⟩), (true, ⟨false, 67677650306653008⟩), (true, ⟨false, 64433169339687750⟩), (true, ⟨false, 62810928856205121⟩), (true, ⟨false, 61999808614463806⟩)], [(true, ⟨false, 61568900986038732⟩), (true, ⟨false, 61353447171826195⟩), (true, ⟨false, 61245720264719927⟩), (true, ⟨false, 61191856811166793⟩), (true, ⟨false, 61164925084390226⟩), (true, ⟨false, 61151459221001942⟩), (true, ⟨false, 61144726289307800⟩), (true, ⟨false, 61141359823460729⟩), (true, ⟨false, 61040339547534172⟩), (true, ⟨false, 61015084478552532⟩), (true, ⟨false, 61008770711307122⟩), (true, ⟨false, 61005613827684417⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 6724883], [0, 0, 0, 6392310], [0, 0, 0, 6059737], [0, 0, 0, 5727163], [0, 0, 0, 5394590]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p43_173 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_173 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_174 : SlimCountTreeJ := .split 1 t_bn_p43_172 t_bn_p43_173

private theorem ok_bn_p43_174 :
    checkJointSubtreeFast sqN_bn_p43 pc_bn_p43_15 spec_bn_p43 6
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2478642, 16000000⟩, lamU := ⟨2891749, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨2891749, 16000000⟩, lamU := ⟨3304856, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_172 ok_bn_p43_173

private def t_bn_p43_175 : SlimCountTreeJ := .split 0 t_bn_p43_167 t_bn_p43_174

private theorem ok_bn_p43_175 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_175 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p43_14_eq pc_bn_p43_15_eq ok_bn_p43_167 ok_bn_p43_174

private def t_bn_p43_176 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40784421411224759⟩), (false, ⟨false, 27554751002478784⟩), (false, ⟨false, 20939915798105796⟩), (false, ⟨false, 20888237398071632⟩), (true, ⟨false, 59337284951106474⟩), (true, ⟨false, 46107614542360499⟩), (true, ⟨false, 39492779337987511⟩), (true, ⟨false, 39079352137714199⟩), (true, ⟨false, 38872638537577543⟩), (true, ⟨false, 38769281737509215⟩), (true, ⟨false, 38743442537492133⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41274799895305246⟩), (false, ⟨false, 27921224689758893⟩), (false, ⟨false, 24582830888372305⟩), (false, ⟨false, 22913633987679011⟩), (false, ⟨false, 22079035537332364⟩), (false, ⟨false, 21661736312159040⟩), (true, ⟨false, 58847660081000344⟩), (true, ⟨false, 45494084875453991⟩), (true, ⟨false, 38817297272680815⟩), (true, ⟨false, 38608647660094153⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6749788], [0, 0, 0, 5888730], [0, 0, 0, 5027672], [0, 0, 0, 4166614], [0, 0, 0, 3305556]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p43_176 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_177 : SlimCountTreeJ := .split 3 t_bn_p43_175 t_bn_p43_176

private theorem ok_bn_p43_177 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_177 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_175 ok_bn_p43_176

private def t_bn_p43_178 : SlimCountTreeJ := .split 2 t_bn_p43_162 t_bn_p43_177

private theorem ok_bn_p43_178 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_178 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_162 ok_bn_p43_177

private def t_bn_p43_179 : SlimCountTreeJ := .split 1 t_bn_p43_159 t_bn_p43_178

private theorem ok_bn_p43_179 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 8000000⟩, lamU := ⟨1239321, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 8000000⟩, lamU := ⟨1652428, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_159 ok_bn_p43_178

private def t_bn_p43_180 : SlimCountTreeJ := .split 3 t_bn_p43_144 t_bn_p43_179

private theorem ok_bn_p43_180 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_180 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_144 ok_bn_p43_179

private def t_bn_p43_181 : SlimCountTreeJ := .split 1 t_bn_p43_115 t_bn_p43_180

private theorem ok_bn_p43_181 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_181 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_115 ok_bn_p43_180

private def t_bn_p43_182 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))

private theorem ok_bn_p43_182 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_183 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 85438328458336199⟩), (false, ⟨false, 85121239669583550⟩), (false, ⟨false, 85041967472395387⟩), (false, ⟨false, 85002331373801306⟩), (true, ⟨false, 60881047440508522⟩), (true, ⟨false, 50734206200423768⟩), (true, ⟨false, 50575661806047443⟩), (true, ⟨false, 50496389608859281⟩), (true, ⟨false, 50476571559562240⟩)], [], (.coupledZero 18)⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 45905890080822266⟩), (false, ⟨false, 43993144660788004⟩), (false, ⟨false, 43754051483283721⟩), (false, ⟨false, 43634504894531579⟩), (false, ⟨false, 43604618247343543⟩), (true, ⟨false, 81737966732628902⟩), (true, ⟨false, 77912475892560380⟩), (true, ⟨false, 77434289537551814⟩), (true, ⟨false, 77195196360047531⟩), (true, ⟨false, 77135423065671460⟩)], [], .fast⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 2, true⟩)))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p43_183 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_184 : SlimCountTreeJ := .split 1 t_bn_p43_182 t_bn_p43_183

private theorem ok_bn_p43_184 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨413107, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 4000000⟩, lamU := ⟨826214, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_182 ok_bn_p43_183

private def t_bn_p43_185 : SlimCountTreeJ := .split 3 t_bn_p43_181 t_bn_p43_184

private theorem ok_bn_p43_185 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_181 ok_bn_p43_184

private def t_bn_p43_186 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_186 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_187 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_187 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_188 : SlimCountTreeJ := .split 3 t_bn_p43_186 t_bn_p43_187

private theorem ok_bn_p43_188 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_188 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_186 ok_bn_p43_187

private def t_bn_p43_189 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_189 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_189 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_190 : SlimCountTreeJ := .split 1 t_bn_p43_188 t_bn_p43_189

private theorem ok_bn_p43_190 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_190 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_188 ok_bn_p43_189

private def t_bn_p43_191 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_bn_p43_191 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_192 : SlimCountTreeJ := .split 2 t_bn_p43_190 t_bn_p43_191

private theorem ok_bn_p43_192 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_192 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_190 ok_bn_p43_191

private def t_bn_p43_193 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_193 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_193 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_194 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p43_194 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_195 : SlimCountTreeJ := .split 3 t_bn_p43_193 t_bn_p43_194

private theorem ok_bn_p43_195 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_195 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_193 ok_bn_p43_194

private def t_bn_p43_196 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_196 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_197 : SlimCountTreeJ := .split 1 t_bn_p43_195 t_bn_p43_196

private theorem ok_bn_p43_197 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1652428, 8000000⟩, lamU := ⟨2065535, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨2065535, 8000000⟩, lamU := ⟨2478642, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_195 ok_bn_p43_196

private def t_bn_p43_198 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward)

private theorem ok_bn_p43_198 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_199 : SlimCountTreeJ := .split 2 t_bn_p43_197 t_bn_p43_198

private theorem ok_bn_p43_199 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_199 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_197 ok_bn_p43_198

private def t_bn_p43_200 : SlimCountTreeJ := .split 3 t_bn_p43_192 t_bn_p43_199

private theorem ok_bn_p43_200 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_200 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_192 ok_bn_p43_199

private def t_bn_p43_201 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_201 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_202 : SlimCountTreeJ := .split 1 t_bn_p43_200 t_bn_p43_201

private theorem ok_bn_p43_202 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_202 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_200 ok_bn_p43_201

private def t_bn_p43_203 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66064401548512231⟩), (false, ⟨false, 64850557065546858⟩), (false, ⟨false, 64774691785361522⟩), (false, ⟨false, 64755725465315188⟩), (true, ⟨false, 29132267591168935⟩), (true, ⟨false, 24276889659307446⟩), (true, ⟨false, 21849200693376701⟩), (true, ⟨false, 20635356210411329⟩), (true, ⟨false, 20331895089669986⟩), (true, ⟨false, 20256029809484650⟩)], [(false, ⟨false, 64320981848003127⟩), (false, ⟨false, 64103610039347096⟩), (false, ⟨false, 63994924135019081⟩), (false, ⟨false, 63940581182855073⟩), (false, ⟨false, 63913409706773069⟩), (false, ⟨false, 63899823968732067⟩), (false, ⟨false, 63893031099711566⟩), (false, ⟨false, 63840373097480377⟩), (false, ⟨false, 63814044096364783⟩), (false, ⟨false, 63800879595806986⟩), (false, ⟨false, 63794297345528087⟩)], (.coupledZero 15)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward .leafJointInward) (.split 0 .leafJointInward .leafJointInward)) .leafJointInward))

private theorem ok_bn_p43_203 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_203 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_204 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p43_204 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_204 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_205 : SlimCountTreeJ := .split 3 t_bn_p43_203 t_bn_p43_204

private theorem ok_bn_p43_205 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_205 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_203 ok_bn_p43_204

private def t_bn_p43_206 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p43_206 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_206 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_207 : SlimCountTreeJ := .split 1 t_bn_p43_205 t_bn_p43_206

private theorem ok_bn_p43_207 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨826214, 4000000⟩, lamU := ⟨1239321, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨1239321, 4000000⟩, lamU := ⟨1652428, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_205 ok_bn_p43_206

private def t_bn_p43_208 : SlimCountTreeJ := .split 3 t_bn_p43_202 t_bn_p43_207

private theorem ok_bn_p43_208 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ } t_bn_p43_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_202 ok_bn_p43_207

private def t_bn_p43_209 : SlimCountTreeJ := .split 1 t_bn_p43_185 t_bn_p43_208

private theorem ok_bn_p43_209 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 6
      spec_bn_p43.rootBoxShift t_bn_p43_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨413107, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨413107, 2000000⟩, lamU := ⟨826214, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79999, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p43_185 ok_bn_p43_208

private def t_bn_p43_210 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.leafRhoFloor ⟨75476271, 1000000000⟩ ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 1, true⟩) (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))

private theorem ok_bn_p43_210 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 7
      spec_bn_p43.rootBoxShift t_bn_p43_210 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_211 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_211 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 8
      spec_bn_p43.rootBoxShift t_bn_p43_211 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_212 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_212 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 9
      spec_bn_p43.rootBoxShift t_bn_p43_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_213 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_213 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 10
      spec_bn_p43.rootBoxShift t_bn_p43_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_214 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_214 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 11
      spec_bn_p43.rootBoxShift t_bn_p43_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_215 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_215 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 12
      spec_bn_p43.rootBoxShift t_bn_p43_215 = true := by
  prawitz_kernel_rfl

private def t_bn_p43_216 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p43_216 :
    checkJointSubtreeFast sqN_bn_p43 rc0_bn_p43 spec_bn_p43 13
      spec_bn_p43.rootBoxShift t_bn_p43_216 = true := by
  prawitz_kernel_rfl

private def roots_bn_p43 : List SlimCountTreeJ :=
  [t_bn_p43_1, t_bn_p43_2, t_bn_p43_3, t_bn_p43_4, t_bn_p43_5, t_bn_p43_112, t_bn_p43_209, t_bn_p43_210, t_bn_p43_211, t_bn_p43_212, t_bn_p43_213, t_bn_p43_214, t_bn_p43_215, t_bn_p43_216]

private theorem roots_bn_p43_ok :
    checkJointCountForestFast spec_bn_p43 roots_bn_p43 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p43_eq rc0_bn_p43_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p43_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p43_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p43_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p43_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p43_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p43_112
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p43_209
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p43_210
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p43_211
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p43_212
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p43_213
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p43_214
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p43_215
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p43_216
    (by decide)))))))))))))))

theorem bn_p43_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p43 P H) :
    Real.sqrt (spec_bn_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p43.n H - gaussianCDF (H / Real.sqrt (spec_bn_p43.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p43_ok

end BerryEsseen.Data.Finite12To14.N13

end
