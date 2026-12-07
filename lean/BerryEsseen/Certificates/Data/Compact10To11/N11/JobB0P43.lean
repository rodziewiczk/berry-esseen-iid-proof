module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p43 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    lamMax := ⟨92023, 250000⟩, d0 := ⟨168011, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨6996, 15625⟩, outer1 := ⟨32767, 62500⟩,
    hMinus := ⟨318281, 200000⟩, hPlus := ⟨318281, 200000⟩,
    dCap := ⟨1183333, 1000000⟩,
    bCharge := ⟨2737, 1000000⟩, gCharge := ⟨7026899, 1000000⟩, hCharge := ⟨160367, 50000⟩,
    gapA := ⟨12719, 25000⟩, gapB := ⟨11849, 15625⟩,
    quads := [
    { a := ⟨false, 732737, 1000000⟩, fPlus := ⟨false, 113061, 250000⟩, fMinus := ⟨false, 303411, 500000⟩, qBudget := ⟨2253, 6250⟩ },
    { a := ⟨false, 799681, 1000000⟩, fPlus := ⟨false, 113061, 250000⟩, fMinus := ⟨false, 303411, 500000⟩, qBudget := ⟨228157, 500000⟩ },
    { a := ⟨false, 146599, 200000⟩, fPlus := ⟨false, 45223, 100000⟩, fMinus := ⟨false, 607001, 1000000⟩, qBudget := ⟨14429, 40000⟩ },
    { a := ⟨false, 799979, 1000000⟩, fPlus := ⟨false, 45223, 100000⟩, fMinus := ⟨false, 607001, 1000000⟩, qBudget := ⟨228289, 500000⟩ },
    { a := ⟨false, 641041, 1000000⟩, fPlus := ⟨false, 225851, 500000⟩, fMinus := ⟨false, 613751, 1000000⟩, qBudget := ⟨36997, 100000⟩ },
    { a := ⟨false, 701573, 1000000⟩, fPlus := ⟨false, 225851, 500000⟩, fMinus := ⟨false, 613751, 1000000⟩, qBudget := ⟨29159, 62500⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 35191, 1000000⟩, ⟨false, 205121, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p43 : FiniteCountSpec :=
  { spec_b0_p43 with rhoLo := ⟨1021783518, 1000000000⟩, thetaHiOpt := (some ⟨57317665, 1000000000⟩) }

private theorem tight_b0_p43_ok :
    checkScalarTightSpec spec_b0_p43 ⟨1021783518, 1000000000⟩ ⟨1021783518, 1000000000⟩
      (some ⟨57317665, 1000000000⟩) [⟨15755317, 1000000000⟩, ⟨14942872, 1000000000⟩, ⟨14904559, 1000000000⟩, ⟨14902750, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p43 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p43_eq :
    sqN_b0_p43 = sqrtCheckedF (DInterval.ofNat specTight_b0_p43.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p43 : ProbSlabCache :=
  { n := 11, pL := ⟨43, 100⟩, pU := ⟨44, 100⟩,
    massTbl := [(⟨false, 1958249556727561⟩, ⟨false, 2379157275360319⟩), (⟨false, 16924871168859632⟩, ⟨false, 19742831425358437⟩), (⟨false, 66490565306234300⟩, ⟨false, 74468574674597620⟩), (⟨false, 156727761078980850⟩, ⟨false, 168534142684615620⟩), (⟨false, 246286481695541100⟩, ⟨false, 254279583699595740⟩), (⟨false, 268554928749396828⟩, ⟨false, 270915129865095870⟩), (⟨false, 202594069056562722⟩, ⟨false, 212861887751146788⟩), (⟨false, 109167230193385980⟩, ⟨false, 119463304350133590⟩), (⟨false, 41177113143119250⟩, ⟨false, 46932012423266685⟩), (⟨false, 10354478743591345⟩, ⟨false, 12291717539427040⟩), (⟨false, 1562254687629570⟩, ⟨false, 1931555613338527⟩), (⟨false, 107140273633288⟩, ⟨false, 137968258095610⟩)],
    cumHiTbl := [⟨false, 2379157275360319⟩, ⟨false, 22121988700718756⟩, ⟨false, 96590563375316376⟩, ⟨false, 265124706059931996⟩, ⟨false, 519404289759527736⟩, ⟨false, 787959218508925488⟩, ⟨false, 990553287565488672⟩, ⟨false, 1099720517758874982⟩, ⟨false, 1140897630901994397⟩, ⟨false, 1151252109645585852⟩, ⟨false, 1152814364333215444⟩, ⟨false, 1152921504606848733⟩],
    cdfMidTbl := [⟨⟨false, 2159397856067708⟩, ⟨false, 2159397856067710⟩⟩, ⟨⟨false, 20447395628251749⟩, ⟨false, 20447395628251762⟩⟩, ⟨⟨false, 90848095016747819⟩, ⟨false, 90848095016747887⟩⟩, ⟨⟨false, 253455020153008589⟩, ⟨false, 253455020153008822⟩⟩, ⟨⟨false, 503840904876100289⟩, ⟨false, 503840904876101182⟩⟩, ⟨⟨false, 773725867347539219⟩, ⟨false, 773725867347540574⟩⟩, ⟨⟨false, 981513404825549555⟩, ⟨false, 981513404825551372⟩⟩, ⟨⟨false, 1095783415954417325⟩, ⟨false, 1095783415954419472⟩⟩, ⟨⟨false, 1139772314043848675⟩, ⟨false, 1139772314043850987⟩⟩, ⟨⟨false, 1151061500279189480⟩, ⟨false, 1151061500279191847⟩⟩, ⟨⟨false, 1152799835150826019⟩, ⟨false, 1152799835150828408⟩⟩, ⟨⟨false, 1152921504606845632⟩, ⟨false, 1152921504606848023⟩⟩] }

private theorem rc0_b0_p43_eq :
    rc0_b0_p43 = buildProbSlabCache specTight_b0_p43.n
      specTight_b0_p43.rootBoxShift.pL specTight_b0_p43.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_1 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 0
      specTight_b0_p43.rootBoxShift t_b0_p43_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_2 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 1
      specTight_b0_p43.rootBoxShift t_b0_p43_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_3 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 2
      specTight_b0_p43.rootBoxShift t_b0_p43_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_4 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 3
      specTight_b0_p43.rootBoxShift t_b0_p43_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_5 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 124011841308642633⟩), (true, ⟨false, 124011841308642633⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 13723390], [0, 0, 0, 12334470], [0, 0, 0, 10945549], [0, 0, 0, 9556629], [0, 0, 0, 9036486]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 125150444112556172⟩), (true, ⟨false, 125150444112556172⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 119632298217777511⟩), (true, ⟨false, 119632298217777511⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120761716224859700⟩), (true, ⟨false, 120761716224859700⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 115876853504470600⟩), (true, ⟨false, 115876853504470600⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117004699386137746⟩), (true, ⟨false, 117004699386137746⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 126294169450998122⟩), (true, ⟨false, 126294169450998122⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127443049490693632⟩), (true, ⟨false, 127443049490693632⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 123035787484460573⟩), (true, ⟨false, 123035787484460573⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 114901895770009147⟩), (true, ⟨false, 114901895770009147⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116020736717477645⟩), (true, ⟨false, 116020736717477645⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 118605021467846810⟩), (true, ⟨false, 118605021467846810⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p43_6 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_7 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104698934087418342⟩), (true, ⟨false, 89293797555518025⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90763290546115443⟩), (true, ⟨false, 106209033697606172⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 115065871827774462⟩), (true, ⟨false, 99219851882538705⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100735865575977495⟩), (true, ⟨false, 116562402165452338⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 125330374488807422⟩), (true, ⟨false, 125330374488807422⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99794010389184993⟩), (true, ⟨false, 77761518076604942⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110176187478162929⟩), (true, ⟨false, 87488559544660082⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 90026807664295167⟩), (true, ⟨false, 112649363423155185⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9499280], [0, 0, 0, 8173974], [0, 0, 0, 6848669], [0, 0, 0, 5523364], [0, 0, 0, 4933961]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 120880980564636143⟩), (true, ⟨false, 120880980564636143⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 100797440899593492⟩), (true, ⟨false, 78501845435500149⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 81994745771860457⟩), (true, ⟨false, 103766621122647513⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p43_7 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_8 : SlimCountTree1011 := .split 1 t_b0_p43_6 t_b0_p43_7

private theorem ok_b0_p43_8 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_6 ok_b0_p43_7

private def t_b0_p43_9 : SlimCountTree1011 := .split 3 t_b0_p43_5 t_b0_p43_8

private theorem ok_b0_p43_9 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_5 ok_b0_p43_8

private def t_b0_p43_10 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94198175938706255⟩), (true, ⟨false, 66230272254758277⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104612360797185271⟩), (true, ⟨false, 75766298378875565⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7233941], [0, 0, 0, 6571289], [0, 0, 0, 5908636], [0, 0, 0, 5245984], [0, 0, 0, 4804833]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 88282261435238911⟩), (true, ⟨false, 55106480748220651⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10120445], [0, 0, 0, 9457793], [0, 0, 0, 8795140], [0, 0, 0, 8132488], [0, 0, 0, 7469835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98763246661979116⟩), (true, ⟨false, 64465090932107734⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7383772], [0, 0, 0, 6721119], [0, 0, 0, 6058467], [0, 0, 0, 5395814], [0, 0, 0, 4926131]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69487785010937138⟩), (true, ⟨false, 97717465206491114⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9682686], [0, 0, 0, 9020034], [0, 0, 0, 8357381], [0, 0, 0, 7694728], [0, 0, 0, 7032076]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79113282548068616⟩), (true, ⟨false, 108080316142559873⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2194840], [0, 0, 0, 1985173], [0, 0, 0, 1775505], [0, 0, 0, 1565838], [0, 0, 0, 1619234]⟩) (.active ⟨[0, 0, 0, 964161], [0, 0, 0, 1173828], [0, 0, 0, 1383496], [0, 0, 0, 1593163], [0, 0, 0, 1539767]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68606689760955603⟩), (true, ⟨false, 103341596466576696⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9676869], [0, 0, 0, 8351564], [0, 0, 0, 7026258], [0, 0, 0, 5700953], [0, 0, 0, 5295998]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95124226539605086⟩), (true, ⟨false, 66826952618124605⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1320064], [0, 0, 0, 3074140], [0, 0, 0, 4828215]⟩) (.active ⟨[0, 0, 0, 5335564], [0, 0, 0, 3581488], [0, 0, 0, 1827413], [0, 0, 0, 73337], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 89131878368420085⟩), (true, ⟨false, 55569119024252048⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 7324279], [0, 0, 0, 6679925], [0, 0, 0, 6035571], [0, 0, 0, 5391217], [0, 0, 0, 4950272]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 71403637844942126⟩), (true, ⟨false, 99275739697144712⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 61196999196375158⟩), (true, ⟨false, 94603232880770716⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9552646], [0, 0, 0, 8263937], [0, 0, 0, 6975229], [0, 0, 0, 5686520], [0, 0, 0, 5290277]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51978787401959801⟩), (true, ⟨false, 5848448288196932⟩)], [(false, ⟨false, 50825083543300227⟩), (false, ⟨false, 50466103198896655⟩), (false, ⟨false, 50351868777959157⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 37529560585823493⟩), (true, ⟨false, 23537491664812613⟩)], [(false, ⟨false, 37482675997559266⟩), (false, ⟨false, 37471164330698431⟩), (false, ⟨false, 37468334724102213⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63281023019864487⟩), (true, ⟨false, 14509367758281534⟩)], [(false, ⟨false, 62919187800220525⟩), (false, ⟨false, 62833898050374562⟩), (false, ⟨false, 62813699066040209⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 7888890], [0, 0, 0, 7226238], [0, 0, 0, 6563585], [0, 0, 0, 5900933], [0, 0, 0, 5416408]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48168744274979621⟩), (true, ⟨false, 32946676266587512⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 52639682940842032⟩), (true, ⟨false, 5809306302591398⟩)], [(false, ⟨false, 51446996176833927⟩), (false, ⟨false, 51081039344481683⟩), (false, ⟨false, 50966165863916078⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 39059902775136368⟩), (true, ⟨false, 24105275989161680⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)))) .leafJointInward)))

private theorem ok_b0_p43_10 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_11 : SlimCountTree1011 := .split 1 t_b0_p43_9 t_b0_p43_10

private theorem ok_b0_p43_11 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_9 ok_b0_p43_10

private def t_b0_p43_12 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128513723290923581⟩), (true, ⟨false, 128513723290923581⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130386220507942938⟩), (true, ⟨false, 130386220507942938⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128249568054734072⟩), (true, ⟨false, 128249568054734072⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130118155457111384⟩), (true, ⟨false, 130118155457111384⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132274514776074799⟩), (true, ⟨false, 132274514776074799⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111865556660311955⟩), (true, ⟨false, 89070011364763545⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91619977128051703⟩), (true, ⟨false, 114334803124220846⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132002461617349554⟩), (true, ⟨false, 132002461617349554⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111362676124226749⟩), (true, ⟨false, 88397985493980809⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91977067593093751⟩), (true, ⟨false, 114314983049277464⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 134750956707205165⟩), (true, ⟨false, 134750956707205165⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p43_12 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_13 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1515412], [0, 0, 0, 1795045], [0, 0, 0, 2074679], [0, 0, 0, 2354312], [0, 0, 0, 2633946]⟩) (.active ⟨[0, 0, 0, 1643589], [0, 0, 0, 1363955], [0, 0, 0, 1084322], [0, 0, 0, 804688], [0, 0, 0, 525055]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1078864], [0, 0, 0, 1193402], [0, 0, 0, 1307940], [0, 0, 0, 1422478], [0, 0, 0, 1537016]⟩) (.active ⟨[0, 0, 0, 2080136], [0, 0, 0, 1965598], [0, 0, 0, 1851060], [0, 0, 0, 1736522], [0, 0, 0, 1621984]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76542738965064301⟩), (true, ⟨false, 31134844429807024⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1651717], [0, 0, 0, 1932935], [0, 0, 0, 2214153], [0, 0, 0, 2495370], [0, 0, 0, 2776588]⟩) (.active ⟨[0, 0, 0, 1475010], [0, 0, 0, 1193792], [0, 0, 0, 912574], [0, 0, 0, 631356], [0, 0, 0, 350138]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62382590124385484⟩), (true, ⟨false, 47772232950788373⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76115254935620080⟩), (true, ⟨false, 30582899266712580⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1638974], [0, 0, 0, 1919224], [0, 0, 0, 2199475], [0, 0, 0, 2479726], [0, 0, 0, 2759977]⟩) (.active ⟨[0, 0, 0, 1481740], [0, 0, 0, 1201490], [0, 0, 0, 921239], [0, 0, 0, 640988], [0, 0, 0, 360737]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62362138274538788⟩), (true, ⟨false, 47446563987826222⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76542738965064301⟩), (true, ⟨false, 31134844429807024⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62382590124385484⟩), (true, ⟨false, 47772232950788373⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 98799313073336221⟩), (true, ⟨false, 64286484427396517⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2671753], [0, 0, 0, 2952004], [0, 0, 0, 3232254], [0, 0, 0, 3512505], [0, 0, 0, 3792756]⟩) (.active ⟨[0, 0, 0, 448962], [0, 0, 0, 168711], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1672818], [0, 0, 0, 1952451], [0, 0, 0, 2232085], [0, 0, 0, 2511719], [0, 0, 0, 2791352]⟩) (.active ⟨[0, 0, 0, 1447896], [0, 0, 0, 1168263], [0, 0, 0, 888629], [0, 0, 0, 608996], [0, 0, 0, 329362]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75641410907915340⟩), (true, ⟨false, 29988382120995649⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62294343849026779⟩), (true, ⟨false, 47077168951437644⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71121061876098396⟩), (true, ⟨false, 26117955737766873⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58454553338119613⟩), (true, ⟨false, 43251525440187554⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 98908746837106356⟩), (true, ⟨false, 64298038418687698⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2638647], [0, 0, 0, 2916147], [0, 0, 0, 3193647], [0, 0, 0, 3471147], [0, 0, 0, 3748647]⟩) (.active ⟨[0, 0, 0, 470777], [0, 0, 0, 193276], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80806408378777905⟩), (true, ⟨false, 109394269662228586⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p43_13 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_14 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99581421625076336⟩), (true, ⟨false, 65195972487891109⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1553430], [0, 0, 0, 1782505], [0, 0, 0, 2011581], [0, 0, 0, 2240657], [0, 0, 0, 2469733]⟩) (.active ⟨[0, 0, 0, 1567285], [0, 0, 0, 1338209], [0, 0, 0, 1109133], [0, 0, 0, 880057], [0, 0, 0, 650982]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98908746837106356⟩), (true, ⟨false, 64298038418687698⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80806408378777905⟩), (true, ⟨false, 109394269662228586⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p43_14 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_15 : SlimCountTree1011 := .split 3 t_b0_p43_13 t_b0_p43_14

private theorem ok_b0_p43_15 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_13 ok_b0_p43_14

private def t_b0_p43_16 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63668662503663677⟩), (true, ⟨false, 14818072483608342⟩)], [(false, ⟨false, 63334628237087908⟩), (false, ⟨false, 63256512876902337⟩), (false, ⟨false, 63238165053518270⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 1712139], [0, 0, 0, 1991772], [0, 0, 0, 2271406], [0, 0, 0, 2551039], [0, 0, 0, 2830673]⟩) (.active ⟨[0, 0, 0, 1371057], [0, 0, 0, 1091423], [0, 0, 0, 811790], [0, 0, 0, 532156], [0, 0, 0, 252523]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48534025937528786⟩), (true, ⟨false, 33276238944300712⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1769201], [0, 0, 0, 2048834], [0, 0, 0, 2328468], [0, 0, 0, 2608101], [0, 0, 0, 2887735]⟩) (.active ⟨[0, 0, 0, 1313994], [0, 0, 0, 1034361], [0, 0, 0, 754727], [0, 0, 0, 475094], [0, 0, 0, 195460]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63668662503663677⟩), (true, ⟨false, 14818072483608342⟩)], [(false, ⟨false, 63334628237087908⟩), (false, ⟨false, 63256512876902337⟩), (false, ⟨false, 63238165053518270⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48534025937528786⟩), (true, ⟨false, 33276238944300712⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1738346], [0, 0, 0, 2015846], [0, 0, 0, 2293346], [0, 0, 0, 2570847], [0, 0, 0, 2848347]⟩) (.active ⟨[0, 0, 0, 1333783], [0, 0, 0, 1056283], [0, 0, 0, 778782], [0, 0, 0, 501282], [0, 0, 0, 223782]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63668662503663677⟩), (true, ⟨false, 14818072483608342⟩)], [(false, ⟨false, 63334628237087908⟩), (false, ⟨false, 63256512876902337⟩), (false, ⟨false, 63238165053518270⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48534025937528786⟩), (true, ⟨false, 33276238944300712⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], (.normalized 18 (.active ⟨[0, 0, 0, 2366093], [0, 0, 0, 2712577], [0, 0, 0, 3059061], [0, 0, 0, 3405545], [0, 0, 0, 3752029]⟩) (.active ⟨[0, 0, 0, 706036], [0, 0, 0, 359552], [0, 0, 0, 13068], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p43_16 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_17 : SlimCountTree1011 := .split 1 t_b0_p43_15 t_b0_p43_16

private theorem ok_b0_p43_17 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_17 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_15 ok_b0_p43_16

private def t_b0_p43_18 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 138617826616712295⟩), (true, ⟨false, 138617826616712295⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94280730673012223⟩), (true, ⟨false, 55282573279445475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83365244663922178⟩), (true, ⟨false, 39893179367901813⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) .leafJointInward))

private theorem ok_b0_p43_18 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_19 : SlimCountTree1011 := .split 3 t_b0_p43_17 t_b0_p43_18

private theorem ok_b0_p43_19 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_17 ok_b0_p43_18

private def t_b0_p43_20 : SlimCountTree1011 := .split 1 t_b0_p43_12 t_b0_p43_19

private theorem ok_b0_p43_20 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_12 ok_b0_p43_19

private def t_b0_p43_21 : SlimCountTree1011 := .split 3 t_b0_p43_11 t_b0_p43_20

private theorem ok_b0_p43_21 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_21 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_11 ok_b0_p43_20

private def t_b0_p43_22 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p43_22 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 500000⟩, lamU := ⟨184046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_23 : SlimCountTree1011 := .split 1 t_b0_p43_21 t_b0_p43_22

private theorem ok_b0_p43_23 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 4
      specTight_b0_p43.rootBoxShift t_b0_p43_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 500000⟩, lamU := ⟨184046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_21 ok_b0_p43_22

private def t_b0_p43_24 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 134750956707205165⟩), (true, ⟨false, 134750956707205165⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p43_24 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_25 : SlimCountTree1011 :=
  (.split 0 (.leaf ⟨⟨[(false, ⟨false, 130386221584936937⟩), (true, ⟨false, 130386221584936937⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130118155268346662⟩), (true, ⟨false, 130118155268346662⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_b0_p43_25 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_25 = true := by
  prawitz_kernel_rfl

private def pc_b0_p43_26 : ProbSlabCache :=
  { n := 11, pL := ⟨86, 200⟩, pU := ⟨87, 200⟩,
    massTbl := [(⟨false, 2159397856067708⟩, ⟨false, 2379157275360319⟩), (⟨false, 18287997772184041⟩, ⟨false, 19742831425358437⟩), (⟨false, 70400699388496070⟩, ⟨false, 74468574674597620⟩), (⟨false, 162606925136260770⟩, ⟨false, 168534142684615620⟩), (⟨false, 250385884723091700⟩, ⟨false, 254279583699595740⟩), (⟨false, 268554928749396828⟩, ⟨false, 269884962471439392⟩), (⟨false, 202594069056562722⟩, ⟨false, 207787537478010798⟩), (⟨false, 109167230193385980⟩, ⟨false, 114270011128868100⟩), (⟨false, 41177113143119250⟩, ⟨false, 43988898089431515⟩), (⟨false, 10354478743591345⟩, ⟨false, 11289186235340860⟩), (⟨false, 1562254687629570⟩, ⟨false, 1738334871636561⟩), (⟨false, 107140273633288⟩, ⟨false, 121669456019615⟩)],
    cumHiTbl := [⟨false, 2379157275360319⟩, ⟨false, 22121988700718756⟩, ⟨false, 96590563375316376⟩, ⟨false, 265124706059931996⟩, ⟨false, 519404289759527736⟩, ⟨false, 787959218508925488⟩, ⟨false, 990553287565488672⟩, ⟨false, 1099720517758874982⟩, ⟨false, 1140897630901994397⟩, ⟨false, 1151252109645585852⟩, ⟨false, 1152814364333215444⟩, ⟨false, 1152921504606848733⟩],
    cdfMidTbl := [⟨⟨false, 2266857730419541⟩, ⟨false, 2266857730419543⟩⟩, ⟨⟨false, 21270515267813312⟩, ⟨false, 21270515267813325⟩⟩, ⟨⟨false, 93685333637177222⟩, ⟨false, 93685333637177345⟩⟩, ⟨⟨false, 259250491054357292⟩, ⟨false, 259250491054357580⟩⟩, ⟨⟨false, 511609717778340902⟩, ⟨false, 511609717778341520⟩⟩, ⟨⟨false, 780867007260935084⟩, ⟨false, 780867007260936164⟩⟩, ⟨⟨false, 986071901888638670⟩, ⟨false, 986071901888640212⟩⟩, ⟨⟨false, 1097778782853373550⟩, ⟨false, 1097778782853375422⟩⟩, ⟨⟨false, 1140345501811301165⟩, ⟨false, 1140345501811303202⟩⟩, ⟨⟨false, 1151159073587690965⟩, ⟨false, 1151159073587693112⟩⟩, ⟨⟨false, 1152807309638189145⟩, ⟨false, 1152807309638191303⟩⟩, ⟨⟨false, 1152921504606846007⟩, ⟨false, 1152921504606848167⟩⟩] }

private theorem pc_b0_p43_26_eq :
    pc_b0_p43_26 = buildProbSlabCache specTight_b0_p43.n ⟨86, 200⟩ ⟨87, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p43_27 : ProbSlabCache :=
  { n := 11, pL := ⟨87, 200⟩, pU := ⟨88, 200⟩,
    massTbl := [(⟨false, 1958249556727561⟩, ⟨false, 2159397856067710⟩), (⟨false, 16924871168859632⟩, ⟨false, 18287997772184052⟩), (⟨false, 66490565306234300⟩, ⟨false, 70400699388496125⟩), (⟨false, 156727761078980850⟩, ⟨false, 162606925136260935⟩), (⟨false, 246286481695541100⟩, ⟨false, 250385884723092360⟩), (⟨false, 269884962471438930⟩, ⟨false, 270915129865095870⟩), (⟨false, 207787537478010336⟩, ⟨false, 212861887751146788⟩), (⟨false, 114270011128867770⟩, ⟨false, 119463304350133590⟩), (⟨false, 43988898089431350⟩, ⟨false, 46932012423266685⟩), (⟨false, 11289186235340805⟩, ⟨false, 12291717539427040⟩), (⟨false, 1738334871636539⟩, ⟨false, 1931555613338527⟩), (⟨false, 121669456019613⟩, ⟨false, 137968258095610⟩)],
    cumHiTbl := [⟨false, 2159397856067710⟩, ⟨false, 20447395628251762⟩, ⟨false, 90848095016747887⟩, ⟨false, 253455020153008822⟩, ⟨false, 503840904876101182⟩, ⟨false, 773725867347540574⟩, ⟨false, 981513404825551372⟩, ⟨false, 1095783415954419472⟩, ⟨false, 1139772314043850987⟩, ⟨false, 1151061500279191847⟩, ⟨false, 1152799835150828408⟩, ⟨false, 1152921504606848023⟩],
    cdfMidTbl := [⟨⟨false, 2056589122535423⟩, ⟨false, 2056589122535425⟩⟩, ⟨⟨false, 19651851615338484⟩, ⟨false, 19651851615338508⟩⟩, ⟨⟨false, 88077872420683709⟩, ⟨false, 88077872420683843⟩⟩, ⟨⟨false, 247738587633155864⟩, ⟨false, 247738587633156328⟩⟩, ⟨⟨false, 496099700185890254⟩, ⟨false, 496099700185891378⟩⟩, ⟨⟨false, 766537356076645376⟩, ⟨false, 766537356076647424⟩⟩, ⟨⟨false, 976877755102788146⟩, ⟨false, 976877755102791118⟩⟩, ⟨⟨false, 1093733532339534056⟩, ⟨false, 1093733532339537688⟩⟩, ⟨⟨false, 1139177445709379651⟩, ⟨false, 1139177445709383613⟩⟩, ⟨⟨false, 1150959201027487756⟩, ⟨false, 1150959201027491828⟩⟩, ⟨⟨false, 1152791918521415681⟩, ⟨false, 1152791918521419775⟩⟩, ⟨⟨false, 1152921504606844928⟩, ⟨false, 1152921504606849024⟩⟩] }

private theorem pc_b0_p43_27_eq :
    pc_b0_p43_27 = buildProbSlabCache specTight_b0_p43.n ⟨87, 200⟩ ⟨88, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p43_28 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127289439669236231⟩), (true, ⟨false, 127289439669236231⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128218585678646060⟩), (true, ⟨false, 128218585678646060⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127190519642361982⟩), (true, ⟨false, 127190519642361982⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128118777901997525⟩), (true, ⟨false, 128118777901997525⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 129151632429736255⟩), (true, ⟨false, 129151632429736255⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130088599309698803⟩), (true, ⟨false, 130088599309698803⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 129050931130546392⟩), (true, ⟨false, 129050931130546392⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129986996189599979⟩), (true, ⟨false, 129986996189599979⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 130386220507942938⟩), (true, ⟨false, 130386220507942938⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p43_28 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_26 specTight_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_29 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127049945887618039⟩), (true, ⟨false, 127049945887618039⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127977259120578829⟩), (true, ⟨false, 127977259120578829⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 126867767473909798⟩), (true, ⟨false, 126867767473909798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127794076869891818⟩), (true, ⟨false, 127794076869891818⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128908457220092113⟩), (true, ⟨false, 128908457220092113⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129843558490958837⟩), (true, ⟨false, 129843558490958837⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128724259406477505⟩), (true, ⟨false, 128724259406477505⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129658335914081286⟩), (true, ⟨false, 129658335914081286⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 130118155457111384⟩), (true, ⟨false, 130118155457111384⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p43_29 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_27 specTight_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_30 : SlimCountTree1011 := .split 0 t_b0_p43_28 t_b0_p43_29

private theorem ok_b0_p43_30 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_30 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_26_eq pc_b0_p43_27_eq ok_b0_p43_28 ok_b0_p43_29

private def t_b0_p43_31 : SlimCountTree1011 := .split 3 t_b0_p43_25 t_b0_p43_30

private theorem ok_b0_p43_31 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_31 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_25 ok_b0_p43_30

private def t_b0_p43_32 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117258345818322217⟩), (true, ⟨false, 101317336555227088⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102843433157233093⟩), (true, ⟨false, 118752176750402863⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117079174673834628⟩), (true, ⟨false, 101075871035796142⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102963616303088684⟩), (true, ⟨false, 118734448534235450⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111865556660311955⟩), (true, ⟨false, 89070011364763545⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91097666369547672⟩), (true, ⟨false, 113782192492222318⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91619977128051703⟩), (true, ⟨false, 114334803124220846⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8781407], [0, 0, 0, 8301859], [0, 0, 0, 7822311], [0, 0, 0, 7342763], [0, 0, 0, 6863215]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 116858049326531458⟩), (true, ⟨false, 100792340145668616⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103039730135357822⟩), (true, ⟨false, 118674358479554771⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 113855913108981825⟩), (true, ⟨false, 97846282867363572⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100434728425857898⟩), (true, ⟨false, 115833493573204366⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111362676124226749⟩), (true, ⟨false, 88397985493980809⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 91977067593093751⟩), (true, ⟨false, 114314983049277464⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80132738455034308⟩), (true, ⟨false, 90517461167977563⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71185751219628132⟩), (true, ⟨false, 103458110742065287⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 77580919592120144⟩), (true, ⟨false, 87655526190633865⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68893232632276535⟩), (true, ⟨false, 100674098415987506⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5190779], [0, 0, 0, 4911738], [0, 0, 0, 4632698], [0, 0, 0, 4353657], [0, 0, 0, 4074617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_b0_p43_32 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_33 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117258345818322217⟩), (true, ⟨false, 101317336555227088⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102843433157233093⟩), (true, ⟨false, 118752176750402863⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117079174673834628⟩), (true, ⟨false, 101075871035796142⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102963616303088684⟩), (true, ⟨false, 118734448534235450⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 132274514776074799⟩), (true, ⟨false, 132274514776074799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111865556660311955⟩), (true, ⟨false, 89070011364763545⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91619977128051703⟩), (true, ⟨false, 114334803124220846⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 116858049326531458⟩), (true, ⟨false, 100792340145668616⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103039730135357822⟩), (true, ⟨false, 118674358479554771⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 116595028653704527⟩), (true, ⟨false, 100466764577053978⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103071889431776302⟩), (true, ⟨false, 118571947800880751⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 132002461617349554⟩), (true, ⟨false, 132002461617349554⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 111362676124226749⟩), (true, ⟨false, 88397985493980809⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91977067593093751⟩), (true, ⟨false, 114314983049277464⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p43_33 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_34 : SlimCountTree1011 := .split 3 t_b0_p43_32 t_b0_p43_33

private theorem ok_b0_p43_34 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_32 ok_b0_p43_33

private def t_b0_p43_35 : SlimCountTree1011 := .split 1 t_b0_p43_31 t_b0_p43_34

private theorem ok_b0_p43_35 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨92023, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 2000000⟩, lamU := ⟨184046, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_31 ok_b0_p43_34

private def t_b0_p43_36 : SlimCountTree1011 := .split 3 t_b0_p43_24 t_b0_p43_35

private theorem ok_b0_p43_36 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_24 ok_b0_p43_35

private def t_b0_p43_37 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 107769029395457525⟩), (true, ⟨false, 79086812736958948⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 107177896211017453⟩), (true, ⟨false, 78301901949688971⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80806408378777905⟩), (true, ⟨false, 109394269662228586⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p43_37 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_38 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99581421625076336⟩), (true, ⟨false, 65195972487891109⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76542738965064301⟩), (true, ⟨false, 31134844429807024⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62382590124385484⟩), (true, ⟨false, 47772232950788373⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76115254935620080⟩), (true, ⟨false, 30582899266712580⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62362138274538788⟩), (true, ⟨false, 47446563987826222⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49259496533839998⟩), (true, ⟨false, 65354590008193669⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49578764272601879⟩), (true, ⟨false, 65291443321232673⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))

private theorem ok_b0_p43_38 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_26 specTight_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_39 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 98908746837106356⟩), (true, ⟨false, 64298038418687698⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75641410907915340⟩), (true, ⟨false, 29988382120995649⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62294343849026779⟩), (true, ⟨false, 47077168951437644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75121103152219981⟩), (true, ⟨false, 29351248446553338⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62179329390773146⟩), (true, ⟨false, 46664012832277395⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80806408378777905⟩), (true, ⟨false, 109394269662228586⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49850134562774707⟩), (true, ⟨false, 65183385790562221⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37548061244882620⟩), (true, ⟨false, 84979565389256193⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50073847039304941⟩), (true, ⟨false, 65030443800942308⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38058941161330640⟩), (true, ⟨false, 85127453817613609⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p43_39 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_27 specTight_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_40 : SlimCountTree1011 := .split 0 t_b0_p43_38 t_b0_p43_39

private theorem ok_b0_p43_40 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_40 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_26_eq pc_b0_p43_27_eq ok_b0_p43_38 ok_b0_p43_39

private def t_b0_p43_41 : SlimCountTree1011 := .split 3 t_b0_p43_37 t_b0_p43_40

private theorem ok_b0_p43_41 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_41 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_37 ok_b0_p43_40

private def t_b0_p43_42 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63668662503663677⟩), (true, ⟨false, 14818072483608342⟩)], [(false, ⟨false, 63334628237087908⟩), (false, ⟨false, 63256512876902337⟩), (false, ⟨false, 63238165053518270⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48534025937528786⟩), (true, ⟨false, 33276238944300712⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63668662503663677⟩), (true, ⟨false, 14818072483608342⟩)], [(false, ⟨false, 63334628237087908⟩), (false, ⟨false, 63256512876902337⟩), (false, ⟨false, 63238165053518270⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48534025937528786⟩), (true, ⟨false, 33276238944300712⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p43_42 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_43 : SlimCountTree1011 := .split 1 t_b0_p43_41 t_b0_p43_42

private theorem ok_b0_p43_43 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_41 ok_b0_p43_42

private def t_b0_p43_44 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75871920898010956⟩), (true, ⟨false, 30589048436517875⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61756659485039571⟩), (true, ⟨false, 47197338990325038⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72065220293042768⟩), (true, ⟨false, 27301090274295945⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58587265495668127⟩), (true, ⟨false, 43985874598537610⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 99581421625076336⟩), (true, ⟨false, 65195972487891109⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63915852916580522⟩), (true, ⟨false, 77596596607910134⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52532327695673869⟩), (true, ⟨false, 93637686185589187⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 61234043966721223⟩), (true, ⟨false, 74497578869702012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50200110317517872⟩), (true, ⟨false, 90628754315494597⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8848075], [0, 0, 0, 8368527], [0, 0, 0, 7888979], [0, 0, 0, 7409431], [0, 0, 0, 6929883]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48674974827336127⟩), (true, ⟨false, 64744777834941221⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6508876], [0, 0, 0, 6226959], [0, 0, 0, 5945042], [0, 0, 0, 5663125], [0, 0, 0, 5381208]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46057810427384705⟩), (true, ⟨false, 61618894465936119⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11113954], [0, 0, 0, 10634537], [0, 0, 0, 10155121], [0, 0, 0, 9675704], [0, 0, 0, 9196288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49259496533839998⟩), (true, ⟨false, 65354590008193669⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49578764272601879⟩), (true, ⟨false, 65291443321232673⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))

private theorem ok_b0_p43_44 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_26 specTight_b0_p43 5
      { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_45 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 104865733391426947⟩), (true, ⟨false, 75690153924712807⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104519434403060951⟩), (true, ⟨false, 75242185161268594⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75641410907915340⟩), (true, ⟨false, 29988382120995649⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62294343849026779⟩), (true, ⟨false, 47077168951437644⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75121103152219981⟩), (true, ⟨false, 29351248446553338⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62179329390773146⟩), (true, ⟨false, 46664012832277395⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 98908746837106356⟩), (true, ⟨false, 64298038418687698⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p43_45 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_27 specTight_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_46 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 64908436615602765⟩), (true, ⟨false, 77969248101068243⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20302306], [0, 0, 0, 19417159], [0, 0, 0, 18532012], [0, 0, 0, 17646865], [0, 0, 0, 16761718]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53996195607065782⟩), (true, ⟨false, 94511747626152459⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 65061074396708902⟩), (true, ⟨false, 77806624367208743⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20274185], [0, 0, 0, 19392279], [0, 0, 0, 18510373], [0, 0, 0, 17628468], [0, 0, 0, 16746562]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54392770793272035⟩), (true, ⟨false, 94585179199512939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 80019949094768504⟩), (true, ⟨false, 108831357968865902⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8842925], [0, 0, 0, 8365145], [0, 0, 0, 7887365], [0, 0, 0, 7409584], [0, 0, 0, 6931804]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62413091005797223⟩), (true, ⟨false, 75072853111558506⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51836531191583571⟩), (true, ⟨false, 91717141438385248⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5244849], [0, 0, 0, 4965809], [0, 0, 0, 4686768], [0, 0, 0, 4407728], [0, 0, 0, 4128687]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49850134562774707⟩), (true, ⟨false, 65183385790562221⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11076532], [0, 0, 0, 10598752], [0, 0, 0, 10120972], [0, 0, 0, 9643191], [0, 0, 0, 9165411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37548061244882620⟩), (true, ⟨false, 84979565389256193⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6415918], [0, 0, 0, 6135852], [0, 0, 0, 5855786], [0, 0, 0, 5575720], [0, 0, 0, 5295654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50073847039304941⟩), (true, ⟨false, 65030443800942308⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11060838], [0, 0, 0, 10584808], [0, 0, 0, 10108777], [0, 0, 0, 9632746], [0, 0, 0, 9156715]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38058941161330640⟩), (true, ⟨false, 85127453817613609⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10928072], [0, 0, 0, 10452042], [0, 0, 0, 9976011], [0, 0, 0, 9499980], [0, 0, 0, 9023949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49850134562774707⟩), (true, ⟨false, 65183385790562221⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5372596], [0, 0, 0, 5092530], [0, 0, 0, 4812464], [0, 0, 0, 4532398], [0, 0, 0, 4252332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37548061244882620⟩), (true, ⟨false, 84979565389256193⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47383944921302259⟩), (true, ⟨false, 62226445562335647⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5378357], [0, 0, 0, 5099316], [0, 0, 0, 4820276], [0, 0, 0, 4541235], [0, 0, 0, 4262195]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35506517290652289⟩), (true, ⟨false, 82152315762301765⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p43_46 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_27 specTight_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_47 : SlimCountTree1011 := .split 2 t_b0_p43_45 t_b0_p43_46

private theorem ok_b0_p43_47 :
    checkSlimSubtree1011Fast sqN_b0_p43 pc_b0_p43_27 specTight_b0_p43 5
      { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_47 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_45 ok_b0_p43_46

private def t_b0_p43_48 : SlimCountTree1011 := .split 0 t_b0_p43_44 t_b0_p43_47

private theorem ok_b0_p43_48 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_48 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨86, 200⟩, pU := ⟨87, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨87, 200⟩, pU := ⟨88, 200⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p43_26_eq pc_b0_p43_27_eq ok_b0_p43_44 ok_b0_p43_47

private def t_b0_p43_49 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105866735854571614⟩), (true, ⟨false, 76914377306651958⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99581421625076336⟩), (true, ⟨false, 65195972487891109⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80272373103634505⟩), (true, ⟨false, 109329156133847247⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4062170], [0, 0, 0, 3499966], [0, 0, 0, 2937762], [0, 0, 0, 2375557], [0, 0, 0, 1813353]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 221239], [0, 0, 0, 783444], [0, 0, 0, 1345648]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69346092673729770⟩), (true, ⟨false, 104153377642308237⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4101834], [0, 0, 0, 3539629], [0, 0, 0, 2977425], [0, 0, 0, 2415221], [0, 0, 0, 1853016]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 143290], [0, 0, 0, 705494], [0, 0, 0, 1267699]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105280797603086162⟩), (true, ⟨false, 76125416254827882⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98908746837106356⟩), (true, ⟨false, 64298038418687698⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80806408378777905⟩), (true, ⟨false, 109394269662228586⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4063512], [0, 0, 0, 3504980], [0, 0, 0, 2946448], [0, 0, 0, 2387917], [0, 0, 0, 1829385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 201029], [0, 0, 0, 759561], [0, 0, 0, 1318093]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70044403073876451⟩), (true, ⟨false, 104306148202511351⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4102553], [0, 0, 0, 3544021], [0, 0, 0, 2985490], [0, 0, 0, 2426958], [0, 0, 0, 1868426]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 123934], [0, 0, 0, 682466], [0, 0, 0, 1240997]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p43_49 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_50 : SlimCountTree1011 := .split 3 t_b0_p43_48 t_b0_p43_49

private theorem ok_b0_p43_50 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_50 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_48 ok_b0_p43_49

private def t_b0_p43_51 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62951105044139659⟩), (true, ⟨false, 14247127279316625⟩)], [(false, ⟨false, 62565645644062500⟩), (false, ⟨false, 62474162750766135⟩), (false, ⟨false, 62452336673912341⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47857897319576775⟩), (true, ⟨false, 32666500701934640⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9283359], [0, 0, 0, 8803812], [0, 0, 0, 8324264], [0, 0, 0, 7844716], [0, 0, 0, 7365168]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62706732346157721⟩), (true, ⟨false, 13516524801271092⟩)], [(false, ⟨false, 62215656483985985⟩), (false, ⟨false, 62098025916452036⟩), (false, ⟨false, 62069659164975388⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48476128020204204⟩), (true, ⟨false, 32472870375472257⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4317326], [0, 0, 0, 3755122], [0, 0, 0, 3192917], [0, 0, 0, 2630713], [0, 0, 0, 2068508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 452483], [0, 0, 0, 1014687]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4321081], [0, 0, 0, 3762549], [0, 0, 0, 3204017], [0, 0, 0, 2645485], [0, 0, 0, 2086954]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 426644], [0, 0, 0, 985175]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83365244663922178⟩), (true, ⟨false, 39893179367901813⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) .leafJointInward)

private theorem ok_b0_p43_51 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_52 : SlimCountTree1011 := .split 1 t_b0_p43_50 t_b0_p43_51

private theorem ok_b0_p43_52 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨184046, 2000000⟩, lamU := ⟨276069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨276069, 2000000⟩, lamU := ⟨368092, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_50 ok_b0_p43_51

private def t_b0_p43_53 : SlimCountTree1011 := .split 3 t_b0_p43_43 t_b0_p43_52

private theorem ok_b0_p43_53 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_53 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_43 ok_b0_p43_52

private def t_b0_p43_54 : SlimCountTree1011 := .split 1 t_b0_p43_36 t_b0_p43_53

private theorem ok_b0_p43_54 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_54 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨92023, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 1000000⟩, lamU := ⟨184046, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_36 ok_b0_p43_53

private def t_b0_p43_55 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 130948854313438092⟩), (true, ⟨false, 130948854313438092⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 134750956707205165⟩), (true, ⟨false, 134750956707205165⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 107769029395457525⟩), (true, ⟨false, 79086812736958948⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82489917233888979⟩), (true, ⟨false, 111223284267500055⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 107177896211017453⟩), (true, ⟨false, 78301901949688971⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83007676893770489⟩), (true, ⟨false, 111285376295691120⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 138617826616712295⟩), (true, ⟨false, 138617826616712295⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92949787721201054⟩), (true, ⟨false, 53885404399447968⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 92184371582579881⟩), (true, ⟨false, 52885734318073648⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.leaf ⟨⟨[(false, ⟨false, 94280730673012223⟩), (true, ⟨false, 55282573279445475⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p43_55 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_56 : SlimCountTree1011 := .split 3 t_b0_p43_54 t_b0_p43_55

private theorem ok_b0_p43_56 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_56 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_54 ok_b0_p43_55

private def t_b0_p43_57 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p43_57 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 500000⟩, lamU := ⟨184046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ } t_b0_p43_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_58 : SlimCountTree1011 := .split 1 t_b0_p43_56 t_b0_p43_57

private theorem ok_b0_p43_58 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 5
      specTight_b0_p43.rootBoxShift t_b0_p43_58 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨92023, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ }) (rBox := { pL := ⟨43, 100⟩, pU := ⟨44, 100⟩, lamL := ⟨92023, 500000⟩, lamU := ⟨184046, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨168011, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p43_56 ok_b0_p43_57

private def t_b0_p43_59 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41828107086463407⟩), (true, ⟨false, 9731209950670629⟩)], [(false, ⟨false, 41156623715179709⟩), (false, ⟨false, 41018613089085672⟩), (false, ⟨false, 40989817547930086⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p43_59 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 6
      specTight_b0_p43.rootBoxShift t_b0_p43_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_60 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_60 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 7
      specTight_b0_p43.rootBoxShift t_b0_p43_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_61 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_61 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 8
      specTight_b0_p43.rootBoxShift t_b0_p43_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_62 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_62 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 9
      specTight_b0_p43.rootBoxShift t_b0_p43_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_63 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_63 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 10
      specTight_b0_p43.rootBoxShift t_b0_p43_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p43_64 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p43_64 :
    checkSlimSubtree1011Fast sqN_b0_p43 rc0_b0_p43 specTight_b0_p43 11
      specTight_b0_p43.rootBoxShift t_b0_p43_64 = true := by
  prawitz_kernel_rfl

private def roots_b0_p43 : List SlimCountTree1011 :=
  [t_b0_p43_1, t_b0_p43_2, t_b0_p43_3, t_b0_p43_4, t_b0_p43_23, t_b0_p43_58, t_b0_p43_59, t_b0_p43_60, t_b0_p43_61, t_b0_p43_62, t_b0_p43_63, t_b0_p43_64]

private theorem roots_b0_p43_ok :
    checkSlimCountForest1011Fast specTight_b0_p43 roots_b0_p43 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p43_eq rc0_b0_p43_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p43_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p43_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p43_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p43_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p43_23
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p43_58
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p43_59
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p43_60
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p43_61
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p43_62
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p43_63
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p43_64
    (by decide)))))))))))))

theorem b0_p43_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p43 P H) :
    Real.sqrt (spec_b0_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p43.n H - gaussianCDF (H / Real.sqrt (spec_b0_p43.n : ℝ))) ≤
      spec_b0_p43.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p43) (checkScalarTightSpec_sound tight_b0_p43_ok hyp) roots_b0_p43_ok

theorem b0_p43_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p43 P H) :
    Real.sqrt (spec_b0_p43.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p43.n H - gaussianCDF (H / Real.sqrt (spec_b0_p43.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p43) (checkScalarTightSpec_sound tight_b0_p43_ok hyp) (by prawitz_kernel_rfl) roots_b0_p43_ok

end BerryEsseen.Data.Compact10To11.N11

end
