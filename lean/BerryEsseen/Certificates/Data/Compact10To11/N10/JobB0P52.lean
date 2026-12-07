module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p52 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨236149, 1000000⟩, d0 := ⟨23099, 250000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨503097, 1000000⟩, outer1 := ⟨250971, 500000⟩,
    hMinus := ⟨196087, 125000⟩, hPlus := ⟨196087, 125000⟩,
    dCap := ⟨533847, 500000⟩,
    bCharge := ⟨235067, 1000000⟩, gCharge := ⟨4505767, 500000⟩, hCharge := ⟨1762929, 500000⟩,
    gapA := ⟨835721, 1000000⟩, gapB := ⟨7389, 10000⟩,
    quads := [
    { a := ⟨false, 356061, 500000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 517, 5000⟩, ⟨false, 501, 62500⟩)),
    useAlloc := true }

private def specTight_b0_p52 : FiniteCountSpec :=
  { spec_b0_p52 with rhoLo := ⟨1002402242, 1000000000⟩, thetaHiOpt := (some ⟨45687567, 1000000000⟩) }

private theorem tight_b0_p52_ok :
    checkScalarTightSpec spec_b0_p52 ⟨1002402242, 1000000000⟩ ⟨1002402242, 1000000000⟩
      (some ⟨45687567, 1000000000⟩) [⟨12328252, 1000000000⟩, ⟨11939775, 1000000000⟩, ⟨11926106, 1000000000⟩, ⟨11925625, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p52 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p52_eq :
    sqN_b0_p52 = sqrtCheckedF (DInterval.ofNat specTight_b0_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p52 : ProbSlabCache :=
  { n := 10, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 606426706783476⟩, ⟨false, 748535002928768⟩), (⟨false, 6838428821175370⟩, ⟨false, 8109129198394990⟩), (⟨false, 34701388805326095⟩, ⟨false, 39532004842175550⟩), (⟨false, 104350275556441560⟩, ⟨false, 114203569544062680⟩), (⟨false, 205925277826807560⟩, ⟨false, 216510933927285480⟩), (⟨false, 278656333399680012⟩, ⟨false, 281464214105471040⟩), (⟨false, 254099637734105520⟩, ⟨false, 261857901953600400⟩), (⟨false, 157299775740160560⟩, ⟨false, 168735183021772920⟩), (⟨false, 63903033894440250⟩, ⟨false, 71353441756547595⟩), (⟨false, 15384063715328210⟩, ⟨false, 17880531504004830⟩), (⟨false, 1666606902493889⟩, ⟨false, 2016315254706928⟩)],
    cumHiTbl := [⟨false, 748535002928768⟩, ⟨false, 8857664201323758⟩, ⟨false, 48389669043499308⟩, ⟨false, 162593238587561988⟩, ⟨false, 379104172514847468⟩, ⟨false, 660568386620318508⟩, ⟨false, 914668024354424448⟩, ⟨false, 1071967800094585248⟩, ⟨false, 1135870833989025543⟩, ⟨false, 1151254897704353763⟩, ⟨false, 1152921504606847654⟩],
    cdfMidTbl := [⟨⟨false, 674117864111728⟩, ⟨false, 674117864111729⟩⟩, ⟨⟨false, 8124894256925558⟩, ⟨false, 8124894256925579⟩⟩, ⟨⟨false, 45182703158025968⟩, ⟨false, 45182703158026034⟩⟩, ⟨⟨false, 154405718866532408⟩, ⟨false, 154405718866532594⟩⟩, ⟨⟨false, 365666025565880468⟩, ⟨false, 365666025565880864⟩⟩, ⟨⟨false, 645863906030278868⟩, ⟨false, 645863906030279516⟩⟩, ⟨⟨false, 903940901194856408⟩, ⟨false, 903940901194857266⟩⟩, ⟨⟨false, 1066936898140905368⟩, ⟨false, 1066936898140906346⟩⟩, ⟨⟨false, 1134494449506701993⟩, ⟨false, 1134494449506703016⟩⟩, ⟨⟨false, 1151087532298301163⟩, ⟨false, 1151087532298302196⟩⟩, ⟨⟨false, 1152921504606846334⟩, ⟨false, 1152921504606847369⟩⟩] }

private theorem rc0_b0_p52_eq :
    rc0_b0_p52 = buildProbSlabCache specTight_b0_p52.n
      specTight_b0_p52.rootBoxShift.pL specTight_b0_p52.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p52_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_1 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 0
      specTight_b0_p52.rootBoxShift t_b0_p52_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_2 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 1
      specTight_b0_p52.rootBoxShift t_b0_p52_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_3 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 2
      specTight_b0_p52.rootBoxShift t_b0_p52_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_4 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 3
      specTight_b0_p52.rootBoxShift t_b0_p52_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 93365158341302061⟩), (true, ⟨false, 93365158341302061⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 .leafJointInward (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)))))

private theorem ok_b0_p52_5 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 4
      specTight_b0_p52.rootBoxShift t_b0_p52_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_6 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88960715909868171⟩), (true, ⟨false, 88960715909868171⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 29040942293879468⟩), (true, ⟨false, 16338949942654876⟩)], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25502424874063788⟩), (true, ⟨false, 12817736895551472⟩)], [(false, ⟨false, 25264027341505317⟩), (false, ⟨false, 25197521897200708⟩), (false, ⟨false, 25178770830399636⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 27715873538621918⟩), (true, ⟨false, 36313847465435265⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24616970851882601⟩), (true, ⟨false, 57862062253350891⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 25240550170345544⟩), (true, ⟨false, 33285500073387571⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22703385235718669⟩), (true, ⟨false, 55196015977200643⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))))))

private theorem ok_b0_p52_6 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_7 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76856885878090252⟩), (true, ⟨false, 66219313922635361⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72727758853869980⟩), (true, ⟨false, 81663694572777095⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73818931883432957⟩), (true, ⟨false, 63136828699114089⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70058388628041567⟩), (true, ⟨false, 78820640868782541⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 86687934781013693⟩), (true, ⟨false, 86687934781013693⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85569055818258687⟩), (true, ⟨false, 85569055818258687⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86643025507379628⟩), (true, ⟨false, 86643025507379628⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84126047140577722⟩), (true, ⟨false, 84126047140577722⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85197145814865774⟩), (true, ⟨false, 85197145814865774⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76856885878090252⟩), (true, ⟨false, 66219313922635361⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 72541440729688246⟩), (true, ⟨false, 81544533311346788⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10728151], [0, 0, 0, 9993082], [0, 0, 0, 9258012], [0, 0, 0, 8522943], [0, 0, 0, 7787873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71222395088589767⟩), (true, ⟨false, 80136981085774763⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10692675], [0, 0, 0, 9962854], [0, 0, 0, 9233032], [0, 0, 0, 8503211], [0, 0, 0, 7773389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 72727758853869980⟩), (true, ⟨false, 81663694572777095⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 83770181615985977⟩), (true, ⟨false, 83770181615985977⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82649562921955338⟩), (true, ⟨false, 82649562921955338⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 83717763697992240⟩), (true, ⟨false, 83717763697992240⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81139895234065552⟩), (true, ⟨false, 81139895234065552⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82205170831576885⟩), (true, ⟨false, 82205170831576885⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73818931883432957⟩), (true, ⟨false, 63136828699114089⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70058388628041567⟩), (true, ⟨false, 78820640868782541⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10626494], [0, 0, 0, 9185201], [0, 0, 0, 7743908], [0, 0, 0, 6302615], [0, 0, 0, 4861322]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_b0_p52_7 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨236149, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_8 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66348236317626200⟩), (true, ⟨false, 46802807958177200⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66348236317626200⟩), (true, ⟨false, 46802807958177200⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 29040942293879468⟩), (true, ⟨false, 16338949942654876⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63150343191932031⟩), (true, ⟨false, 43571329112427787⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63150343191932031⟩), (true, ⟨false, 43571329112427787⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25502424874063788⟩), (true, ⟨false, 12817736895551472⟩)], [(false, ⟨false, 25264027341505317⟩), (false, ⟨false, 25197521897200708⟩), (false, ⟨false, 25178770830399636⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66348236317626200⟩), (true, ⟨false, 46802807958177200⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11123771], [0, 0, 0, 9660636], [0, 0, 0, 8197501], [0, 0, 0, 6734366], [0, 0, 0, 5625641]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54733714099676529⟩), (true, ⟨false, 28234019573604138⟩)], [(false, ⟨false, 54675003789148087⟩), (false, ⟨false, 54669835583666007⟩), (false, ⟨false, 54669380340589786⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 3598894], [0, 0, 0, 3135949], [0, 0, 0, 2673004], [0, 0, 0, 2210059], [0, 0, 0, 1843633]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 394585], [0, 0, 0, 857530], [0, 0, 0, 1223956]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63150343191932031⟩), (true, ⟨false, 43571329112427787⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11042834], [0, 0, 0, 9601541], [0, 0, 0, 8160248], [0, 0, 0, 6718955], [0, 0, 0, 5619538]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51426951091235304⟩), (true, ⟨false, 24862637523345405⟩)], [(false, ⟨false, 51221127391936606⟩), (false, ⟨false, 51201428711728085⟩), (false, ⟨false, 51199539122871307⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 3572518], [0, 0, 0, 3116483], [0, 0, 0, 2660449], [0, 0, 0, 2204415], [0, 0, 0, 1842950]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 411199], [0, 0, 0, 867233], [0, 0, 0, 1228698]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59427302566716187⟩), (true, ⟨false, 76350551667600171⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46928979865785944⟩), (true, ⟨false, 53283647750501075⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43718681724610027⟩), (true, ⟨false, 68198263851586970⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13869638], [0, 0, 0, 13134569], [0, 0, 0, 12399499], [0, 0, 0, 11664430], [0, 0, 0, 10929360]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45667243049528859⟩), (true, ⟨false, 51823494532112402⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42632814186762107⟩), (true, ⟨false, 66860217946072852⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13811043], [0, 0, 0, 13081221], [0, 0, 0, 12351400], [0, 0, 0, 11621578], [0, 0, 0, 10891757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 27715873538621918⟩), (true, ⟨false, 36313847465435265⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17147183], [0, 0, 0, 15684048], [0, 0, 0, 14220913], [0, 0, 0, 12757778], [0, 0, 0, 11294643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24616970851882601⟩), (true, ⟨false, 57862062253350891⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9137537], [0, 0, 0, 8347773], [0, 0, 0, 7558009], [0, 0, 0, 6768245], [0, 0, 0, 5978481]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56985059476872090⟩), (true, ⟨false, 73575736100447230⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44368366357439049⟩), (true, ⟨false, 50326698286737971⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41509884529045754⟩), (true, ⟨false, 65485882641286338⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13749520], [0, 0, 0, 13025075], [0, 0, 0, 12300630], [0, 0, 0, 11576185], [0, 0, 0, 10851740]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43032534004093882⟩), (true, ⟨false, 48793330869098163⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40350221971676554⟩), (true, ⟨false, 64075427033587167⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13685101], [0, 0, 0, 12966158], [0, 0, 0, 12247215], [0, 0, 0, 11528272], [0, 0, 0, 10809330]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 25240550170345544⟩), (true, ⟨false, 33285500073387571⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22703385235718669⟩), (true, ⟨false, 55196015977200643⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9044038], [0, 0, 0, 8266064], [0, 0, 0, 7488090], [0, 0, 0, 6710116], [0, 0, 0, 5932142]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59427302566716187⟩), (true, ⟨false, 76350551667600171⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10823786], [0, 0, 0, 9360651], [0, 0, 0, 7897516], [0, 0, 0, 6434381], [0, 0, 0, 4971247]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46734601429308657⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5930716], [0, 0, 0, 5140953], [0, 0, 0, 4351189], [0, 0, 0, 3561425], [0, 0, 0, 3194224]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56985059476872090⟩), (true, ⟨false, 73575736100447230⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 10742761], [0, 0, 0, 9301468], [0, 0, 0, 7860175], [0, 0, 0, 6418882], [0, 0, 0, 4977589]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 25240550170345544⟩), (true, ⟨false, 33285500073387571⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22703385235718669⟩), (true, ⟨false, 55196015977200643⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p52_8 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨236149, 4000000⟩, lamU := ⟨472298, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_9 : SlimCountTree1011 := .split 1 t_b0_p52_7 t_b0_p52_8

private theorem ok_b0_p52_9 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨236149, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨236149, 4000000⟩, lamU := ⟨472298, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_7 ok_b0_p52_8

private def t_b0_p52_10 : SlimCountTree1011 := .split 3 t_b0_p52_6 t_b0_p52_9

private theorem ok_b0_p52_10 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_6 ok_b0_p52_9

private def t_b0_p52_11 : SlimCountTree1011 :=
  (.split 2 .leafJointInward (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward)))

private theorem ok_b0_p52_11 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨236149, 2000000⟩, lamU := ⟨472298, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_12 : SlimCountTree1011 := .split 1 t_b0_p52_10 t_b0_p52_11

private theorem ok_b0_p52_12 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨236149, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨236149, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨236149, 2000000⟩, lamU := ⟨472298, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_10 ok_b0_p52_11

private def t_b0_p52_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88960715909868171⟩), (true, ⟨false, 88960715909868171⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66348236317626200⟩), (true, ⟨false, 46802807958177200⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54733714099676529⟩), (true, ⟨false, 28234019573604138⟩)], [(false, ⟨false, 54675003789148087⟩), (false, ⟨false, 54669835583666007⟩), (false, ⟨false, 54669380340589786⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63150343191932031⟩), (true, ⟨false, 43571329112427787⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51426951091235304⟩), (true, ⟨false, 24862637523345405⟩)], [(false, ⟨false, 51221127391936606⟩), (false, ⟨false, 51201428711728085⟩), (false, ⟨false, 51199539122871307⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 61882479187937693⟩), (true, ⟨false, 78549903807840756⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2706055], [0, 0, 0, 1916291], [0, 0, 0, 1126527], [0, 0, 0, 336763], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 359600], [0, 0, 0, 1149364], [0, 0, 0, 1939128], [0, 0, 0, 2728892], [0, 0, 0, 3518655]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59421602268447297⟩), (true, ⟨false, 75765024833453360⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1588088], [0, 0, 0, 1132054], [0, 0, 0, 676020], [0, 0, 0, 219986], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1481529], [0, 0, 0, 1937563], [0, 0, 0, 2393597], [0, 0, 0, 2849631], [0, 0, 0, 3305665]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62517229615386941⟩), (true, ⟨false, 78956062118736380⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 .leafJointInward (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p52_13 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨236149, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ } t_b0_p52_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_14 : SlimCountTree1011 := .split 3 t_b0_p52_12 t_b0_p52_13

private theorem ok_b0_p52_14 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      specTight_b0_p52.rootBoxShift t_b0_p52_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨236149, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨236149, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨23099, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p52_12 ok_b0_p52_13

private def t_b0_p52_15 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62517229615386941⟩), (true, ⟨false, 78956062118736380⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 88960715909868171⟩), (true, ⟨false, 88960715909868171⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88960715909868171⟩), (true, ⟨false, 88960715909868171⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68803207910684330⟩), (true, ⟨false, 49557685191805618⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 61882479187937693⟩), (true, ⟨false, 78549903807840756⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59421602268447297⟩), (true, ⟨false, 75765024833453360⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62517229615386941⟩), (true, ⟨false, 78956062118736380⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 2 .leafJointInward (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 1677723052755839⟩), (true, ⟨false, 40587762938094420⟩)], [(false, ⟨false, 1499756898653304⟩), (true, ⟨false, 39984289944126970⟩), (false, ⟨false, 1361070548975770⟩), (true, ⟨false, 39840623448815827⟩), (false, ⟨false, 1327573571308431⟩), (true, ⟨false, 39805924375334770⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 62517229615386941⟩), (true, ⟨false, 78956062118736380⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyThetaVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p52_15 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 6
      specTight_b0_p52.rootBoxShift t_b0_p52_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_16 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 7
      specTight_b0_p52.rootBoxShift t_b0_p52_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_17 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 8
      specTight_b0_p52.rootBoxShift t_b0_p52_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_18 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 9
      specTight_b0_p52.rootBoxShift t_b0_p52_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_19 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 10
      specTight_b0_p52.rootBoxShift t_b0_p52_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p52 : List SlimCountTree1011 :=
  [t_b0_p52_1, t_b0_p52_2, t_b0_p52_3, t_b0_p52_4, t_b0_p52_5, t_b0_p52_14, t_b0_p52_15, t_b0_p52_16, t_b0_p52_17, t_b0_p52_18, t_b0_p52_19]

private theorem roots_b0_p52_ok :
    checkSlimCountForest1011Fast specTight_b0_p52 roots_b0_p52 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p52_eq rc0_b0_p52_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p52_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p52_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p52_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p52_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p52_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p52_14
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p52_15
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p52_16
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p52_17
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p52_18
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p52_19
    (by decide))))))))))))

theorem b0_p52_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) ≤
      spec_b0_p52.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p52) (checkScalarTightSpec_sound tight_b0_p52_ok hyp) roots_b0_p52_ok

theorem b0_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p52) (checkScalarTightSpec_sound tight_b0_p52_ok hyp) (by prawitz_kernel_rfl) roots_b0_p52_ok

end BerryEsseen.Data.Compact10To11.N10

end
