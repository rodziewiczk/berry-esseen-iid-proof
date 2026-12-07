module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p49 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨306507, 1000000⟩, d0 := ⟨16163, 125000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨19, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨490607, 1000000⟩, outer1 := ⟨266109, 500000⟩,
    hMinus := ⟨25011, 15625⟩, hPlus := ⟨25011, 15625⟩,
    dCap := ⟨1145367, 1000000⟩,
    bCharge := ⟨56711, 500000⟩, gCharge := ⟨7980789, 1000000⟩, hCharge := ⟨673359, 200000⟩,
    gapA := ⟨87377, 125000⟩, gapB := ⟨359101, 500000⟩,
    quads := [
    { a := ⟨false, 15277, 20000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 1229, 20000⟩, ⟨false, 80221, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p49 : FiniteCountSpec :=
  { spec_b0_p49 with rhoLo := ⟨1, 1⟩, thetaHiOpt := (some ⟨51218980, 1000000000⟩) }

private theorem tight_b0_p49_ok :
    checkScalarTightSpec spec_b0_p49 ⟨1000000000, 1000000000⟩ ⟨1, 1⟩
      (some ⟨51218980, 1000000000⟩) [⟨14247714, 1000000000⟩, ⟨13524744, 1000000000⟩, ⟨13492075, 1000000000⟩, ⟨13490597, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p49 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p49_eq :
    sqN_b0_p49 = sqrtCheckedF (DInterval.ofNat specTight_b0_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p49 : ProbSlabCache :=
  { n := 10, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 1125899906842624⟩, ⟨false, 1372465703913776⟩), (⟨false, 11258999068426240⟩, ⟨false, 13186435194465700⟩), (⟨false, 50665495807918080⟩, ⟨false, 57011940399601665⟩), (⟨false, 135107988821114880⟩, ⟨false, 146069808082639560⟩), (⟨false, 236438980436951040⟩, ⟨false, 245597765550712680⟩), (⟨false, 283159776752585964⟩, ⟨false, 283726776524341248⟩), (⟨false, 226712893151580360⟩, ⟨false, 236438980436951040⟩), (⟨false, 124469823691063680⟩, ⟨false, 135107988821114880⟩), (⟨false, 44845745300456760⟩, ⟨false, 50665495807918080⟩), (⟨false, 9574908582668330⟩, ⟨false, 11258999068426240⟩), (⟨false, 919942197158330⟩, ⟨false, 1125899906842624⟩)],
    cumHiTbl := [⟨false, 1372465703913776⟩, ⟨false, 14558900898379476⟩, ⟨false, 71570841297981141⟩, ⟨false, 217640649380620701⟩, ⟨false, 463238414931333381⟩, ⟨false, 746398191683919597⟩, ⟨false, 973111084835500167⟩, ⟨false, 1097580908526563967⟩, ⟨false, 1142426653827020817⟩, ⟨false, 1152001562409689167⟩, ⟨false, 1152921504606847498⟩],
    cdfMidTbl := [⟨⟨false, 1243693948096776⟩, ⟨false, 1243693948096777⟩⟩, ⟨⟨false, 13434357399738436⟩, ⟨false, 13434357399738457⟩⟩, ⟨⟨false, 67206046188910321⟩, ⟨false, 67206046188910387⟩⟩, ⟨⟨false, 207757787182389361⟩, ⟨false, 207757787182389547⟩⟩, ⟨⟨false, 448852729035065041⟩, ⟨false, 448852729035065437⟩⟩, ⟨⟨false, 732437670540984409⟩, ⟨false, 732437670540985309⟩⟩, ⟨⟨false, 964078835632453339⟩, ⟨false, 964078835632454449⟩⟩, ⟨⟨false, 1093824099248042659⟩, ⟨false, 1093824099248043889⟩⟩, ⟨⟨false, 1141515118176050119⟩, ⟨false, 1141515118176051439⟩⟩, ⟨⟨false, 1151903260912843829⟩, ⟨false, 1151903260912845159⟩⟩, ⟨⟨false, 1152921504606846380⟩, ⟨false, 1152921504606847712⟩⟩] }

private theorem rc0_b0_p49_eq :
    rc0_b0_p49 = buildProbSlabCache specTight_b0_p49.n
      specTight_b0_p49.rootBoxShift.pL specTight_b0_p49.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p49_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_1 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 0
      specTight_b0_p49.rootBoxShift t_b0_p49_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_2 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 1
      specTight_b0_p49.rootBoxShift t_b0_p49_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_3 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 2
      specTight_b0_p49.rootBoxShift t_b0_p49_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_4 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 3
      specTight_b0_p49.rootBoxShift t_b0_p49_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111408231842287495⟩), (true, ⟨false, 111408231842287495⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 114591912320931545⟩), (true, ⟨false, 114591912320931545⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 2 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85323452412878856⟩), (true, ⟨false, 59602802444773846⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78509693760252397⟩), (true, ⟨false, 48073514459522177⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 666742], [0, 0, 0, 868321], [0, 0, 0, 1069899], [0, 0, 0, 1271478], [0, 0, 0, 1473056]⟩) (.active ⟨[0, 0, 0, 2397829], [0, 0, 0, 2196251], [0, 0, 0, 1994672], [0, 0, 0, 1793094], [0, 0, 0, 1591516]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71327329233504159⟩), (true, ⟨false, 36985652895301643⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 71852542991072189⟩), (true, ⟨false, 37533173410337930⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74854418432018678⟩), (true, ⟨false, 97410957974772606⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74854418432018678⟩), (true, ⟨false, 97410957974772606⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31384216857549688⟩), (true, ⟨false, 43295793862395900⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25365202757903414⟩), (true, ⟨false, 68933207645522905⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 32808028403713109⟩), (true, ⟨false, 44281575912856480⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26959492308637484⟩), (true, ⟨false, 70077309035447049⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87248132219011763⟩), (true, ⟨false, 61802252647157842⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71852542991072189⟩), (true, ⟨false, 37533173410337930⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74854418432018678⟩), (true, ⟨false, 97410957974772606⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56390602416524899⟩), (true, ⟨false, 88128569487450793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))))) .leafJointInward)

private theorem ok_b0_p49_5 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 4
      specTight_b0_p49.rootBoxShift t_b0_p49_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 109787368680006932⟩), (true, ⟨false, 109787368680006932⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109787368680006932⟩), (true, ⟨false, 109787368680006932⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 108731274762039939⟩), (true, ⟨false, 108731274762039939⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 108731274762039939⟩), (true, ⟨false, 108731274762039939⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108731274762039939⟩), (true, ⟨false, 108731274762039939⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 111387605960660706⟩), (true, ⟨false, 111387605960660706⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 106858544838340875⟩), (true, ⟨false, 106858544838340875⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107637814426050166⟩), (true, ⟨false, 107637814426050166⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105729903803181360⟩), (true, ⟨false, 105729903803181360⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106507250448887070⟩), (true, ⟨false, 106507250448887070⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101765287611576145⟩), (true, ⟨false, 94303553042990765⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97964030771302383⟩), (true, ⟨false, 104244108286013630⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 109209845188896086⟩), (true, ⟨false, 109209845188896086⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 98015692823340001⟩), (true, ⟨false, 83830413096979687⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91802840573648757⟩), (true, ⟨false, 71512812627800546⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90427540423658884⟩), (true, ⟨false, 102799043589334680⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81201456933821135⟩), (true, ⟨false, 99133146867442072⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14735145], [0, 0, 0, 13950810], [0, 0, 0, 13166476], [0, 0, 0, 12382142], [0, 0, 0, 11597808]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95695532481002531⟩), (true, ⟨false, 81443397145158026⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89398268800659211⟩), (true, ⟨false, 69027726671864944⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88597990747562432⟩), (true, ⟨false, 100745096742586755⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79526990746802163⟩), (true, ⟨false, 97136293630673815⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14693327], [0, 0, 0, 13915709], [0, 0, 0, 13138092], [0, 0, 0, 12360475], [0, 0, 0, 11582857]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99592634718216953⟩), (true, ⟨false, 85533730944844230⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 158558], [0, 0, 0, 1680862], [0, 0, 0, 3203166], [0, 0, 0, 4725470]⟩) (.active ⟨[0, 0, 0, 4496931], [0, 0, 0, 2974627], [0, 0, 0, 1452323], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 90427540423658884⟩), (true, ⟨false, 102799043589334680⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81201456933821135⟩), (true, ⟨false, 99133146867442072⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 97264591400988403⟩), (true, ⟨false, 83143580786396178⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 124236], [0, 0, 0, 1663996], [0, 0, 0, 3203755], [0, 0, 0, 4743515]⟩) (.active ⟨[0, 0, 0, 4548253], [0, 0, 0, 3008493], [0, 0, 0, 1468734], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88597990747562432⟩), (true, ⟨false, 100745096742586755⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79526990746802163⟩), (true, ⟨false, 97136293630673815⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))))

private theorem ok_b0_p49_6 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨306507, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_7 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85323452412878856⟩), (true, ⟨false, 59602802444773846⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82823378504947121⟩), (true, ⟨false, 57025808744595803⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51763249903490425⟩), (true, ⟨false, 12950668232678420⟩)], [(false, ⟨false, 51559615063975398⟩), (false, ⟨false, 51517567236524295⟩), (false, ⟨false, 51508852033052784⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47500277987773529⟩), (true, ⟨false, 32170715651593647⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35721574704968249⟩), (true, ⟨false, 20273390513306639⟩)], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 68568558564402257⟩), (true, ⟨false, 34242952503327049⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35721574704968249⟩), (true, ⟨false, 20273390513306639⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33203654389163883⟩), (true, ⟨false, 17487368449771962⟩)], [(false, ⟨false, 33111287651880746⟩), (false, ⟨false, 33085925209192455⟩), (false, ⟨false, 33078940800907370⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72263217798264746⟩), (true, ⟨false, 95346602541120005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63597318709123969⟩), (true, ⟨false, 91425040435861933⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70734838082912456⟩), (true, ⟨false, 93405956689727699⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62206741231543597⟩), (true, ⟨false, 89539447713584649⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31384216857549688⟩), (true, ⟨false, 43295793862395900⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25365202757903414⟩), (true, ⟨false, 68933207645522905⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29882964405376407⟩), (true, ⟨false, 41079430978873012⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24515045071060277⟩), (true, ⟨false, 67251702010770561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31296491070945905⟩), (true, ⟨false, 43210221713922970⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25274912237269135⟩), (true, ⟨false, 68858778980469039⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward)) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29793813904349249⟩), (true, ⟨false, 40992145152093883⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24424232109396409⟩), (true, ⟨false, 67176161698487120⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))))))

private theorem ok_b0_p49_7 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_8 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85323452412878856⟩), (true, ⟨false, 59602802444773846⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78509693760252397⟩), (true, ⟨false, 48073514459522177⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82823378504947121⟩), (true, ⟨false, 57025808744595803⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75895873485049458⟩), (true, ⟨false, 45410283282745369⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85323452412878856⟩), (true, ⟨false, 59602802444773846⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78509693760252397⟩), (true, ⟨false, 48073514459522177⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3875331], [0, 0, 0, 3378994], [0, 0, 0, 2882658], [0, 0, 0, 2386321], [0, 0, 0, 1889985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 181914], [0, 0, 0, 678251], [0, 0, 0, 1174587]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82823378504947121⟩), (true, ⟨false, 57025808744595803⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75895873485049458⟩), (true, ⟨false, 45410283282745369⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3871113], [0, 0, 0, 3379027], [0, 0, 0, 2886941], [0, 0, 0, 2394855], [0, 0, 0, 1902769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 177192], [0, 0, 0, 669278], [0, 0, 0, 1161364]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35721574704968249⟩), (true, ⟨false, 20273390513306639⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33203654389163883⟩), (true, ⟨false, 17487368449771962⟩)], [(false, ⟨false, 33111287651880746⟩), (false, ⟨false, 33085925209192455⟩), (false, ⟨false, 33078940800907370⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 71852542991072189⟩), (true, ⟨false, 37533173410337930⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 72263217798264746⟩), (true, ⟨false, 95346602541120005⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72263217798264746⟩), (true, ⟨false, 95346602541120005⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14823636], [0, 0, 0, 14039301], [0, 0, 0, 13254967], [0, 0, 0, 12470633], [0, 0, 0, 11686299]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43766099938795883⟩), (true, ⟨false, 54443428562055516⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37386660222311959⟩), (true, ⟨false, 76319373788067849⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43012322658290278⟩), (true, ⟨false, 53379898119928308⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36908992032868060⟩), (true, ⟨false, 75480603653354482⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 63597318709123969⟩), (true, ⟨false, 91425040435861933⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8049894], [0, 0, 0, 7626530], [0, 0, 0, 7203166], [0, 0, 0, 6779802], [0, 0, 0, 6356438]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70734838082912456⟩), (true, ⟨false, 93405956689727699⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70734838082912456⟩), (true, ⟨false, 93405956689727699⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 14780451], [0, 0, 0, 14002834], [0, 0, 0, 13225216], [0, 0, 0, 12447599], [0, 0, 0, 11669982]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42215647066832688⟩), (true, ⟨false, 52274226735560252⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36389111126087034⟩), (true, ⟨false, 74600175461118681⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41376190083810035⟩), (true, ⟨false, 51126356585262901⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35827331268029636⟩), (true, ⟨false, 73678229001336127⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 62206741231543597⟩), (true, ⟨false, 89539447713584649⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 8025847], [0, 0, 0, 7606108], [0, 0, 0, 7186370], [0, 0, 0, 6766632], [0, 0, 0, 6346893]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72263217798264746⟩), (true, ⟨false, 95346602541120005⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63597318709123969⟩), (true, ⟨false, 91425040435861933⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3726027], [0, 0, 0, 3229691], [0, 0, 0, 2733354], [0, 0, 0, 2237018], [0, 0, 0, 1740681]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 331218], [0, 0, 0, 827554], [0, 0, 0, 1323891]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70734838082912456⟩), (true, ⟨false, 93405956689727699⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62206741231543597⟩), (true, ⟨false, 89539447713584649⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3720432], [0, 0, 0, 3228346], [0, 0, 0, 2736260], [0, 0, 0, 2244174], [0, 0, 0, 1752088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 327872], [0, 0, 0, 819958], [0, 0, 0, 1312044]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 31296491070945905⟩), (true, ⟨false, 43210221713922970⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5892275], [0, 0, 0, 5395938], [0, 0, 0, 4899602], [0, 0, 0, 4403265], [0, 0, 0, 3906929]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25274912237269135⟩), (true, ⟨false, 68858778980469039⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5803941], [0, 0, 0, 5307604], [0, 0, 0, 4811268], [0, 0, 0, 4314931], [0, 0, 0, 3818595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 29793813904349249⟩), (true, ⟨false, 40992145152093883⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5869263], [0, 0, 0, 5377177], [0, 0, 0, 4885091], [0, 0, 0, 4393006], [0, 0, 0, 3900920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 24424232109396409⟩), (true, ⟨false, 67176161698487120⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5779857], [0, 0, 0, 5287771], [0, 0, 0, 4795685], [0, 0, 0, 4303599], [0, 0, 0, 3811513]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 31384216857549688⟩), (true, ⟨false, 43295793862395900⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25365202757903414⟩), (true, ⟨false, 68933207645522905⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29882964405376407⟩), (true, ⟨false, 41079430978873012⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24515045071060277⟩), (true, ⟨false, 67251702010770561⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p49_8 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_9 : SlimCountTree1011 := .split 3 t_b0_p49_7 t_b0_p49_8

private theorem ok_b0_p49_9 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_7 ok_b0_p49_8

private def t_b0_p49_10 : SlimCountTree1011 := .split 1 t_b0_p49_6 t_b0_p49_9

private theorem ok_b0_p49_10 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨306507, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 4000000⟩, lamU := ⟨613014, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_6 ok_b0_p49_9

private def t_b0_p49_11 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 111408231842287495⟩), (true, ⟨false, 111408231842287495⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114591912320931545⟩), (true, ⟨false, 114591912320931545⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87248132219011763⟩), (true, ⟨false, 61802252647157842⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 643842], [0, 0, 0, 1040376], [0, 0, 0, 1436911], [0, 0, 0, 1833445], [0, 0, 0, 2229980]⟩) (.active ⟨[0, 0, 0, 2420290], [0, 0, 0, 2023756], [0, 0, 0, 1627222], [0, 0, 0, 1230687], [0, 0, 0, 834153]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71852542991072189⟩), (true, ⟨false, 37533173410337930⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74854418432018678⟩), (true, ⟨false, 97410957974772606⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56390602416524899⟩), (true, ⟨false, 88128569487450793⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56390602416524899⟩), (true, ⟨false, 88128569487450793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p49_11 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_12 : SlimCountTree1011 := .split 3 t_b0_p49_10 t_b0_p49_11

private theorem ok_b0_p49_12 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_10 ok_b0_p49_11

private def t_b0_p49_13 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p49_13 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 2000000⟩, lamU := ⟨613014, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ } t_b0_p49_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_14 : SlimCountTree1011 := .split 1 t_b0_p49_12 t_b0_p49_13

private theorem ok_b0_p49_14 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 5
      specTight_b0_p49.rootBoxShift t_b0_p49_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨306507, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨306507, 2000000⟩, lamU := ⟨613014, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16163, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p49_12 ok_b0_p49_13

private def t_b0_p49_15 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 114591912475984495⟩), (true, ⟨false, 114591912475984495⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 114591912475984495⟩), (true, ⟨false, 114591912475984495⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56390602416524899⟩), (true, ⟨false, 88128569487450793⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88924454931956552⟩), (true, ⟨false, 63706797853877142⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76750510144144992⟩), (true, ⟨false, 99097532734180915⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p49_15 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 6
      specTight_b0_p49.rootBoxShift t_b0_p49_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_16 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 7
      specTight_b0_p49.rootBoxShift t_b0_p49_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_17 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 8
      specTight_b0_p49.rootBoxShift t_b0_p49_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_18 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 9
      specTight_b0_p49.rootBoxShift t_b0_p49_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p49_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p49_19 :
    checkSlimSubtree1011Fast sqN_b0_p49 rc0_b0_p49 specTight_b0_p49 10
      specTight_b0_p49.rootBoxShift t_b0_p49_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p49 : List SlimCountTree1011 :=
  [t_b0_p49_1, t_b0_p49_2, t_b0_p49_3, t_b0_p49_4, t_b0_p49_5, t_b0_p49_14, t_b0_p49_15, t_b0_p49_16, t_b0_p49_17, t_b0_p49_18, t_b0_p49_19]

private theorem roots_b0_p49_ok :
    checkSlimCountForest1011Fast specTight_b0_p49 roots_b0_p49 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p49_eq rc0_b0_p49_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p49_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p49_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p49_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p49_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p49_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p49_14
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p49_15
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p49_16
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p49_17
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p49_18
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p49_19
    (by decide))))))))))))

theorem b0_p49_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) ≤
      spec_b0_p49.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p49) (checkScalarTightSpec_sound tight_b0_p49_ok hyp) roots_b0_p49_ok

theorem b0_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p49 P H) :
    Real.sqrt (spec_b0_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p49.n H - gaussianCDF (H / Real.sqrt (spec_b0_p49.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p49) (checkScalarTightSpec_sound tight_b0_p49_ok hyp) (by prawitz_kernel_rfl) roots_b0_p49_ok

end BerryEsseen.Data.Compact10To11.N10

end
