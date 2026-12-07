module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p44 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    lamMax := ⟨337, 1000⟩, d0 := ⟨74547, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨87263, 200000⟩, outer1 := ⟨532507, 1000000⟩,
    hMinus := ⟨318281, 200000⟩, hPlus := ⟨318281, 200000⟩,
    dCap := ⟨564357, 500000⟩,
    bCharge := ⟨9951, 1000000⟩, gCharge := ⟨7503787, 1000000⟩, hCharge := ⟨3319779, 1000000⟩,
    gapA := ⟨707, 1250⟩, gapB := ⟨777091, 1000000⟩,
    quads := [
    { a := ⟨false, 678349, 1000000⟩, fPlus := ⟨false, 53657, 125000⟩, fMinus := ⟨false, 17297, 31250⟩, qBudget := ⟨73577, 200000⟩ },
    { a := ⟨false, 746777, 1000000⟩, fPlus := ⟨false, 53657, 125000⟩, fMinus := ⟨false, 17297, 31250⟩, qBudget := ⟨470253, 1000000⟩ },
    { a := ⟨false, 678577, 1000000⟩, fPlus := ⟨false, 214623, 500000⟩, fMinus := ⟨false, 553659, 1000000⟩, qBudget := ⟨5752, 15625⟩ },
    { a := ⟨false, 149409, 200000⟩, fPlus := ⟨false, 214623, 500000⟩, fMinus := ⟨false, 553659, 1000000⟩, qBudget := ⟨470517, 1000000⟩ },
    { a := ⟨false, 293007, 500000⟩, fPlus := ⟨false, 214431, 500000⟩, fMinus := ⟨false, 139881, 250000⟩, qBudget := ⟨15093, 40000⟩ },
    { a := ⟨false, 647533, 1000000⟩, fPlus := ⟨false, 214431, 500000⟩, fMinus := ⟨false, 139881, 250000⟩, qBudget := ⟨480483, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 24579, 1000000⟩, ⟨false, 180337, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p44 : FiniteCountSpec :=
  { spec_b0_p44 with rhoLo := ⟨1015088193, 1000000000⟩, thetaHiOpt := (some ⟨55059326, 1000000000⟩) }

private theorem tight_b0_p44_ok :
    checkScalarTightSpec spec_b0_p44 ⟨1015088193, 1000000000⟩ ⟨1015088193, 1000000000⟩
      (some ⟨55059326, 1000000000⟩) [⟨15064784, 1000000000⟩, ⟨14388599, 1000000000⟩, ⟨14358455, 1000000000⟩, ⟨14357110, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p44 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p44_eq :
    sqN_b0_p44 = sqrtCheckedF (DInterval.ofNat specTight_b0_p44.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p44 : ProbSlabCache :=
  { n := 11, pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    massTbl := [(⟨false, 1606161916810191⟩, ⟨false, 1958249556727564⟩), (⟨false, 14455457251291716⟩, ⟨false, 16924871168859654⟩), (⟨false, 59135961482557025⟩, ⟨false, 66490565306234355⟩), (⟨false, 145151905457185440⟩, ⟨false, 156727761078981015⟩), (⟨false, 237521299839030570⟩, ⟨false, 246286481695541760⟩), (⟨false, 270915129865095408⟩, ⟨false, 272069852542889940⟩), (⟨false, 212861887751146326⟩, ⟨false, 222602606626000986⟩), (⟨false, 119463304350132930⟩, ⟨false, 130092432443766870⟩), (⟨false, 46932012423266520⟩, ⟨false, 53219631454268235⟩), (⟨false, 12291717539426930⟩, ⟨false, 14514444942073175⟩), (⟨false, 1931555613338516⟩, ⟨false, 2375090990521073⟩), (⟨false, 137968258095608⟩, ⟨false, 176659660451980⟩)],
    cumHiTbl := [⟨false, 1958249556727564⟩, ⟨false, 18883120725587218⟩, ⟨false, 85373686031821573⟩, ⟨false, 242101447110802588⟩, ⟨false, 488387928806344348⟩, ⟨false, 759303058671440218⟩, ⟨false, 972164946422587006⟩, ⟨false, 1091628250772720596⟩, ⟨false, 1138560263195987281⟩, ⟨false, 1150851980735414321⟩, ⟨false, 1152783536348752848⟩, ⟨false, 1152921504606848458⟩],
    cdfMidTbl := [⟨⟨false, 1774281622154663⟩, ⟨false, 1774281622154664⟩⟩, ⟨⟨false, 17423125839176415⟩, ⟨false, 17423125839176438⟩⟩, ⟨⟨false, 80159483285795150⟩, ⟨false, 80159483285795228⟩⟩, ⟨⟨false, 231065856603337520⟩, ⟨false, 231065856603337763⟩⟩, ⟨⟨false, 473059860662099090⟩, ⟨false, 473059860662099663⟩⟩, ⟨⟨false, 744703580533465856⟩, ⟨false, 744703580533466891⟩⟩, ⟨⟨false, 962508004574471504⟩, ⟨false, 962508004574473001⟩⟩, ⟨⟨false, 1087247990029101434⟩, ⟨false, 1087247990029103261⟩⟩, ⟨⟨false, 1137256362576227834⟩, ⟨false, 1137256362576229826⟩⟩, ⟨⟨false, 1150621963647381704⟩, ⟨false, 1150621963647383806⟩⟩, ⟨⟨false, 1152765276251584760⟩, ⟨false, 1152765276251586873⟩⟩, ⟨⟨false, 1152921504606846080⟩, ⟨false, 1152921504606848195⟩⟩] }

private theorem rc0_b0_p44_eq :
    rc0_b0_p44 = buildProbSlabCache specTight_b0_p44.n
      specTight_b0_p44.rootBoxShift.pL specTight_b0_p44.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_1 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 0
      specTight_b0_p44.rootBoxShift t_b0_p44_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_2 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 1
      specTight_b0_p44.rootBoxShift t_b0_p44_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_3 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 2
      specTight_b0_p44.rootBoxShift t_b0_p44_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_4 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 3
      specTight_b0_p44.rootBoxShift t_b0_p44_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_5 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 122118458918238477⟩), (true, ⟨false, 122118458918238477⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 106543531419128406⟩), (true, ⟨false, 106543531419128406⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 108354766357841692⟩), (true, ⟨false, 108354766357841692⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 96503987564587868⟩), (true, ⟨false, 96503987564587868⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98276418099400349⟩), (true, ⟨false, 98276418099400349⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p44_6 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_7 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82442768004285294⟩), (true, ⟨false, 56935662079808434⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65510628843494412⟩), (true, ⟨false, 36390413542205778⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1617409], [0, 0, 0, 1892518], [0, 0, 0, 2167627], [0, 0, 0, 2442736], [0, 0, 0, 2717845]⟩) (.active ⟨[0, 0, 0, 1500769], [0, 0, 0, 1225660], [0, 0, 0, 950551], [0, 0, 0, 675442], [0, 0, 0, 400333]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76657254218743218⟩), (true, ⟨false, 46380687574991038⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2675289], [0, 0, 0, 2950398], [0, 0, 0, 3225507], [0, 0, 0, 3500616], [0, 0, 0, 3775725]⟩) (.active ⟨[0, 0, 0, 442890], [0, 0, 0, 167781], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62202193808622818⟩), (true, ⟨false, 86807120645095515⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52842847004710312⟩), (true, ⟨false, 82394691676497723⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 72120144885649754⟩), (true, ⟨false, 47161388216885345⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 66134065686240443⟩), (true, ⟨false, 36643936548497051⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1094215], [0, 0, 0, 1205818], [0, 0, 0, 1317421], [0, 0, 0, 1429024], [0, 0, 0, 1540627]⟩) (.active ⟨[0, 0, 0, 2014487], [0, 0, 0, 1902884], [0, 0, 0, 1791281], [0, 0, 0, 1679678], [0, 0, 0, 1568075]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 55496086930439419⟩), (true, ⟨false, 78875821846381588⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101062796127196282⟩), (true, ⟨false, 74500478188916474⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79950946812479236⟩), (true, ⟨false, 105371855247815101⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p44_7 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_8 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 70476174428046988⟩), (true, ⟨false, 36160340627869640⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2712953], [0, 0, 0, 2988062], [0, 0, 0, 3263171], [0, 0, 0, 3538281], [0, 0, 0, 3813390]⟩) (.active ⟨[0, 0, 0, 370893], [0, 0, 0, 95784], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59955746639338351⟩), (true, ⟨false, 26458408065000099⟩)], [(false, ⟨false, 59676398026720082⟩), (false, ⟨false, 59645076670391538⟩), (false, ⟨false, 59641551647688079⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52278432695573981⟩), (true, ⟨false, 15308178625976744⟩)], [(false, ⟨false, 51600510724024165⟩), (false, ⟨false, 51483965753793217⟩), (false, ⟨false, 51463715042553514⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87302088910574944⟩), (true, ⟨false, 50893529678665108⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79883505102203682⟩), (true, ⟨false, 39558094143763786⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80006185400824133⟩), (true, ⟨false, 44137677415553033⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72535295204762432⟩), (true, ⟨false, 32947799196666403⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33786879937245367⟩), (true, ⟨false, 66714064601764912⟩)], [(true, ⟨false, 66668906801246178⟩), (true, ⟨false, 66665666389761596⟩), (true, ⟨false, 66665431728236831⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43778702841375039⟩), (true, ⟨false, 77782339243120235⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 35579132036865518⟩), (true, ⟨false, 68084050978338501⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1711004], [0, 0, 0, 2255940], [0, 0, 0, 2800876], [0, 0, 0, 3345812], [0, 0, 0, 3890748]⟩) (.active ⟨[0, 0, 0, 1363538], [0, 0, 0, 818602], [0, 0, 0, 273666], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52199909542416174⟩), (true, ⟨false, 87116054122286717⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3883167], [0, 0, 0, 4158276], [0, 0, 0, 4433385], [0, 0, 0, 4708494], [0, 0, 0, 4983603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 45366077140287775⟩), (true, ⟨false, 78956030492851506⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53574715137336638⟩), (true, ⟨false, 88044432461711592⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward))))

private theorem ok_b0_p44_8 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_9 : SlimCountTree1011 := .split 1 t_b0_p44_7 t_b0_p44_8

private theorem ok_b0_p44_9 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_7 ok_b0_p44_8

private def t_b0_p44_10 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89042317232162093⟩), (true, ⟨false, 52831715718015527⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89042317232162093⟩), (true, ⟨false, 52831715718015527⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61530389716781266⟩), (true, ⟨false, 96469373268109636⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61530389716781266⟩), (true, ⟨false, 96469373268109636⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p44_10 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_11 : SlimCountTree1011 := .split 3 t_b0_p44_9 t_b0_p44_10

private theorem ok_b0_p44_11 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_9 ok_b0_p44_10

private def t_b0_p44_12 : SlimCountTree1011 := .split 1 t_b0_p44_6 t_b0_p44_11

private theorem ok_b0_p44_12 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_6 ok_b0_p44_11

private def t_b0_p44_13 : SlimCountTree1011 := .split 3 t_b0_p44_5 t_b0_p44_12

private theorem ok_b0_p44_13 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_13 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_5 ok_b0_p44_12

private def t_b0_p44_14 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p44_14 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 2000⟩, lamU := ⟨674, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_15 : SlimCountTree1011 := .split 1 t_b0_p44_13 t_b0_p44_14

private theorem ok_b0_p44_15 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 4
      specTight_b0_p44.rootBoxShift t_b0_p44_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 2000⟩, lamU := ⟨674, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_13 ok_b0_p44_14

private def t_b0_p44_16 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 126208623361238077⟩), (true, ⟨false, 126208623361238077⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p44_16 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 122962611715060949⟩), (true, ⟨false, 122962611715060949⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p44_17 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_17 = true := by
  prawitz_kernel_rfl

private def pc_b0_p44_18 : ProbSlabCache :=
  { n := 11, pL := ⟨88, 200⟩, pU := ⟨89, 200⟩,
    massTbl := [(⟨false, 1774281622154663⟩, ⟨false, 1958249556727564⟩), (⟨false, 15648844217021752⟩, ⟨false, 16924871168859654⟩), (⟨false, 62736357446618735⟩, ⟨false, 66490565306234355⟩), (⟨false, 150906373317542370⟩, ⟨false, 156727761078981015⟩), (⟨false, 241994004058761570⟩, ⟨false, 246286481695541760⟩), (⟨false, 270915129865095408⟩, ⟨false, 271643719871367228⟩), (⟨false, 212861887751146326⟩, ⟨false, 217804424041006110⟩), (⟨false, 119463304350132930⟩, ⟨false, 124739985454630260⟩), (⟨false, 46932012423266520⟩, ⟨false, 50008372547126565⟩), (⟨false, 12291717539426930⟩, ⟨false, 13365601071153980⟩), (⟨false, 1931555613338516⟩, ⟨false, 2143312604203067⟩), (⟨false, 137968258095608⟩, ⟨false, 156228355261322⟩)],
    cumHiTbl := [⟨false, 1958249556727564⟩, ⟨false, 18883120725587218⟩, ⟨false, 85373686031821573⟩, ⟨false, 242101447110802588⟩, ⟨false, 488387928806344348⟩, ⟨false, 759303058671440218⟩, ⟨false, 972164946422587006⟩, ⟨false, 1091628250772720596⟩, ⟨false, 1138560263195987281⟩, ⟨false, 1150851980735414321⟩, ⟨false, 1152783536348752848⟩, ⟨false, 1152921504606848458⟩],
    cdfMidTbl := [⟨⟨false, 1864203541824195⟩, ⟨false, 1864203541824197⟩⟩, ⟨⟨false, 18140455989948435⟩, ⟨false, 18140455989948459⟩⟩, ⟨⟨false, 82734552028468450⟩, ⟨false, 82734552028468529⟩⟩, ⟨⟨false, 236543812102253755⟩, ⟨false, 236543812102253999⟩⟩, ⟨⟨false, 480707390874092305⟩, ⟨false, 480707390874092879⟩⟩, ⟨⟨false, 752024587374816679⟩, ⟨false, 752024587374817715⟩⟩, ⟨⟨false, 967375007915750203⟩, ⟨false, 967375007915752163⟩⟩, ⟨⟨false, 1089466694128899493⟩, ⟨false, 1089466694128902113⟩⟩, ⟨⟨false, 1137920121168647113⟩, ⟨false, 1137920121168649898⟩⟩, ⟨⟨false, 1150739637739701383⟩, ⟨false, 1150739637739704278⟩⟩, ⟨⟨false, 1152774664137079511⟩, ⟨false, 1152774664137082417⟩⟩, ⟨⟨false, 1152921504606845482⟩, ⟨false, 1152921504606848390⟩⟩] }

private theorem pc_b0_p44_18_eq :
    pc_b0_p44_18 = buildProbSlabCache specTight_b0_p44.n ⟨88, 200⟩ ⟨89, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p44_19 : ProbSlabCache :=
  { n := 11, pL := ⟨89, 200⟩, pU := ⟨90, 200⟩,
    massTbl := [(⟨false, 1606161916810191⟩, ⟨false, 1774281622154664⟩), (⟨false, 14455457251291716⟩, ⟨false, 15648844217021774⟩), (⟨false, 59135961482557025⟩, ⟨false, 62736357446618790⟩), (⟨false, 145151905457185440⟩, ⟨false, 150906373317542535⟩), (⟨false, 237521299839030570⟩, ⟨false, 241994004058761900⟩), (⟨false, 271643719871366766⟩, ⟨false, 272069852542889940⟩), (⟨false, 217804424041005648⟩, ⟨false, 222602606626000986⟩), (⟨false, 124739985454629930⟩, ⟨false, 130092432443766870⟩), (⟨false, 50008372547126400⟩, ⟨false, 53219631454268235⟩), (⟨false, 13365601071153870⟩, ⟨false, 14514444942073175⟩), (⟨false, 2143312604203056⟩, ⟨false, 2375090990521073⟩), (⟨false, 156228355261320⟩, ⟨false, 176659660451980⟩)],
    cumHiTbl := [⟨false, 1774281622154664⟩, ⟨false, 17423125839176438⟩, ⟨false, 80159483285795228⟩, ⟨false, 231065856603337763⟩, ⟨false, 473059860662099663⟩, ⟨false, 744703580533466891⟩, ⟨false, 962508004574473001⟩, ⟨false, 1087247990029103261⟩, ⟨false, 1137256362576229826⟩, ⟨false, 1150621963647383806⟩, ⟨false, 1152765276251586873⟩, ⟨false, 1152921504606848195⟩],
    cdfMidTbl := [⟨⟨false, 1688320313228650⟩, ⟨false, 1688320313228652⟩⟩, ⟨⟨false, 16730413963668528⟩, ⟨false, 16730413963668552⟩⟩, ⟨⟨false, 77647490059341303⟩, ⟨false, 77647490059341437⟩⟩, ⟨⟨false, 225667715685478398⟩, ⟨false, 225667715685478697⟩⟩, ⟨⟨false, 465447085704288558⟩, ⟨false, 465447085704289187⟩⟩, ⟨⟨false, 737341701662269728⟩, ⟨false, 737341701662270819⟩⟩, ⟨⟨false, 957564037664435610⟩, ⟨false, 957564037664437163⟩⟩, ⟨⟨false, 1084971271485985710⟩, ⟨false, 1084971271485987923⟩⟩, ⟨⟨false, 1136568318667111200⟩, ⟨false, 1136568318667113578⟩⟩, ⟨⟨false, 1150498743170009345⟩, ⟨false, 1150498743170011778⟩⟩, ⟨⟨false, 1152755345872288765⟩, ⟨false, 1152755345872291220⟩⟩, ⟨⟨false, 1152921504606845744⟩, ⟨false, 1152921504606848201⟩⟩] }

private theorem pc_b0_p44_19_eq :
    pc_b0_p44_19 = buildProbSlabCache specTight_b0_p44.n ⟨89, 200⟩ ⟨90, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_20 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 119889387329890443⟩), (true, ⟨false, 119889387329890443⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8905004], [0, 0, 0, 8026547], [0, 0, 0, 7148089], [0, 0, 0, 6269632], [0, 0, 0, 5391174]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120685087307097011⟩), (true, ⟨false, 120685087307097011⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 119624763946021225⟩), (true, ⟨false, 119624763946021225⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 18485076], [0, 0, 0, 16671081], [0, 0, 0, 14857086], [0, 0, 0, 13043091], [0, 0, 0, 11229096]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120419502777100056⟩), (true, ⟨false, 120419502777100056⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 119429136473467093⟩), (true, ⟨false, 119429136473467093⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120199679684597193⟩), (true, ⟨false, 120199679684597193⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 116656389255508043⟩), (true, ⟨false, 116656389255508043⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117409413602348608⟩), (true, ⟨false, 117409413602348608⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 122521323742134659⟩), (true, ⟨false, 122521323742134659⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p44_20 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_18 specTight_b0_p44 5
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_21 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117910062128970721⟩), (true, ⟨false, 117910062128970721⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 118677493981724723⟩), (true, ⟨false, 118677493981724723⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 115219874085548734⟩), (true, ⟨false, 115219874085548734⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 115970323336168208⟩), (true, ⟨false, 115970323336168208⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 115926746383959055⟩), (true, ⟨false, 115926746383959055⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116674894438632499⟩), (true, ⟨false, 116674894438632499⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 119615144208397214⟩), (true, ⟨false, 119615144208397214⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120386449942122303⟩), (true, ⟨false, 120386449942122303⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 120236211764119501⟩), (true, ⟨false, 120236211764119501⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 116723375449290188⟩), (true, ⟨false, 116723375449290188⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 117479039255290087⟩), (true, ⟨false, 117479039255290087⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p44_21 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_19 specTight_b0_p44 5
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_22 : SlimCountTree1011 := .split 0 t_b0_p44_20 t_b0_p44_21

private theorem ok_b0_p44_22 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_22 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_18_eq pc_b0_p44_19_eq ok_b0_p44_20 ok_b0_p44_21

private def t_b0_p44_23 : SlimCountTree1011 := .split 3 t_b0_p44_17 t_b0_p44_22

private theorem ok_b0_p44_23 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_17 ok_b0_p44_22

private def t_b0_p44_24 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 124135087271654208⟩), (true, ⟨false, 124135087271654208⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105104602508081040⟩), (true, ⟨false, 84051928815649844⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 88225104377459715⟩), (true, ⟨false, 108220478888910412⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 73632603017843944⟩), (true, ⟨false, 82610716766545294⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65842094626802408⟩), (true, ⟨false, 94559461068420212⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86746413660000544⟩), (true, ⟨false, 106837454663782312⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81583126476239744⟩), (true, ⟨false, 104587258868467026⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16291971], [0, 0, 0, 15417167], [0, 0, 0, 14542362], [0, 0, 0, 13667557], [0, 0, 0, 12792752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 123533524684122025⟩), (true, ⟨false, 123533524684122025⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104293918006814689⟩), (true, ⟨false, 83080165985970476⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 88179131762598760⟩), (true, ⟨false, 107840626598412382⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86719678173432966⟩), (true, ⟨false, 106639634786851321⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81612711438249872⟩), (true, ⟨false, 104423969498563578⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16264799], [0, 0, 0, 15393849], [0, 0, 0, 14522898], [0, 0, 0, 13651947], [0, 0, 0, 12780996]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86649618122545483⟩), (true, ⟨false, 106400309646773924⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81583350342198188⟩), (true, ⟨false, 104202800783482591⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16233853], [0, 0, 0, 15366955], [0, 0, 0, 14500056], [0, 0, 0, 13633157], [0, 0, 0, 12766259]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_b0_p44_24 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_25 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 108148934404596483⟩), (true, ⟨false, 93548599117027924⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96216529728684436⟩), (true, ⟨false, 110092912306617596⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105280420071783293⟩), (true, ⟨false, 90719295994491591⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93694038188561247⟩), (true, ⟨false, 107367044261235363⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 124135087271654208⟩), (true, ⟨false, 124135087271654208⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105104602508081040⟩), (true, ⟨false, 84051928815649844⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88225104377459715⟩), (true, ⟨false, 108220478888910412⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 104473843446926643⟩), (true, ⟨false, 89870054393007995⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93162149863997268⟩), (true, ⟨false, 106702480019902580⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 108125651555959120⟩), (true, ⟨false, 93304328356259416⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96944382921308161⟩), (true, ⟨false, 110499454982528511⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 122003098469999599⟩), (true, ⟨false, 122003098469999599⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103247636778823234⟩), (true, ⟨false, 82094444677031492⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87183001031814189⟩), (true, ⟨false, 106794049465969451⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p44_25 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_26 : SlimCountTree1011 := .split 3 t_b0_p44_24 t_b0_p44_25

private theorem ok_b0_p44_26 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_24 ok_b0_p44_25

private def t_b0_p44_27 : SlimCountTree1011 := .split 1 t_b0_p44_23 t_b0_p44_26

private theorem ok_b0_p44_27 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 8000⟩, lamU := ⟨337, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 8000⟩, lamU := ⟨674, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_23 ok_b0_p44_26

private def t_b0_p44_28 : SlimCountTree1011 := .split 3 t_b0_p44_16 t_b0_p44_27

private theorem ok_b0_p44_28 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_28 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_16 ok_b0_p44_27

private def t_b0_p44_29 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93522977691098168⟩), (true, ⟨false, 61579285116095208⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78072189292204367⟩), (true, ⟨false, 103751851745121804⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68254144817792637⟩), (true, ⟨false, 99141288758926997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68254144817792637⟩), (true, ⟨false, 99141288758926997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92553938133751335⟩), (true, ⟨false, 60395197227679429⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78185077261007649⟩), (true, ⟨false, 103445283887708325⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68515811099415952⟩), (true, ⟨false, 98909655529935022⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68515811099415952⟩), (true, ⟨false, 98909655529935022⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p44_29 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_30 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87302088910574944⟩), (true, ⟨false, 50893529678665108⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 86244614043934589⟩), (true, ⟨false, 49613224030325729⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 87302088910574944⟩), (true, ⟨false, 50893529678665108⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60621295821174973⟩), (true, ⟨false, 14388130238769856⟩)], [(false, ⟨false, 60325215442687275⟩), (false, ⟨false, 60261340745555152⟩), (false, ⟨false, 60247505167242164⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48273222791842952⟩), (true, ⟨false, 32582313435803000⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13150820], [0, 0, 0, 12677990], [0, 0, 0, 12205160], [0, 0, 0, 11732330], [0, 0, 0, 11259500]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 86244614043934589⟩), (true, ⟨false, 49613224030325729⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 59364701446254674⟩), (true, ⟨false, 12821301308131221⟩)], [(false, ⟨false, 58907660300833537⟩), (false, ⟨false, 58805812953884884⟩), (false, ⟨false, 58782966464370160⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47827398616280855⟩), (true, ⟨false, 31472309519496801⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 24253955], [0, 0, 0, 23385437], [0, 0, 0, 22516919], [0, 0, 0, 21648401], [0, 0, 0, 20779883]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))))

private theorem ok_b0_p44_30 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_31 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59152774866854273⟩), (true, ⟨false, 94213763660615947⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59152774866854273⟩), (true, ⟨false, 94213763660615947⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37069613405998749⟩), (true, ⟨false, 52022068435290471⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59152774866854273⟩), (true, ⟨false, 94213763660615947⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37308221829020132⟩), (true, ⟨false, 51471319989477995⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) .leafJointInward)))

private theorem ok_b0_p44_31 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_32 : SlimCountTree1011 := .split 2 t_b0_p44_30 t_b0_p44_31

private theorem ok_b0_p44_32 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_32 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_30 ok_b0_p44_31

private def t_b0_p44_33 : SlimCountTree1011 := .split 1 t_b0_p44_29 t_b0_p44_32

private theorem ok_b0_p44_33 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_29 ok_b0_p44_32

private def t_b0_p44_34 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99439563297374088⟩), (true, ⟨false, 72624066739490965⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 72448029748351710⟩), (true, ⟨false, 29839980885155967⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60843826909094056⟩), (true, ⟨false, 46142351311274691⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71873688183685415⟩), (true, ⟨false, 29151662438313206⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60633544207692579⟩), (true, ⟨false, 45660127249114847⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 93447397334565830⟩), (true, ⟨false, 61511082612059533⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p44_34 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_18 specTight_b0_p44 5
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_35 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63546083889582671⟩), (true, ⟨false, 74986765014266383⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53877780326724139⟩), (true, ⟨false, 90486441802444633⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63581613566198869⟩), (true, ⟨false, 74734762998245202⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54137165837173044⟩), (true, ⟨false, 90447449900475398⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 59767848484401382⟩), (true, ⟨false, 71098296265242784⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50217657530809406⟩), (true, ⟨false, 86424509000625172⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5250439], [0, 0, 0, 4972490], [0, 0, 0, 4694540], [0, 0, 0, 4416591], [0, 0, 0, 4138642]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63546364462513746⟩), (true, ⟨false, 74698499814466973⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54103000208280462⟩), (true, ⟨false, 90409557808224461⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5226955], [0, 0, 0, 4950161], [0, 0, 0, 4673367], [0, 0, 0, 4396573], [0, 0, 0, 4119780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49841194496885728⟩), (true, ⟨false, 63332174972938645⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11035727], [0, 0, 0, 10561558], [0, 0, 0, 10087388], [0, 0, 0, 9613219], [0, 0, 0, 9139050]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38848085810537536⟩), (true, ⟨false, 81964283256940946⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10913120], [0, 0, 0, 10438951], [0, 0, 0, 9964781], [0, 0, 0, 9490612], [0, 0, 0, 9016442]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49940353051382934⟩), (true, ⟨false, 63086189288768023⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11014730], [0, 0, 0, 10542532], [0, 0, 0, 10070334], [0, 0, 0, 9598136], [0, 0, 0, 9125939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39213481141240436⟩), (true, ⟨false, 81988863645745491⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10890859], [0, 0, 0, 10418662], [0, 0, 0, 9946464], [0, 0, 0, 9474266], [0, 0, 0, 9002068]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46018205035136912⟩), (true, ⟨false, 59361707915903700⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35199760182541231⟩), (true, ⟨false, 77772300420953399⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49865169448443507⟩), (true, ⟨false, 63008144942285961⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39141622485868506⟩), (true, ⟨false, 81906443436519035⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5277164], [0, 0, 0, 5000370], [0, 0, 0, 4723577], [0, 0, 0, 4446783], [0, 0, 0, 4169989]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p44_35 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_18 specTight_b0_p44 5
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_36 : SlimCountTree1011 := .split 2 t_b0_p44_34 t_b0_p44_35

private theorem ok_b0_p44_36 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_18 specTight_b0_p44 5
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_34 ok_b0_p44_35

private def t_b0_p44_37 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 98551920409684416⟩), (true, ⟨false, 71542629608651924⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71254050080968476⟩), (true, ⟨false, 28421264177090255⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60377716053333482⟩), (true, ⟨false, 45134939456100303⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 70588981358951415⟩), (true, ⟨false, 27648761350713949⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60076441073926374⟩), (true, ⟨false, 44566764839612969⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 92553938133751335⟩), (true, ⟨false, 60395197227679429⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p44_37 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_19 specTight_b0_p44 5
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_38 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63572503519219430⟩), (true, ⟨false, 74440085415319524⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54350980785387292⟩), (true, ⟨false, 90365440728775515⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63518942809954911⟩), (true, ⟨false, 74102778408477822⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54519445107843145⟩), (true, ⟨false, 90240505030998187⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63572503519219430⟩), (true, ⟨false, 74440085415319524⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54350980785387292⟩), (true, ⟨false, 90365440728775515⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5217575], [0, 0, 0, 4942000], [0, 0, 0, 4666426], [0, 0, 0, 4390852], [0, 0, 0, 4115278]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63518942809954911⟩), (true, ⟨false, 74102778408477822⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54519445107843145⟩), (true, ⟨false, 90240505030998187⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5207076], [0, 0, 0, 4932784], [0, 0, 0, 4658492], [0, 0, 0, 4384200], [0, 0, 0, 4109908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49993674632651203⟩), (true, ⟨false, 62796475390446690⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10991073], [0, 0, 0, 10520956], [0, 0, 0, 10050838], [0, 0, 0, 9580721], [0, 0, 0, 9110603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39532487779720536⟩), (true, ⟨false, 81969166399164658⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10865987], [0, 0, 0, 10395869], [0, 0, 0, 9925752], [0, 0, 0, 9455634], [0, 0, 0, 8985517]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50001368657038707⟩), (true, ⟨false, 62463067855365932⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10964778], [0, 0, 0, 10496848], [0, 0, 0, 10028918], [0, 0, 0, 9560987], [0, 0, 0, 9093057]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 38785986789542903⟩), (true, ⟨false, 81090507095529521⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31616437424585872⟩), (true, ⟨false, 76683932253574900⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 6373219], [0, 0, 0, 6098927], [0, 0, 0, 5824635], [0, 0, 0, 5550343], [0, 0, 0, 5276051]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49993674632651203⟩), (true, ⟨false, 62796475390446690⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39532487779720536⟩), (true, ⟨false, 81969166399164658⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5267145], [0, 0, 0, 4991571], [0, 0, 0, 4715997], [0, 0, 0, 4440422], [0, 0, 0, 4164848]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50001368657038707⟩), (true, ⟨false, 62463067855365932⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39805345323021711⟩), (true, ⟨false, 81905300388000972⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5256175], [0, 0, 0, 4981883], [0, 0, 0, 4707591], [0, 0, 0, 4433299], [0, 0, 0, 4159007]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p44_38 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_19 specTight_b0_p44 5
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_39 : SlimCountTree1011 := .split 2 t_b0_p44_37 t_b0_p44_38

private theorem ok_b0_p44_39 :
    checkSlimSubtree1011Fast sqN_b0_p44 pc_b0_p44_19 specTight_b0_p44 5
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_39 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_37 ok_b0_p44_38

private def t_b0_p44_40 : SlimCountTree1011 := .split 0 t_b0_p44_36 t_b0_p44_39

private theorem ok_b0_p44_40 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_40 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p44_18_eq pc_b0_p44_19_eq ok_b0_p44_36 ok_b0_p44_39

private def t_b0_p44_41 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99439563297374088⟩), (true, ⟨false, 72624066739490965⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93522977691098168⟩), (true, ⟨false, 61579285116095208⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78072189292204367⟩), (true, ⟨false, 103751851745121804⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4073975], [0, 0, 0, 3519646], [0, 0, 0, 2965318], [0, 0, 0, 2410989], [0, 0, 0, 1856661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 187835], [0, 0, 0, 742164], [0, 0, 0, 1296492]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68254144817792637⟩), (true, ⟨false, 99141288758926997⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4109279], [0, 0, 0, 3554951], [0, 0, 0, 3000622], [0, 0, 0, 2446294], [0, 0, 0, 1891965]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 117557], [0, 0, 0, 671885], [0, 0, 0, 1226214]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 97451135760367891⟩), (true, ⟨false, 70526860265549942⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91394437681501408⟩), (true, ⟨false, 59349251047891014⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77155552420497253⟩), (true, ⟨false, 102345819555371456⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4071419], [0, 0, 0, 3521810], [0, 0, 0, 2972201], [0, 0, 0, 2422592], [0, 0, 0, 1872983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 171298], [0, 0, 0, 720907], [0, 0, 0, 1270516]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67452804244053767⟩), (true, ⟨false, 97755105238819474⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4106329], [0, 0, 0, 3556720], [0, 0, 0, 3007111], [0, 0, 0, 2457502], [0, 0, 0, 1907893]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 101591], [0, 0, 0, 651200], [0, 0, 0, 1200809]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p44_41 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_42 : SlimCountTree1011 := .split 3 t_b0_p44_40 t_b0_p44_41

private theorem ok_b0_p44_42 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_42 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_40 ok_b0_p44_41

private def t_b0_p44_43 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60621295821174973⟩), (true, ⟨false, 14388130238769856⟩)], [(false, ⟨false, 60325215442687275⟩), (false, ⟨false, 60261340745555152⟩), (false, ⟨false, 60247505167242164⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48273222791842952⟩), (true, ⟨false, 32582313435803000⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 87180893329656265⟩), (true, ⟨false, 50786941153185951⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9248724], [0, 0, 0, 8775894], [0, 0, 0, 8303064], [0, 0, 0, 7830234], [0, 0, 0, 7357404]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 59364701446254674⟩), (true, ⟨false, 12821301308131221⟩)], [(false, ⟨false, 58907660300833537⟩), (false, ⟨false, 58805812953884884⟩), (false, ⟨false, 58782966464370160⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47827398616280855⟩), (true, ⟨false, 31472309519496801⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 86244614043934589⟩), (true, ⟨false, 49613224030325729⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 9223221], [0, 0, 0, 8754417], [0, 0, 0, 8285612], [0, 0, 0, 7816808], [0, 0, 0, 7348003]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87302088910574944⟩), (true, ⟨false, 50893529678665108⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79883505102203682⟩), (true, ⟨false, 39558094143763786⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85019782032482733⟩), (true, ⟨false, 48536962904876998⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77460397929732372⟩), (true, ⟨false, 37117206114526007⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p44_43 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_44 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37069613405998749⟩), (true, ⟨false, 52022068435290471⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11131940], [0, 0, 0, 10659110], [0, 0, 0, 10186280], [0, 0, 0, 9713450], [0, 0, 0, 9240620]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 36958459443280270⟩), (true, ⟨false, 51905773429207439⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5417129], [0, 0, 0, 5139965], [0, 0, 0, 4862801], [0, 0, 0, 4585636], [0, 0, 0, 4308472]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37308221829020132⟩), (true, ⟨false, 51471319989477995⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11086350], [0, 0, 0, 10617546], [0, 0, 0, 10148742], [0, 0, 0, 9679937], [0, 0, 0, 9211133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37308221829020132⟩), (true, ⟨false, 51471319989477995⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5399397], [0, 0, 0, 5124593], [0, 0, 0, 4849788], [0, 0, 0, 4574984], [0, 0, 0, 4300179]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) .leafJointInward)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4145143], [0, 0, 0, 3590815], [0, 0, 0, 3036486], [0, 0, 0, 2482158], [0, 0, 0, 1927829]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 47360], [0, 0, 0, 601689], [0, 0, 0, 1156017]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 58056186659023488⟩), (true, ⟨false, 93001120438645148⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4141798], [0, 0, 0, 3592189], [0, 0, 0, 3042580], [0, 0, 0, 2492971], [0, 0, 0, 1943362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 31963], [0, 0, 0, 581572], [0, 0, 0, 1131181]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))

private theorem ok_b0_p44_44 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_45 : SlimCountTree1011 := .split 2 t_b0_p44_43 t_b0_p44_44

private theorem ok_b0_p44_45 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_45 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_43 ok_b0_p44_44

private def t_b0_p44_46 : SlimCountTree1011 := .split 1 t_b0_p44_42 t_b0_p44_45

private theorem ok_b0_p44_46 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_46 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨674, 8000⟩, lamU := ⟨1011, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨1011, 8000⟩, lamU := ⟨1348, 8000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_42 ok_b0_p44_45

private def t_b0_p44_47 : SlimCountTree1011 := .split 3 t_b0_p44_33 t_b0_p44_46

private theorem ok_b0_p44_47 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_47 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_33 ok_b0_p44_46

private def t_b0_p44_48 : SlimCountTree1011 := .split 1 t_b0_p44_28 t_b0_p44_47

private theorem ok_b0_p44_48 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_48 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 4000⟩, lamU := ⟨337, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 4000⟩, lamU := ⟨674, 4000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_28 ok_b0_p44_47

private def t_b0_p44_49 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 122962611715060949⟩), (true, ⟨false, 122962611715060949⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 126208623361238077⟩), (true, ⟨false, 126208623361238077⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101062796127196282⟩), (true, ⟨false, 74500478188916474⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79950946812479236⟩), (true, ⟨false, 105371855247815101⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 100170222355937352⟩), (true, ⟨false, 73422469455271699⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80050292131155140⟩), (true, ⟨false, 105061888211607834⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87302088910574944⟩), (true, ⟨false, 50893529678665108⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79883505102203682⟩), (true, ⟨false, 39558094143763786⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86244614043934589⟩), (true, ⟨false, 49613224030325729⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78754256099325960⟩), (true, ⟨false, 38216367259484889⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 89042317232162093⟩), (true, ⟨false, 52831715718015527⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59152774866854273⟩), (true, ⟨false, 94213763660615947⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 58751590112306661⟩), (true, ⟨false, 94368258627841875⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59152774866854273⟩), (true, ⟨false, 94213763660615947⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_49 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_50 : SlimCountTree1011 := .split 3 t_b0_p44_48 t_b0_p44_49

private theorem ok_b0_p44_50 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_50 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_48 ok_b0_p44_49

private def t_b0_p44_51 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p44_51 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 2000⟩, lamU := ⟨674, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ } t_b0_p44_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_52 : SlimCountTree1011 := .split 1 t_b0_p44_50 t_b0_p44_51

private theorem ok_b0_p44_52 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 5
      specTight_b0_p44.rootBoxShift t_b0_p44_52 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000⟩, lamU := ⟨337, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨337, 2000⟩, lamU := ⟨674, 2000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨74547, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_50 ok_b0_p44_51

private def t_b0_p44_53 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 62154726729446494⟩), (true, ⟨false, 62154726729446494⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49752410412143096⟩), (true, ⟨false, 17945627395129542⟩)], [(false, ⟨false, 49272903130725445⟩), (false, ⟨false, 49206248296123679⟩), (false, ⟨false, 49196912793701403⟩)], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 35175849302490976⟩), (true, ⟨false, 68107686501357446⟩)], [(true, ⟨false, 67944071724185727⟩), (true, ⟨false, 67932543753312873⟩), (true, ⟨false, 67931729923059141⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 41398224005897338⟩), (true, ⟨false, 74554805814214576⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 26080547745497573⟩), (true, ⟨false, 57655961877920733⟩)], [(true, ⟨false, 57538852830309901⟩), (true, ⟨false, 57529353248311663⟩), (true, ⟨false, 57528580030372019⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8210874], [0, 0, 0, 7691158], [0, 0, 0, 7171441], [0, 0, 0, 6651725], [0, 0, 0, 6132008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p44_53 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 6
      specTight_b0_p44.rootBoxShift t_b0_p44_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_54 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_54 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 7
      specTight_b0_p44.rootBoxShift t_b0_p44_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_55 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_55 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 8
      specTight_b0_p44.rootBoxShift t_b0_p44_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_56 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_56 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 9
      specTight_b0_p44.rootBoxShift t_b0_p44_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_57 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_57 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 10
      specTight_b0_p44.rootBoxShift t_b0_p44_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_58 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p44_58 :
    checkSlimSubtree1011Fast sqN_b0_p44 rc0_b0_p44 specTight_b0_p44 11
      specTight_b0_p44.rootBoxShift t_b0_p44_58 = true := by
  prawitz_kernel_rfl

private def roots_b0_p44 : List SlimCountTree1011 :=
  [t_b0_p44_1, t_b0_p44_2, t_b0_p44_3, t_b0_p44_4, t_b0_p44_15, t_b0_p44_52, t_b0_p44_53, t_b0_p44_54, t_b0_p44_55, t_b0_p44_56, t_b0_p44_57, t_b0_p44_58]

private theorem roots_b0_p44_ok :
    checkSlimCountForest1011Fast specTight_b0_p44 roots_b0_p44 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p44_eq rc0_b0_p44_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p44_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p44_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p44_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p44_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p44_15
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p44_52
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p44_53
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p44_54
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p44_55
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p44_56
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p44_57
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p44_58
    (by decide)))))))))))))

theorem b0_p44_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p44 P H) :
    Real.sqrt (spec_b0_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p44.n H - gaussianCDF (H / Real.sqrt (spec_b0_p44.n : ℝ))) ≤
      spec_b0_p44.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p44) (checkScalarTightSpec_sound tight_b0_p44_ok hyp) roots_b0_p44_ok

theorem b0_p44_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p44 P H) :
    Real.sqrt (spec_b0_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p44.n H - gaussianCDF (H / Real.sqrt (spec_b0_p44.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p44) (checkScalarTightSpec_sound tight_b0_p44_ok hyp) (by prawitz_kernel_rfl) roots_b0_p44_ok

end BerryEsseen.Data.Compact10To11.N11

end
