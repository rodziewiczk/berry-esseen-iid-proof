module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p52 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨404373, 1000000⟩, d0 := ⟨35623, 250000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨516461, 1000000⟩, outer1 := ⟨257319, 500000⟩,
    hMinus := ⟨1745537, 1000000⟩, hPlus := ⟨1745537, 1000000⟩,
    dCap := ⟨653677, 500000⟩,
    bCharge := ⟨226091, 1000000⟩, gCharge := ⟨7588241, 1000000⟩, hCharge := ⟨2673923, 1000000⟩,
    gapA := ⟨36409, 50000⟩, gapB := ⟨19769, 31250⟩,
    quads := [
    { a := ⟨false, 958897, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 31593, 250000⟩, ⟨false, 4179, 125000⟩)),
    useAlloc := true }

private def specTight_bn_p52 : FiniteCountSpec :=
  { spec_bn_p52 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨70448890, 1000000000⟩) }

private theorem tight_bn_p52_ok :
    checkScalarTightSpec spec_bn_p52 ⟨1002402242, 1000000000⟩ ⟨11, 10⟩
      (some ⟨70448890, 1000000000⟩) [⟨19779478, 1000000000⟩, ⟨18925512, 1000000000⟩, ⟨18881120, 1000000000⟩, ⟨18878809, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p52 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p52_eq :
    sqN_bn_p52 = sqrtCheckedF (DInterval.ofNat specTight_bn_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p52 : ProbSlabCache :=
  { n := 11, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 285020552188233⟩, ⟨false, 359296801405809⟩), (⟨false, 3535467700547662⟩, ⟨false, 4281620216752560⟩), (⟨false, 19934020013726170⟩, ⟨false, 23192109507409700⟩), (⟨false, 67436365578350340⟩, ⟨false, 75374355899081415⟩), (⟨false, 152090526623513610⟩, ⟨false, 163311104448009540⟩), (⟨false, 240108873946057578⟩, ⟨false, 247688508412814700⟩), (⟨false, 268329217447215540⟩, ⟨false, 270761070620022906⟩), (⟨false, 207635703977011860⟩, ⟨false, 218090224055641410⟩), (⟨false, 112469339654214840⟩, ⟨false, 122965764627117060⟩), (⟨false, 40613928208466470⟩, ⟨false, 46221173937852485⟩), (⟨false, 8799684445167726⟩, ⟨false, 10424349866834827⟩), (⟨false, 866635589296822⟩, ⟨false, 1068647084994672⟩)],
    cumHiTbl := [⟨false, 359296801405809⟩, ⟨false, 4640917018158369⟩, ⟨false, 27833026525568069⟩, ⟨false, 103207382424649484⟩, ⟨false, 266518486872659024⟩, ⟨false, 514206995285473724⟩, ⟨false, 782536212732689726⟩, ⟨false, 990171916709701916⟩, ⟨false, 1102641256363916921⟩, ⟨false, 1143255184572383446⟩, ⟨false, 1152054869017551194⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 320205985453070⟩, ⟨false, 320205985453072⟩⟩, ⟨⟨false, 4213236650698297⟩, ⟨false, 4213236650698310⟩⟩, ⟨⟨false, 25727353484948227⟩, ⟨false, 25727353484948350⟩⟩, ⟨⟨false, 97063635619566442⟩, ⟨false, 97063635619566730⟩⟩, ⟨⟨false, 254754364548722722⟩, ⟨false, 254754364548723340⟩⟩, ⟨⟨false, 498760018786469662⟩, ⟨false, 498760018786470742⟩⟩, ⟨⟨false, 768450478733453122⟩, ⟨false, 768450478733454664⟩⟩, ⟨⟨false, 981363999744229642⟩, ⟨false, 981363999744231514⟩⟩, ⟨⟨false, 1099026735039658702⟩, ⟨false, 1099026735039660739⟩⟩, ⟨⟨false, 1142376163832711502⟩, ⟨false, 1142376163832713594⟩⟩, ⟨⟨false, 1151958669144860018⟩, ⟨false, 1151958669144862132⟩⟩, ⟨⟨false, 1152921504606846232⟩, ⟨false, 1152921504606848348⟩⟩] }

private theorem rc0_bn_p52_eq :
    rc0_bn_p52 = buildProbSlabCache specTight_bn_p52.n
      specTight_bn_p52.rootBoxShift.pL specTight_bn_p52.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p52_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_1 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 0
      specTight_bn_p52.rootBoxShift t_bn_p52_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_2 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 1
      specTight_bn_p52.rootBoxShift t_bn_p52_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_3 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 2
      specTight_bn_p52.rootBoxShift t_bn_p52_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_4 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 3
      specTight_bn_p52.rootBoxShift t_bn_p52_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_5 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 4
      specTight_bn_p52.rootBoxShift t_bn_p52_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 121244104781195427⟩), (true, ⟨false, 121244104781195427⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p52_6 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨404373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_7 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_7 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_8 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84031973433879434⟩), (true, ⟨false, 53274579982928041⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70693752417443338⟩), (true, ⟨false, 99532460444413007⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81808518326713658⟩), (true, ⟨false, 50771383292074220⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74032676548176936⟩), (true, ⟨false, 38755933409425701⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 70693752417443338⟩), (true, ⟨false, 99532460444413007⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79509244784157581⟩), (true, ⟨false, 49148765938014715⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70260650604351175⟩), (true, ⟨false, 35110881572769306⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69390087246866815⟩), (true, ⟨false, 97205351991447765⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p52_8 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 8000000⟩, lamU := ⟨1213119, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_9 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64769559634554762⟩), (true, ⟨false, 25319132513699393⟩)], [(false, ⟨false, 64162431991822324⟩), (false, ⟨false, 64071249962609145⟩), (false, ⟨false, 64057464334219164⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54828868364296119⟩), (true, ⟨false, 12328708566752003⟩)], [(false, ⟨false, 52942024340451751⟩), (false, ⟨false, 52477100739468510⟩), (false, ⟨false, 52358712075915189⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63819043399621880⟩), (true, ⟨false, 24177468472923776⟩)], [(false, ⟨false, 62544506053974955⟩), (false, ⟨false, 62347032944719226⟩), (false, ⟨false, 62315960021136910⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64769559634554762⟩), (true, ⟨false, 25319132513699393⟩)], [(false, ⟨false, 64162431991822324⟩), (false, ⟨false, 64071249962609145⟩), (false, ⟨false, 64057464334219164⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54828868364296119⟩), (true, ⟨false, 12328708566752003⟩)], [(false, ⟨false, 52942024340451751⟩), (false, ⟨false, 52477100739468510⟩), (false, ⟨false, 52358712075915189⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61003163067435469⟩), (true, ⟨false, 21587593371518706⟩)], [(false, ⟨false, 60119712639084223⟩), (false, ⟨false, 59975471605407635⟩), (false, ⟨false, 59951647337697296⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50551420116812215⟩), (true, ⟨false, 8507263567950862⟩)], [(false, ⟨false, 48318117522503557⟩), (false, ⟨false, 47688974914519314⟩), (false, ⟨false, 47503472592908579⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5220189241062818⟩), (true, ⟨false, 57944864257868357⟩)], [(false, ⟨false, 5062354058161466⟩), (true, ⟨false, 56444318001875413⟩), (false, ⟨false, 4705679492012327⟩), (true, ⟨false, 56069948356240868⟩), (false, ⟨false, 4614616496261858⟩), (true, ⟨false, 55974372456722402⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43394861354256894⟩), (true, ⟨false, 83952262267762342⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p52_9 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 8000000⟩, lamU := ⟨1617492, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_10 : SlimCountTree1011 := .split 1 t_bn_p52_8 t_bn_p52_9

private theorem ok_bn_p52_10 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 8000000⟩, lamU := ⟨1213119, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 8000000⟩, lamU := ⟨1617492, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_8 ok_bn_p52_9

private def t_bn_p52_11 : SlimCountTree1011 := .split 3 t_bn_p52_7 t_bn_p52_10

private theorem ok_bn_p52_11 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_7 ok_bn_p52_10

private def t_bn_p52_12 : SlimCountTree1011 := .split 1 t_bn_p52_6 t_bn_p52_11

private theorem ok_bn_p52_12 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨404373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_6 ok_bn_p52_11

private def t_bn_p52_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 121244104781195427⟩), (true, ⟨false, 121244104781195427⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 85839897332864584⟩), (true, ⟨false, 55777403566192442⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72734887692742609⟩), (true, ⟨false, 100741627835525279⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5220189241062818⟩), (true, ⟨false, 57944864257868357⟩)], [(false, ⟨false, 5062354058161466⟩), (true, ⟨false, 56444318001875413⟩), (false, ⟨false, 4705679492012327⟩), (true, ⟨false, 56069948356240868⟩), (false, ⟨false, 4614616496261858⟩), (true, ⟨false, 55974372456722402⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p52_13 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_14 : SlimCountTree1011 := .split 3 t_bn_p52_12 t_bn_p52_13

private theorem ok_bn_p52_14 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_12 ok_bn_p52_13

private def t_bn_p52_15 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 0 (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p52_15 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_16 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36298739357725097⟩), (true, ⟨false, 81241042108405708⟩)], [(true, ⟨false, 81231290474772436⟩), (true, ⟨false, 81230209454322780⟩), (true, ⟨false, 81230088221477326⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p52_16 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_17 : SlimCountTree1011 := .split 3 t_bn_p52_15 t_bn_p52_16

private theorem ok_bn_p52_17 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_17 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_15 ok_bn_p52_16

private def t_bn_p52_18 : SlimCountTree1011 := .split 1 t_bn_p52_14 t_bn_p52_17

private theorem ok_bn_p52_18 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 5
      specTight_bn_p52.rootBoxShift t_bn_p52_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_14 ok_bn_p52_17

private def t_bn_p52_19 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 121244104781195427⟩), (true, ⟨false, 121244104781195427⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p52_19 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨404373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_20 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 81808518326713658⟩), (true, ⟨false, 50771383292074220⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74032676548176936⟩), (true, ⟨false, 38755933409425701⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68161588162083584⟩), (true, ⟨false, 97289521493075501⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63261307470695492⟩), (true, ⟨false, 95554653757299849⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79509244784157581⟩), (true, ⟨false, 49148765938014715⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70260650604351175⟩), (true, ⟨false, 35110881572769306⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66884001891021841⟩), (true, ⟨false, 94973600748867060⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61071993209891844⟩), (true, ⟨false, 92740474434059179⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p52_20 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 8000000⟩, lamU := ⟨1213119, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_21 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64769559634554762⟩), (true, ⟨false, 25319132513699393⟩)], [(false, ⟨false, 64162431991822324⟩), (false, ⟨false, 64071249962609145⟩), (false, ⟨false, 64057464334219164⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54828868364296119⟩), (true, ⟨false, 12328708566752003⟩)], [(false, ⟨false, 52942024340451751⟩), (false, ⟨false, 52477100739468510⟩), (false, ⟨false, 52358712075915189⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63819043399621880⟩), (true, ⟨false, 24177468472923776⟩)], [(false, ⟨false, 62544506053974955⟩), (false, ⟨false, 62347032944719226⟩), (false, ⟨false, 62315960021136910⟩)], (.ownSingle 11)⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 67564430532710731⟩), (true, ⟨false, 27913048284253771⟩)], [(false, ⟨false, 66572961394811425⟩), (false, ⟨false, 66430792683360704⟩), (false, ⟨false, 66410191664954223⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63819043399621880⟩), (true, ⟨false, 24177468472923776⟩)], [(false, ⟨false, 62544506053974955⟩), (false, ⟨false, 62347032944719226⟩), (false, ⟨false, 62315960021136910⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5220189241062818⟩), (true, ⟨false, 57944864257868357⟩)], [(false, ⟨false, 5062354058161466⟩), (true, ⟨false, 56444318001875413⟩), (false, ⟨false, 4705679492012327⟩), (true, ⟨false, 56069948356240868⟩), (false, ⟨false, 4614616496261858⟩), (true, ⟨false, 55974372456722402⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5220189241062818⟩), (true, ⟨false, 57944864257868357⟩)], [(false, ⟨false, 5062354058161466⟩), (true, ⟨false, 56444318001875413⟩), (false, ⟨false, 4705679492012327⟩), (true, ⟨false, 56069948356240868⟩), (false, ⟨false, 4614616496261858⟩), (true, ⟨false, 55974372456722402⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p52_21 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 8000000⟩, lamU := ⟨1617492, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_22 : SlimCountTree1011 := .split 1 t_bn_p52_20 t_bn_p52_21

private theorem ok_bn_p52_22 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 8000000⟩, lamU := ⟨1213119, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 8000000⟩, lamU := ⟨1617492, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_20 ok_bn_p52_21

private def t_bn_p52_23 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 84031973433879434⟩), (true, ⟨false, 53274579982928041⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70693752417443338⟩), (true, ⟨false, 99532460444413007⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81721498820236286⟩), (true, ⟨false, 51645759024265711⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69390087246866815⟩), (true, ⟨false, 97205351991447765⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54120522932944665⟩), (true, ⟨false, 91236960721100742⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6600753419989619⟩), (true, ⟨false, 60606642799550761⟩)], [(true, ⟨false, 59186537488077531⟩), (false, ⟨false, 6441188545636308⟩), (true, ⟨false, 58850865149012943⟩), (false, ⟨false, 6364160954152231⟩), (true, ⟨false, 58769914839909831⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52078898781529429⟩), (true, ⟨false, 88470081503769199⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5220189241062818⟩), (true, ⟨false, 57944864257868357⟩)], [(false, ⟨false, 5062354058161466⟩), (true, ⟨false, 56444318001875413⟩), (false, ⟨false, 4705679492012327⟩), (true, ⟨false, 56069948356240868⟩), (false, ⟨false, 4614616496261858⟩), (true, ⟨false, 55974372456722402⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p52_23 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_24 : SlimCountTree1011 := .split 3 t_bn_p52_22 t_bn_p52_23

private theorem ok_bn_p52_24 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_22 ok_bn_p52_23

private def t_bn_p52_25 : SlimCountTree1011 := .split 1 t_bn_p52_19 t_bn_p52_24

private theorem ok_bn_p52_25 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨404373, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 4000000⟩, lamU := ⟨808746, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_19 ok_bn_p52_24

private def t_bn_p52_26 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 121244104781195427⟩), (true, ⟨false, 121244104781195427⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p52_26 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_27 : SlimCountTree1011 := .split 3 t_bn_p52_25 t_bn_p52_26

private theorem ok_bn_p52_27 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_25 ok_bn_p52_26

private def t_bn_p52_28 : SlimCountTree1011 :=
  (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 0 (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)))

private theorem ok_bn_p52_28 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 4000000⟩, lamU := ⟨1213119, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_29 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p52_29 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 4000000⟩, lamU := ⟨1617492, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_30 : SlimCountTree1011 := .split 1 t_bn_p52_28 t_bn_p52_29

private theorem ok_bn_p52_30 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨808746, 4000000⟩, lamU := ⟨1213119, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨1213119, 4000000⟩, lamU := ⟨1617492, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_28 ok_bn_p52_29

private def t_bn_p52_31 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36298739357725097⟩), (true, ⟨false, 81241042108405708⟩)], [(true, ⟨false, 81231290474772436⟩), (true, ⟨false, 81230209454322780⟩), (true, ⟨false, 81230088221477326⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_bn_p52_31 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_32 : SlimCountTree1011 := .split 3 t_bn_p52_30 t_bn_p52_31

private theorem ok_bn_p52_32 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ } t_bn_p52_32 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_30 ok_bn_p52_31

private def t_bn_p52_33 : SlimCountTree1011 := .split 1 t_bn_p52_27 t_bn_p52_32

private theorem ok_bn_p52_33 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 6
      specTight_bn_p52.rootBoxShift t_bn_p52_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨404373, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ }) (rBox := { pL := ⟨52, 100⟩, pU := ⟨53, 100⟩, lamL := ⟨404373, 2000000⟩, lamU := ⟨808746, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨35623, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p52_27 ok_bn_p52_32

private def t_bn_p52_34 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 121244104781195427⟩), (true, ⟨false, 121244104781195427⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68383804376841718⟩), (true, ⟨false, 28687563582544815⟩)], [(false, ⟨false, 67394865918733429⟩), (false, ⟨false, 67256325562540836⟩), (false, ⟨false, 67236711136847356⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58092612977742331⟩), (true, ⟨false, 94447474990752644⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34529939143669757⟩), (true, ⟨false, 80025642219649112⟩)], [(true, ⟨false, 79920059513799217⟩), (true, ⟨false, 79908107899740971⟩), (true, ⟨false, 79906753657159922⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32881346413246611⟩), (true, ⟨false, 77511248195770500⟩)], [(true, ⟨false, 77328088494682316⟩), (true, ⟨false, 77306853273424115⟩), (true, ⟨false, 77304389260058777⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36298739357725097⟩), (true, ⟨false, 81241042108405708⟩)], [(true, ⟨false, 81231290474772436⟩), (true, ⟨false, 81230209454322780⟩), (true, ⟨false, 81230088221477326⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p52_34 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 7
      specTight_bn_p52.rootBoxShift t_bn_p52_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_35 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_35 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 8
      specTight_bn_p52.rootBoxShift t_bn_p52_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_36 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_36 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 9
      specTight_bn_p52.rootBoxShift t_bn_p52_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_37 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_37 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 10
      specTight_bn_p52.rootBoxShift t_bn_p52_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p52_38 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p52_38 :
    checkSlimSubtree1011Fast sqN_bn_p52 rc0_bn_p52 specTight_bn_p52 11
      specTight_bn_p52.rootBoxShift t_bn_p52_38 = true := by
  prawitz_kernel_rfl

private def roots_bn_p52 : List SlimCountTree1011 :=
  [t_bn_p52_1, t_bn_p52_2, t_bn_p52_3, t_bn_p52_4, t_bn_p52_5, t_bn_p52_18, t_bn_p52_33, t_bn_p52_34, t_bn_p52_35, t_bn_p52_36, t_bn_p52_37, t_bn_p52_38]

private theorem roots_bn_p52_ok :
    checkSlimCountForest1011Fast specTight_bn_p52 roots_bn_p52 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p52_eq rc0_bn_p52_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p52_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p52_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p52_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p52_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p52_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p52_18
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p52_33
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p52_34
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p52_35
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p52_36
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p52_37
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p52_38
    (by decide)))))))))))))

theorem bn_p52_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p52 P H) :
    Real.sqrt (spec_bn_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p52.n H - gaussianCDF (H / Real.sqrt (spec_bn_p52.n : ℝ))) ≤
      spec_bn_p52.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p52) (checkScalarTightSpec_sound tight_bn_p52_ok hyp) roots_bn_p52_ok

theorem bn_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p52 P H) :
    Real.sqrt (spec_bn_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p52.n H - gaussianCDF (H / Real.sqrt (spec_bn_p52.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p52) (checkScalarTightSpec_sound tight_bn_p52_ok hyp) (by prawitz_kernel_rfl) roots_bn_p52_ok

end BerryEsseen.Data.Compact10To11.N11

end
