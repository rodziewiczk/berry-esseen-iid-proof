module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_bn_p53 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    lamMax := ⟨177331, 500000⟩, d0 := ⟨133931, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨21, 10⟩, rPos := ⟨19, 10⟩,
    outer0 := ⟨278589, 500000⟩, outer1 := ⟨523637, 1000000⟩,
    hMinus := ⟨50489, 31250⟩, hPlus := ⟨50489, 31250⟩,
    dCap := ⟨1315481, 1000000⟩,
    bCharge := ⟨17081, 62500⟩, gCharge := ⟨7781543, 1000000⟩, hCharge := ⟨587707, 200000⟩,
    gapA := ⟨764687, 1000000⟩, gapB := ⟨25229, 40000⟩,
    quads := [
    { a := ⟨false, 876967, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 28987, 200000⟩, ⟨false, 463, 31250⟩)),
    useAlloc := true }

private def specTight_bn_p53 : FiniteCountSpec :=
  { spec_bn_p53 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨69318125, 1000000000⟩) }

private theorem tight_bn_p53_ok :
    checkScalarTightSpec spec_bn_p53 ⟨1005411372, 1000000000⟩ ⟨11, 10⟩
      (some ⟨69318125, 1000000000⟩) [⟨19317898, 1000000000⟩, ⟨18541551, 1000000000⟩, ⟨18502999, 1000000000⟩, ⟨18501082, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p53 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_bn_p53_eq :
    sqN_bn_p53 = sqrtCheckedF (DInterval.ofNat specTight_bn_p53.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p53 : ProbSlabCache :=
  { n := 10, pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    massTbl := [(⟨false, 489077920143898⟩, ⟨false, 606426706783478⟩), (⟨false, 5741349497341410⟩, ⟨false, 6838428821175390⟩), (⟨false, 30329302779434025⟩, ⟨false, 34701388805326140⟩), (⟨false, 94943904353010840⟩, ⟨false, 104350275556441680⟩), (⟨false, 195047803507815720⟩, ⟨false, 205925277826807770⟩), (⟨false, 274762992767531688⟩, ⟨false, 278656333399680516⟩), (⟨false, 261857901953600190⟩, ⟨false, 268789884229107360⟩), (⟨false, 168735183021772680⟩, ⟨false, 180306257743749000⟩), (⟨false, 71353441756547505⟩, ⟨false, 79373950419802590⟩), (⟨false, 17880531504004810⟩, ⟨false, 20706247935600670⟩), (⟨false, 2016315254706926⟩, ⟨false, 2430733453309644⟩)],
    cumHiTbl := [⟨false, 606426706783478⟩, ⟨false, 7444855527958868⟩, ⟨false, 42146244333285008⟩, ⟨false, 146496519889726688⟩, ⟨false, 352421797716534458⟩, ⟨false, 631078131116214974⟩, ⟨false, 892936033069815374⟩, ⟨false, 1061671216091588294⟩, ⟨false, 1133024657848135889⟩, ⟨false, 1150905189352140719⟩, ⟨false, 1152921504606847647⟩],
    cdfMidTbl := [⟨⟨false, 544915634566644⟩, ⟨false, 544915634566645⟩⟩, ⟨⟨false, 6814375086032324⟩, ⟨false, 6814375086032355⟩⟩, ⟨⟨false, 39273995794427279⟩, ⟨false, 39273995794427355⟩⟩, ⟨⟨false, 138863369724126479⟩, ⟨false, 138863369724126675⟩⟩, ⟨⟨false, 339380684437418699⟩, ⟨false, 339380684437419105⟩⟩, ⟨⟨false, 616223944751254439⟩, ⟨false, 616223944751255097⟩⟩, ⟨⟨false, 881656102937458889⟩, ⟨false, 881656102937459757⟩⟩, ⟨⟨false, 1056164495723473529⟩, ⟨false, 1056164495723474517⟩⟩, ⟨⟨false, 1131456423256149179⟩, ⟨false, 1131456423256150257⟩⟩, ⟨⟨false, 1150706689076928859⟩, ⟨false, 1150706689076929957⟩⟩, ⟨⟨false, 1152921504606846521⟩, ⟨false, 1152921504606847621⟩⟩] }

private theorem rc0_bn_p53_eq :
    rc0_bn_p53 = buildProbSlabCache specTight_bn_p53.n
      specTight_bn_p53.rootBoxShift.pL specTight_bn_p53.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p53_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_1 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 0
      specTight_bn_p53.rootBoxShift t_bn_p53_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_2 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 1
      specTight_bn_p53.rootBoxShift t_bn_p53_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_3 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 2
      specTight_bn_p53.rootBoxShift t_bn_p53_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_4 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 3
      specTight_bn_p53.rootBoxShift t_bn_p53_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 63211255412230484⟩), (true, ⟨false, 26132760498701488⟩)], [(false, ⟨false, 62369440536210018⟩), (false, ⟨false, 62245721856007439⟩), (false, ⟨false, 62227352327174485⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35903650258068623⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) .leafJointInward)))

private theorem ok_bn_p53_5 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 4
      specTight_bn_p53.rootBoxShift t_bn_p53_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 115582881895423614⟩), (true, ⟨false, 115582881895423614⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 115582881895423614⟩), (true, ⟨false, 115582881895423614⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 78005531838212932⟩), (true, ⟨false, 49491713549546093⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69031769693777091⟩), (true, ⟨false, 35956025075855080⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69532684716155563⟩), (true, ⟨false, 95916856474220269⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63211255412230484⟩), (true, ⟨false, 26132760498701488⟩)], [(false, ⟨false, 62369440536210018⟩), (false, ⟨false, 62245721856007439⟩), (false, ⟨false, 62227352327174485⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59664953773938830⟩), (true, ⟨false, 22880939696208549⟩)], [(false, ⟨false, 59153062083693137⟩), (false, ⟨false, 59071755378141605⟩), (false, ⟨false, 59058747912941841⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49431872995537958⟩), (true, ⟨false, 10234672479092978⟩)], [(false, ⟨false, 47730070237803423⟩), (false, ⟨false, 47263999160421879⟩), (false, ⟨false, 47131791528195082⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 58265566297536710⟩), (true, ⟨false, 21393825045065884⟩)], [(false, ⟨false, 57135368565191562⟩), (false, ⟨false, 56947525166224565⟩), (false, ⟨false, 56915804779951203⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52595082500575459⟩), (true, ⟨false, 87456100405128883⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52595082500575459⟩), (true, ⟨false, 87456100405128883⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7683487941219513⟩), (true, ⟨false, 58473505372270667⟩)], [(true, ⟨false, 57336935079728541⟩), (true, ⟨false, 57075661059126926⟩), (true, ⟨false, 57014596523397953⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50200553722368554⟩), (true, ⟨false, 84359603476581900⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5920222031489601⟩), (true, ⟨false, 55441416384797366⟩)], [(true, ⟨false, 54190543962223554⟩), (false, ⟨false, 5911624640267169⟩), (true, ⟨false, 53883258736702942⟩), (false, ⟨false, 5838001072516953⟩), (true, ⟨false, 53806235986721355⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 80141663139529804⟩), (true, ⟨false, 51844644995134179⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69532684716155563⟩), (true, ⟨false, 95916856474220269⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 76274268308458933⟩), (true, ⟨false, 48059961139654904⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68165141361122288⟩), (true, ⟨false, 93418691983799116⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 62359862070973145⟩), (true, ⟨false, 25334518683869635⟩)], [(false, ⟨false, 61512099872552221⟩), (false, ⟨false, 61384242061057745⟩), (false, ⟨false, 61364753184967092⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58265566297536710⟩), (true, ⟨false, 21393825045065884⟩)], [(false, ⟨false, 57135368565191562⟩), (false, ⟨false, 56947525166224565⟩), (false, ⟨false, 56915804779951203⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 59664953773938830⟩), (true, ⟨false, 22880939696208549⟩)], [(false, ⟨false, 59153062083693137⟩), (false, ⟨false, 59071755378141605⟩), (false, ⟨false, 59058747912941841⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49431872995537958⟩), (true, ⟨false, 10234672479092978⟩)], [(false, ⟨false, 47730070237803423⟩), (false, ⟨false, 47263999160421879⟩), (false, ⟨false, 47131791528195082⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55529676135630509⟩), (true, ⟨false, 18937074466023617⟩)], [(false, ⟨false, 54742019630154543⟩), (false, ⟨false, 54603017680069996⟩), (false, ⟨false, 54578187153976733⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44598279328065787⟩), (true, ⟨false, 6218305978833093⟩)], [(false, ⟨false, 42540985769414306⟩), (false, ⟨false, 41868665579796507⟩), (false, ⟨false, 41637299286932568⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52595082500575459⟩), (true, ⟨false, 87456100405128883⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7683487941219513⟩), (true, ⟨false, 58473505372270667⟩)], [(true, ⟨false, 57336935079728541⟩), (true, ⟨false, 57075661059126926⟩), (true, ⟨false, 57014596523397953⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50200553722368554⟩), (true, ⟨false, 84359603476581900⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5920222031489601⟩), (true, ⟨false, 55441416384797366⟩)], [(true, ⟨false, 54190543962223554⟩), (false, ⟨false, 5911624640267169⟩), (true, ⟨false, 53883258736702942⟩), (false, ⟨false, 5838001072516953⟩), (true, ⟨false, 53806235986721355⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52595082500575459⟩), (true, ⟨false, 87456100405128883⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44282515931622476⟩), (true, ⟨false, 83216733671086922⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50200553722368554⟩), (true, ⟨false, 84359603476581900⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42020210108487820⟩), (true, ⟨false, 80150980835050743⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))))

private theorem ok_bn_p53_6 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ } t_bn_p53_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 115582881895423614⟩), (true, ⟨false, 115582881895423614⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63211255412230484⟩), (true, ⟨false, 26132760498701488⟩)], [(false, ⟨false, 62369440536210018⟩), (false, ⟨false, 62245721856007439⟩), (false, ⟨false, 62227352327174485⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))

private theorem ok_bn_p53_7 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ } t_bn_p53_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_8 : SlimCountTree1011 := .split 3 t_bn_p53_6 t_bn_p53_7

private theorem ok_bn_p53_8 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ } t_bn_p53_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_6 ok_bn_p53_7

private def t_bn_p53_9 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 35903650258068623⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward)) (.split 2 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35903650258068623⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p53_9 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨177331, 1000000⟩, lamU := ⟨354662, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ } t_bn_p53_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_10 : SlimCountTree1011 := .split 1 t_bn_p53_8 t_bn_p53_9

private theorem ok_bn_p53_10 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 5
      specTight_bn_p53.rootBoxShift t_bn_p53_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨177331, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ }) (rBox := { pL := ⟨53, 100⟩, pU := ⟨54, 100⟩, lamL := ⟨177331, 1000000⟩, lamU := ⟨354662, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨133931, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p53_8 ok_bn_p53_9

private def t_bn_p53_11 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 115582881895423614⟩), (true, ⟨false, 115582881895423614⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 115582881895423614⟩), (true, ⟨false, 115582881895423614⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63211255412230484⟩), (true, ⟨false, 26132760498701488⟩)], [(false, ⟨false, 62369440536210018⟩), (false, ⟨false, 62245721856007439⟩), (false, ⟨false, 62227352327174485⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63211255412230484⟩), (true, ⟨false, 26132760498701488⟩)], [(false, ⟨false, 62369440536210018⟩), (false, ⟨false, 62245721856007439⟩), (false, ⟨false, 62227352327174485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52595082500575459⟩), (true, ⟨false, 87456100405128883⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7683487941219513⟩), (true, ⟨false, 58473505372270667⟩)], [(true, ⟨false, 57336935079728541⟩), (true, ⟨false, 57075661059126926⟩), (true, ⟨false, 57014596523397953⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50200553722368554⟩), (true, ⟨false, 84359603476581900⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5920222031489601⟩), (true, ⟨false, 55441416384797366⟩)], [(true, ⟨false, 54190543962223554⟩), (false, ⟨false, 5911624640267169⟩), (true, ⟨false, 53883258736702942⟩), (false, ⟨false, 5838001072516953⟩), (true, ⟨false, 53806235986721355⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56384094535303095⟩), (true, ⟨false, 90568215383995569⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.split 3 (.split 1 (.split 3 (.split 2 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 .leafJointInward (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 35903650258068623⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 35903650258068623⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p53_11 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 6
      specTight_bn_p53.rootBoxShift t_bn_p53_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_12 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 7
      specTight_bn_p53.rootBoxShift t_bn_p53_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_13 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_13 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 8
      specTight_bn_p53.rootBoxShift t_bn_p53_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_14 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_14 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 9
      specTight_bn_p53.rootBoxShift t_bn_p53_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p53_15 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p53_15 :
    checkSlimSubtree1011Fast sqN_bn_p53 rc0_bn_p53 specTight_bn_p53 10
      specTight_bn_p53.rootBoxShift t_bn_p53_15 = true := by
  prawitz_kernel_rfl

private def roots_bn_p53 : List SlimCountTree1011 :=
  [t_bn_p53_1, t_bn_p53_2, t_bn_p53_3, t_bn_p53_4, t_bn_p53_5, t_bn_p53_10, t_bn_p53_11, t_bn_p53_12, t_bn_p53_13, t_bn_p53_14, t_bn_p53_15]

private theorem roots_bn_p53_ok :
    checkSlimCountForest1011Fast specTight_bn_p53 roots_bn_p53 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p53_eq rc0_bn_p53_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p53_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p53_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p53_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p53_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p53_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p53_10
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p53_11
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p53_12
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p53_13
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p53_14
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p53_15
    (by decide))))))))))))

theorem bn_p53_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p53 P H) :
    Real.sqrt (spec_bn_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p53.n H - gaussianCDF (H / Real.sqrt (spec_bn_p53.n : ℝ))) ≤
      spec_bn_p53.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p53) (checkScalarTightSpec_sound tight_bn_p53_ok hyp) roots_bn_p53_ok

theorem bn_p53_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p53 P H) :
    Real.sqrt (spec_bn_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p53.n H - gaussianCDF (H / Real.sqrt (spec_bn_p53.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p53) (checkScalarTightSpec_sound tight_bn_p53_ok hyp) (by prawitz_kernel_rfl) roots_bn_p53_ok

end BerryEsseen.Data.Compact10To11.N10

end
