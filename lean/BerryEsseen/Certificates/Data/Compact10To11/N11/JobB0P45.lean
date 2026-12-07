module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p45 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    lamMax := ⟨66687, 200000⟩, d0 := ⟨143063, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨106463, 250000⟩, outer1 := ⟨245207, 500000⟩,
    hMinus := ⟨790987, 500000⟩, hPlus := ⟨790987, 500000⟩,
    dCap := ⟨223921, 200000⟩,
    bCharge := ⟨10853, 500000⟩, gCharge := ⟨1918567, 250000⟩, hCharge := ⟨32927, 10000⟩,
    gapA := ⟨298419, 500000⟩, gapB := ⟨384969, 500000⟩,
    quads := [
    { a := ⟨false, 127859, 200000⟩, fPlus := ⟨false, 426873, 1000000⟩, fMinus := ⟨false, 518293, 1000000⟩, qBudget := ⟨90917, 250000⟩ },
    { a := ⟨false, 88609, 125000⟩, fPlus := ⟨false, 426873, 1000000⟩, fMinus := ⟨false, 518293, 1000000⟩, qBudget := ⟨236321, 500000⟩ },
    { a := ⟨false, 1279, 2000⟩, fPlus := ⟨false, 53359, 125000⟩, fMinus := ⟨false, 129607, 250000⟩, qBudget := ⟨36391, 100000⟩ },
    { a := ⟨false, 354559, 500000⟩, fPlus := ⟨false, 53359, 125000⟩, fMinus := ⟨false, 129607, 250000⟩, qBudget := ⟨236453, 500000⟩ },
    { a := ⟨false, 68327, 125000⟩, fPlus := ⟨false, 426829, 1000000⟩, fMinus := ⟨false, 523527, 1000000⟩, qBudget := ⟨373057, 1000000⟩ },
    { a := ⟨false, 9512, 15625⟩, fPlus := ⟨false, 426829, 1000000⟩, fMinus := ⟨false, 523527, 1000000⟩, qBudget := ⟨60359, 125000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 427, 40000⟩, ⟨false, 157771, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p45 : FiniteCountSpec :=
  { spec_b0_p45 with rhoLo := ⟨1009636021, 1000000000⟩, thetaHiOpt := (some ⟨54650327, 1000000000⟩) }

private theorem tight_b0_p45_ok :
    checkScalarTightSpec spec_b0_p45 ⟨1009636021, 1000000000⟩ ⟨1009636021, 1000000000⟩
      (some ⟨54650327, 1000000000⟩) [⟨15002499, 1000000000⟩, ⟨14338741, 1000000000⟩, ⟨14309202, 1000000000⟩, ⟨14307886, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p45 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p45_eq :
    sqN_b0_p45 = sqrtCheckedF (DInterval.ofNat specTight_b0_p45.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p45 : ProbSlabCache :=
  { n := 11, pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    massTbl := [(⟨false, 1312596064787206⟩, ⟨false, 1606161916810192⟩), (⟨false, 12299511273746785⟩, ⟨false, 14455457251291738⟩), (⟨false, 52386807277069650⟩, ⟨false, 59135961482557080⟩), (⟨false, 133877396374733550⟩, ⟨false, 145151905457185605⟩), (⟨false, 228087416045842320⟩, ⟨false, 237521299839030900⟩), (⟨false, 272015362839856482⟩, ⟨false, 272194723809946014⟩), (⟨false, 222602606626000524⟩, ⟨false, 231716790567285408⟩), (⟨false, 130092432443766540⟩, ⟨false, 140991697964221500⟩), (⟨false, 53219631454268070⟩, ⟨false, 60052019503279485⟩), (⟨false, 14514444942073120⟩, ⟨false, 17051808007104090⟩), (⟨false, 2375090990521051⟩, ⟨false, 2905122845654777⟩), (⟨false, 176659660451979⟩, ⟨false, 224975843266195⟩)],
    cumHiTbl := [⟨false, 1606161916810192⟩, ⟨false, 16061619168101930⟩, ⟨false, 75197580650659010⟩, ⟨false, 220349486107844615⟩, ⟨false, 457870785946875515⟩, ⟨false, 729940638489765455⟩, ⟨false, 952543245115766441⟩, ⟨false, 1082635677559533311⟩, ⟨false, 1135855309013801546⟩, ⟨false, 1150369753955874721⟩, ⟨false, 1152744844946395794⟩, ⟨false, 1152921504606847774⟩],
    cdfMidTbl := [⟨⟨false, 1452650924673802⟩, ⟨false, 1452650924673804⟩⟩, ⟨⟨false, 14793050700806605⟩, ⟨false, 14793050700806629⟩⟩, ⟨⟨false, 70480040592003170⟩, ⟨false, 70480040592003249⟩⟩, ⟨⟨false, 209952960227752430⟩, ⟨false, 209952960227752674⟩⟩, ⟨⟨false, 442834348977352130⟩, ⟨false, 442834348977352704⟩⟩, ⟨⟨false, 715027825369086104⟩, ⟨false, 715027825369087140⟩⟩, ⟨⟨false, 942271920338331920⟩, ⟨false, 942271920338333418⟩⟩, ⟨⟨false, 1077784454035588460⟩, ⟨false, 1077784454035590288⟩⟩, ⟨⟨false, 1134351612597287300⟩, ⟨false, 1134351612597289293⟩⟩, ⟨⟨false, 1150093543573172865⟩, ⟨false, 1150093543573174968⟩⟩, ⟨⟨false, 1152722012781990460⟩, ⟨false, 1152722012781992574⟩⟩, ⟨⟨false, 1152921504606846507⟩, ⟨false, 1152921504606848623⟩⟩] }

private theorem rc0_b0_p45_eq :
    rc0_b0_p45 = buildProbSlabCache specTight_b0_p45.n
      specTight_b0_p45.rootBoxShift.pL specTight_b0_p45.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_1 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 0
      specTight_b0_p45.rootBoxShift t_b0_p45_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_2 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 1
      specTight_b0_p45.rootBoxShift t_b0_p45_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_3 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 2
      specTight_b0_p45.rootBoxShift t_b0_p45_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_4 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 3
      specTight_b0_p45.rootBoxShift t_b0_p45_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93371424660557402⟩), (true, ⟨false, 93371424660557402⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 58755418045425779⟩), (true, ⟨false, 25350166777563728⟩)], [(false, ⟨false, 58183570108309068⟩), (false, ⟨false, 58118715981289006⟩), (false, ⟨false, 58111313276545811⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47525370744764579⟩), (true, ⟨false, 15019863352528974⟩)], [(false, ⟨false, 46960903389142909⟩), (false, ⟨false, 46877145401908661⟩), (false, ⟨false, 46864593950438161⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 22471309231956156⟩), (true, ⟨false, 55568815673339125⟩)], [(true, ⟨false, 55457777747295338⟩), (true, ⟨false, 55448568065182834⟩), (true, ⟨false, 55447802879627850⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 32663592993196875⟩), (true, ⟨false, 66577617067052769⟩)], [(true, ⟨false, 66416301942540660⟩), (true, ⟨false, 66405061309517767⟩), (true, ⟨false, 66404283951198244⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25027098162768842⟩), (true, ⟨false, 57572385252003297⟩)], [(true, ⟨false, 57455025673491885⟩), (true, ⟨false, 57445721244452708⟩), (true, ⟨false, 57444984636639314⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85119930602979528⟩), (true, ⟨false, 48993594304299864⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 50410485869266696⟩), (true, ⟨false, 85056597339031894⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58704756428849611⟩), (true, ⟨false, 94209408140464245⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))) .leafJointInward)

private theorem ok_b0_p45_5 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 4
      specTight_b0_p45.rootBoxShift t_b0_p45_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_6 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p45_6 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_7 : SlimCountTree1011 :=
  (.leaf ⟨⟨[(false, ⟨false, 120351911072435311⟩), (true, ⟨false, 120351911072435311⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)

private theorem ok_b0_p45_7 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p45_8 : ProbSlabCache :=
  { n := 11, pL := ⟨90, 200⟩, pU := ⟨91, 200⟩,
    massTbl := [(⟨false, 1452650924673802⟩, ⟨false, 1606161916810192⟩), (⟨false, 13340399776132803⟩, ⟨false, 14455457251291738⟩), (⟨false, 55686989891196565⟩, ⟨false, 59135961482557080⟩), (⟨false, 139472919635749260⟩, ⟨false, 145151905457185605⟩), (⟨false, 232881388749599700⟩, ⟨false, 237521299839030900⟩), (⟨false, 272069852542889478⟩, ⟨false, 272194723809946014⟩), (⟨false, 222602606626000524⟩, ⟨false, 227244094969246278⟩), (⟨false, 130092432443766540⟩, ⟨false, 135512533697256870⟩), (⟨false, 53219631454268070⟩, ⟨false, 56567158561699005⟩), (⟨false, 14514444942073120⟩, ⟨false, 15741930975885675⟩), (⟨false, 2375090990521051⟩, ⟨false, 2628469208817606⟩), (⟨false, 176659660451979⟩, ⟨false, 199491824856049⟩)],
    cumHiTbl := [⟨false, 1606161916810192⟩, ⟨false, 16061619168101930⟩, ⟨false, 75197580650659010⟩, ⟨false, 220349486107844615⟩, ⟨false, 457870785946875515⟩, ⟨false, 729940638489765455⟩, ⟨false, 952543245115766441⟩, ⟨false, 1082635677559533311⟩, ⟨false, 1135855309013801546⟩, ⟨false, 1150369753955874721⟩, ⟨false, 1152744844946395794⟩, ⟨false, 1152921504606847774⟩],
    cdfMidTbl := [⟨⟨false, 1527654340922529⟩, ⟨false, 1527654340922531⟩⟩, ⟨⟨false, 15416055221181687⟩, ⟨false, 15416055221181700⟩⟩, ⟨⟨false, 72808762055129337⟩, ⟨false, 72808762055129405⟩⟩, ⟨⟨false, 215111226944780337⟩, ⟨false, 215111226944780570⟩⟩, ⟨⟨false, 450332652926760687⟩, ⟨false, 450332652926761250⟩⟩, ⟨⟨false, 722502101985362397⟩, ⟨false, 722502101985363422⟩⟩, ⟨⟨false, 947445801892243275⟩, ⟨false, 947445801892244762⟩⟩, ⟨⟨false, 1080240354022528485⟩, ⟨false, 1080240354022530302⟩⟩, ⟨⟨false, 1135116641546687355⟩, ⟨false, 1135116641546689337⟩⟩, ⟨⟨false, 1150234766420161835⟩, ⟨false, 1150234766420163927⟩⟩, ⟨⟨false, 1152733744138973596⟩, ⟨false, 1152733744138975710⟩⟩, ⟨⟨false, 1152921504606846128⟩, ⟨false, 1152921504606848243⟩⟩] }

private theorem pc_b0_p45_8_eq :
    pc_b0_p45_8 = buildProbSlabCache specTight_b0_p45.n ⟨90, 200⟩ ⟨91, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_9 : ProbSlabCache :=
  { n := 11, pL := ⟨91, 200⟩, pU := ⟨92, 200⟩,
    massTbl := [(⟨false, 1312596064787206⟩, ⟨false, 1452650924673804⟩), (⟨false, 12299511273746785⟩, ⟨false, 13340399776132825⟩), (⟨false, 52386807277069650⟩, ⟨false, 55686989891196620⟩), (⟨false, 133877396374733550⟩, ⟨false, 139472919635749425⟩), (⟨false, 228087416045842320⟩, ⟨false, 232881388749600030⟩), (⟨false, 272015362839856482⟩, ⟨false, 272193476391734436⟩), (⟨false, 227244094969245816⟩, ⟨false, 231716790567285408⟩), (⟨false, 135512533697256540⟩, ⟨false, 140991697964221500⟩), (⟨false, 56567158561698840⟩, ⟨false, 60052019503279485⟩), (⟨false, 15741930975885565⟩, ⟨false, 17051808007104090⟩), (⟨false, 2628469208817595⟩, ⟨false, 2905122845654777⟩), (⟨false, 199491824856047⟩, ⟨false, 224975843266195⟩)],
    cumHiTbl := [⟨false, 1452650924673804⟩, ⟨false, 14793050700806629⟩, ⟨false, 70480040592003249⟩, ⟨false, 209952960227752674⟩, ⟨false, 442834348977352704⟩, ⟨false, 715027825369087140⟩, ⟨false, 942271920338333418⟩, ⟨false, 1077784454035590288⟩, ⟨false, 1134351612597289293⟩, ⟨false, 1150093543573174968⟩, ⟨false, 1152722012781992574⟩, ⟨false, 1152921504606848623⟩],
    cdfMidTbl := [⟨⟨false, 1381010267795447⟩, ⟨false, 1381010267795449⟩⟩, ⟨⟨false, 14191948834948602⟩, ⟨false, 14191948834948626⟩⟩, ⟨⟨false, 68210422516723402⟩, ⟨false, 68210422516723536⟩⟩, ⟨⟨false, 204874671601029367⟩, ⟨false, 204874671601029666⟩⟩, ⟨⟨false, 435377506462116727⟩, ⟨false, 435377506462117356⟩⟩, ⟨⟨false, 707519563104561793⟩, ⟨false, 707519563104562884⟩⟩, ⟨⟨false, 937021850503490029⟩, ⟨false, 937021850503491582⟩⟩, ⟨⟨false, 1075267138831349929⟩, ⟨false, 1075267138831351812⟩⟩, ⟨⟨false, 1133559506951161909⟩, ⟨false, 1133559506951163957⟩⟩, ⟨⟨false, 1149945840846592914⟩, ⟨false, 1149945840846595017⟩⟩, ⟨⟨false, 1152709618821582649⟩, ⟨false, 1152709618821584774⟩⟩, ⟨⟨false, 1152921504606845792⟩, ⟨false, 1152921504606847919⟩⟩] }

private theorem pc_b0_p45_9_eq :
    pc_b0_p45_9 = buildProbSlabCache specTight_b0_p45.n ⟨91, 200⟩ ⟨92, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_10 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 105824892458426383⟩), (true, ⟨false, 105824892458426383⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6667815], [0, 0, 0, 6236489], [0, 0, 0, 5805163], [0, 0, 0, 5373837], [0, 0, 0, 4942512]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 106585032103798543⟩), (true, ⟨false, 106585032103798543⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 102806554301483473⟩), (true, ⟨false, 102806554301483473⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6699071], [0, 0, 0, 6269373], [0, 0, 0, 5839675], [0, 0, 0, 5409977], [0, 0, 0, 4980278]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 104293750661242092⟩), (true, ⟨false, 104293750661242092⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104630242278876698⟩), (true, ⟨false, 104630242278876698⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 109906017009131089⟩), (true, ⟨false, 109906017009131089⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 115187938095137927⟩), (true, ⟨false, 115187938095137927⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 115919082808145034⟩), (true, ⟨false, 115919082808145034⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 117496695378308080⟩), (true, ⟨false, 117496695378308080⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118245342721931504⟩), (true, ⟨false, 118245342721931504⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 111935159599348759⟩), (true, ⟨false, 111935159599348759⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p45_10 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_8 specTight_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_11 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105996627215455197⟩), (true, ⟨false, 105996627215455197⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106338297989318530⟩), (true, ⟨false, 106338297989318530⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 107579521989848873⟩), (true, ⟨false, 107579521989848873⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 107926210630780702⟩), (true, ⟨false, 107926210630780702⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 112737567751729000⟩), (true, ⟨false, 112737567751729000⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 109041298076576644⟩), (true, ⟨false, 109041298076576644⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 109392832181407867⟩), (true, ⟨false, 109392832181407867⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110380882348706343⟩), (true, ⟨false, 110380882348706343⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 110737088812628381⟩), (true, ⟨false, 110737088812628381⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 115071358725990165⟩), (true, ⟨false, 115071358725990165⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p45_11 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_9 specTight_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨66687, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_12 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 118132291659573095⟩), (true, ⟨false, 118132291659573095⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118910514349596059⟩), (true, ⟨false, 118910514349596059⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 117623802807203066⟩), (true, ⟨false, 117623802807203066⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118400795336670102⟩), (true, ⟨false, 118400795336670102⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 114202759389987371⟩), (true, ⟨false, 114202759389987371⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 115810239471185955⟩), (true, ⟨false, 115810239471185955⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 116551591296468193⟩), (true, ⟨false, 116551591296468193⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p45_12 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_9 specTight_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨66687, 3200000⟩, lamU := ⟨133374, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_13 : SlimCountTree1011 := .split 1 t_b0_p45_11 t_b0_p45_12

private theorem ok_b0_p45_13 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_9 specTight_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_13 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 3200000⟩, lamU := ⟨66687, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨66687, 3200000⟩, lamU := ⟨133374, 3200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_11 ok_b0_p45_12

private def t_b0_p45_14 : SlimCountTree1011 := .split 0 t_b0_p45_10 t_b0_p45_13

private theorem ok_b0_p45_14 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_14 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_8_eq pc_b0_p45_9_eq ok_b0_p45_10 ok_b0_p45_13

private def t_b0_p45_15 : SlimCountTree1011 := .split 3 t_b0_p45_7 t_b0_p45_14

private theorem ok_b0_p45_15 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_7 ok_b0_p45_14

private def t_b0_p45_16 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 121571407423499361⟩), (true, ⟨false, 121571407423499361⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 102337291813079592⟩), (true, ⟨false, 81219837635377842⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 85901505811378384⟩), (true, ⟨false, 106265452032750076⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85901505811378384⟩), (true, ⟨false, 106265452032750076⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15469342], [0, 0, 0, 14609074], [0, 0, 0, 13748805], [0, 0, 0, 12888537], [0, 0, 0, 12028268]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 120646387873983500⟩), (true, ⟨false, 120646387873983500⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101204461960428265⟩), (true, ⟨false, 79923335900214381⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 85557911435637660⟩), (true, ⟨false, 105553188657530764⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 85040202017971831⟩), (true, ⟨false, 105203867264212646⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15398886], [0, 0, 0, 14545462], [0, 0, 0, 13692038], [0, 0, 0, 12838613], [0, 0, 0, 11985189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84818778382698922⟩), (true, ⟨false, 104798007988800880⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15352087], [0, 0, 0, 14503708], [0, 0, 0, 13655330], [0, 0, 0, 12806952], [0, 0, 0, 11958574]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p45_16 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_17 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103706198801567077⟩), (true, ⟨false, 89122896326502348⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 92115071874372637⟩), (true, ⟨false, 106189736123506532⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 105971782043597386⟩), (true, ⟨false, 91222525764567898⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94566327226268735⟩), (true, ⟨false, 108598471140987249⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 113354314513197804⟩), (true, ⟨false, 113354314513197804⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101120390766559086⟩), (true, ⟨false, 80072520950653319⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84742025187022058⟩), (true, ⟨false, 105047337804469327⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 106593849757907405⟩), (true, ⟨false, 91739355376028625⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95423427399262281⟩), (true, ⟨false, 109362162026610494⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 106014433076458591⟩), (true, ⟨false, 91098923438339597⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95113329109613968⟩), (true, ⟨false, 108922252218226418⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 118748131258813422⟩), (true, ⟨false, 118748131258813422⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 101204461960428265⟩), (true, ⟨false, 79923335900214381⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85557911435637660⟩), (true, ⟨false, 105553188657530764⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p45_17 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_18 : SlimCountTree1011 := .split 3 t_b0_p45_16 t_b0_p45_17

private theorem ok_b0_p45_18 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_16 ok_b0_p45_17

private def t_b0_p45_19 : SlimCountTree1011 := .split 1 t_b0_p45_15 t_b0_p45_18

private theorem ok_b0_p45_19 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1600000⟩, lamU := ⟨66687, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 1600000⟩, lamU := ⟨133374, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_15 ok_b0_p45_18

private def t_b0_p45_20 : SlimCountTree1011 := .split 3 t_b0_p45_6 t_b0_p45_19

private theorem ok_b0_p45_20 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_6 ok_b0_p45_19

private def t_b0_p45_21 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 96572265093870810⟩), (true, ⟨false, 69687558035951444⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90549877008053201⟩), (true, ⟨false, 58544233958610585⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75813368851958213⟩), (true, ⟨false, 101978707836975660⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66066198556790301⟩), (true, ⟨false, 97555030778980503⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66066198556790301⟩), (true, ⟨false, 97555030778980503⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95360851163214907⟩), (true, ⟨false, 68280784463302265⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89253900766621320⟩), (true, ⟨false, 57034344076363972⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75635382166666823⟩), (true, ⟨false, 101335535867007868⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66043123778202902⟩), (true, ⟨false, 96982000412490259⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66043123778202902⟩), (true, ⟨false, 96982000412490259⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p45_21 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_22 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84212532982260637⟩), (true, ⟨false, 47765399993009914⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82822449951543028⟩), (true, ⟨false, 46158945462281001⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 84212532982260637⟩), (true, ⟨false, 47765399993009914⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57444236398517819⟩), (true, ⟨false, 11071723425278838⟩)], [(false, ⟨false, 56832785275342757⟩), (false, ⟨false, 56692223894367653⟩), (false, ⟨false, 56659607181225256⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45511946867681743⟩), (true, ⟨false, 30058115057725191⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82822449951543028⟩), (true, ⟨false, 46158945462281001⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55808369459483222⟩), (true, ⟨false, 9176454661196105⟩)], [(false, ⟨false, 55011483180677004⟩), (false, ⟨false, 54819699840838953⟩), (false, ⟨false, 54772944111245297⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44739400497908553⟩), (true, ⟨false, 28598380981111882⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))))

private theorem ok_b0_p45_22 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_23 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56640350427869641⟩), (true, ⟨false, 92975139650960281⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56762373484142317⟩), (true, ⟨false, 92473638871090334⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56640350427869641⟩), (true, ⟨false, 92975139650960281⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34696440521520425⟩), (true, ⟨false, 50453540579994957⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23689300324447992⟩), (true, ⟨false, 73043583666995729⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56762373484142317⟩), (true, ⟨false, 92473638871090334⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34644352300362885⟩), (true, ⟨false, 49527053301504795⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266688535917591⟩), (true, ⟨false, 72782229036864532⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)))

private theorem ok_b0_p45_23 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_24 : SlimCountTree1011 := .split 2 t_b0_p45_22 t_b0_p45_23

private theorem ok_b0_p45_24 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_22 ok_b0_p45_23

private def t_b0_p45_25 : SlimCountTree1011 := .split 1 t_b0_p45_21 t_b0_p45_24

private theorem ok_b0_p45_25 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_21 ok_b0_p45_24

private def t_b0_p45_26 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 96572265093870810⟩), (true, ⟨false, 69687558035951444⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90549877008053201⟩), (true, ⟨false, 58544233958610585⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75813368851958213⟩), (true, ⟨false, 101978707836975660⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 61923193945818840⟩), (true, ⟨false, 73596619564924634⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52681116147826902⟩), (true, ⟨false, 89807654697138745⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47518311918660751⟩), (true, ⟨false, 61569188495712482⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19560187], [0, 0, 0, 18697536], [0, 0, 0, 17834884], [0, 0, 0, 16972233], [0, 0, 0, 16109581]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36901942384595172⟩), (true, ⟨false, 81047334361071192⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10432234], [0, 0, 0, 9966596], [0, 0, 0, 9500958], [0, 0, 0, 9035321], [0, 0, 0, 8569683]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47473679631860726⟩), (true, ⟨false, 61148685286189651⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19505112], [0, 0, 0, 18646899], [0, 0, 0, 17788687], [0, 0, 0, 16930474], [0, 0, 0, 16072261]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37134005781381374⟩), (true, ⟨false, 80892470528385162⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10401446], [0, 0, 0, 9938204], [0, 0, 0, 9474962], [0, 0, 0, 9011720], [0, 0, 0, 8548478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47518311918660751⟩), (true, ⟨false, 61569188495712482⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36901942384595172⟩), (true, ⟨false, 81047334361071192⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47473679631860726⟩), (true, ⟨false, 61148685286189651⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37134005781381374⟩), (true, ⟨false, 80892470528385162⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p45_26 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_8 specTight_b0_p45 5
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_27 : SlimCountTree1011 :=
  (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95360851163214907⟩), (true, ⟨false, 68280784463302265⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89253900766621320⟩), (true, ⟨false, 57034344076363972⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 75635382166666823⟩), (true, ⟨false, 101335535867007868⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60937998992449498⟩), (true, ⟨false, 72196933250361272⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52017650422650361⟩), (true, ⟨false, 88767983946162057⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60739049447189655⟩), (true, ⟨false, 71690257001665528⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52048142964845998⟩), (true, ⟨false, 88470480587450389⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47383100467633590⟩), (true, ⟨false, 60684728867610253⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19441779], [0, 0, 0, 18588354], [0, 0, 0, 17734930], [0, 0, 0, 16881506], [0, 0, 0, 16028082]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37319419386457525⟩), (true, ⟨false, 80693946854597722⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10366271], [0, 0, 0, 9905614], [0, 0, 0, 9444957], [0, 0, 0, 8984300], [0, 0, 0, 8523643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47246811705297705⟩), (true, ⟨false, 60177352798468202⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19372230], [0, 0, 0, 18523852], [0, 0, 0, 17675473], [0, 0, 0, 16827095], [0, 0, 0, 15978717]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37458471887155435⟩), (true, ⟨false, 80451887527529387⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10327801], [0, 0, 0, 9869867], [0, 0, 0, 9411934], [0, 0, 0, 8954000], [0, 0, 0, 8496067]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47383100467633590⟩), (true, ⟨false, 60684728867610253⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37319419386457525⟩), (true, ⟨false, 80693946854597722⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 47246811705297705⟩), (true, ⟨false, 60177352798468202⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37458471887155435⟩), (true, ⟨false, 80451887527529387⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4980239], [0, 0, 0, 4711806], [0, 0, 0, 4443374], [0, 0, 0, 4174942], [0, 0, 0, 3906510]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p45_27 :
    checkSlimSubtree1011Fast sqN_b0_p45 pc_b0_p45_9 specTight_b0_p45 5
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_28 : SlimCountTree1011 := .split 0 t_b0_p45_26 t_b0_p45_27

private theorem ok_b0_p45_28 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_28 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_8_eq pc_b0_p45_9_eq ok_b0_p45_26 ok_b0_p45_27

private def t_b0_p45_29 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95293433136965865⟩), (true, ⟨false, 68506506535139020⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89203956584990282⟩), (true, ⟨false, 57329190442674242⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12715287], [0, 0, 0, 10994750], [0, 0, 0, 9274213], [0, 0, 0, 7553676], [0, 0, 0, 5833139]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74616179322621628⟩), (true, ⟨false, 100700368755062438⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64831054456277128⟩), (true, ⟨false, 96213845560796652⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3876312], [0, 0, 0, 3331923], [0, 0, 0, 2787534], [0, 0, 0, 2243146], [0, 0, 0, 1698757]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 314815], [0, 0, 0, 859203], [0, 0, 0, 1403592]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95360851163214907⟩), (true, ⟨false, 68280784463302265⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89253900766621320⟩), (true, ⟨false, 57034344076363972⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12656694], [0, 0, 0, 10955302], [0, 0, 0, 9253909], [0, 0, 0, 7552517], [0, 0, 0, 5851124]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75635382166666823⟩), (true, ⟨false, 101335535867007868⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66043123778202902⟩), (true, ⟨false, 96982000412490259⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3855436], [0, 0, 0, 3317105], [0, 0, 0, 2778774], [0, 0, 0, 2240443], [0, 0, 0, 1702111]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 315965], [0, 0, 0, 854296], [0, 0, 0, 1392627]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p45_29 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_30 : SlimCountTree1011 := .split 3 t_b0_p45_28 t_b0_p45_29

private theorem ok_b0_p45_30 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_28 ok_b0_p45_29

private def t_b0_p45_31 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 57444236398517819⟩), (true, ⟨false, 11071723425278838⟩)], [(false, ⟨false, 56832785275342757⟩), (false, ⟨false, 56692223894367653⟩), (false, ⟨false, 56659607181225256⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45511946867681743⟩), (true, ⟨false, 30058115057725191⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 84212532982260637⟩), (true, ⟨false, 47765399993009914⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55808369459483222⟩), (true, ⟨false, 9176454661196105⟩)], [(false, ⟨false, 55011483180677004⟩), (false, ⟨false, 54819699840838953⟩), (false, ⟨false, 54772944111245297⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44739400497908553⟩), (true, ⟨false, 28598380981111882⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 82822449951543028⟩), (true, ⟨false, 46158945462281001⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) .leafJointInward))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82791396867811453⟩), (true, ⟨false, 46516106026317943⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75259706226923741⟩), (true, ⟨false, 35181221362208530⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82822449951543028⟩), (true, ⟨false, 46158945462281001⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75284129605198243⟩), (true, ⟨false, 34782690288006085⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p45_31 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_32 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34696440521520425⟩), (true, ⟨false, 50453540579994957⟩)], [], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23689300324447992⟩), (true, ⟨false, 73043583666995729⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10504531], [0, 0, 0, 10040179], [0, 0, 0, 9575828], [0, 0, 0, 9111476], [0, 0, 0, 8647125]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34696440521520425⟩), (true, ⟨false, 50453540579994957⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 23689300324447992⟩), (true, ⟨false, 73043583666995729⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34644352300362885⟩), (true, ⟨false, 49527053301504795⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10580346], [0, 0, 0, 10121162], [0, 0, 0, 9661977], [0, 0, 0, 9202792], [0, 0, 0, 8743608]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266688535917591⟩), (true, ⟨false, 72782229036864532⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10432153], [0, 0, 0, 9972969], [0, 0, 0, 9513784], [0, 0, 0, 9054599], [0, 0, 0, 8595415]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34644352300362885⟩), (true, ⟨false, 49527053301504795⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24266688535917591⟩), (true, ⟨false, 72782229036864532⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5038475], [0, 0, 0, 4769309], [0, 0, 0, 4500143], [0, 0, 0, 4230978], [0, 0, 0, 3961812]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55367001055808108⟩), (true, ⟨false, 91567566350331881⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3910035], [0, 0, 0, 3365646], [0, 0, 0, 2821258], [0, 0, 0, 2276869], [0, 0, 0, 1732481]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 247405], [0, 0, 0, 791793], [0, 0, 0, 1336182]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56762373484142317⟩), (true, ⟨false, 92473638871090334⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6633193], [0, 0, 0, 5714824], [0, 0, 0, 4796455], [0, 0, 0, 3878085], [0, 0, 0, 2959716]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 101473]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))

private theorem ok_b0_p45_32 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_33 : SlimCountTree1011 := .split 2 t_b0_p45_31 t_b0_p45_32

private theorem ok_b0_p45_33 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_31 ok_b0_p45_32

private def t_b0_p45_34 : SlimCountTree1011 := .split 1 t_b0_p45_30 t_b0_p45_33

private theorem ok_b0_p45_34 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_30 ok_b0_p45_33

private def t_b0_p45_35 : SlimCountTree1011 := .split 3 t_b0_p45_25 t_b0_p45_34

private theorem ok_b0_p45_35 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_25 ok_b0_p45_34

private def t_b0_p45_36 : SlimCountTree1011 := .split 1 t_b0_p45_20 t_b0_p45_35

private theorem ok_b0_p45_36 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_20 ok_b0_p45_35

private def t_b0_p45_37 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 118125195742230010⟩), (true, ⟨false, 118125195742230010⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 120357628323355153⟩), (true, ⟨false, 120357628323355153⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p45_37 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_38 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2296825], [0, 0, 0, 1816416], [0, 0, 0, 887713], [0, 0, 0, 0], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 805524], [0, 0, 0, 1285932], [0, 0, 0, 2214635], [0, 0, 0, 3143338], [0, 0, 0, 4072041]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 90837625130552423⟩), (true, ⟨false, 64495837501983849⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71761558180343471⟩), (true, ⟨false, 96811429070032318⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_b0_p45_38 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_39 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 80861892026721852⟩), (true, ⟨false, 44821265421476520⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73305987670593164⟩), (true, ⟨false, 33525497089659494⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 76504637087215566⟩), (true, ⟨false, 40618598751929376⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69028464562850941⟩), (true, ⟨false, 29275421565868341⟩)], [(false, ⟨false, 68794206619842043⟩), (false, ⟨false, 68765620702336484⟩), (false, ⟨false, 68762124601394013⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82739360243000826⟩), (true, ⟨false, 46777225248630983⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80629153365207253⟩), (true, ⟨false, 44553659965890864⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 53639717562914674⟩), (true, ⟨false, 89658044511262141⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 51104307330481043⟩), (true, ⟨false, 86222849330704133⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54518176044753626⟩), (true, ⟨false, 90629213561592598⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 54640025677231584⟩), (true, ⟨false, 90129305062954913⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))

private theorem ok_b0_p45_39 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_40 : SlimCountTree1011 := .split 1 t_b0_p45_38 t_b0_p45_39

private theorem ok_b0_p45_40 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_40 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨133374, 1600000⟩, lamU := ⟨200061, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨200061, 1600000⟩, lamU := ⟨266748, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_38 ok_b0_p45_39

private def t_b0_p45_41 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)

private theorem ok_b0_p45_41 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_42 : SlimCountTree1011 := .split 3 t_b0_p45_40 t_b0_p45_41

private theorem ok_b0_p45_42 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_42 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_40 ok_b0_p45_41

private def t_b0_p45_43 : SlimCountTree1011 := .split 1 t_b0_p45_37 t_b0_p45_42

private theorem ok_b0_p45_43 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨66687, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 800000⟩, lamU := ⟨133374, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_37 ok_b0_p45_42

private def t_b0_p45_44 : SlimCountTree1011 := .split 3 t_b0_p45_36 t_b0_p45_43

private theorem ok_b0_p45_44 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_44 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_36 ok_b0_p45_43

private def t_b0_p45_45 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p45_45 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 400000⟩, lamU := ⟨133374, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ } t_b0_p45_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_46 : SlimCountTree1011 := .split 1 t_b0_p45_44 t_b0_p45_45

private theorem ok_b0_p45_46 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 5
      specTight_b0_p45.rootBoxShift t_b0_p45_46 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨66687, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨66687, 400000⟩, lamU := ⟨133374, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨143063, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_44 ok_b0_p45_45

private def t_b0_p45_47 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 75119189636570122⟩), (true, ⟨false, 75119189636570122⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77931431457061789⟩), (true, ⟨false, 77931431457061789⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71371471952272822⟩), (true, ⟨false, 36869569297878385⟩)], [(false, ⟨false, 71311347216547348⟩), (false, ⟨false, 71305826453597089⟩), (false, ⟨false, 71305323697676057⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59400587741458975⟩), (true, ⟨false, 26004162761124069⟩)], [(false, ⟨false, 58858366371490866⟩), (false, ⟨false, 58798202263315029⟩), (false, ⟨false, 58791484415553120⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 39605813743328011⟩), (true, ⟨false, 74121757433593243⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43786841034105195⟩), (true, ⟨false, 78130450398062459⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 26344714347425671⟩), (true, ⟨false, 59649548452267795⟩)], [(true, ⟨false, 59536751742471119⟩), (true, ⟨false, 59528054045257923⟩), (true, ⟨false, 59527379241153379⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 32801995374181743⟩), (true, ⟨false, 66070199544890924⟩)], [(true, ⟨false, 65948507185818802⟩), (true, ⟨false, 65940040615557968⟩), (true, ⟨false, 65939449657567579⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8314682], [0, 0, 0, 7775010], [0, 0, 0, 7235337], [0, 0, 0, 6695665], [0, 0, 0, 6155993]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38639418568702015⟩), (true, ⟨false, 7978432233529505⟩)], [(false, ⟨false, 38218834488047101⟩), (false, ⟨false, 38136107104829065⟩), (false, ⟨false, 38119666292365813⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 17009986111739181⟩), (true, ⟨false, 48807983103317953⟩)], [(true, ⟨false, 48804278110425002⟩), (true, ⟨false, 48803925762715392⟩), (true, ⟨false, 48803893310224919⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p45_47 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 6
      specTight_b0_p45.rootBoxShift t_b0_p45_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_48 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_48 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 7
      specTight_b0_p45.rootBoxShift t_b0_p45_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_49 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_49 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 8
      specTight_b0_p45.rootBoxShift t_b0_p45_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_50 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_50 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 9
      specTight_b0_p45.rootBoxShift t_b0_p45_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_51 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_51 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 10
      specTight_b0_p45.rootBoxShift t_b0_p45_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_52 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p45_52 :
    checkSlimSubtree1011Fast sqN_b0_p45 rc0_b0_p45 specTight_b0_p45 11
      specTight_b0_p45.rootBoxShift t_b0_p45_52 = true := by
  prawitz_kernel_rfl

private def roots_b0_p45 : List SlimCountTree1011 :=
  [t_b0_p45_1, t_b0_p45_2, t_b0_p45_3, t_b0_p45_4, t_b0_p45_5, t_b0_p45_46, t_b0_p45_47, t_b0_p45_48, t_b0_p45_49, t_b0_p45_50, t_b0_p45_51, t_b0_p45_52]

private theorem roots_b0_p45_ok :
    checkSlimCountForest1011Fast specTight_b0_p45 roots_b0_p45 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p45_eq rc0_b0_p45_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p45_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p45_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p45_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p45_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p45_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p45_46
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p45_47
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p45_48
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p45_49
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p45_50
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p45_51
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p45_52
    (by decide)))))))))))))

theorem b0_p45_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p45 P H) :
    Real.sqrt (spec_b0_p45.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p45.n H - gaussianCDF (H / Real.sqrt (spec_b0_p45.n : ℝ))) ≤
      spec_b0_p45.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p45) (checkScalarTightSpec_sound tight_b0_p45_ok hyp) roots_b0_p45_ok

theorem b0_p45_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p45 P H) :
    Real.sqrt (spec_b0_p45.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p45.n H - gaussianCDF (H / Real.sqrt (spec_b0_p45.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p45) (checkScalarTightSpec_sound tight_b0_p45_ok hyp) (by prawitz_kernel_rfl) roots_b0_p45_ok

end BerryEsseen.Data.Compact10To11.N11

end
