module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p42 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    lamMax := ⟨226293, 500000⟩, d0 := ⟨79169, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨455311, 1000000⟩, outer1 := ⟨112551, 200000⟩,
    hMinus := ⟨841059, 500000⟩, hPlus := ⟨841059, 500000⟩,
    dCap := ⟨28729, 25000⟩,
    bCharge := ⟨7, 250000⟩, gCharge := ⟨7257457, 1000000⟩, hCharge := ⟨2539037, 1000000⟩,
    gapA := ⟨254877, 500000⟩, gapB := ⟨798571, 1000000⟩,
    quads := [
    { a := ⟨false, 881897, 1000000⟩, fPlus := ⟨false, 109419, 250000⟩, fMinus := ⟨false, 156881, 250000⟩, qBudget := ⟨465377, 1000000⟩ },
    { a := ⟨false, 928403, 1000000⟩, fPlus := ⟨false, 109419, 250000⟩, fMinus := ⟨false, 156881, 250000⟩, qBudget := ⟨525643, 1000000⟩ },
    { a := ⟨false, 882229, 1000000⟩, fPlus := ⟨false, 27353, 62500⟩, fMinus := ⟨false, 627719, 1000000⟩, qBudget := ⟨465641, 1000000⟩ },
    { a := ⟨false, 464381, 500000⟩, fPlus := ⟨false, 27353, 62500⟩, fMinus := ⟨false, 627719, 1000000⟩, qBudget := ⟨525919, 1000000⟩ },
    { a := ⟨false, 805707, 1000000⟩, fPlus := ⟨false, 21851, 50000⟩, fMinus := ⟨false, 316081, 500000⟩, qBudget := ⟨471647, 1000000⟩ },
    { a := ⟨false, 424519, 500000⟩, fPlus := ⟨false, 21851, 50000⟩, fMinus := ⟨false, 316081, 500000⟩, qBudget := ⟨266099, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 10791, 200000⟩, ⟨false, 111701, 500000⟩)),
    useAlloc := false }

private def sqN_bn_p42 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p42_eq :
    sqN_bn_p42 = sqrtCheckedF (DInterval.ofNat spec_bn_p42.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p42 : ProbSlabCache :=
  { n := 14, pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 562071609876050⟩), (⟨false, 4653388956562682⟩, ⟨false, 5698243217364096⟩), (⟨false, 22817933567706459⟩, ⟨false, 26821041350696502⟩), (⟨false, 68854115327114208⟩, ⟨false, 77688533567534708⟩), (⟨false, 142842090130372633⟩, ⟨false, 154707338397418807⟩), (⟨false, 215516135986177026⟩, ⟨false, 224058903885917100⟩), (⟨false, 243374326634700261⟩, ⟨false, 243887740830916182⟩), (⟨false, 201413235835612944⟩, ⟨false, 210256871356519416⟩), (⟨false, 127619593395840546⟩, ⟨false, 138787978680510159⟩), (⟨false, 61609458880749780⟩, ⟨false, 69799802143415344⟩), (⟨false, 22306873043030576⟩, ⟨false, 26327995545323472⟩), (⟨false, 5873910142992164⟩, ⟨false, 7222352844969080⟩), (⟨false, 1063380284507177⟩, ⟨false, 1362110404972317⟩), (⟨false, 118466769096284⟩, ⟨false, 158085688026476⟩), (⟨false, 6127591504980⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 562071609876050⟩, ⟨false, 6260314827240146⟩, ⟨false, 33081356177936648⟩, ⟨false, 110769889745471356⟩, ⟨false, 265477228142890163⟩, ⟨false, 489536132028807263⟩, ⟨false, 732910458663510527⟩, ⟨false, 934323694499126903⟩, ⟨false, 1061943287894970452⟩, ⟨false, 1123552746775722234⟩, ⟨false, 1145859619818753811⟩, ⟨false, 1151733529961746339⟩, ⟨false, 1152796910246253607⟩, ⟨false, 1152915377015349919⟩, ⟨false, 1152921504606854900⟩],
    cdfMidTbl := [⟨⟨false, 497908528817747⟩, ⟨false, 497908528817748⟩⟩, ⟨⟨false, 5650179392236167⟩, ⟨false, 5650179392236196⟩⟩, ⟨⟨false, 30403480714311584⟩, ⟨false, 30403480714311795⟩⟩, ⟨⟨false, 103587154188273908⟩, ⟨false, 103587154188274483⟩⟩, ⟨⟨false, 252340925271218936⟩, ⟨false, 252340925271220512⟩⟩, ⟨⟨false, 472237804263397324⟩, ⟨false, 472237804263400902⟩⟩, ⟨⟨false, 716036517928638058⟩, ⟨false, 716036517928644639⟩⟩, ⟨⟨false, 921978288478158778⟩, ⟨false, 921978288478168791⟩⟩, ⟨⟨false, 1055168890083556114⟩, ⟨false, 1055168890083569130⟩⟩, ⟨⟨false, 1120799041599258888⟩, ⟨false, 1120799041599273906⟩⟩, ⟨⟨false, 1145053662811583391⟩, ⟨false, 1145053662811599410⟩⟩, ⟨⟨false, 1151572691437820791⟩, ⟨false, 1151572691437837174⟩⟩, ⟨⟨false, 1152777294553538520⟩, ⟨false, 1152777294553554994⟩⟩, ⟨⟨false, 1152914272834255588⟩, ⟨false, 1152914272834272076⟩⟩, ⟨⟨false, 1152921504606840029⟩, ⟨false, 1152921504606856518⟩⟩] }

private theorem rc0_bn_p42_eq :
    rc0_bn_p42 = buildProbSlabCache spec_bn_p42.n
      spec_bn_p42.rootBoxShift.pL spec_bn_p42.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p42_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_1 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 0
      spec_bn_p42.rootBoxShift t_bn_p42_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_2 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 1
      spec_bn_p42.rootBoxShift t_bn_p42_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_3 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 2
      spec_bn_p42.rootBoxShift t_bn_p42_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_4 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 3
      spec_bn_p42.rootBoxShift t_bn_p42_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_5 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 4
      spec_bn_p42.rootBoxShift t_bn_p42_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_6 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_7 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4, 6], 5, true⟩))) (.leafRhoFloor ⟨75595981, 1000000000⟩ ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 4, true⟩)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p42_7 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63182867853421528⟩), (false, ⟨false, 59815073781796457⟩), (false, ⟨false, 58131176745983922⟩), (false, ⟨false, 57710202487030788⟩), (false, ⟨false, 57604958922292504⟩), (false, ⟨false, 57591803476700218⟩), (true, ⟨false, 40413528859500845⟩), (true, ⟨false, 33677940716250704⟩), (true, ⟨false, 30310146644625633⟩), (true, ⟨false, 29468198126719365⟩), (true, ⟨false, 29257710997242798⟩), (true, ⟨false, 29244555551650512⟩)], [], (.coupledZero 16)⟩, [], [6], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25510241392544796⟩), (false, ⟨false, 21258534493787330⟩), (false, ⟨false, 20195607769097963⟩), (false, ⟨false, 19929876087925621⟩), (false, ⟨false, 19863443167632535⟩), (false, ⟨false, 19855139052595899⟩), (true, ⟨false, 50922962837183253⟩), (true, ⟨false, 48797109387804520⟩), (true, ⟨false, 48265646025459836⟩), (true, ⟨false, 48132780184873665⟩), (true, ⟨false, 48099563724727122⟩)], [(true, ⟨false, 47922322769413929⟩), (true, ⟨false, 47833702291757332⟩), (true, ⟨false, 47789392052929034⟩), (true, ⟨false, 47767236933514885⟩), (true, ⟨false, 47756159373807810⟩), (true, ⟨false, 47750620593954273⟩), (true, ⟨false, 47728806239316269⟩), (true, ⟨false, 47723352650656768⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38430992021462514⟩), (false, ⟨false, 32025826684552095⟩), (false, ⟨false, 31925745976162869⟩), (false, ⟨false, 31875705621968256⟩), (false, ⟨false, 31850685444870950⟩), (false, ⟨false, 31838175356322297⟩), (true, ⟨false, 63843713466100971⟩), (true, ⟨false, 62242422131873366⟩), (true, ⟨false, 61441776464759563⟩), (true, ⟨false, 61041453631202662⟩), (true, ⟨false, 61016433454105355⟩)], [(true, ⟨false, 60999048829100732⟩), (true, ⟨false, 60990356516598420⟩)], (.coupledZero 15)⟩, [], [6], 4, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 24547931635987196⟩), (false, ⟨false, 20456609696655996⟩), (false, ⟨false, 19433779211823196⟩), (false, ⟨false, 19401815759172171⟩), (true, ⟨false, 49362634486574156⟩), (true, ⟨false, 47316973516908556⟩), (true, ⟨false, 47061265895700356⟩), (true, ⟨false, 47045284169374843⟩)], [(true, ⟨false, 46871607752821812⟩), (true, ⟨false, 46784769544545297⟩), (true, ⟨false, 46741350440407039⟩), (true, ⟨false, 46719640888337910⟩), (true, ⟨false, 46708786112303346⟩), (true, ⟨false, 46703358724286064⟩), (true, ⟨false, 46698014814160649⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p42_8 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p42_9 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_10 : SlimCountTreeJ := .split 3 t_bn_p42_8 t_bn_p42_9

private theorem ok_bn_p42_10 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_8 ok_bn_p42_9

private def t_bn_p42_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 38036396484369867⟩), (false, ⟨false, 36671235139681911⟩), (false, ⟨false, 36585912555638913⟩), (false, ⟨false, 36543251263617414⟩), (false, ⟨false, 36532585940612039⟩), (false, ⟨false, 36527253279109352⟩), (true, ⟨false, 10921290757503648⟩), (true, ⟨false, 8190968068127736⟩), (true, ⟨false, 7508387395783758⟩), (true, ⟨false, 7167097059611769⟩), (true, ⟨false, 6996451891525774⟩), (true, ⟨false, 6911129307482777⟩), (true, ⟨false, 6868468015461278⟩), (true, ⟨false, 6847137369450529⟩), (true, ⟨false, 6836472046445154⟩), (true, ⟨false, 6831139384942467⟩)], [(false, ⟨false, 36233123668101754⟩), (false, ⟨false, 36086058862597955⟩), (false, ⟨false, 36012526459846055⟩), (false, ⟨false, 35975760258470105⟩), (false, ⟨false, 35957377157782130⟩), (false, ⟨false, 35948185607438143⟩), (false, ⟨false, 35943589832266149⟩), (false, ⟨false, 35941291944680152⟩), (false, ⟨false, 35872337364853480⟩), (false, ⟨false, 35837860074940144⟩), (false, ⟨false, 35820621429983476⟩), (false, ⟨false, 35812002107505142⟩), (false, ⟨false, 35807692446265975⟩), (false, ⟨false, 35805537615646392⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 56278614997570173⟩), (false, ⟨false, 51418030119119514⟩), (false, ⟨false, 51266136841667930⟩), (true, ⟨false, 19442339513802636⟩), (true, ⟨false, 19290446236351052⟩), (true, ⟨false, 19214499597625260⟩), (true, ⟨false, 19176526278262364⟩), (true, ⟨false, 19157539618580916⟩), (true, ⟨false, 19148046288740192⟩)], [(false, ⟨false, 50888776980499153⟩), (false, ⟨false, 50700097049914764⟩), (false, ⟨false, 50605757084622570⟩), (false, ⟨false, 50593964588961045⟩), (false, ⟨false, 50588068341130283⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 43363751072563095⟩), (false, ⟨false, 43176756544689468⟩), (false, ⟨false, 43153382228705264⟩), (true, ⟨false, 11967649783912117⟩), (true, ⟨false, 8975737337934087⟩), (true, ⟨false, 8601748282186833⟩), (true, ⟨false, 8508251018250019⟩), (true, ⟨false, 8484876702265815⟩)], [(false, ⟨false, 42785967199328567⟩), (false, ⟨false, 42602259684640219⟩), (false, ⟨false, 42510405927296045⟩), (false, ⟨false, 42464479048623958⟩), (false, ⟨false, 42441515609287914⟩), (false, ⟨false, 42430033889619892⟩), (false, ⟨false, 42424293029785881⟩), (false, ⟨false, 42421422599868876⟩), (false, ⟨false, 42335287277124986⟩), (false, ⟨false, 42313753446439013⟩), (false, ⟨false, 42308369988767520⟩), (false, ⟨false, 42305678259931773⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 37705669352911716⟩), (false, ⟨false, 36414574500073940⟩), (false, ⟨false, 36374227785922759⟩), (false, ⟨false, 36369184446653861⟩), (true, ⟨false, 10328758822702204⟩), (true, ⟨false, 7746569117026653⟩), (true, ⟨false, 7101021690607765⟩), (true, ⟨false, 6778247977398321⟩), (true, ⟨false, 6616861120793599⟩), (true, ⟨false, 6536167692491238⟩), (true, ⟨false, 6531124353222340⟩)], [(false, ⟨false, 36088175886764975⟩), (false, ⟨false, 35947671606820532⟩), (false, ⟨false, 35877419466848310⟩), (false, ⟨false, 35842293396862199⟩), (false, ⟨false, 35824730361869144⟩), (false, ⟨false, 35815948844372616⟩), (false, ⟨false, 35811558085624352⟩), (false, ⟨false, 35809362706250220⟩), (false, ⟨false, 35743484173624901⟩), (false, ⟨false, 35710544907312242⟩), (false, ⟨false, 35694075274155912⟩), (false, ⟨false, 35689957865866829⟩), (false, ⟨false, 35687899161722288⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59293793542286892⟩), (false, ⟨false, 54734782777224259⟩), (false, ⟨false, 54592313690816051⟩), (false, ⟨false, 54574505055015025⟩), (false, ⟨false, 54565600737114512⟩), (true, ⟨false, 18236043060250531⟩), (true, ⟨false, 17666166714617701⟩), (true, ⟨false, 17523697628209493⟩), (true, ⟨false, 17452463085005389⟩)], [(false, ⟨false, 53858542243826905⟩), (false, ⟨false, 53770159932165954⟩), (false, ⟨false, 53725968776335478⟩), (false, ⟨false, 53703873198420240⟩), (false, ⟨false, 53692825409462621⟩), (false, ⟨false, 53687301514983812⟩), (false, ⟨false, 53666063651152686⟩), (false, ⟨false, 53660754185194904⟩)], (.coupledZero 18)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_11 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_12 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 14031096366827247⟩), (false, ⟨false, 11692580305689372⟩), (false, ⟨false, 10523322275120435⟩), (false, ⟨false, 9938693259835966⟩), (false, ⟨false, 9792536006014849⟩), (false, ⟨false, 9719457379104290⟩), (false, ⟨false, 9682918065649011⟩), (false, ⟨false, 9673783237285191⟩), (true, ⟨false, 44280655119597766⟩), (true, ⟨false, 41942139058459891⟩), (true, ⟨false, 41869060431549332⟩), (true, ⟨false, 41850790774821692⟩)], [(true, ⟨false, 41669521524477142⟩), (true, ⟨false, 41578886899304867⟩), (true, ⟨false, 41556228243011798⟩), (true, ⟨false, 41553395910975164⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 15240924984197399⟩), (false, ⟨false, 12700770820164499⟩), (false, ⟨false, 12065732279156274⟩), (false, ⟨false, 11906972643904217⟩), (false, ⟨false, 11867282735091203⟩), (false, ⟨false, 11862321496489576⟩), (true, ⟨false, 50251092528409412⟩), (true, ⟨false, 49616053987401187⟩), (true, ⟨false, 49457294352149130⟩), (true, ⟨false, 49377914534523102⟩), (true, ⟨false, 49338224625710088⟩), (true, ⟨false, 49333263387108461⟩)], [(true, ⟨false, 49109465014563204⟩), (true, ⟨false, 49053515421426889⟩), (true, ⟨false, 49039528023142810⟩), (true, ⟨false, 49032534324000771⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [6, 8], 8, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p42_12 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_13 : SlimCountTreeJ := .split 2 t_bn_p42_11 t_bn_p42_12

private theorem ok_bn_p42_13 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_11 ok_bn_p42_12

private def t_bn_p42_14 : SlimCountTreeJ := .split 1 t_bn_p42_10 t_bn_p42_13

private theorem ok_bn_p42_14 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_10 ok_bn_p42_13

private def t_bn_p42_15 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p42_15 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_16 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74889624927986684⟩), (false, ⟨false, 60991888430481575⟩), (false, ⟨false, 54043020181729020⟩), (false, ⟨false, 50568586057352743⟩), (false, ⟨false, 48831368995164604⟩), (false, ⟨false, 48614216862391086⟩), (false, ⟨false, 48505640796004327⟩), (false, ⟨false, 48451352762810948⟩), (false, ⟨false, 48437780754512603⟩), (true, ⟨false, 27795472995010218⟩), (true, ⟨false, 13897736497505109⟩), (true, ⟨false, 6948868248752554⟩), (true, ⟨false, 3474434124376277⟩), (true, ⟨false, 1737217062188138⟩), (true, ⟨false, 868608531094069⟩), (true, ⟨false, 841464514497379⟩)], [(false, ⟨false, 47765966343744534⟩), (false, ⟨false, 47430059138360500⟩), (false, ⟨false, 47262105535668483⟩), (false, ⟨false, 47178128734322474⟩), (false, ⟨false, 47136140333649470⟩), (false, ⟨false, 47115146133312968⟩), (false, ⟨false, 47104649033144717⟩), (false, ⟨false, 47099400483060591⟩), (false, ⟨false, 47096776208018528⟩), (false, ⟨false, 47095464070497497⟩), (false, ⟨false, 47094808001736981⟩), (false, ⟨false, 47094479967356723⟩), (true, ⟨false, 420732257248689⟩), (true, ⟨false, 210366128624344⟩), (true, ⟨false, 105183064312172⟩), (true, ⟨false, 52591532156086⟩), (true, ⟨false, 26295766078043⟩), (true, ⟨false, 13147883039021⟩), (true, ⟨false, 6573941519510⟩), (true, ⟨false, 3286970759755⟩), (true, ⟨false, 1643485379877⟩), (true, ⟨false, 821742689938⟩), (true, ⟨false, 410871344969⟩), (true, ⟨false, 205435672484⟩), (false, ⟨false, 47094315950166594⟩), (false, ⟨false, 47094233941571530⟩), (false, ⟨false, 47094192937273998⟩), (false, ⟨false, 47094172435125232⟩), (false, ⟨false, 47094162184050849⟩), (false, ⟨false, 47094157058513657⟩), (false, ⟨false, 47094154495745061⟩), (false, ⟨false, 47094153214360763⟩), (false, ⟨false, 47094152573668614⟩), (false, ⟨false, 47094152253322540⟩), (false, ⟨false, 47094152093149503⟩), (false, ⟨false, 47094152013062984⟩), (true, ⟨false, 102717836242⟩), (true, ⟨false, 51358918121⟩), (true, ⟨false, 25679459060⟩), (true, ⟨false, 12839729530⟩), (true, ⟨false, 6419864765⟩), (true, ⟨false, 3209932382⟩), (true, ⟨false, 1604966191⟩), (true, ⟨false, 802483095⟩), (true, ⟨false, 401241547⟩), (true, ⟨false, 200620773⟩), (true, ⟨false, 100310386⟩), (true, ⟨false, 50155193⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58288057719770939⟩), (false, ⟨false, 44842079504210958⟩), (false, ⟨false, 38119090396430968⟩), (false, ⟨false, 34757595842540973⟩), (false, ⟨false, 33076848565595975⟩), (false, ⟨false, 32236474927123476⟩), (false, ⟨false, 32026381517505351⟩), (true, ⟨false, 44397040203225963⟩), (true, ⟨false, 30951061987665982⟩), (true, ⟨false, 24228072879885992⟩), (true, ⟨false, 20866578325995997⟩), (true, ⟨false, 19185831049050999⟩), (true, ⟨false, 18345457410578500⟩), (true, ⟨false, 18135364000960375⟩), (true, ⟨false, 18030317296151313⟩), (true, ⟨false, 18004055619949047⟩)], [(false, ⟨false, 31711241403078164⟩), (false, ⟨false, 31553671345864571⟩), (false, ⟨false, 31474886317257774⟩), (false, ⟨false, 31435493802954376⟩), (false, ⟨false, 31415797545802677⟩), (false, ⟨false, 31405949417226827⟩), (false, ⟨false, 31401025352938902⟩), (false, ⟨false, 31398563320794940⟩), (false, ⟨false, 31397332304722959⟩), (false, ⟨false, 31396716796686968⟩), (false, ⟨false, 31396409042668973⟩), (false, ⟨false, 31396255165659975⟩), (true, ⟨false, 17754569696027524⟩), (true, ⟨false, 17629826734066763⟩), (true, ⟨false, 17567455253086382⟩), (true, ⟨false, 17536269512596192⟩), (true, ⟨false, 17520676642351097⟩), (true, ⟨false, 17512880207228549⟩), (true, ⟨false, 17508981989667275⟩), (true, ⟨false, 17507032880886638⟩), (true, ⟨false, 17506058326496320⟩), (true, ⟨false, 17505571049301161⟩), (true, ⟨false, 17505327410703581⟩), (true, ⟨false, 17505205591404791⟩), (false, ⟨false, 31396178227155476⟩), (false, ⟨false, 31396139757903227⟩), (false, ⟨false, 31396120523277102⟩), (false, ⟨false, 31396110905964040⟩), (false, ⟨false, 31396106097307509⟩), (false, ⟨false, 31396103692979243⟩), (false, ⟨false, 31396102490815110⟩), (false, ⟨false, 31396101889733044⟩), (false, ⟨false, 31396101589192011⟩), (false, ⟨false, 31396101438921494⟩), (false, ⟨false, 31396101363786236⟩), (false, ⟨false, 31396101326218607⟩), (true, ⟨false, 17505144681755396⟩), (true, ⟨false, 17505114226930699⟩), (true, ⟨false, 17505098999518350⟩), (true, ⟨false, 17505091385812176⟩), (true, ⟨false, 17505087578959089⟩), (true, ⟨false, 17505085675532545⟩), (true, ⟨false, 17505084723819273⟩), (true, ⟨false, 17505084247962637⟩), (true, ⟨false, 17505084010034319⟩), (true, ⟨false, 17505083891070160⟩), (true, ⟨false, 17505083831588081⟩), (true, ⟨false, 17505083801847041⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58764007299748195⟩), (false, ⟨false, 45351868125829645⟩), (false, ⟨false, 38645798538870370⟩), (false, ⟨false, 35292763745390733⟩), (false, ⟨false, 33616246348650914⟩), (false, ⟨false, 32777987650281005⟩), (false, ⟨false, 32568422975688527⟩), (false, ⟨false, 32463640638392288⟩), (false, ⟨false, 32411249469744169⟩), (false, ⟨false, 32385053885420109⟩), (false, ⟨false, 32371956093258079⟩), (true, ⟨false, 43921090623248708⟩), (true, ⟨false, 30508951449330158⟩), (true, ⟨false, 23802881862370883⟩), (true, ⟨false, 20449847068891246⟩), (true, ⟨false, 18773329672151427⟩), (true, ⟨false, 17935070973781518⟩), (true, ⟨false, 17515941624596563⟩), (true, ⟨false, 17463550455948443⟩), (true, ⟨false, 17450452663786413⟩)], [(false, ⟨false, 32155842522584587⟩), (false, ⟨false, 32047785737247841⟩), (false, ⟨false, 31993757344579468⟩), (false, ⟨false, 31966743148245282⟩), (false, ⟨false, 31953236050078189⟩), (false, ⟨false, 31946482500994642⟩), (false, ⟨false, 31943105726452869⟩), (false, ⟨false, 31941417339181982⟩), (false, ⟨false, 31940573145546539⟩), (false, ⟨false, 31940151048728817⟩), (false, ⟨false, 31939940000319956⟩), (false, ⟨false, 31939834476115526⟩), (true, ⟨false, 17273632469599011⟩), (true, ⟨false, 17185222372505310⟩), (true, ⟨false, 17141017323958459⟩), (true, ⟨false, 17118914799685034⟩), (true, ⟨false, 17107863537548321⟩), (true, ⟨false, 17102337906479965⟩), (true, ⟨false, 17099575090945787⟩), (true, ⟨false, 17098193683178698⟩), (true, ⟨false, 17097502979295153⟩), (true, ⟨false, 17097157627353381⟩), (true, ⟨false, 17096984951382495⟩), (true, ⟨false, 17096898613397052⟩), (false, ⟨false, 31939781714013311⟩), (false, ⟨false, 31939755332962203⟩), (false, ⟨false, 31939742142436649⟩), (false, ⟨false, 31939735547173872⟩), (false, ⟨false, 31939732249542484⟩), (false, ⟨false, 31939730600726790⟩), (false, ⟨false, 31939729776318943⟩), (false, ⟨false, 31939729364115019⟩), (false, ⟨false, 31939729158013057⟩), (false, ⟨false, 31939729054962076⟩), (false, ⟨false, 31939729003436586⟩), (false, ⟨false, 31939728977673841⟩), (true, ⟨false, 17096855444404330⟩), (true, ⟨false, 17096833859907969⟩), (true, ⟨false, 17096823067659789⟩), (true, ⟨false, 17096817671535699⟩), (true, ⟨false, 17096814973473654⟩), (true, ⟨false, 17096813624442631⟩), (true, ⟨false, 17096812949927120⟩), (true, ⟨false, 17096812612669364⟩), (true, ⟨false, 17096812444040486⟩), (true, ⟨false, 17096812359726047⟩), (true, ⟨false, 17096812317568828⟩), (true, ⟨false, 17096812296490218⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p42_16 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_17 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4, 6], 6, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 41686490511555187⟩), (false, ⟨false, 28692270577940336⟩), (false, ⟨false, 22195160611132910⟩), (false, ⟨false, 18946605627729197⟩), (false, ⟨false, 18895846956113514⟩), (false, ⟨false, 18870467620305672⟩), (true, ⟨false, 60998607411441715⟩), (true, ⟨false, 48004387477826864⟩), (true, ⟨false, 41507277511019438⟩), (true, ⟨false, 38258722527615725⟩), (true, ⟨false, 37852653154690261⟩), (true, ⟨false, 37827273818882419⟩)], [(false, ⟨false, 18077363376310625⟩), (false, ⟨false, 17879087315311863⟩), (false, ⟨false, 17779949284812482⟩), (false, ⟨false, 17730380269562791⟩), (false, ⟨false, 17705595761937946⟩), (false, ⟨false, 17693203508125523⟩), (false, ⟨false, 17687007381219312⟩), (false, ⟨false, 17683909317766206⟩), (false, ⟨false, 17682360286039653⟩), (false, ⟨false, 17681585770176377⟩), (true, ⟨false, 37122997250214817⟩), (true, ⟨false, 36946928108047916⟩), (true, ⟨false, 36858893536964466⟩), (true, ⟨false, 36814876251422741⟩), (true, ⟨false, 36792867608651878⟩), (true, ⟨false, 36781863287266447⟩), (true, ⟨false, 36776361126573731⟩), (true, ⟨false, 36773610046227373⟩), (true, ⟨false, 36772234506054194⟩), (true, ⟨false, 36771546735967605⟩), (false, ⟨false, 17433643879445015⟩), (false, ⟨false, 17371658406762174⟩), (false, ⟨false, 17340665670420754⟩), (false, ⟨false, 17325169302250044⟩), (false, ⟨false, 17317421118164689⟩), (false, ⟨false, 17313547026122011⟩), (false, ⟨false, 17311609980100672⟩), (false, ⟨false, 17310641457090003⟩), (false, ⟨false, 17310157195584668⟩), (true, ⟨false, 36661460536482880⟩), (true, ⟨false, 36633938986611699⟩), (true, ⟨false, 36620178211676108⟩), (true, ⟨false, 36613297824208313⟩), (true, ⟨false, 36609857630474415⟩), (true, ⟨false, 36608137533607466⟩), (true, ⟨false, 36607277485173992⟩), (true, ⟨false, 36606847460957255⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 6, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42230668924064611⟩), (false, ⟨false, 29100266700010078⟩), (false, ⟨false, 22535065587982811⟩), (false, ⟨false, 20893765309975994⟩), (false, ⟨false, 20483440240474290⟩), (false, ⟨false, 20278277705723438⟩), (false, ⟨false, 20175696438348012⟩), (false, ⟨false, 20162873779926083⟩), (true, ⟨false, 60454428998932291⟩), (true, ⟨false, 47324026774877758⟩), (true, ⟨false, 40758825662850491⟩), (true, ⟨false, 39117525384843674⟩), (true, ⟨false, 38296875245840266⟩), (true, ⟨false, 38091712711089414⟩), (true, ⟨false, 38040422077401701⟩), (true, ⟨false, 38027599418979772⟩)], [(false, ⟨false, 19638747616929765⟩), (false, ⟨false, 19507716076180685⟩), (false, ⟨false, 19442200305806145⟩), (false, ⟨false, 19409442420618875⟩), (false, ⟨false, 19393063478025240⟩), (false, ⟨false, 19384874006728423⟩), (false, ⟨false, 19380779271080014⟩), (false, ⟨false, 19378731903255810⟩), (false, ⟨false, 19377708219343708⟩), (true, ⟨false, 37787975989719987⟩), (true, ⟨false, 37668164275090095⟩), (true, ⟨false, 37608258417775149⟩), (true, ⟨false, 37578305489117676⟩), (true, ⟨false, 37563329024788939⟩), (true, ⟨false, 37555840792624571⟩), (true, ⟨false, 37552096676542387⟩), (true, ⟨false, 37550224618501295⟩), (true, ⟨false, 37549288589480749⟩), (false, ⟨false, 19271213102362827⟩), (false, ⟨false, 19244589323117607⟩), (false, ⟨false, 19231277433494997⟩), (false, ⟨false, 19224621488683692⟩), (false, ⟨false, 19221293516278039⟩), (false, ⟨false, 19219629530075213⟩), (false, ⟨false, 19218797536973800⟩), (true, ⟨false, 37496856338876725⟩), (true, ⟨false, 37483748276225719⟩), (true, ⟨false, 37480471260562967⟩), (true, ⟨false, 37478832752731591⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8833457376005979⟩), (false, ⟨false, 8431936586187525⟩), (false, ⟨false, 8231176191278298⟩), (false, ⟨false, 8130795993823685⟩), (false, ⟨false, 8080605895096378⟩), (false, ⟨false, 8055510845732725⟩), (false, ⟨false, 8042963321050898⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 62533018941151537⟩), (true, ⟨false, 61729977361514630⟩), (true, ⟨false, 61629597164060016⟩), (true, ⟨false, 61579407065332709⟩)], [(true, ⟨false, 60936346425389091⟩), (true, ⟨false, 60614816105417282⟩), (true, ⟨false, 60454050945431378⟩), (true, ⟨false, 60373668365438426⟩), (true, ⟨false, 60333477075441950⟩), (true, ⟨false, 60313381430443712⟩), (true, ⟨false, 60303333607944593⟩), (true, ⟨false, 60298309696695033⟩), (true, ⟨false, 60295797741070253⟩), (true, ⟨false, 60155088976775949⟩), (true, ⟨false, 60137500381239161⟩), (true, ⟨false, 60128706083470767⟩), (true, ⟨false, 60124308934586570⟩), (true, ⟨false, 60122110360144471⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p42_17 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_18 : SlimCountTreeJ := .split 2 t_bn_p42_16 t_bn_p42_17

private theorem ok_bn_p42_18 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_16 ok_bn_p42_17

private def t_bn_p42_19 : SlimCountTreeJ := .split 1 t_bn_p42_15 t_bn_p42_18

private theorem ok_bn_p42_19 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_15 ok_bn_p42_18

private def t_bn_p42_20 : SlimCountTreeJ := .split 3 t_bn_p42_14 t_bn_p42_19

private theorem ok_bn_p42_20 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_14 ok_bn_p42_19

private def t_bn_p42_21 : SlimCountTreeJ := .split 1 t_bn_p42_7 t_bn_p42_20

private theorem ok_bn_p42_21 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_7 ok_bn_p42_20

private def t_bn_p42_22 : SlimCountTreeJ := .split 3 t_bn_p42_6 t_bn_p42_21

private theorem ok_bn_p42_22 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_6 ok_bn_p42_21

private def t_bn_p42_23 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_23 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_24 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 52603505256209597⟩), (false, ⟨false, 49829638368075318⟩), (false, ⟨false, 48442704924008179⟩), (false, ⟨false, 48095971562991394⟩), (false, ⟨false, 47922604882483001⟩), (false, ⟨false, 47835921542228805⟩), (false, ⟨false, 47814250707165256⟩), (true, ⟨false, 11095467552537115⟩), (true, ⟨false, 9708534108469975⟩), (true, ⟨false, 9015067386436405⟩), (true, ⟨false, 8668334025419620⟩), (true, ⟨false, 8494967344911228⟩), (true, ⟨false, 8408284004657032⟩), (true, ⟨false, 8386613169593483⟩)], [(false, ⟨false, 47443814870297714⟩), (false, ⟨false, 47258596951863943⟩), (false, ⟨false, 47165987992647057⟩), (false, ⟨false, 47119683513038614⟩), (false, ⟨false, 47096531273234393⟩), (false, ⟨false, 47084955153332282⟩), (false, ⟨false, 47079167093381227⟩), (false, ⟨false, 47076273063405699⟩), (false, ⟨false, 47032851308968192⟩), (false, ⟨false, 47011140431749438⟩), (false, ⟨false, 47000284993140061⟩), (false, ⟨false, 46994857273835373⟩), (false, ⟨false, 46992143414183029⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p42_24 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_25 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 61480598181477227⟩), (false, ⟨false, 57976388804285925⟩), (false, ⟨false, 57921635532767310⟩), (false, ⟨false, 57914791373827483⟩), (true, ⟨false, 14016837508765208⟩), (true, ⟨false, 13140785164467382⟩), (true, ⟨false, 12702758992318469⟩), (true, ⟨false, 12593252449281241⟩), (true, ⟨false, 12538499177762627⟩)], [(false, ⟨false, 57369183578343168⟩), (false, ⟨false, 57096379680601010⟩), (false, ⟨false, 57028178706165470⟩), (false, ⟨false, 56994078218947700⟩), (false, ⟨false, 56977027975338815⟩), (false, ⟨false, 56968502853534373⟩), (false, ⟨false, 56964240292632152⟩), (false, ⟨false, 56948118321563496⟩), (false, ⟨false, 56940057336029168⟩), (false, ⟨false, 56936026843262004⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_25 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_26 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_26 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_27 : SlimCountTreeJ := .split 3 t_bn_p42_25 t_bn_p42_26

private theorem ok_bn_p42_27 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_25 ok_bn_p42_26

private def t_bn_p42_28 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_28 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_29 : SlimCountTreeJ := .split 1 t_bn_p42_27 t_bn_p42_28

private theorem ok_bn_p42_29 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_27 ok_bn_p42_28

private def t_bn_p42_30 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_30 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_31 : SlimCountTreeJ := .split 2 t_bn_p42_29 t_bn_p42_30

private theorem ok_bn_p42_31 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_29 ok_bn_p42_30

private def t_bn_p42_32 : SlimCountTreeJ := .split 3 t_bn_p42_24 t_bn_p42_31

private theorem ok_bn_p42_32 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_24 ok_bn_p42_31

private def t_bn_p42_33 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_33 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_34 : SlimCountTreeJ := .split 1 t_bn_p42_32 t_bn_p42_33

private theorem ok_bn_p42_34 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_32 ok_bn_p42_33

private def t_bn_p42_35 : SlimCountTreeJ := .split 3 t_bn_p42_23 t_bn_p42_34

private theorem ok_bn_p42_35 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_23 ok_bn_p42_34

private def t_bn_p42_36 : SlimCountTreeJ := .split 1 t_bn_p42_22 t_bn_p42_35

private theorem ok_bn_p42_36 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 5
      spec_bn_p42.rootBoxShift t_bn_p42_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_22 ok_bn_p42_35

private def t_bn_p42_37 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p42_37 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_38 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p42_38 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨226293, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_38 = true := by
  prawitz_kernel_rfl

private def pc_bn_p42_39 : ProbSlabCache :=
  { n := 14, pL := ⟨84, 200⟩, pU := ⟨85, 200⟩,
    massTbl := [(⟨false, 497908528817747⟩, ⟨false, 562071609876050⟩), (⟨false, 5152270863418420⟩, ⟨false, 5698243217364096⟩), (⟨false, 24753301322075417⟩, ⟨false, 26821041350696502⟩), (⟨false, 73183673473962324⟩, ⟨false, 77688533567534708⟩), (⟨false, 148753771082945028⟩, ⟨false, 154707338397418807⟩), (⟨false, 219896878992178388⟩, ⟨false, 224058903885917100⟩), (⟨false, 243374326634700261⟩, ⟨false, 243798713665243737⟩), (⟨false, 201413235835612944⟩, ⟨false, 205941770549524152⟩), (⟨false, 127619593395840546⟩, ⟨false, 133190601605400339⟩), (⟨false, 61609458880749780⟩, ⟨false, 65630151515704776⟩), (⟨false, 22306873043030576⟩, ⟨false, 24254621212325504⟩), (⟨false, 5873910142992164⟩, ⟨false, 6519028626237764⟩), (⟨false, 1063380284507177⟩, ⟨false, 1204603115717820⟩), (⟨false, 118466769096284⟩, ⟨false, 136978280717082⟩), (⟨false, 6127591504980⟩, ⟨false, 7231772584442⟩)],
    cumHiTbl := [⟨false, 562071609876050⟩, ⟨false, 6260314827240146⟩, ⟨false, 33081356177936648⟩, ⟨false, 110769889745471356⟩, ⟨false, 265477228142890163⟩, ⟨false, 489536132028807263⟩, ⟨false, 732910458663510527⟩, ⟨false, 934323694499126903⟩, ⟨false, 1061943287894970452⟩, ⟨false, 1123552746775722234⟩, ⟨false, 1145859619818753811⟩, ⟨false, 1151733529961746339⟩, ⟨false, 1152796910246253607⟩, ⟨false, 1152915377015349919⟩, ⟨false, 1152921504606854900⟩],
    cdfMidTbl := [⟨⟨false, 529087595687676⟩, ⟨false, 529087595687678⟩⟩, ⟨⟨false, 5948227212125076⟩, ⟨false, 5948227212125106⟩⟩, ⟨⟨false, 31718464738776512⟩, ⟨false, 31718464738776724⟩⟩, ⟨⟨false, 107132666331921108⟩, ⟨false, 107132666331921684⟩⟩, ⟨⟨false, 258858857632413917⟩, ⟨false, 258858857632415494⟩⟩, ⟨⟨false, 480865146201965403⟩, ⟨false, 480865146201968982⟩⟩, ⟨⟨false, 724495423917903516⟩, ⟨false, 724495423917910098⟩⟩, ⟨⟨false, 928198661686578732⟩, ⟨false, 928198661686588746⟩⟩, ⟨⟨false, 1058599597985463984⟩, ⟨false, 1058599597985477001⟩⟩, ⟨⟨false, 1122200631851297448⟩, ⟨false, 1122200631851312467⟩⟩, ⟨⟨false, 1145465945105249217⟩, ⟨false, 1145465945105266238⟩⟩, ⟨⟨false, 1151655379091739517⟩, ⟨false, 1151655379091756902⟩⟩, ⟨⟨false, 1152787429247277182⟩, ⟨false, 1152787429247294749⟩⟩, ⟨⟨false, 1152914846147900474⟩, ⟨false, 1152914846147918055⟩⟩, ⟨⟨false, 1152921504606838425⟩, ⟨false, 1152921504606856008⟩⟩] }

private theorem pc_bn_p42_39_eq :
    pc_bn_p42_39 = buildProbSlabCache spec_bn_p42.n ⟨84, 200⟩ ⟨85, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p42_40 : ProbSlabCache :=
  { n := 14, pL := ⟨85, 200⟩, pU := ⟨86, 200⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 497908528817748⟩), (⟨false, 4653388956562682⟩, ⟨false, 5152270863418448⟩), (⟨false, 22817933567706459⟩, ⟨false, 24753301322075599⟩), (⟨false, 68854115327114208⟩, ⟨false, 73183673473962688⟩), (⟨false, 142842090130372633⟩, ⟨false, 148753771082946029⟩), (⟨false, 215516135986177026⟩, ⟨false, 219896878992180390⟩), (⟨false, 243798713665240734⟩, ⟨false, 243887740830916182⟩), (⟨false, 205941770549520720⟩, ⟨false, 210256871356519416⟩), (⟨false, 133190601605397336⟩, ⟨false, 138787978680510159⟩), (⟨false, 65630151515702774⟩, ⟨false, 69799802143415344⟩), (⟨false, 24254621212324503⟩, ⟨false, 26327995545323472⟩), (⟨false, 6519028626237400⟩, ⟨false, 7222352844969080⟩), (⟨false, 1204603115717729⟩, ⟨false, 1362110404972317⟩), (⟨false, 136978280717068⟩, ⟨false, 158085688026476⟩), (⟨false, 7231772584441⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 497908528817748⟩, ⟨false, 5650179392236196⟩, ⟨false, 30403480714311795⟩, ⟨false, 103587154188274483⟩, ⟨false, 252340925271220512⟩, ⟨false, 472237804263400902⟩, ⟨false, 716036517928644639⟩, ⟨false, 921978288478168791⟩, ⟨false, 1055168890083569130⟩, ⟨false, 1120799041599273906⟩, ⟨false, 1145053662811599410⟩, ⟨false, 1151572691437837174⟩, ⟨false, 1152777294553554994⟩, ⟨false, 1152914272834272076⟩, ⟨false, 1152921504606856518⟩],
    cdfMidTbl := [⟨⟨false, 468442849408253⟩, ⟨false, 468442849408255⟩⟩, ⟨⟨false, 5365613947588859⟩, ⟨false, 5365613947588889⟩⟩, ⟨⟨false, 29135071046399919⟩, ⟨false, 29135071046400131⟩⟩, ⟨⟨false, 100132052075163163⟩, ⟨false, 100132052075163739⟩⟩, ⟨⟨false, 245923887572000693⟩, ⟨false, 245923887572002270⟩⟩, ⟨⟨false, 463656672462473545⟩, ⟨false, 463656672462477124⟩⟩, ⟨⟨false, 707536407503548678⟩, ⟨false, 707536407503555260⟩⟩, ⟨⟨false, 915663342959687806⟩, ⟨false, 915663342959697820⟩⟩, ⟨⟨false, 1051650210722242615⟩, ⟨false, 1051650210722255632⟩⟩, ⟨⟨false, 1119346730045085025⟩, ⟨false, 1119346730045100044⟩⟩, ⟨⟨false, 1144622068045534562⟩, ⟨false, 1144622068045551583⟩⟩, ⟨⟨false, 1151485240412468718⟩, ⟨false, 1151485240412486467⟩⟩, ⟨⟨false, 1152766465821579820⟩, ⟨false, 1152766465821597660⟩⟩, ⟨⟨false, 1152913653960617774⟩, ⟨false, 1152913653960635628⟩⟩, ⟨⟨false, 1152921504606835955⟩, ⟨false, 1152921504606853811⟩⟩] }

private theorem pc_bn_p42_40_eq :
    pc_bn_p42_40 = buildProbSlabCache spec_bn_p42.n ⟨85, 200⟩ ⟨86, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p42_41 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leafRhoFloor ⟨69002382, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p42_41 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_41 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_42 : SlimCountTreeJ :=
  (.split 1 (.leafRhoFloor ⟨75595981, 1000000000⟩ ⟨⟨[(false, ⟨false, 133052084941524798⟩), (false, ⟨false, 128300224765041769⟩), (false, ⟨false, 128003233504011579⟩), (false, ⟨false, 127854737873496484⟩), (true, ⟨false, 133052084941524798⟩), (true, ⟨false, 128300224765041769⟩), (true, ⟨false, 128003233504011579⟩), (true, ⟨false, 127854737873496484⟩)], [(false, ⟨false, 127823523337882837⟩), (true, ⟨false, 127823523337882837⟩)], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 2 (.leafRhoFloor ⟨93252128, 1000000000⟩ ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)))))))

private theorem ok_bn_p42_42 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_43 : SlimCountTreeJ := .split 0 t_bn_p42_41 t_bn_p42_42

private theorem ok_bn_p42_43 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_43 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_41 ok_bn_p42_42

private def t_bn_p42_44 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_44 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_45 : SlimCountTreeJ := .split 3 t_bn_p42_43 t_bn_p42_44

private theorem ok_bn_p42_45 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_43 ok_bn_p42_44

private def t_bn_p42_46 : SlimCountTreeJ := .split 1 t_bn_p42_38 t_bn_p42_45

private theorem ok_bn_p42_46 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨226293, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 4000000⟩, lamU := ⟨452586, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_38 ok_bn_p42_45

private def t_bn_p42_47 : SlimCountTreeJ := .split 3 t_bn_p42_37 t_bn_p42_46

private theorem ok_bn_p42_47 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_37 ok_bn_p42_46

private def t_bn_p42_48 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_bn_p42_48 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_49 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p42_49 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_50 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65367467916592824⟩), (false, ⟨false, 55296271393625801⟩), (false, ⟨false, 54037371828254923⟩), (false, ⟨false, 53407922045569484⟩), (false, ⟨false, 53329240822733804⟩), (false, ⟨false, 53289900211315964⟩), (true, ⟨false, 54431812993570229⟩), (true, ⟨false, 44360616470603206⟩), (true, ⟨false, 39325018209119694⟩), (true, ⟨false, 39010293317776974⟩), (true, ⟨false, 38852930872105614⟩), (true, ⟨false, 38774249649269934⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65560201893987225⟩), (false, ⟨false, 55494681338581055⟩), (false, ⟨false, 54236491269155283⟩), (false, ⟨false, 53607396234442397⟩), (false, ⟨false, 53450122475764175⟩), (false, ⟨false, 53430463255929397⟩), (true, ⟨false, 54239079016175827⟩), (true, ⟨false, 44173558460769657⟩), (true, ⟨false, 39140798183066572⟩), (true, ⟨false, 38826250665710129⟩), (true, ⟨false, 38668976907031907⟩), (true, ⟨false, 38629658467362351⟩), (true, ⟨false, 38609999247527573⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)))))))

private theorem ok_bn_p42_50 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_51 : SlimCountTreeJ := .split 1 t_bn_p42_49 t_bn_p42_50

private theorem ok_bn_p42_51 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_49 ok_bn_p42_50

private def t_bn_p42_52 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p42_52 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p42_53 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_53 = true := by
  prawitz_kernel_rfl

private def pc_bn_p42_54 : ProbSlabCache :=
  { n := 14, pL := ⟨168, 400⟩, pU := ⟨169, 400⟩,
    massTbl := [(⟨false, 529087595687676⟩, ⟨false, 562071609876050⟩), (⟨false, 5419139616437400⟩, ⟨false, 5698243217364096⟩), (⟨false, 25770237526651436⟩, ⟨false, 26821041350696502⟩), (⟨false, 75414201593144596⟩, ⟨false, 77688533567534708⟩), (⟨false, 151726191300492809⟩, ⟨false, 154707338397418807⟩), (⟨false, 222006288569551486⟩, ⟨false, 224058903885917100⟩), (⟨false, 243374326634700261⟩, ⟨false, 243630277715941116⟩), (⟨false, 201413235835612944⟩, ⟨false, 203703237768678648⟩), (⟨false, 127619593395840546⟩, ⟨false, 130400936298888255⟩), (⟨false, 61609458880749780⟩, ⟨false, 63601033865835466⟩), (⟨false, 22306873043030576⟩, ⟨false, 23265313253953771⟩), (⟨false, 5873910142992164⟩, ⟨false, 6189433986490664⟩), (⟨false, 1063380284507177⟩, ⟨false, 1132050155537847⟩), (⟨false, 118466769096284⟩, ⟨false, 127416900623306⟩), (⟨false, 6127591504980⟩, ⟨false, 6658458937953⟩)],
    cumHiTbl := [⟨false, 562071609876050⟩, ⟨false, 6260314827240146⟩, ⟨false, 33081356177936648⟩, ⟨false, 110769889745471356⟩, ⟨false, 265477228142890163⟩, ⟨false, 489536132028807263⟩, ⟨false, 732910458663510527⟩, ⟨false, 934323694499126903⟩, ⟨false, 1061943287894970452⟩, ⟨false, 1123552746775722234⟩, ⟨false, 1145859619818753811⟩, ⟨false, 1151733529961746339⟩, ⟨false, 1152796910246253607⟩, ⟨false, 1152915377015349919⟩, ⟨false, 1152921504606854900⟩],
    cdfMidTbl := [⟨⟨false, 545348089723941⟩, ⟨false, 545348089723942⟩⟩, ⟨⟨false, 6102480459740245⟩, ⟨false, 6102480459740274⟩⟩, ⟨⟨false, 32393837817236385⟩, ⟨false, 32393837817236596⟩⟩, ⟨⟨false, 108939733536253109⟩, ⟨false, 108939733536254048⟩⟩, ⟨⟨false, 262155519405797507⟩, ⟨false, 262155519405799447⟩⟩, ⟨⟨false, 485195345919992197⟩, ⟨false, 485195345919996139⟩⟩, ⟨⟨false, 728708590634735200⟩, ⟨false, 728708590634742145⟩⟩, ⟨⟨false, 931273141005282136⟩, ⟨false, 931273141005292513⟩⟩, ⟨⟨false, 1060282259343326080⟩, ⟨false, 1060282259343339460⟩⟩, ⟨⟨false, 1122882796247459308⟩, ⟨false, 1122882796247474690⟩⟩, ⟨⟨false, 1145665065077581109⟩, ⟨false, 1145665065077597492⟩⟩, ⟨⟨false, 1151695007819187893⟩, ⟨false, 1151695007819205004⟩⟩, ⟨⟨false, 1152792249020009477⟩, ⟨false, 1152792249020026679⟩⟩, ⟨⟨false, 1152915116700579951⟩, ⟨false, 1152915116700597181⟩⟩, ⟨⟨false, 1152921504606836083⟩, ⟨false, 1152921504606853315⟩⟩] }

private theorem pc_bn_p42_54_eq :
    pc_bn_p42_54 = buildProbSlabCache spec_bn_p42.n ⟨168, 400⟩ ⟨169, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p42_55 : ProbSlabCache :=
  { n := 14, pL := ⟨169, 400⟩, pU := ⟨170, 400⟩,
    massTbl := [(⟨false, 497908528817747⟩, ⟨false, 529087595687678⟩), (⟨false, 5152270863418420⟩, ⟨false, 5419139616437428⟩), (⟨false, 24753301322075417⟩, ⟨false, 25770237526651618⟩), (⟨false, 73183673473962324⟩, ⟨false, 75414201593144960⟩), (⟨false, 148753771082945028⟩, ⟨false, 151726191300493810⟩), (⟨false, 219896878992178388⟩, ⟨false, 222006288569553488⟩), (⟨false, 243630277715938113⟩, ⟨false, 243798713665243737⟩), (⟨false, 203703237768675216⟩, ⟨false, 205941770549524152⟩), (⟨false, 130400936298885252⟩, ⟨false, 133190601605400339⟩), (⟨false, 63601033865833464⟩, ⟨false, 65630151515704776⟩), (⟨false, 23265313253951769⟩, ⟨false, 24254621212325504⟩), (⟨false, 6189433986490300⟩, ⟨false, 6519028626237764⟩), (⟨false, 1132050155537665⟩, ⟨false, 1204603115717820⟩), (⟨false, 127416900623292⟩, ⟨false, 136978280717082⟩), (⟨false, 6658458937951⟩, ⟨false, 7231772584442⟩)],
    cumHiTbl := [⟨false, 529087595687678⟩, ⟨false, 5948227212125106⟩, ⟨false, 31718464738776724⟩, ⟨false, 107132666331921684⟩, ⟨false, 258858857632415494⟩, ⟨false, 480865146201968982⟩, ⟨false, 724495423917910098⟩, ⟨false, 928198661686588746⟩, ⟨false, 1058599597985477001⟩, ⟨false, 1122200631851312467⟩, ⟨false, 1145465945105266238⟩, ⟨false, 1151655379091756902⟩, ⟨false, 1152787429247294749⟩, ⟨false, 1152914846147918055⟩, ⟨false, 1152921504606856008⟩],
    cdfMidTbl := [⟨⟨false, 513278268725993⟩, ⟨false, 513278268725994⟩⟩, ⟨⟨false, 5797483612269511⟩, ⟨false, 5797483612269526⟩⟩, ⟨⟨false, 31055068155649427⟩, ⟨false, 31055068155649533⟩⟩, ⟨⟨false, 105348527246371935⟩, ⟨false, 105348527246372405⟩⟩, ⟨⟨false, 255587306503044041⟩, ⟨false, 255587306503046513⟩⟩, ⟨⟨false, 476545858208085191⟩, ⟨false, 476545858208089665⟩⟩, ⟨⟨false, 720271288884903281⟩, ⟨false, 720271288884910758⟩⟩, ⟨⟨false, 925100346212305217⟩, ⟨false, 925100346212316126⟩⟩, ⟨⟨false, 1056895181634737399⟩, ⟨false, 1056895181634751311⟩⟩, ⟨⟨false, 1121506098783261145⟩, ⟨false, 1121506098783277059⟩⟩, ⟨⟨false, 1145262173526590073⟩, ⟨false, 1145262173526606988⟩⟩, ⟨⟨false, 1151614616309463897⟩, ⟨false, 1151614616309481176⟩⟩, ⟨⟨false, 1152782446083538861⟩, ⟨false, 1152782446083556231⟩⟩, ⟨⟨false, 1152914564986729723⟩, ⟨false, 1152914564986747107⟩⟩, ⟨⟨false, 1152921504606838446⟩, ⟨false, 1152921504606855832⟩⟩] }

private theorem pc_bn_p42_55_eq :
    pc_bn_p42_55 = buildProbSlabCache spec_bn_p42.n ⟨169, 400⟩ ⟨170, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p42_56 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52023284009560571⟩), (false, ⟨false, 42152798235261019⟩), (false, ⟨false, 40918987513473575⟩), (false, ⟨false, 40302082152579853⟩), (false, ⟨false, 39993629472132992⟩), (false, ⟨false, 39839403131909561⟩), (false, ⟨false, 39800846546853703⟩), (false, ⟨false, 39781568254325774⟩), (true, ⟨false, 67775996900602481⟩), (true, ⟨false, 57905511126302929⟩), (true, ⟨false, 56671700404515485⟩), (true, ⟨false, 56054795043621763⟩), (true, ⟨false, 55746342363174902⟩), (true, ⟨false, 55707785778119044⟩)], [], .fast⟩, [], [4], 5, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p42_56 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_57 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52247173578621012⟩), (false, ⟨false, 42347645143011077⟩), (false, ⟨false, 41110204088559835⟩), (false, ⟨false, 40491483561334214⟩), (false, ⟨false, 40336803429527808⟩), (false, ⟨false, 40298133396576206⟩), (false, ⟨false, 40278798380100405⟩), (true, ⟨false, 67552107331542040⟩), (true, ⟨false, 57652578895932105⟩), (true, ⟨false, 56415137841480863⟩), (true, ⟨false, 56105777577868052⟩), (true, ⟨false, 55951097446061647⟩), (true, ⟨false, 55873757380158444⟩), (true, ⟨false, 55835087347206843⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43614509898918173⟩), (false, ⟨false, 38162696161553401⟩), (false, ⟨false, 35436789292871015⟩), (false, ⟨false, 35096050934285716⟩), (false, ⟨false, 35010866344639391⟩), (false, ⟨false, 34968274049816229⟩), (true, ⟨false, 81889498673633596⟩), (true, ⟨false, 80526545239292403⟩), (true, ⟨false, 79845068522121806⟩)], [(true, ⟨false, 79834919576870974⟩)], .fast⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_57 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_57 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_58 : SlimCountTreeJ := .split 0 t_bn_p42_56 t_bn_p42_57

private theorem ok_bn_p42_58 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_58 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_56 ok_bn_p42_57

private def t_bn_p42_59 : SlimCountTreeJ := .split 3 t_bn_p42_53 t_bn_p42_58

private theorem ok_bn_p42_59 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_53 ok_bn_p42_58

private def t_bn_p42_60 : SlimCountTreeJ := .split 1 t_bn_p42_52 t_bn_p42_59

private theorem ok_bn_p42_60 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_52 ok_bn_p42_59

private def t_bn_p42_61 : SlimCountTreeJ := .split 2 t_bn_p42_51 t_bn_p42_60

private theorem ok_bn_p42_61 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_51 ok_bn_p42_60

private def t_bn_p42_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p42_62 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_63 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65753079283329429⟩), (false, ⟨false, 55694209016226368⟩), (false, ⟨false, 54436850232838485⟩), (false, ⟨false, 53808170841144543⟩), (false, ⟨false, 53651000993221057⟩), (false, ⟨false, 53572416069259314⟩), (false, ⟨false, 53533123607278443⟩), (true, ⟨false, 54046201626833623⟩), (true, ⟨false, 43987331359730562⟩), (true, ⟨false, 38957896226179031⟩), (true, ⟨false, 38643556530332060⟩), (true, ⟨false, 38486386682408574⟩), (true, ⟨false, 38407801758446831⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65946203265316198⟩), (false, ⟨false, 55894955496060191⟩), (false, ⟨false, 54638549524903190⟩), (false, ⟨false, 54010346539324689⟩), (false, ⟨false, 53696245046535439⟩), (false, ⟨false, 53617719673338126⟩), (false, ⟨false, 53598088330038798⟩), (true, ⟨false, 53853077644846854⟩), (true, ⟨false, 43801829875590847⟩), (true, ⟨false, 38776205990962843⟩), (true, ⟨false, 38148003005384342⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))))

private theorem ok_bn_p42_63 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_63 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_64 : SlimCountTreeJ := .split 1 t_bn_p42_62 t_bn_p42_63

private theorem ok_bn_p42_64 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_64 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_62 ok_bn_p42_63

private def t_bn_p42_65 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p42_65 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_65 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_66 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p42_66 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_66 = true := by
  prawitz_kernel_rfl

private def pc_bn_p42_67 : ProbSlabCache :=
  { n := 14, pL := ⟨170, 400⟩, pU := ⟨171, 400⟩,
    massTbl := [(⟨false, 468442849408253⟩, ⟨false, 497908528817748⟩), (⟨false, 4897171098180606⟩, ⟨false, 5152270863418448⟩), (⟨false, 23769457098811060⟩, ⟨false, 24753301322075599⟩), (⟨false, 70996981028763244⟩, ⟨false, 73183673473962688⟩), (⟨false, 145791835496837530⟩, ⟨false, 148753771082946029⟩), (⟨false, 217732784890472852⟩, ⟨false, 219896878992180390⟩), (⟨false, 243798713665240734⟩, ⟨false, 243879735041078136⟩), (⟨false, 205941770549520720⟩, ⟨false, 208126935456142560⟩), (⟨false, 133190601605397336⟩, ⟨false, 135986867762557812⟩), (⟨false, 65630151515702774⟩, ⟨false, 67696519322844412⟩), (⟨false, 24254621212324503⟩, ⟨false, 25275338000451539⟩), (⟨false, 6519028626237400⟩, ⟨false, 6863172366934884⟩), (⟨false, 1204603115717729⟩, ⟨false, 1281225409111193⟩), (⟨false, 136978280717068⟩, ⟨false, 147188139037968⟩), (⟨false, 7231772584441⟩, ⟨false, 7850646218183⟩)],
    cumHiTbl := [⟨false, 497908528817748⟩, ⟨false, 5650179392236196⟩, ⟨false, 30403480714311795⟩, ⟨false, 103587154188274483⟩, ⟨false, 252340925271220512⟩, ⟨false, 472237804263400902⟩, ⟨false, 716036517928644639⟩, ⟨false, 921978288478168791⟩, ⟨false, 1055168890083569130⟩, ⟨false, 1120799041599273906⟩, ⟨false, 1145053662811599410⟩, ⟨false, 1151572691437837174⟩, ⟨false, 1152777294553554994⟩, ⟨false, 1152914272834272076⟩, ⟨false, 1152921504606856518⟩],
    cdfMidTbl := [⟨⟨false, 482967068981087⟩, ⟨false, 482967068981088⟩⟩, ⟨⟨false, 5506245472719003⟩, ⟨false, 5506245472719032⟩⟩, ⟨⟨false, 29763536500791105⟩, ⟨false, 29763536500791316⟩⟩, ⟨⟨false, 101848383913188561⟩, ⟨false, 101848383913189136⟩⟩, ⟨⟨false, 249119768795488239⟩, ⟨false, 249119768795489815⟩⟩, ⟨⟨false, 467941303631498345⟩, ⟨false, 467941303631501923⟩⟩, ⟨⟨false, 711791445393193814⟩, ⟨false, 711791445393200395⟩⟩, ⟨⟨false, 918832586608851134⟩, ⟨false, 918832586608861147⟩⟩, ⟨⟨false, 1053420605149637945⟩, ⟨false, 1053420605149650961⟩⟩, ⟨⟨false, 1120079304238103429⟩, ⟨false, 1120079304238118447⟩⟩, ⟨⟨false, 1144840324269875453⟩, ⟨false, 1144840324269891472⟩⟩, ⟨⟨false, 1151529575868872693⟩, ⟨false, 1151529575868889076⟩⟩, ⟨⟨false, 1152771969548207137⟩, ⟨false, 1152771969548223611⟩⟩, ⟨⟨false, 1152913969295032353⟩, ⟨false, 1152913969295048841⟩⟩, ⟨⟨false, 1152921504606838671⟩, ⟨false, 1152921504606855160⟩⟩] }

private theorem pc_bn_p42_67_eq :
    pc_bn_p42_67 = buildProbSlabCache spec_bn_p42.n ⟨170, 400⟩ ⟨171, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p42_68 : ProbSlabCache :=
  { n := 14, pL := ⟨171, 400⟩, pU := ⟨172, 400⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 468442849408255⟩), (⟨false, 4653388956562682⟩, ⟨false, 4897171098180634⟩), (⟨false, 22817933567706459⟩, ⟨false, 23769457098811242⟩), (⟨false, 68854115327114208⟩, ⟨false, 70996981028763608⟩), (⟨false, 142842090130372633⟩, ⟨false, 145791835496838531⟩), (⟨false, 215516135986177026⟩, ⟨false, 217732784890474854⟩), (⟨false, 243873522300146739⟩, ⟨false, 243887740830916182⟩), (⟨false, 208126935456139128⟩, ⟨false, 210256871356519416⟩), (⟨false, 135986867762554809⟩, ⟨false, 138787978680510159⟩), (⟨false, 67696519322842410⟩, ⟨false, 69799802143415344⟩), (⟨false, 25275338000449537⟩, ⟨false, 26327995545323472⟩), (⟨false, 6863172366934156⟩, ⟨false, 7222352844969080⟩), (⟨false, 1281225409111102⟩, ⟨false, 1362110404972317⟩), (⟨false, 147188139037954⟩, ⟨false, 158085688026476⟩), (⟨false, 7850646218181⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 468442849408255⟩, ⟨false, 5365613947588889⟩, ⟨false, 29135071046400131⟩, ⟨false, 100132052075163739⟩, ⟨false, 245923887572002270⟩, ⟨false, 463656672462477124⟩, ⟨false, 707536407503555260⟩, ⟨false, 915663342959697820⟩, ⟨false, 1051650210722255632⟩, ⟨false, 1119346730045100044⟩, ⟨false, 1144622068045551583⟩, ⟨false, 1151485240412486467⟩, ⟨false, 1152766465821597660⟩, ⟨false, 1152913653960635628⟩, ⟨false, 1152921504606853811⟩],
    cdfMidTbl := [⟨⟨false, 454325091714019⟩, ⟨false, 454325091714020⟩⟩, ⟨⟨false, 5228218068542715⟩, ⟨false, 5228218068542744⟩⟩, ⟨⟨false, 28517921332961943⟩, ⟨false, 28517921332962063⟩⟩, ⟨⟨false, 98437993277782859⟩, ⟨false, 98437993277783343⟩⟩, ⟨⟨false, 242753327767831581⟩, ⟨false, 242753327767833066⟩⟩, ⟨⟨false, 459384223741952209⟩, ⟨false, 459384223741955696⟩⟩, ⟨⟨false, 703271742294874453⟩, ⟨false, 703271742294880943⟩⟩, ⟨⟨false, 912470664117073333⟩, ⟨false, 912470664117083255⟩⟩, ⟨⟨false, 1049857592808292540⟩, ⟨false, 1049857592808305465⟩⟩, ⟨⟨false, 1118601161796022176⟩, ⟨false, 1118601161796037103⟩⟩, ⟨⟨false, 1144398803111985693⟩, ⟨false, 1144398803112001621⟩⟩, ⟨⟨false, 1151439655287339053⟩, ⟨false, 1151439655287355709⟩⟩, ⟨⟨false, 1152760777987637909⟩, ⟨false, 1152760777987654656⟩⟩, ⟨⟨false, 1152913326409183933⟩, ⟨false, 1152913326409200708⟩⟩, ⟨⟨false, 1152921504606837932⟩, ⟨false, 1152921504606854709⟩⟩] }

private theorem pc_bn_p42_68_eq :
    pc_bn_p42_68 = buildProbSlabCache spec_bn_p42.n ⟨171, 400⟩ ⟨172, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p42_69 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43842703422871896⟩), (false, ⟨false, 38362365495012909⟩), (false, ⟨false, 35622196531083415⟩), (true, ⟨false, 81661305149679874⟩), (true, ⟨false, 80291220667715127⟩), (true, ⟨false, 80205590387592330⟩)], [(true, ⟨false, 80195242001688818⟩)], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_69 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_70 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_70 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_70 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_71 : SlimCountTreeJ := .split 0 t_bn_p42_69 t_bn_p42_70

private theorem ok_bn_p42_71 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_71 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_69 ok_bn_p42_70

private def t_bn_p42_72 : SlimCountTreeJ := .split 3 t_bn_p42_66 t_bn_p42_71

private theorem ok_bn_p42_72 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_66 ok_bn_p42_71

private def t_bn_p42_73 : SlimCountTreeJ := .split 1 t_bn_p42_65 t_bn_p42_72

private theorem ok_bn_p42_73 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_65 ok_bn_p42_72

private def t_bn_p42_74 : SlimCountTreeJ := .split 2 t_bn_p42_64 t_bn_p42_73

private theorem ok_bn_p42_74 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_64 ok_bn_p42_73

private def t_bn_p42_75 : SlimCountTreeJ := .split 0 t_bn_p42_61 t_bn_p42_74

private theorem ok_bn_p42_75 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_75 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_61 ok_bn_p42_74

private def t_bn_p42_76 : SlimCountTreeJ := .split 3 t_bn_p42_48 t_bn_p42_75

private theorem ok_bn_p42_76 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_48 ok_bn_p42_75

private def t_bn_p42_77 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63042439799127648⟩), (false, ⟨false, 54060606281062290⟩), (false, ⟨false, 49569689522029611⟩), (false, ⟨false, 48446960332271441⟩), (false, ⟨false, 48166278034831898⟩), (false, ⟨false, 48025936886112127⟩), (false, ⟨false, 47955766311752241⟩), (true, ⟨false, 51052113448646688⟩), (true, ⟨false, 42070279930581330⟩), (true, ⟨false, 37579363171548651⟩), (true, ⟨false, 35333904792032312⟩), (true, ⟨false, 34211175602274142⟩), (true, ⟨false, 33649811007395057⟩), (true, ⟨false, 33369128709955515⟩), (true, ⟨false, 33228787561235744⟩), (true, ⟨false, 33211244917645772⟩)], [], .fast⟩, [], [4, 6], 6, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74889624927986684⟩), (false, ⟨false, 60991888430481575⟩), (false, ⟨false, 54043020181729020⟩), (false, ⟨false, 50568586057352743⟩), (false, ⟨false, 48831368995164604⟩), (false, ⟨false, 48614216862391086⟩), (false, ⟨false, 48505640796004327⟩), (false, ⟨false, 48451352762810948⟩), (false, ⟨false, 48437780754512603⟩), (true, ⟨false, 27795472995010218⟩), (true, ⟨false, 13897736497505109⟩), (true, ⟨false, 6948868248752554⟩), (true, ⟨false, 3474434124376277⟩), (true, ⟨false, 1737217062188138⟩), (true, ⟨false, 868608531094069⟩), (true, ⟨false, 841464514497379⟩)], [(false, ⟨false, 47765966343744534⟩), (false, ⟨false, 47430059138360500⟩), (false, ⟨false, 47262105535668483⟩), (false, ⟨false, 47178128734322474⟩), (false, ⟨false, 47136140333649470⟩), (false, ⟨false, 47115146133312968⟩), (false, ⟨false, 47104649033144717⟩), (false, ⟨false, 47099400483060591⟩), (false, ⟨false, 47096776208018528⟩), (false, ⟨false, 47095464070497497⟩), (false, ⟨false, 47094808001736981⟩), (false, ⟨false, 47094479967356723⟩), (true, ⟨false, 420732257248689⟩), (true, ⟨false, 210366128624344⟩), (true, ⟨false, 105183064312172⟩), (true, ⟨false, 52591532156086⟩), (true, ⟨false, 26295766078043⟩), (true, ⟨false, 13147883039021⟩), (true, ⟨false, 6573941519510⟩), (true, ⟨false, 3286970759755⟩), (true, ⟨false, 1643485379877⟩), (true, ⟨false, 821742689938⟩), (true, ⟨false, 410871344969⟩), (true, ⟨false, 205435672484⟩), (false, ⟨false, 47094315950166594⟩), (false, ⟨false, 47094233941571530⟩), (false, ⟨false, 47094192937273998⟩), (false, ⟨false, 47094172435125232⟩), (false, ⟨false, 47094162184050849⟩), (false, ⟨false, 47094157058513657⟩), (false, ⟨false, 47094154495745061⟩), (false, ⟨false, 47094153214360763⟩), (false, ⟨false, 47094152573668614⟩), (false, ⟨false, 47094152253322540⟩), (false, ⟨false, 47094152093149503⟩), (false, ⟨false, 47094152013062984⟩), (true, ⟨false, 102717836242⟩), (true, ⟨false, 51358918121⟩), (true, ⟨false, 25679459060⟩), (true, ⟨false, 12839729530⟩), (true, ⟨false, 6419864765⟩), (true, ⟨false, 3209932382⟩), (true, ⟨false, 1604966191⟩), (true, ⟨false, 802483095⟩), (true, ⟨false, 401241547⟩), (true, ⟨false, 200620773⟩), (true, ⟨false, 100310386⟩), (true, ⟨false, 50155193⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58288057719770939⟩), (false, ⟨false, 44842079504210958⟩), (false, ⟨false, 38119090396430968⟩), (false, ⟨false, 34757595842540973⟩), (false, ⟨false, 33076848565595975⟩), (false, ⟨false, 32236474927123476⟩), (false, ⟨false, 32026381517505351⟩), (true, ⟨false, 44397040203225963⟩), (true, ⟨false, 30951061987665982⟩), (true, ⟨false, 24228072879885992⟩), (true, ⟨false, 20866578325995997⟩), (true, ⟨false, 19185831049050999⟩), (true, ⟨false, 18345457410578500⟩), (true, ⟨false, 18135364000960375⟩), (true, ⟨false, 18030317296151313⟩), (true, ⟨false, 18004055619949047⟩)], [(false, ⟨false, 31711241403078164⟩), (false, ⟨false, 31553671345864571⟩), (false, ⟨false, 31474886317257774⟩), (false, ⟨false, 31435493802954376⟩), (false, ⟨false, 31415797545802677⟩), (false, ⟨false, 31405949417226827⟩), (false, ⟨false, 31401025352938902⟩), (false, ⟨false, 31398563320794940⟩), (false, ⟨false, 31397332304722959⟩), (false, ⟨false, 31396716796686968⟩), (false, ⟨false, 31396409042668973⟩), (false, ⟨false, 31396255165659975⟩), (true, ⟨false, 17754569696027524⟩), (true, ⟨false, 17629826734066763⟩), (true, ⟨false, 17567455253086382⟩), (true, ⟨false, 17536269512596192⟩), (true, ⟨false, 17520676642351097⟩), (true, ⟨false, 17512880207228549⟩), (true, ⟨false, 17508981989667275⟩), (true, ⟨false, 17507032880886638⟩), (true, ⟨false, 17506058326496320⟩), (true, ⟨false, 17505571049301161⟩), (true, ⟨false, 17505327410703581⟩), (true, ⟨false, 17505205591404791⟩), (false, ⟨false, 31396178227155476⟩), (false, ⟨false, 31396139757903227⟩), (false, ⟨false, 31396120523277102⟩), (false, ⟨false, 31396110905964040⟩), (false, ⟨false, 31396106097307509⟩), (false, ⟨false, 31396103692979243⟩), (false, ⟨false, 31396102490815110⟩), (false, ⟨false, 31396101889733044⟩), (false, ⟨false, 31396101589192011⟩), (false, ⟨false, 31396101438921494⟩), (false, ⟨false, 31396101363786236⟩), (false, ⟨false, 31396101326218607⟩), (true, ⟨false, 17505144681755396⟩), (true, ⟨false, 17505114226930699⟩), (true, ⟨false, 17505098999518350⟩), (true, ⟨false, 17505091385812176⟩), (true, ⟨false, 17505087578959089⟩), (true, ⟨false, 17505085675532545⟩), (true, ⟨false, 17505084723819273⟩), (true, ⟨false, 17505084247962637⟩), (true, ⟨false, 17505084010034319⟩), (true, ⟨false, 17505083891070160⟩), (true, ⟨false, 17505083831588081⟩), (true, ⟨false, 17505083801847041⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58764007299748195⟩), (false, ⟨false, 45351868125829645⟩), (false, ⟨false, 38645798538870370⟩), (false, ⟨false, 35292763745390733⟩), (false, ⟨false, 33616246348650914⟩), (false, ⟨false, 32777987650281005⟩), (false, ⟨false, 32568422975688527⟩), (false, ⟨false, 32463640638392288⟩), (false, ⟨false, 32411249469744169⟩), (false, ⟨false, 32385053885420109⟩), (false, ⟨false, 32371956093258079⟩), (true, ⟨false, 43921090623248708⟩), (true, ⟨false, 30508951449330158⟩), (true, ⟨false, 23802881862370883⟩), (true, ⟨false, 20449847068891246⟩), (true, ⟨false, 18773329672151427⟩), (true, ⟨false, 17935070973781518⟩), (true, ⟨false, 17515941624596563⟩), (true, ⟨false, 17463550455948443⟩), (true, ⟨false, 17450452663786413⟩)], [(false, ⟨false, 32155842522584587⟩), (false, ⟨false, 32047785737247841⟩), (false, ⟨false, 31993757344579468⟩), (false, ⟨false, 31966743148245282⟩), (false, ⟨false, 31953236050078189⟩), (false, ⟨false, 31946482500994642⟩), (false, ⟨false, 31943105726452869⟩), (false, ⟨false, 31941417339181982⟩), (false, ⟨false, 31940573145546539⟩), (false, ⟨false, 31940151048728817⟩), (false, ⟨false, 31939940000319956⟩), (false, ⟨false, 31939834476115526⟩), (true, ⟨false, 17273632469599011⟩), (true, ⟨false, 17185222372505310⟩), (true, ⟨false, 17141017323958459⟩), (true, ⟨false, 17118914799685034⟩), (true, ⟨false, 17107863537548321⟩), (true, ⟨false, 17102337906479965⟩), (true, ⟨false, 17099575090945787⟩), (true, ⟨false, 17098193683178698⟩), (true, ⟨false, 17097502979295153⟩), (true, ⟨false, 17097157627353381⟩), (true, ⟨false, 17096984951382495⟩), (true, ⟨false, 17096898613397052⟩), (false, ⟨false, 31939781714013311⟩), (false, ⟨false, 31939755332962203⟩), (false, ⟨false, 31939742142436649⟩), (false, ⟨false, 31939735547173872⟩), (false, ⟨false, 31939732249542484⟩), (false, ⟨false, 31939730600726790⟩), (false, ⟨false, 31939729776318943⟩), (false, ⟨false, 31939729364115019⟩), (false, ⟨false, 31939729158013057⟩), (false, ⟨false, 31939729054962076⟩), (false, ⟨false, 31939729003436586⟩), (false, ⟨false, 31939728977673841⟩), (true, ⟨false, 17096855444404330⟩), (true, ⟨false, 17096833859907969⟩), (true, ⟨false, 17096823067659789⟩), (true, ⟨false, 17096817671535699⟩), (true, ⟨false, 17096814973473654⟩), (true, ⟨false, 17096813624442631⟩), (true, ⟨false, 17096812949927120⟩), (true, ⟨false, 17096812612669364⟩), (true, ⟨false, 17096812444040486⟩), (true, ⟨false, 17096812359726047⟩), (true, ⟨false, 17096812317568828⟩), (true, ⟨false, 17096812296490218⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_77 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_78 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 77383605919036833⟩), (false, ⟨false, 68205869086852457⟩), (false, ⟨false, 63617000670760269⟩), (false, ⟨false, 63043392118748745⟩), (false, ⟨false, 62899989980745864⟩), (false, ⟨false, 62864139446245143⟩), (true, ⟨false, 36710947328737502⟩), (true, ⟨false, 18355473664368751⟩), (true, ⟨false, 17208256560345704⟩), (true, ⟨false, 16634648008334180⟩), (true, ⟨false, 16491245870331299⟩), (true, ⟨false, 16419544801329858⟩), (true, ⟨false, 16383694266829138⟩), (true, ⟨false, 16365768999578778⟩)], [(false, ⟨false, 62820796710198373⟩), (false, ⟨false, 62799125342174988⟩), (false, ⟨false, 62788289658163296⟩), (false, ⟨false, 62782871816157450⟩), (false, ⟨false, 62777473814881605⟩)], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60611579387633102⟩), (false, ⟨false, 45014243152358558⟩), (false, ⟨false, 41114909093539922⟩), (false, ⟨false, 39165242064130604⟩), (false, ⟨false, 38677825306778274⟩), (false, ⟨false, 38434116928102109⟩), (false, ⟨false, 38312262738764027⟩), (false, ⟨false, 38251335644094986⟩), (false, ⟨false, 38236103870427725⟩), (true, ⟨false, 47778246197752517⟩), (true, ⟨false, 32180909962477973⟩), (true, ⟨false, 24382241844840701⟩), (true, ⟨false, 24138533466164536⟩), (true, ⟨false, 24016679276826453⟩), (true, ⟨false, 23955752182157412⟩), (true, ⟨false, 23940520408490151⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60836713827702089⟩), (false, ⟨false, 45252746777735670⟩), (false, ⟨false, 41356755015244065⟩), (false, ⟨false, 39408759133998263⟩), (false, ⟨false, 38434761193375362⟩), (true, ⟨false, 47553111757683531⟩), (true, ⟨false, 31969144707717112⟩), (true, ⟨false, 24177161182733903⟩), (true, ⟨false, 23933661697578177⟩), (true, ⟨false, 23811911955000314⟩), (true, ⟨false, 23751037083711383⟩), (true, ⟨false, 23720599648066917⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_78 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_79 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 77383605919036833⟩), (false, ⟨false, 68205869086852457⟩), (false, ⟨false, 63617000670760269⟩), (false, ⟨false, 63043392118748745⟩), (false, ⟨false, 62899989980745864⟩), (false, ⟨false, 62864139446245143⟩), (true, ⟨false, 36710947328737502⟩), (true, ⟨false, 18355473664368751⟩), (true, ⟨false, 17208256560345704⟩), (true, ⟨false, 16634648008334180⟩), (true, ⟨false, 16491245870331299⟩), (true, ⟨false, 16419544801329858⟩), (true, ⟨false, 16383694266829138⟩), (true, ⟨false, 16365768999578778⟩)], [(false, ⟨false, 62820796710198373⟩), (false, ⟨false, 62799125342174988⟩), (false, ⟨false, 62788289658163296⟩), (false, ⟨false, 62782871816157450⟩), (false, ⟨false, 62777473814881605⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 60611579387633102⟩), (false, ⟨false, 45014243152358558⟩), (false, ⟨false, 41114909093539922⟩), (false, ⟨false, 39165242064130604⟩), (false, ⟨false, 38677825306778274⟩), (false, ⟨false, 38434116928102109⟩), (false, ⟨false, 38312262738764027⟩), (false, ⟨false, 38251335644094986⟩), (false, ⟨false, 38236103870427725⟩), (true, ⟨false, 47778246197752517⟩), (true, ⟨false, 32180909962477973⟩), (true, ⟨false, 24382241844840701⟩), (true, ⟨false, 24138533466164536⟩), (true, ⟨false, 24016679276826453⟩), (true, ⟨false, 23955752182157412⟩), (true, ⟨false, 23940520408490151⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 60836713827702089⟩), (false, ⟨false, 45252746777735670⟩), (false, ⟨false, 41356755015244065⟩), (false, ⟨false, 39408759133998263⟩), (false, ⟨false, 38434761193375362⟩), (true, ⟨false, 47553111757683531⟩), (true, ⟨false, 31969144707717112⟩), (true, ⟨false, 24177161182733903⟩), (true, ⟨false, 23933661697578177⟩), (true, ⟨false, 23811911955000314⟩), (true, ⟨false, 23751037083711383⟩), (true, ⟨false, 23720599648066917⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p42_79 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_80 : SlimCountTreeJ := .split 3 t_bn_p42_78 t_bn_p42_79

private theorem ok_bn_p42_80 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_78 ok_bn_p42_79

private def t_bn_p42_81 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74889624927986684⟩), (false, ⟨false, 60991888430481575⟩), (false, ⟨false, 54043020181729020⟩), (false, ⟨false, 50568586057352743⟩), (false, ⟨false, 48831368995164604⟩), (false, ⟨false, 48614216862391086⟩), (false, ⟨false, 48505640796004327⟩), (false, ⟨false, 48451352762810948⟩), (false, ⟨false, 48437780754512603⟩), (true, ⟨false, 27795472995010218⟩), (true, ⟨false, 13897736497505109⟩), (true, ⟨false, 6948868248752554⟩), (true, ⟨false, 3474434124376277⟩), (true, ⟨false, 1737217062188138⟩), (true, ⟨false, 868608531094069⟩), (true, ⟨false, 841464514497379⟩)], [(false, ⟨false, 47765966343744534⟩), (false, ⟨false, 47430059138360500⟩), (false, ⟨false, 47262105535668483⟩), (false, ⟨false, 47178128734322474⟩), (false, ⟨false, 47136140333649470⟩), (false, ⟨false, 47115146133312968⟩), (false, ⟨false, 47104649033144717⟩), (false, ⟨false, 47099400483060591⟩), (false, ⟨false, 47096776208018528⟩), (false, ⟨false, 47095464070497497⟩), (false, ⟨false, 47094808001736981⟩), (false, ⟨false, 47094479967356723⟩), (true, ⟨false, 420732257248689⟩), (true, ⟨false, 210366128624344⟩), (true, ⟨false, 105183064312172⟩), (true, ⟨false, 52591532156086⟩), (true, ⟨false, 26295766078043⟩), (true, ⟨false, 13147883039021⟩), (true, ⟨false, 6573941519510⟩), (true, ⟨false, 3286970759755⟩), (true, ⟨false, 1643485379877⟩), (true, ⟨false, 821742689938⟩), (true, ⟨false, 410871344969⟩), (true, ⟨false, 205435672484⟩), (false, ⟨false, 47094315950166594⟩), (false, ⟨false, 47094233941571530⟩), (false, ⟨false, 47094192937273998⟩), (false, ⟨false, 47094172435125232⟩), (false, ⟨false, 47094162184050849⟩), (false, ⟨false, 47094157058513657⟩), (false, ⟨false, 47094154495745061⟩), (false, ⟨false, 47094153214360763⟩), (false, ⟨false, 47094152573668614⟩), (false, ⟨false, 47094152253322540⟩), (false, ⟨false, 47094152093149503⟩), (false, ⟨false, 47094152013062984⟩), (true, ⟨false, 102717836242⟩), (true, ⟨false, 51358918121⟩), (true, ⟨false, 25679459060⟩), (true, ⟨false, 12839729530⟩), (true, ⟨false, 6419864765⟩), (true, ⟨false, 3209932382⟩), (true, ⟨false, 1604966191⟩), (true, ⟨false, 802483095⟩), (true, ⟨false, 401241547⟩), (true, ⟨false, 200620773⟩), (true, ⟨false, 100310386⟩), (true, ⟨false, 50155193⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58288057719770939⟩), (false, ⟨false, 44842079504210958⟩), (false, ⟨false, 38119090396430968⟩), (false, ⟨false, 34757595842540973⟩), (false, ⟨false, 33076848565595975⟩), (false, ⟨false, 32236474927123476⟩), (false, ⟨false, 32026381517505351⟩), (true, ⟨false, 44397040203225963⟩), (true, ⟨false, 30951061987665982⟩), (true, ⟨false, 24228072879885992⟩), (true, ⟨false, 20866578325995997⟩), (true, ⟨false, 19185831049050999⟩), (true, ⟨false, 18345457410578500⟩), (true, ⟨false, 18135364000960375⟩), (true, ⟨false, 18030317296151313⟩), (true, ⟨false, 18004055619949047⟩)], [(false, ⟨false, 31711241403078164⟩), (false, ⟨false, 31553671345864571⟩), (false, ⟨false, 31474886317257774⟩), (false, ⟨false, 31435493802954376⟩), (false, ⟨false, 31415797545802677⟩), (false, ⟨false, 31405949417226827⟩), (false, ⟨false, 31401025352938902⟩), (false, ⟨false, 31398563320794940⟩), (false, ⟨false, 31397332304722959⟩), (false, ⟨false, 31396716796686968⟩), (false, ⟨false, 31396409042668973⟩), (false, ⟨false, 31396255165659975⟩), (true, ⟨false, 17754569696027524⟩), (true, ⟨false, 17629826734066763⟩), (true, ⟨false, 17567455253086382⟩), (true, ⟨false, 17536269512596192⟩), (true, ⟨false, 17520676642351097⟩), (true, ⟨false, 17512880207228549⟩), (true, ⟨false, 17508981989667275⟩), (true, ⟨false, 17507032880886638⟩), (true, ⟨false, 17506058326496320⟩), (true, ⟨false, 17505571049301161⟩), (true, ⟨false, 17505327410703581⟩), (true, ⟨false, 17505205591404791⟩), (false, ⟨false, 31396178227155476⟩), (false, ⟨false, 31396139757903227⟩), (false, ⟨false, 31396120523277102⟩), (false, ⟨false, 31396110905964040⟩), (false, ⟨false, 31396106097307509⟩), (false, ⟨false, 31396103692979243⟩), (false, ⟨false, 31396102490815110⟩), (false, ⟨false, 31396101889733044⟩), (false, ⟨false, 31396101589192011⟩), (false, ⟨false, 31396101438921494⟩), (false, ⟨false, 31396101363786236⟩), (false, ⟨false, 31396101326218607⟩), (true, ⟨false, 17505144681755396⟩), (true, ⟨false, 17505114226930699⟩), (true, ⟨false, 17505098999518350⟩), (true, ⟨false, 17505091385812176⟩), (true, ⟨false, 17505087578959089⟩), (true, ⟨false, 17505085675532545⟩), (true, ⟨false, 17505084723819273⟩), (true, ⟨false, 17505084247962637⟩), (true, ⟨false, 17505084010034319⟩), (true, ⟨false, 17505083891070160⟩), (true, ⟨false, 17505083831588081⟩), (true, ⟨false, 17505083801847041⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))

private theorem ok_bn_p42_81 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_82 : SlimCountTreeJ := .split 1 t_bn_p42_80 t_bn_p42_81

private theorem ok_bn_p42_82 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_80 ok_bn_p42_81

private def t_bn_p42_83 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 77736852784073938⟩), (false, ⟨false, 68647427668148838⟩), (false, ⟨false, 64102715110186288⟩), (false, ⟨false, 62966536970695650⟩), (false, ⟨false, 62398447900950331⟩), (false, ⟨false, 62327436767232166⟩), (false, ⟨false, 62291931200373083⟩), (true, ⟨false, 36357700463700398⟩), (true, ⟨false, 18178850231850199⟩), (true, ⟨false, 15906493952868924⟩), (true, ⟨false, 15622449417996264⟩), (true, ⟨false, 15480427150559934⟩), (true, ⟨false, 15444921583700851⟩), (true, ⟨false, 15427168800271310⟩)], [(false, ⟨false, 62128550115373086⟩), (false, ⟨false, 62087704844123087⟩), (false, ⟨false, 62067282208498087⟩), (false, ⟨false, 62057070890685587⟩), (false, ⟨false, 62051965231779337⟩)], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 61062020079339464⟩), (false, ⟨false, 45493686888671239⟩), (false, ⟨false, 41601603591004183⟩), (false, ⟨false, 39655561942170655⟩), (false, ⟨false, 38682541117753891⟩), (false, ⟨false, 38560913514701795⟩), (true, ⟨false, 47327805506046155⟩), (true, ⟨false, 31759472315377930⟩), (true, ⟨false, 23975305720043818⟩), (true, ⟨false, 23488795307835436⟩), (true, ⟨false, 23473591857453924⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 61287617425217349⟩), (false, ⟨false, 45737177983910778⟩), (false, ⟨false, 41849568123584135⟩), (false, ⟨false, 39905763193420813⟩), (false, ⟨false, 38933860728339152⟩), (false, ⟨false, 38690885112068737⟩), (false, ⟨false, 38660513160034935⟩), (false, ⟨false, 38645327184018034⟩), (true, ⟨false, 47102208160168270⟩), (true, ⟨false, 31551768718861699⟩), (true, ⟨false, 23776548998208413⟩), (true, ⟨false, 23290597765667582⟩), (true, ⟨false, 23169109957532374⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_83 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_83 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_84 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 77736852784073938⟩), (false, ⟨false, 68647427668148838⟩), (false, ⟨false, 64102715110186288⟩), (false, ⟨false, 62966536970695650⟩), (false, ⟨false, 62398447900950331⟩), (false, ⟨false, 62327436767232166⟩), (false, ⟨false, 62291931200373083⟩), (true, ⟨false, 36357700463700398⟩), (true, ⟨false, 18178850231850199⟩), (true, ⟨false, 15906493952868924⟩), (true, ⟨false, 15622449417996264⟩), (true, ⟨false, 15480427150559934⟩), (true, ⟨false, 15444921583700851⟩), (true, ⟨false, 15427168800271310⟩)], [(false, ⟨false, 62128550115373086⟩), (false, ⟨false, 62087704844123087⟩), (false, ⟨false, 62067282208498087⟩), (false, ⟨false, 62057070890685587⟩), (false, ⟨false, 62051965231779337⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63409387416131217⟩), (false, ⟨false, 54489509083181474⟩), (false, ⟨false, 50029569916706603⟩), (false, ⟨false, 47799600333469167⟩), (false, ⟨false, 46684615541850449⟩), (false, ⟨false, 46405869343945769⟩), (false, ⟨false, 46266496244993429⟩), (false, ⟨false, 46196809695517259⟩), (false, ⟨false, 46161966420779174⟩), (false, ⟨false, 46144544783410132⟩), (true, ⟨false, 50685165831643118⟩), (true, ⟨false, 32845409165743633⟩), (true, ⟨false, 31730424374124915⟩), (true, ⟨false, 31172931978315556⟩), (true, ⟨false, 31033558879363216⟩), (true, ⟨false, 30998715604625131⟩), (true, ⟨false, 30981293967256088⟩)], [], .fast⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 61062020079339464⟩), (false, ⟨false, 45493686888671239⟩), (false, ⟨false, 41601603591004183⟩), (false, ⟨false, 39655561942170655⟩), (false, ⟨false, 38682541117753891⟩), (false, ⟨false, 38560913514701795⟩), (true, ⟨false, 47327805506046155⟩), (true, ⟨false, 31759472315377930⟩), (true, ⟨false, 23975305720043818⟩), (true, ⟨false, 23488795307835436⟩), (true, ⟨false, 23473591857453924⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63618842114378062⟩), (false, ⟨false, 54707250753329047⟩), (false, ⟨false, 50251455072804540⟩), (false, ⟨false, 48023557232542286⟩), (false, ⟨false, 46909608312411159⟩), (false, ⟨false, 46352633852345596⟩), (false, ⟨false, 46213390237329205⟩), (true, ⟨false, 50475711133396273⟩), (true, ⟨false, 32652528411298244⟩), (true, ⟨false, 31538579491167117⟩), (true, ⟨false, 30981605031101553⟩), (true, ⟨false, 30703117801068771⟩)], [], .fast⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 61287617425217349⟩), (false, ⟨false, 45737177983910778⟩), (false, ⟨false, 41849568123584135⟩), (false, ⟨false, 39905763193420813⟩), (false, ⟨false, 38933860728339152⟩), (false, ⟨false, 38690885112068737⟩), (false, ⟨false, 38660513160034935⟩), (false, ⟨false, 38645327184018034⟩), (true, ⟨false, 47102208160168270⟩), (true, ⟨false, 31551768718861699⟩), (true, ⟨false, 23776548998208413⟩), (true, ⟨false, 23290597765667582⟩), (true, ⟨false, 23169109957532374⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p42_84 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_85 : SlimCountTreeJ := .split 3 t_bn_p42_83 t_bn_p42_84

private theorem ok_bn_p42_85 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_83 ok_bn_p42_84

private def t_bn_p42_86 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58764007299748195⟩), (false, ⟨false, 45351868125829645⟩), (false, ⟨false, 38645798538870370⟩), (false, ⟨false, 35292763745390733⟩), (false, ⟨false, 33616246348650914⟩), (false, ⟨false, 32777987650281005⟩), (false, ⟨false, 32568422975688527⟩), (false, ⟨false, 32463640638392288⟩), (false, ⟨false, 32411249469744169⟩), (false, ⟨false, 32385053885420109⟩), (false, ⟨false, 32371956093258079⟩), (true, ⟨false, 43921090623248708⟩), (true, ⟨false, 30508951449330158⟩), (true, ⟨false, 23802881862370883⟩), (true, ⟨false, 20449847068891246⟩), (true, ⟨false, 18773329672151427⟩), (true, ⟨false, 17935070973781518⟩), (true, ⟨false, 17515941624596563⟩), (true, ⟨false, 17463550455948443⟩), (true, ⟨false, 17450452663786413⟩)], [(false, ⟨false, 32155842522584587⟩), (false, ⟨false, 32047785737247841⟩), (false, ⟨false, 31993757344579468⟩), (false, ⟨false, 31966743148245282⟩), (false, ⟨false, 31953236050078189⟩), (false, ⟨false, 31946482500994642⟩), (false, ⟨false, 31943105726452869⟩), (false, ⟨false, 31941417339181982⟩), (false, ⟨false, 31940573145546539⟩), (false, ⟨false, 31940151048728817⟩), (false, ⟨false, 31939940000319956⟩), (false, ⟨false, 31939834476115526⟩), (true, ⟨false, 17273632469599011⟩), (true, ⟨false, 17185222372505310⟩), (true, ⟨false, 17141017323958459⟩), (true, ⟨false, 17118914799685034⟩), (true, ⟨false, 17107863537548321⟩), (true, ⟨false, 17102337906479965⟩), (true, ⟨false, 17099575090945787⟩), (true, ⟨false, 17098193683178698⟩), (true, ⟨false, 17097502979295153⟩), (true, ⟨false, 17097157627353381⟩), (true, ⟨false, 17096984951382495⟩), (true, ⟨false, 17096898613397052⟩), (false, ⟨false, 31939781714013311⟩), (false, ⟨false, 31939755332962203⟩), (false, ⟨false, 31939742142436649⟩), (false, ⟨false, 31939735547173872⟩), (false, ⟨false, 31939732249542484⟩), (false, ⟨false, 31939730600726790⟩), (false, ⟨false, 31939729776318943⟩), (false, ⟨false, 31939729364115019⟩), (false, ⟨false, 31939729158013057⟩), (false, ⟨false, 31939729054962076⟩), (false, ⟨false, 31939729003436586⟩), (false, ⟨false, 31939728977673841⟩), (true, ⟨false, 17096855444404330⟩), (true, ⟨false, 17096833859907969⟩), (true, ⟨false, 17096823067659789⟩), (true, ⟨false, 17096817671535699⟩), (true, ⟨false, 17096814973473654⟩), (true, ⟨false, 17096813624442631⟩), (true, ⟨false, 17096812949927120⟩), (true, ⟨false, 17096812612669364⟩), (true, ⟨false, 17096812444040486⟩), (true, ⟨false, 17096812359726047⟩), (true, ⟨false, 17096812317568828⟩), (true, ⟨false, 17096812296490218⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))

private theorem ok_bn_p42_86 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_87 : SlimCountTreeJ := .split 1 t_bn_p42_85 t_bn_p42_86

private theorem ok_bn_p42_87 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_85 ok_bn_p42_86

private def t_bn_p42_88 : SlimCountTreeJ := .split 0 t_bn_p42_82 t_bn_p42_87

private theorem ok_bn_p42_88 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_88 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_82 ok_bn_p42_87

private def t_bn_p42_89 : SlimCountTreeJ := .split 3 t_bn_p42_77 t_bn_p42_88

private theorem ok_bn_p42_89 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_77 ok_bn_p42_88

private def t_bn_p42_90 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48701273679218463⟩), (false, ⟨false, 39915343475272124⟩), (false, ⟨false, 35522378373298955⟩), (false, ⟨false, 34973257735552308⟩), (false, ⟨false, 34698697416678985⟩), (false, ⟨false, 34561417257242323⟩), (false, ⟨false, 34544257237312740⟩), (true, ⟨false, 65393279568555873⟩), (true, ⟨false, 56607349364609534⟩), (true, ⟨false, 52214384262636365⟩), (true, ⟨false, 51116142987143072⟩), (true, ⟨false, 51081822947283906⟩)], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34360107559309279⟩), (false, ⟨false, 25770080669481959⟩), (false, ⟨false, 21475067224568299⟩), (false, ⟨false, 21206628884261195⟩), (false, ⟨false, 21173074091722807⟩), (false, ⟨false, 21156296695453613⟩), (true, ⟨false, 79734445688465057⟩), (true, ⟨false, 71144418798637737⟩), (true, ⟨false, 70875980458330633⟩)], [(true, ⟨false, 70851076510743548⟩), (true, ⟨false, 70838624536950005⟩), (true, ⟨false, 70832398550053234⟩), (true, ⟨false, 70826183203270788⟩)], .fast⟩, [], [4], 4, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 41686490511555187⟩), (false, ⟨false, 28692270577940336⟩), (false, ⟨false, 22195160611132910⟩), (false, ⟨false, 18946605627729197⟩), (false, ⟨false, 18895846956113514⟩), (false, ⟨false, 18870467620305672⟩), (true, ⟨false, 60998607411441715⟩), (true, ⟨false, 48004387477826864⟩), (true, ⟨false, 41507277511019438⟩), (true, ⟨false, 38258722527615725⟩), (true, ⟨false, 37852653154690261⟩), (true, ⟨false, 37827273818882419⟩)], [(false, ⟨false, 18077363376310625⟩), (false, ⟨false, 17879087315311863⟩), (false, ⟨false, 17779949284812482⟩), (false, ⟨false, 17730380269562791⟩), (false, ⟨false, 17705595761937946⟩), (false, ⟨false, 17693203508125523⟩), (false, ⟨false, 17687007381219312⟩), (false, ⟨false, 17683909317766206⟩), (false, ⟨false, 17682360286039653⟩), (false, ⟨false, 17681585770176377⟩), (true, ⟨false, 37122997250214817⟩), (true, ⟨false, 36946928108047916⟩), (true, ⟨false, 36858893536964466⟩), (true, ⟨false, 36814876251422741⟩), (true, ⟨false, 36792867608651878⟩), (true, ⟨false, 36781863287266447⟩), (true, ⟨false, 36776361126573731⟩), (true, ⟨false, 36773610046227373⟩), (true, ⟨false, 36772234506054194⟩), (true, ⟨false, 36771546735967605⟩), (false, ⟨false, 17433643879445015⟩), (false, ⟨false, 17371658406762174⟩), (false, ⟨false, 17340665670420754⟩), (false, ⟨false, 17325169302250044⟩), (false, ⟨false, 17317421118164689⟩), (false, ⟨false, 17313547026122011⟩), (false, ⟨false, 17311609980100672⟩), (false, ⟨false, 17310641457090003⟩), (false, ⟨false, 17310157195584668⟩), (true, ⟨false, 36661460536482880⟩), (true, ⟨false, 36633938986611699⟩), (true, ⟨false, 36620178211676108⟩), (true, ⟨false, 36613297824208313⟩), (true, ⟨false, 36609857630474415⟩), (true, ⟨false, 36608137533607466⟩), (true, ⟨false, 36607277485173992⟩), (true, ⟨false, 36606847460957255⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42230668924064611⟩), (false, ⟨false, 29100266700010078⟩), (false, ⟨false, 22535065587982811⟩), (false, ⟨false, 20893765309975994⟩), (false, ⟨false, 20483440240474290⟩), (false, ⟨false, 20278277705723438⟩), (false, ⟨false, 20175696438348012⟩), (false, ⟨false, 20162873779926083⟩), (true, ⟨false, 60454428998932291⟩), (true, ⟨false, 47324026774877758⟩), (true, ⟨false, 40758825662850491⟩), (true, ⟨false, 39117525384843674⟩), (true, ⟨false, 38296875245840266⟩), (true, ⟨false, 38091712711089414⟩), (true, ⟨false, 38040422077401701⟩), (true, ⟨false, 38027599418979772⟩)], [(false, ⟨false, 19638747616929765⟩), (false, ⟨false, 19507716076180685⟩), (false, ⟨false, 19442200305806145⟩), (false, ⟨false, 19409442420618875⟩), (false, ⟨false, 19393063478025240⟩), (false, ⟨false, 19384874006728423⟩), (false, ⟨false, 19380779271080014⟩), (false, ⟨false, 19378731903255810⟩), (false, ⟨false, 19377708219343708⟩), (true, ⟨false, 37787975989719987⟩), (true, ⟨false, 37668164275090095⟩), (true, ⟨false, 37608258417775149⟩), (true, ⟨false, 37578305489117676⟩), (true, ⟨false, 37563329024788939⟩), (true, ⟨false, 37555840792624571⟩), (true, ⟨false, 37552096676542387⟩), (true, ⟨false, 37550224618501295⟩), (true, ⟨false, 37549288589480749⟩), (false, ⟨false, 19271213102362827⟩), (false, ⟨false, 19244589323117607⟩), (false, ⟨false, 19231277433494997⟩), (false, ⟨false, 19224621488683692⟩), (false, ⟨false, 19221293516278039⟩), (false, ⟨false, 19219629530075213⟩), (false, ⟨false, 19218797536973800⟩), (true, ⟨false, 37496856338876725⟩), (true, ⟨false, 37483748276225719⟩), (true, ⟨false, 37480471260562967⟩), (true, ⟨false, 37478832752731591⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8833457376005979⟩), (false, ⟨false, 8431936586187525⟩), (false, ⟨false, 8231176191278298⟩), (false, ⟨false, 8130795993823685⟩), (false, ⟨false, 8080605895096378⟩), (false, ⟨false, 8055510845732725⟩), (false, ⟨false, 8042963321050898⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 62533018941151537⟩), (true, ⟨false, 61729977361514630⟩), (true, ⟨false, 61629597164060016⟩), (true, ⟨false, 61579407065332709⟩)], [(true, ⟨false, 60936346425389091⟩), (true, ⟨false, 60614816105417282⟩), (true, ⟨false, 60454050945431378⟩), (true, ⟨false, 60373668365438426⟩), (true, ⟨false, 60333477075441950⟩), (true, ⟨false, 60313381430443712⟩), (true, ⟨false, 60303333607944593⟩), (true, ⟨false, 60298309696695033⟩), (true, ⟨false, 60295797741070253⟩), (true, ⟨false, 60155088976775949⟩), (true, ⟨false, 60137500381239161⟩), (true, ⟨false, 60128706083470767⟩), (true, ⟨false, 60124308934586570⟩), (true, ⟨false, 60122110360144471⟩)], (.ownSingle 7)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_90 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_90 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_91 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44965565794760379⟩), (false, ⟨false, 29837009626651192⟩), (false, ⟨false, 26054870584623895⟩), (false, ⟨false, 25109335824117070⟩), (false, ⟨false, 24636568443863658⟩), (false, ⟨false, 24577472521331981⟩), (true, ⟨false, 63424259790625240⟩), (true, ⟨false, 48295703622516053⟩), (true, ⟨false, 44513564580488756⟩), (true, ⟨false, 42622495059475107⟩), (true, ⟨false, 42563399136943430⟩)], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45226930066884424⟩), (false, ⟨false, 30030659965384523⟩), (false, ⟨false, 26231592440009547⟩), (false, ⟨false, 25281825558665803⟩), (false, ⟨false, 25163104698497835⟩), (true, ⟨false, 63162895518501196⟩), (true, ⟨false, 47966625417001295⟩), (true, ⟨false, 44167557891626319⟩), (true, ⟨false, 43217791010282575⟩), (true, ⟨false, 42742907569610703⟩), (true, ⟨false, 42683547139526719⟩)], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_91 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_91 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_92 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29319552201887659⟩), (false, ⟨false, 14659776100943829⟩), (false, ⟨false, 12827304088325850⟩), (false, ⟨false, 11911068082016860⟩), (false, ⟨false, 11452950078862365⟩), (false, ⟨false, 11223891077285118⟩), (false, ⟨false, 11109361576496494⟩), (false, ⟨false, 11080729201299338⟩), (true, ⟨false, 79070273383497961⟩), (true, ⟨false, 64410497282554131⟩), (true, ⟨false, 63952379279399636⟩), (true, ⟨false, 63723320277822388⟩), (true, ⟨false, 63608790777033764⟩), (true, ⟨false, 63580158401836608⟩), (true, ⟨false, 63565842214238030⟩)], [(true, ⟨false, 63134119681968413⟩), (true, ⟨false, 63026189048901009⟩), (true, ⟨false, 62972223732367307⟩), (true, ⟨false, 62945241074100456⟩), (true, ⟨false, 62931749744967030⟩)], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_92 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_93 : SlimCountTreeJ := .split 2 t_bn_p42_91 t_bn_p42_92

private theorem ok_bn_p42_93 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_93 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_91 ok_bn_p42_92

private def t_bn_p42_94 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48491574390869229⟩), (false, ⟨false, 39775930059425973⟩), (false, ⟨false, 35418107893704345⟩), (false, ⟨false, 33239196810843531⟩), (false, ⟨false, 32694469040128327⟩), (false, ⟨false, 32422105154770725⟩), (false, ⟨false, 32285923212091924⟩), (false, ⟨false, 32268900469257074⟩), (true, ⟨false, 65602978856905107⟩), (true, ⟨false, 56887334525461851⟩), (true, ⟨false, 52529512359740223⟩), (true, ⟨false, 50350601276879409⟩), (true, ⟨false, 49261145735449002⟩), (true, ⟨false, 49124963792770201⟩), (true, ⟨false, 49107941049935350⟩)], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_94 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_95 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48734316047422571⟩), (false, ⟨false, 39987205452902813⟩), (false, ⟨false, 35613650155642934⟩), (false, ⟨false, 33426872507012994⟩), (false, ⟨false, 32880178094855509⟩), (false, ⟨false, 32811841293335823⟩), (false, ⟨false, 32794757092955901⟩), (true, ⟨false, 65360237200351765⟩), (true, ⟨false, 56613126605832007⟩), (true, ⟨false, 52239571308572128⟩), (true, ⟨false, 50052793659942188⟩), (true, ⟨false, 49506099247784703⟩), (true, ⟨false, 49232752041705960⟩), (true, ⟨false, 49215667841326038⟩)], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_95 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_96 : SlimCountTreeJ := .split 0 t_bn_p42_94 t_bn_p42_95

private theorem ok_bn_p42_96 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_96 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_94 ok_bn_p42_95

private def t_bn_p42_97 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30149425284146596⟩), (false, ⟨false, 15074712642073298⟩), (false, ⟨false, 7537356321036649⟩), (false, ⟨false, 3768678160518324⟩), (false, ⟨false, 1884339080259162⟩), (false, ⟨false, 1413254310194371⟩), (false, ⟨false, 1295483117678173⟩), (false, ⟨false, 1266040319549123⟩), (false, ⟨false, 1251318920484598⟩), (true, ⟨false, 83945127963627740⟩), (true, ⟨false, 68870415321554442⟩), (true, ⟨false, 61333059000517793⟩), (true, ⟨false, 57564380839999468⟩), (true, ⟨false, 55680041759740306⟩), (true, ⟨false, 55444499374707910⟩), (true, ⟨false, 55429777975643385⟩)], [(false, ⟨false, 938489190363448⟩), (false, ⟨false, 860281757833160⟩), (false, ⟨false, 840729899700588⟩), (false, ⟨false, 830953970634302⟩), (false, ⟨false, 830342975067659⟩), (false, ⟨false, 830037477284337⟩), (true, ⟨false, 55021259151602824⟩), (true, ⟨false, 54816999739582544⟩), (true, ⟨false, 54714870033572404⟩), (true, ⟨false, 54663805180567334⟩), (true, ⟨false, 54638272754064799⟩), (true, ⟨false, 54625506540813531⟩), (true, ⟨false, 54619123434187897⟩), (true, ⟨false, 54615931880875080⟩), (true, ⟨false, 54614336104218672⟩), (true, ⟨false, 54613538215890468⟩), (true, ⟨false, 54613139271726366⟩), (false, ⟨false, 726282792623794⟩), (false, ⟨false, 674405450293523⟩), (false, ⟨false, 648466779128387⟩), (false, ⟨false, 635497443545819⟩), (false, ⟨false, 632255109650177⟩), (false, ⟨false, 632052463781699⟩), (true, ⟨false, 54510959697695713⟩), (true, ⟨false, 54459869910680386⟩), (true, ⟨false, 54434325017172723⟩), (true, ⟨false, 54421552570418891⟩), (true, ⟨false, 54415166347041975⟩), (true, ⟨false, 54411973235353517⟩), (true, ⟨false, 54410376679509288⟩), (true, ⟨false, 54409578401587174⟩), (true, ⟨false, 54409179262626117⟩), (true, ⟨false, 54408979693145588⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_97 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_97 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37704898924518501⟩), (false, ⟨false, 22288917879595134⟩), (false, ⟨false, 14580927357133450⟩), (false, ⟨false, 10726932095902608⟩), (false, ⟨false, 8799934465287187⟩), (false, ⟨false, 7836435649979477⟩), (false, ⟨false, 7354686242325622⟩), (false, ⟨false, 7113811538498694⟩), (false, ⟨false, 7053592862541962⟩), (false, ⟨false, 7023483524563596⟩), (true, ⟨false, 76389654323255834⟩), (true, ⟨false, 60973673278332467⟩), (true, ⟨false, 53265682755870783⟩), (true, ⟨false, 49411687494639941⟩), (true, ⟨false, 47484689864024520⟩), (true, ⟨false, 46521191048716810⟩), (true, ⟨false, 46039441641062955⟩), (true, ⟨false, 45798566937236027⟩), (true, ⟨false, 45678129585322563⟩)], [(false, ⟨false, 6948210179617681⟩), (false, ⟨false, 6910573507144724⟩), (false, ⟨false, 6891755170908245⟩), (false, ⟨false, 6882346002790006⟩), (false, ⟨false, 6877641418730886⟩), (false, ⟨false, 6875289126701326⟩), (false, ⟨false, 6874112980686546⟩), (false, ⟨false, 6873524907679156⟩), (false, ⟨false, 6873230871175461⟩), (false, ⟨false, 6873083852923614⟩), (false, ⟨false, 6873010343797690⟩), (false, ⟨false, 6872973589234728⟩), (true, ⟨false, 45617910909365831⟩), (true, ⟨false, 45587801571387465⟩), (true, ⟨false, 45572746902398282⟩), (true, ⟨false, 45565219567903691⟩), (true, ⟨false, 45561455900656395⟩), (true, ⟨false, 45559574067032747⟩), (true, ⟨false, 45558633150220923⟩), (true, ⟨false, 45558162691815011⟩), (true, ⟨false, 45557927462612055⟩), (true, ⟨false, 45557809848010577⟩), (true, ⟨false, 45557751040709838⟩), (true, ⟨false, 45557721637059469⟩), (false, ⟨false, 6872955211953247⟩), (false, ⟨false, 6872946023312507⟩), (false, ⟨false, 6872941428992137⟩), (false, ⟨false, 6872939131831952⟩), (false, ⟨false, 6872937983251859⟩), (false, ⟨false, 6872937408961813⟩), (false, ⟨false, 6872937121816790⟩), (false, ⟨false, 6872936978244278⟩), (false, ⟨false, 6872936906458022⟩), (false, ⟨false, 6872936870564894⟩), (false, ⟨false, 6872936852618330⟩), (false, ⟨false, 6872936843645048⟩), (true, ⟨false, 45557706935234284⟩), (true, ⟨false, 45557699584321692⟩), (true, ⟨false, 45557695908865396⟩), (true, ⟨false, 45557694071137248⟩), (true, ⟨false, 45557693152273174⟩), (true, ⟨false, 45557692692841137⟩), (true, ⟨false, 45557692463125118⟩), (true, ⟨false, 45557692348267109⟩), (true, ⟨false, 45557692290838104⟩), (true, ⟨false, 45557692262123602⟩), (true, ⟨false, 45557692247766351⟩), (true, ⟨false, 45557692240587725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30471956154398527⟩), (false, ⟨false, 15235978077199263⟩), (false, ⟨false, 7617989038599631⟩), (false, ⟨false, 3808994519299815⟩), (false, ⟨false, 2856745889474861⟩), (false, ⟨false, 2380621574562384⟩), (false, ⟨false, 2261590495834264⟩), (false, ⟨false, 2202074956470204⟩), (false, ⟨false, 2187196071629189⟩), (true, ⟨false, 83622597093375809⟩), (true, ⟨false, 68386619016176545⟩), (true, ⟨false, 60768629977576913⟩), (true, ⟨false, 56959635458277097⟩), (true, ⟨false, 56007386828452143⟩), (true, ⟨false, 55992507943611128⟩)], [(false, ⟨false, 2118846194390776⟩), (false, ⟨false, 2084671255771570⟩), (false, ⟨false, 2067583786461967⟩), (false, ⟨false, 2065447852798266⟩), (false, ⟨false, 2064379885966416⟩), (false, ⟨false, 2063845902550491⟩), (true, ⟨false, 55637274568031897⟩), (true, ⟨false, 55459657880242281⟩), (true, ⟨false, 55370849536347473⟩), (true, ⟨false, 55326445364400069⟩), (true, ⟨false, 55304243278426367⟩), (true, ⟨false, 55293142235439516⟩), (true, ⟨false, 55287591713946091⟩), (true, ⟨false, 55284816453199378⟩), (true, ⟨false, 55283428822826022⟩), (true, ⟨false, 55282735007639344⟩), (false, ⟨false, 1934855533641085⟩), (false, ⟨false, 1902607941413733⟩), (false, ⟨false, 1898576992385314⟩), (false, ⟨false, 1896561517871104⟩), (false, ⟨false, 1895553780613999⟩), (true, ⟨false, 55149479128347965⟩), (true, ⟨false, 55116165158525120⟩), (true, ⟨false, 55107836666069408⟩), (true, ⟨false, 55103672419841552⟩), (true, ⟨false, 55101590296727624⟩), (true, ⟨false, 55100549235170660⟩), (true, ⟨false, 55100028704392178⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_98 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_99 : SlimCountTreeJ := .split 0 t_bn_p42_97 t_bn_p42_98

private theorem ok_bn_p42_99 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_99 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_97 ok_bn_p42_98

private def t_bn_p42_100 : SlimCountTreeJ := .split 2 t_bn_p42_96 t_bn_p42_99

private theorem ok_bn_p42_100 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_96 ok_bn_p42_99

private def t_bn_p42_101 : SlimCountTreeJ := .split 3 t_bn_p42_93 t_bn_p42_100

private theorem ok_bn_p42_101 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_93 ok_bn_p42_100

private def t_bn_p42_102 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 41686490511555187⟩), (false, ⟨false, 28692270577940336⟩), (false, ⟨false, 22195160611132910⟩), (false, ⟨false, 18946605627729197⟩), (false, ⟨false, 18895846956113514⟩), (false, ⟨false, 18870467620305672⟩), (true, ⟨false, 60998607411441715⟩), (true, ⟨false, 48004387477826864⟩), (true, ⟨false, 41507277511019438⟩), (true, ⟨false, 38258722527615725⟩), (true, ⟨false, 37852653154690261⟩), (true, ⟨false, 37827273818882419⟩)], [(false, ⟨false, 18077363376310625⟩), (false, ⟨false, 17879087315311863⟩), (false, ⟨false, 17779949284812482⟩), (false, ⟨false, 17730380269562791⟩), (false, ⟨false, 17705595761937946⟩), (false, ⟨false, 17693203508125523⟩), (false, ⟨false, 17687007381219312⟩), (false, ⟨false, 17683909317766206⟩), (false, ⟨false, 17682360286039653⟩), (false, ⟨false, 17681585770176377⟩), (true, ⟨false, 37122997250214817⟩), (true, ⟨false, 36946928108047916⟩), (true, ⟨false, 36858893536964466⟩), (true, ⟨false, 36814876251422741⟩), (true, ⟨false, 36792867608651878⟩), (true, ⟨false, 36781863287266447⟩), (true, ⟨false, 36776361126573731⟩), (true, ⟨false, 36773610046227373⟩), (true, ⟨false, 36772234506054194⟩), (true, ⟨false, 36771546735967605⟩), (false, ⟨false, 17433643879445015⟩), (false, ⟨false, 17371658406762174⟩), (false, ⟨false, 17340665670420754⟩), (false, ⟨false, 17325169302250044⟩), (false, ⟨false, 17317421118164689⟩), (false, ⟨false, 17313547026122011⟩), (false, ⟨false, 17311609980100672⟩), (false, ⟨false, 17310641457090003⟩), (false, ⟨false, 17310157195584668⟩), (true, ⟨false, 36661460536482880⟩), (true, ⟨false, 36633938986611699⟩), (true, ⟨false, 36620178211676108⟩), (true, ⟨false, 36613297824208313⟩), (true, ⟨false, 36609857630474415⟩), (true, ⟨false, 36608137533607466⟩), (true, ⟨false, 36607277485173992⟩), (true, ⟨false, 36606847460957255⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p42_102 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_103 : SlimCountTreeJ := .split 1 t_bn_p42_101 t_bn_p42_102

private theorem ok_bn_p42_103 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_103 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_101 ok_bn_p42_102

private def t_bn_p42_104 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45485112092483853⟩), (false, ⟨false, 30223894470742679⟩), (false, ⟨false, 26408590065307385⟩), (false, ⟨false, 25931677014627973⟩), (false, ⟨false, 25812448751958120⟩), (false, ⟨false, 25752834620623193⟩), (false, ⟨false, 25723027554955730⟩), (false, ⟨false, 25708124022121998⟩), (true, ⟨false, 62904713492901766⟩), (true, ⟨false, 47643495871160592⟩), (true, ⟨false, 43828191465725298⟩), (true, ⟨false, 42874365364366474⟩), (true, ⟨false, 42814751233031547⟩), (true, ⟨false, 42784944167364084⟩), (true, ⟨false, 42770040634530352⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p42_104 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_105 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34803258090086842⟩), (false, ⟨false, 26102443567565131⟩), (false, ⟨false, 21752036306304276⟩), (false, ⟨false, 21208235398646669⟩), (false, ⟨false, 21072285171732267⟩), (false, ⟨false, 21004310058275066⟩), (false, ⟨false, 20970322501546465⟩), (true, ⟨false, 79291295157687494⟩), (true, ⟨false, 70590480635165783⟩), (true, ⟨false, 70318580181336979⟩), (true, ⟨false, 70182629954422577⟩)], [(true, ⟨false, 70176356860456067⟩)], .fast⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_105 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_106 : SlimCountTreeJ := .split 2 t_bn_p42_104 t_bn_p42_105

private theorem ok_bn_p42_106 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_104 ok_bn_p42_105

private def t_bn_p42_107 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_107 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_108 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_108 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_109 : SlimCountTreeJ := .split 0 t_bn_p42_107 t_bn_p42_108

private theorem ok_bn_p42_109 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_109 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_107 ok_bn_p42_108

private def t_bn_p42_110 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38005032134662473⟩), (false, ⟨false, 22468750327872766⟩), (false, ⟨false, 14700609424477912⟩), (false, ⟨false, 10816538972780485⟩), (false, ⟨false, 8874503746931772⟩), (false, ⟨false, 8388994940469593⟩), (false, ⟨false, 8146240537238504⟩), (false, ⟨false, 8024863335622959⟩), (true, ⟨false, 76089521113111863⟩), (true, ⟨false, 60553239306322156⟩), (true, ⟨false, 52785098402927302⟩), (true, ⟨false, 48901027951229875⟩), (true, ⟨false, 46958992725381162⟩), (true, ⟨false, 46473483918918983⟩), (true, ⟨false, 46230729515687894⟩), (true, ⟨false, 46109352314072349⟩), (true, ⟨false, 46048663713264577⟩), (true, ⟨false, 46018319412860691⟩)], [(false, ⟨false, 7751764631987984⟩), (false, ⟨false, 7615215280170496⟩), (false, ⟨false, 7546940604261752⟩), (false, ⟨false, 7512803266307380⟩), (false, ⟨false, 7495734597330194⟩), (false, ⟨false, 7487200262841601⟩), (false, ⟨false, 7482933095597305⟩), (false, ⟨false, 7480799511975157⟩), (false, ⟨false, 7479732720164083⟩), (false, ⟨false, 7479199324258546⟩), (false, ⟨false, 7478932626305777⟩), (true, ⟨false, 45517638456196570⟩), (true, ⟨false, 45392468217030539⟩), (true, ⟨false, 45329883097447524⟩), (true, ⟨false, 45314236817551770⟩), (true, ⟨false, 45310325247577831⟩), (true, ⟨false, 45308369462590862⟩), (true, ⟨false, 45307391570097377⟩), (true, ⟨false, 45306902623850635⟩), (true, ⟨false, 45306658150727264⟩), (false, ⟨false, 7342316600000097⟩), (false, ⟨false, 7274008586847257⟩), (false, ⟨false, 7239854580270837⟩), (false, ⟨false, 7222777576982627⟩), (false, ⟨false, 7214239075338522⟩), (false, ⟨false, 7209969824516470⟩), (false, ⟨false, 7207835199105444⟩), (false, ⟨false, 7206767886399931⟩), (false, ⟨false, 7206234230047174⟩), (false, ⟨false, 7205967401870796⟩), (false, ⟨false, 7205833987782607⟩), (true, ⟨false, 45234232987928560⟩), (true, ⟨false, 45216126697228884⟩), (true, ⟨false, 45207073551879046⟩), (true, ⟨false, 45202546979204127⟩), (true, ⟨false, 45200283692866667⟩), (true, ⟨false, 45199152049697937⟩), (true, ⟨false, 45198586228113572⟩), (true, ⟨false, 45198303317321390⟩), (true, ⟨false, 45198161861925299⟩), (true, ⟨false, 45198091134227253⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30787384749159906⟩), (false, ⟨false, 15393692374579953⟩), (false, ⟨false, 7696846187289976⟩), (false, ⟨false, 3848423093644988⟩), (false, ⟨false, 3367370206939364⟩), (false, ⟨false, 3126843763586552⟩), (false, ⟨false, 3066712152748349⟩), (true, ⟨false, 83307168498614429⟩), (true, ⟨false, 67913476124034476⟩), (true, ⟨false, 60216629936744499⟩), (true, ⟨false, 58292418389922005⟩), (true, ⟨false, 57330312616510758⟩), (true, ⟨false, 56849259729805134⟩), (true, ⟨false, 56608733286452322⟩), (true, ⟨false, 56548601675614119⟩), (true, ⟨false, 56518535870195017⟩), (true, ⟨false, 56503502967485466⟩)], [(true, ⟨false, 56005538065231598⟩), (true, ⟨false, 55881046839668131⟩), (true, ⟨false, 55818801226886397⟩), (true, ⟨false, 55787678420495530⟩), (true, ⟨false, 55772117017300097⟩), (true, ⟨false, 55764336315702380⟩), (true, ⟨false, 55760445964903522⟩), (true, ⟨false, 55758500789504093⟩), (true, ⟨false, 55757528201804378⟩), (false, ⟨false, 3060722480575012⟩), (false, ⟨false, 3057727644488343⟩), (true, ⟨false, 55732233323270394⟩), (true, ⟨false, 55725909603636898⟩), (true, ⟨false, 55724328673728524⟩), (true, ⟨false, 55723538208774337⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_110 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_111 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38299817673859591⟩), (false, ⟨false, 22646468420702545⟩), (false, ⟨false, 14819793794124022⟩), (false, ⟨false, 10906456480834760⟩), (false, ⟨false, 8949787824190129⟩), (false, ⟨false, 8888641928669984⟩), (true, ⟨false, 75794735573914744⟩), (true, ⟨false, 60141386320757698⟩), (true, ⟨false, 52314711694179175⟩), (true, ⟨false, 48401374380889913⟩), (true, ⟨false, 46444705724245282⟩), (true, ⟨false, 46322413933204992⟩), (true, ⟨false, 46307127459324955⟩)], [(false, ⟨false, 8651701583529423⟩), (false, ⟨false, 8592466497244282⟩), (false, ⟨false, 8562848954101712⟩), (false, ⟨false, 8548040182530427⟩), (false, ⟨false, 8544337989637605⟩), (false, ⟨false, 8543412441414399⟩), (false, ⟨false, 8542949667302796⟩), (true, ⟨false, 46193434309842186⟩), (true, ⟨false, 46136587735100801⟩), (true, ⟨false, 46108164447730109⟩), (true, ⟨false, 46093952804044763⟩), (true, ⟨false, 46086846982202090⟩), (true, ⟨false, 46083294071280753⟩), (true, ⟨false, 46081517615820085⟩), (true, ⟨false, 46080629388089751⟩), (true, ⟨false, 46080185274224584⟩), (false, ⟨false, 8494517464185380⟩), (false, ⟨false, 8482409413406026⟩), (false, ⟨false, 8476355388016349⟩), (false, ⟨false, 8473328375321510⟩), (false, ⟨false, 8472571622147800⟩), (true, ⟨false, 46030430642767586⟩), (true, ⟨false, 46017991984903336⟩), (true, ⟨false, 46011772655971211⟩), (true, ⟨false, 46008662991505149⟩), (true, ⟨false, 46007108159272118⟩), (true, ⟨false, 46006330743155602⟩), (true, ⟨false, 46005942035097344⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 31095921667786788⟩), (false, ⟨false, 15547960833893394⟩), (false, ⟨false, 7773980416946697⟩), (false, ⟨false, 5830485312710022⟩), (false, ⟨false, 4858737760591685⟩), (false, ⟨false, 4372863984532516⟩), (false, ⟨false, 4129927096502932⟩), (false, ⟨false, 4008458652488140⟩), (false, ⟨false, 3947724430480744⟩), (false, ⟨false, 3917357319477046⟩), (false, ⟨false, 3902173763975197⟩), (true, ⟨false, 82998631579987548⟩), (true, ⟨false, 67450670746094154⟩), (true, ⟨false, 59676690329147457⟩), (true, ⟨false, 57733195224910782⟩), (true, ⟨false, 57247321448851613⟩), (true, ⟨false, 57004384560822029⟩), (true, ⟨false, 56974017449818331⟩), (true, ⟨false, 56958833894316482⟩)], [(true, ⟨false, 56642826145434249⟩), (true, ⟨false, 56484822270993132⟩), (true, ⟨false, 56405820333772574⟩), (true, ⟨false, 56366319365162295⟩), (true, ⟨false, 56346568880857155⟩), (true, ⟨false, 56336693638704585⟩), (true, ⟨false, 56331756017628300⟩), (true, ⟨false, 56329287207090158⟩), (true, ⟨false, 56328052801821087⟩), (true, ⟨false, 56310766306158507⟩), (true, ⟨false, 56302123058327217⟩), (true, ⟨false, 56297801434411572⟩), (true, ⟨false, 56295640622453750⟩), (true, ⟨false, 56294560216474839⟩)], .fast⟩, [], [4], 2, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_111 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_112 : SlimCountTreeJ := .split 0 t_bn_p42_110 t_bn_p42_111

private theorem ok_bn_p42_112 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_112 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_110 ok_bn_p42_111

private def t_bn_p42_113 : SlimCountTreeJ := .split 2 t_bn_p42_109 t_bn_p42_112

private theorem ok_bn_p42_113 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_113 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_109 ok_bn_p42_112

private def t_bn_p42_114 : SlimCountTreeJ := .split 3 t_bn_p42_106 t_bn_p42_113

private theorem ok_bn_p42_114 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_106 ok_bn_p42_113

private def t_bn_p42_115 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42230668924064611⟩), (false, ⟨false, 29100266700010078⟩), (false, ⟨false, 22535065587982811⟩), (false, ⟨false, 20893765309975994⟩), (false, ⟨false, 20483440240474290⟩), (false, ⟨false, 20278277705723438⟩), (false, ⟨false, 20175696438348012⟩), (false, ⟨false, 20162873779926083⟩), (true, ⟨false, 60454428998932291⟩), (true, ⟨false, 47324026774877758⟩), (true, ⟨false, 40758825662850491⟩), (true, ⟨false, 39117525384843674⟩), (true, ⟨false, 38296875245840266⟩), (true, ⟨false, 38091712711089414⟩), (true, ⟨false, 38040422077401701⟩), (true, ⟨false, 38027599418979772⟩)], [(false, ⟨false, 19638747616929765⟩), (false, ⟨false, 19507716076180685⟩), (false, ⟨false, 19442200305806145⟩), (false, ⟨false, 19409442420618875⟩), (false, ⟨false, 19393063478025240⟩), (false, ⟨false, 19384874006728423⟩), (false, ⟨false, 19380779271080014⟩), (false, ⟨false, 19378731903255810⟩), (false, ⟨false, 19377708219343708⟩), (true, ⟨false, 37787975989719987⟩), (true, ⟨false, 37668164275090095⟩), (true, ⟨false, 37608258417775149⟩), (true, ⟨false, 37578305489117676⟩), (true, ⟨false, 37563329024788939⟩), (true, ⟨false, 37555840792624571⟩), (true, ⟨false, 37552096676542387⟩), (true, ⟨false, 37550224618501295⟩), (true, ⟨false, 37549288589480749⟩), (false, ⟨false, 19271213102362827⟩), (false, ⟨false, 19244589323117607⟩), (false, ⟨false, 19231277433494997⟩), (false, ⟨false, 19224621488683692⟩), (false, ⟨false, 19221293516278039⟩), (false, ⟨false, 19219629530075213⟩), (false, ⟨false, 19218797536973800⟩), (true, ⟨false, 37496856338876725⟩), (true, ⟨false, 37483748276225719⟩), (true, ⟨false, 37480471260562967⟩), (true, ⟨false, 37478832752731591⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8030415796369072⟩), (false, ⟨false, 7628895006550618⟩), (false, ⟨false, 7528514809096004⟩), (false, ⟨false, 7478324710368697⟩), (false, ⟨false, 7453229661005044⟩), (false, ⟨false, 7440682136323217⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 60926935781877723⟩), (true, ⟨false, 60826555584423109⟩)], [(true, ⟨false, 60230548162036341⟩), (true, ⟨false, 59932544450842957⟩), (true, ⟨false, 59783542595246265⟩), (true, ⟨false, 59709041667447919⟩), (true, ⟨false, 59671791203548746⟩), (true, ⟨false, 59653165971599160⟩), (true, ⟨false, 59643853355624367⟩), (true, ⟨false, 59639197047636970⟩), (true, ⟨false, 59636868893643272⟩), (true, ⟨false, 59506455892590015⟩), (true, ⟨false, 59441249392063386⟩), (true, ⟨false, 59408646141800072⟩), (true, ⟨false, 59392344516668415⟩), (true, ⟨false, 59384193704102586⟩), (true, ⟨false, 59380118297819672⟩), (true, ⟨false, 59378080594678215⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8030415796369072⟩), (false, ⟨false, 7628895006550618⟩), (false, ⟨false, 7528514809096004⟩), (false, ⟨false, 7478324710368697⟩), (false, ⟨false, 7453229661005044⟩), (false, ⟨false, 7440682136323217⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 60926935781877723⟩), (true, ⟨false, 60826555584423109⟩)], [(true, ⟨false, 60230548162036341⟩), (true, ⟨false, 59932544450842957⟩), (true, ⟨false, 59783542595246265⟩), (true, ⟨false, 59709041667447919⟩), (true, ⟨false, 59671791203548746⟩), (true, ⟨false, 59653165971599160⟩), (true, ⟨false, 59643853355624367⟩), (true, ⟨false, 59639197047636970⟩), (true, ⟨false, 59636868893643272⟩), (true, ⟨false, 59506455892590015⟩), (true, ⟨false, 59441249392063386⟩), (true, ⟨false, 59408646141800072⟩), (true, ⟨false, 59392344516668415⟩), (true, ⟨false, 59384193704102586⟩), (true, ⟨false, 59380118297819672⟩), (true, ⟨false, 59378080594678215⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_115 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_116 : SlimCountTreeJ := .split 1 t_bn_p42_114 t_bn_p42_115

private theorem ok_bn_p42_116 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_114 ok_bn_p42_115

private def t_bn_p42_117 : SlimCountTreeJ := .split 0 t_bn_p42_103 t_bn_p42_116

private theorem ok_bn_p42_117 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_117 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_103 ok_bn_p42_116

private def t_bn_p42_118 : SlimCountTreeJ := .split 3 t_bn_p42_90 t_bn_p42_117

private theorem ok_bn_p42_118 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_90 ok_bn_p42_117

private def t_bn_p42_119 : SlimCountTreeJ := .split 2 t_bn_p42_89 t_bn_p42_118

private theorem ok_bn_p42_119 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_89 ok_bn_p42_118

private def t_bn_p42_120 : SlimCountTreeJ := .split 1 t_bn_p42_76 t_bn_p42_119

private theorem ok_bn_p42_120 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_76 ok_bn_p42_119

private def t_bn_p42_121 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65367467916592824⟩), (false, ⟨false, 55296271393625801⟩), (false, ⟨false, 54037371828254923⟩), (false, ⟨false, 53407922045569484⟩), (false, ⟨false, 53329240822733804⟩), (false, ⟨false, 53289900211315964⟩), (true, ⟨false, 54431812993570229⟩), (true, ⟨false, 44360616470603206⟩), (true, ⟨false, 39325018209119694⟩), (true, ⟨false, 39010293317776974⟩), (true, ⟨false, 38852930872105614⟩), (true, ⟨false, 38774249649269934⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65560201893987225⟩), (false, ⟨false, 55494681338581055⟩), (false, ⟨false, 54236491269155283⟩), (false, ⟨false, 53607396234442397⟩), (false, ⟨false, 53450122475764175⟩), (false, ⟨false, 53430463255929397⟩), (true, ⟨false, 54239079016175827⟩), (true, ⟨false, 44173558460769657⟩), (true, ⟨false, 39140798183066572⟩), (true, ⟨false, 38826250665710129⟩), (true, ⟨false, 38668976907031907⟩), (true, ⟨false, 38629658467362351⟩), (true, ⟨false, 38609999247527573⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 98744417398485441⟩), (false, ⟨false, 97161603265057008⟩), (false, ⟨false, 96370196198342792⟩), (false, ⟨false, 95974492664985684⟩), (false, ⟨false, 95776640898307130⟩), (false, ⟨false, 95727177956637491⟩), (true, ⟨false, 75975078404564758⟩), (true, ⟨false, 63312565337137298⟩), (true, ⟨false, 63263102395467659⟩), (true, ⟨false, 63238370924632839⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p42_121 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_122 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62653530907862493⟩), (false, ⟨false, 61818756498906949⟩), (true, ⟨false, 100972714076044118⟩), (true, ⟨false, 87616323532755414⟩), (true, ⟨false, 80938128261111062⟩), (true, ⟨false, 77599030625288886⟩), (true, ⟨false, 75929481807377798⟩), (true, ⟨false, 75094707398422254⟩), (true, ⟨false, 74677320193944482⟩), (true, ⟨false, 74625146793384760⟩), (true, ⟨false, 74599060093104899⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47177904562218219⟩), (false, ⟨false, 41280666491940941⟩), (false, ⟨false, 41096377802244776⟩), (false, ⟨false, 41004233457396693⟩), (false, ⟨false, 40958161284972652⟩), (true, ⟨false, 105778878541837569⟩), (true, ⟨false, 93984402401283014⟩), (true, ⟨false, 88087164331005736⟩), (true, ⟨false, 85138545295867097⟩), (true, ⟨false, 83664235778297778⟩), (true, ⟨false, 82927081019513118⟩), (true, ⟨false, 82881008847089076⟩)], [], .fast⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p42_122 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_122 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_123 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62819441898185704⟩), (false, ⟨false, 62401380710472550⟩), (false, ⟨false, 62296865413544261⟩), (false, ⟨false, 62244607765080117⟩), (false, ⟨false, 62218478940848045⟩), (true, ⟨false, 100849938012785303⟩), (true, ⟨false, 87471980005964401⟩), (true, ⟨false, 80783001002553950⟩), (true, ⟨false, 77438511500848725⟩), (true, ⟨false, 75766266749996112⟩), (true, ⟨false, 74930144374569806⟩), (true, ⟨false, 74721113780713229⟩), (true, ⟨false, 74694984956481157⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59289647977071202⟩), (false, ⟨false, 56235923271895629⟩), (false, ⟨false, 55472492095601735⟩), (false, ⟨false, 55090776507454788⟩), (false, ⟨false, 54899918713381315⟩), (true, ⟨false, 71919088257869284⟩), (true, ⟨false, 68865363552693711⟩), (true, ⟨false, 68674505758620237⟩), (true, ⟨false, 68579076861583500⟩), (true, ⟨false, 68531362413065132⟩), (true, ⟨false, 68507505188805948⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48309748386175149⟩), (false, ⟨false, 45290389112039202⟩), (false, ⟨false, 43780709474971228⟩), (false, ⟨false, 43025869656437241⟩), (false, ⟨false, 42931514679120492⟩), (true, ⟨false, 107053862041852912⟩), (true, ⟨false, 94976424945309124⟩), (true, ⟨false, 88937706397037230⟩), (true, ⟨false, 85918347122901283⟩), (true, ⟨false, 85163507304367296⟩), (true, ⟨false, 84786087395100303⟩), (true, ⟨false, 84738909906441928⟩)], [(true, ⟨false, 84726666334556222⟩)], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_123 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_123 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_124 : SlimCountTreeJ := .split 0 t_bn_p42_122 t_bn_p42_123

private theorem ok_bn_p42_124 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_124 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_122 ok_bn_p42_123

private def t_bn_p42_125 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8555293], [0, 0, 0, 8099148], [0, 0, 0, 7643003], [0, 0, 0, 7186859], [0, 0, 0, 6730714]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p42_125 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_126 : SlimCountTreeJ := .split 3 t_bn_p42_124 t_bn_p42_125

private theorem ok_bn_p42_126 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_124 ok_bn_p42_125

private def t_bn_p42_127 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13902409], [0, 0, 0, 13599939], [0, 0, 0, 13297468], [0, 0, 0, 12994997], [0, 0, 0, 12692526]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13882961], [0, 0, 0, 13581214], [0, 0, 0, 13279467], [0, 0, 0, 12977720], [0, 0, 0, 12675974]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51665242402595632⟩), (false, ⟨false, 41755593764693807⟩), (false, ⟨false, 40516887684956078⟩), (false, ⟨false, 39897534645087214⟩), (false, ⟨false, 39587858125152782⟩), (false, ⟨false, 39433019865185566⟩), (false, ⟨false, 39394310300193762⟩), (true, ⟨false, 66923922364464146⟩), (true, ⟨false, 57014273726562321⟩), (true, ⟨false, 55775567646824592⟩), (true, ⟨false, 55156214606955728⟩), (true, ⟨false, 55001376346988512⟩), (true, ⟨false, 54923957217004904⟩), (true, ⟨false, 54904602434509002⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52858080221027182⟩), (false, ⟨false, 42663062454701056⟩), (false, ⟨false, 41388685233910290⟩), (false, ⟨false, 41309036657610867⟩), (false, ⟨false, 41269212369461155⟩), (false, ⟨false, 41249300225386299⟩), (true, ⟨false, 67899265878324255⟩), (true, ⟨false, 57704248111998129⟩), (true, ⟨false, 57067059501602746⟩), (true, ⟨false, 56748465196405054⟩), (true, ⟨false, 56668816620105631⟩), (true, ⟨false, 56648904476030775⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_127 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_128 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54905496625983026⟩), (false, ⟨false, 36865767877146016⟩), (false, ⟨false, 27845903502727511⟩), (false, ⟨false, 26718420455925198⟩), (false, ⟨false, 26436549694224619⟩), (false, ⟨false, 26295614313374330⟩), (false, ⟨false, 26225146622949185⟩), (false, ⟨false, 26207529700342899⟩), (true, ⟨false, 64546429023777059⟩), (true, ⟨false, 46506700274940049⟩), (true, ⟨false, 37486835900521544⟩), (true, ⟨false, 35231869806916918⟩), (true, ⟨false, 35161402116491773⟩), (true, ⟨false, 35126168271279200⟩), (true, ⟨false, 35108551348672914⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48209451997168643⟩), (false, ⟨false, 30380072374687323⟩), (false, ⟨false, 21465382563446663⟩), (false, ⟨false, 20908214450244121⟩), (false, ⟨false, 20768922421943485⟩), (false, ⟨false, 20699276407793167⟩), (false, ⟨false, 20664453400718008⟩), (true, ⟨false, 71242473652591442⟩), (true, ⟨false, 53413094030110122⟩), (true, ⟨false, 44498404218869462⟩), (true, ⟨false, 43941236105666920⟩), (true, ⟨false, 43662652049065649⟩), (true, ⟨false, 43523360020765014⟩), (true, ⟨false, 43453714006614696⟩), (true, ⟨false, 43418890999539537⟩), (true, ⟨false, 43401479496001958⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55205769688271809⟩), (false, ⟨false, 37056040979028324⟩), (false, ⟨false, 27981176624406582⟩), (false, ⟨false, 26846818580078864⟩), (false, ⟨false, 26775921202308381⟩), (false, ⟨false, 26758196857865760⟩), (true, ⟨false, 64593511221891244⟩), (true, ⟨false, 46443782512647759⟩), (true, ⟨false, 37368918158026017⟩), (true, ⟨false, 36234560113698299⟩), (true, ⟨false, 35667381091534440⟩), (true, ⟨false, 35525586335993475⟩), (true, ⟨false, 35454688958222992⟩), (true, ⟨false, 35419240269337751⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48517960917882134⟩), (false, ⟨false, 30561084548869346⟩), (false, ⟨false, 21582646364362952⟩), (false, ⟨false, 21302070171097127⟩), (true, ⟨false, 71281319992280919⟩), (true, ⟨false, 53324443623268131⟩), (true, ⟨false, 44346005438761737⟩), (true, ⟨false, 43784853052230087⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12773603], [0, 0, 0, 12471132], [0, 0, 0, 12168661], [0, 0, 0, 11866190], [0, 0, 0, 11563720]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12741489], [0, 0, 0, 12439742], [0, 0, 0, 12137996], [0, 0, 0, 11836249], [0, 0, 0, 11534502]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_128 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_129 : SlimCountTreeJ := .split 1 t_bn_p42_127 t_bn_p42_128

private theorem ok_bn_p42_129 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_127 ok_bn_p42_128

private def t_bn_p42_130 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 43381150848404632⟩), (false, ⟨false, 37958506992354053⟩), (false, ⟨false, 35247185064328763⟩), (false, ⟨false, 34569354582322440⟩), (false, ⟨false, 34230439341319279⟩), (true, ⟨false, 82122857724147137⟩), (true, ⟨false, 80767196760134492⟩), (true, ⟨false, 80089366278128169⟩), (true, ⟨false, 79750451037125008⟩), (true, ⟨false, 79580993416623427⟩), (true, ⟨false, 79496264606372637⟩), (true, ⟨false, 79453900201247242⟩), (true, ⟨false, 79432717998684544⟩)], [(true, ⟨false, 79422783669797106⟩)], .fast⟩, [], [6], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9552324], [0, 0, 0, 9322799], [0, 0, 0, 9093274], [0, 0, 0, 8863748], [0, 0, 0, 8634223]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38830586523887253⟩), (false, ⟨false, 29122939892915439⟩), (false, ⟨false, 26696028235172485⟩), (false, ⟨false, 26392664277954615⟩), (false, ⟨false, 26316823288650147⟩), (false, ⟨false, 26278902793997913⟩), (false, ⟨false, 26259942546671796⟩), (true, ⟨false, 79758578243172526⟩), (true, ⟨false, 74904754927686619⟩), (true, ⟨false, 73691299098815142⟩), (true, ⟨false, 73084571184379403⟩), (true, ⟨false, 72781207227161534⟩), (true, ⟨false, 72629525248552599⟩), (true, ⟨false, 72591604753900365⟩), (true, ⟨false, 72572644506574248⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13009202], [0, 0, 0, 12706731], [0, 0, 0, 12404260], [0, 0, 0, 12101789], [0, 0, 0, 11799318]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9527953], [0, 0, 0, 9298978], [0, 0, 0, 9070002], [0, 0, 0, 8841026], [0, 0, 0, 8612050]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40039276939910903⟩), (false, ⟨false, 30029457704933177⟩), (false, ⟨false, 28778230300560961⟩), (false, ⟨false, 28152616598374853⟩), (true, ⟨false, 80718069159440533⟩), (true, ⟨false, 75713159541951670⟩), (true, ⟨false, 75087545839765562⟩), (true, ⟨false, 74774738988672508⟩), (true, ⟨false, 74618335563125981⟩), (true, ⟨false, 74598785134932665⟩)], [(true, ⟨false, 74590503886662302⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9847653], [0, 0, 0, 9618677], [0, 0, 0, 9389701], [0, 0, 0, 9160725], [0, 0, 0, 8931749]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_130 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_130 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_131 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41513407368354262⟩), (false, ⟨false, 23894376872228631⟩), (false, ⟨false, 19489619248197223⟩), (false, ⟨false, 17287240436181519⟩), (false, ⟨false, 16186051030173667⟩), (false, ⟨false, 15635456327169741⟩), (false, ⟨false, 15360158975667778⟩), (false, ⟨false, 15222510299916797⟩), (false, ⟨false, 15205304215447924⟩), (true, ⟨false, 77938518281405822⟩), (true, ⟨false, 60319487785280191⟩), (true, ⟨false, 55914730161248783⟩), (true, ⟨false, 53712351349233079⟩), (true, ⟨false, 52611161943225227⟩), (true, ⟨false, 52335864591723264⟩), (true, ⟨false, 52198215915972282⟩), (true, ⟨false, 52129391578096791⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10936320], [0, 0, 0, 10706795], [0, 0, 0, 10477269], [0, 0, 0, 10247744], [0, 0, 0, 10018219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 8116743], [0, 0, 0, 7939440], [0, 0, 0, 7762137], [0, 0, 0, 7584835], [0, 0, 0, 7407532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41830152147492458⟩), (false, ⟨false, 24066128118710368⟩), (false, ⟨false, 19625122111514845⟩), (false, ⟨false, 17404619107917084⟩), (false, ⟨false, 16294367606118203⟩), (false, ⟨false, 16016804730668483⟩), (false, ⟨false, 15878023292943623⟩), (false, ⟨false, 15860675613228015⟩), (true, ⟨false, 77969128762670594⟩), (true, ⟨false, 60205104733888504⟩), (true, ⟨false, 55764098726692981⟩), (true, ⟨false, 53543595723095220⟩), (true, ⟨false, 52988469972195779⟩), (true, ⟨false, 52710907096746059⟩), (true, ⟨false, 52641516377883629⟩), (true, ⟨false, 52606821018452414⟩), (true, ⟨false, 52589473338736806⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10919486], [0, 0, 0, 10690511], [0, 0, 0, 10461535], [0, 0, 0, 10232559], [0, 0, 0, 10003583]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 8105086], [0, 0, 0, 7928208], [0, 0, 0, 7751329], [0, 0, 0, 7574451], [0, 0, 0, 7397572]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9653074], [0, 0, 0, 9423549], [0, 0, 0, 9194023], [0, 0, 0, 8964498], [0, 0, 0, 8734973]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12668237], [0, 0, 0, 12365766], [0, 0, 0, 12063295], [0, 0, 0, 11760825], [0, 0, 0, 11458354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9628631], [0, 0, 0, 9399655], [0, 0, 0, 9170679], [0, 0, 0, 8941703], [0, 0, 0, 8712727]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12635928], [0, 0, 0, 12334181], [0, 0, 0, 12032434], [0, 0, 0, 11730687], [0, 0, 0, 11428940]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_131 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_132 : SlimCountTreeJ := .split 1 t_bn_p42_130 t_bn_p42_131

private theorem ok_bn_p42_132 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_132 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_130 ok_bn_p42_131

private def t_bn_p42_133 : SlimCountTreeJ := .split 2 t_bn_p42_129 t_bn_p42_132

private theorem ok_bn_p42_133 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_133 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_129 ok_bn_p42_132

private def t_bn_p42_134 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13865104], [0, 0, 0, 13564104], [0, 0, 0, 13263104], [0, 0, 0, 12962104], [0, 0, 0, 12661104]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13846062], [0, 0, 0, 13545832], [0, 0, 0, 13245601], [0, 0, 0, 12945371], [0, 0, 0, 12645140]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 6, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53913284420092133⟩), (false, ⟨false, 43467425763940950⟩), (false, ⟨false, 43140992680936225⟩), (false, ⟨false, 42977776139433863⟩), (false, ⟨false, 42896167868682682⟩), (true, ⟨false, 68738360321265279⟩), (true, ⟨false, 58292501665114096⟩), (true, ⟨false, 58210893394362914⟩), (true, ⟨false, 58190491326675118⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54020663958725116⟩), (false, ⟨false, 43561041798642240⟩), (false, ⟨false, 43234178606139650⟩), (false, ⟨false, 43152462808014002⟩), (false, ⟨false, 43132033858482590⟩), (true, ⟨false, 68630980782632295⟩), (true, ⟨false, 63401169702590857⟩), (true, ⟨false, 60786264162570138⟩), (true, ⟨false, 59478811392559778⟩), (true, ⟨false, 58825085007554598⟩), (true, ⟨false, 58498221815052008⟩), (true, ⟨false, 58334790218800713⟩), (true, ⟨false, 58253074420675066⟩), (true, ⟨false, 58232645471143654⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_134 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_134 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_135 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55331771361790218⟩), (false, ⟨false, 37159552052214967⟩), (false, ⟨false, 28073442397427341⟩), (false, ⟨false, 27505560544003114⟩), (false, ⟨false, 27221619617291000⟩), (false, ⟨false, 27079649153934943⟩), (false, ⟨false, 27008663922256915⟩), (true, ⟨false, 64467509548372835⟩), (true, ⟨false, 46295290238797584⟩), (true, ⟨false, 37209180584009958⟩), (true, ⟨false, 36073416877161504⟩), (true, ⟨false, 35505535023737277⟩), (true, ⟨false, 35434549792059248⟩), (true, ⟨false, 35416803484139741⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48651832038530807⟩), (false, ⟨false, 30655026933478642⟩), (false, ⟨false, 21656624380952560⟩), (false, ⟨false, 21621474370981754⟩), (true, ⟨false, 71147448871632246⟩), (true, ⟨false, 53150643766580081⟩), (true, ⟨false, 44152241214053999⟩), (true, ⟨false, 43871041134287558⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14443097], [0, 0, 0, 14142097], [0, 0, 0, 13841097], [0, 0, 0, 13540097], [0, 0, 0, 13239097]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55457198249160028⟩), (false, ⟨false, 37263153713209667⟩), (false, ⟨false, 28166131445234486⟩), (false, ⟨false, 27597567553486037⟩), (false, ⟨false, 27313285607611812⟩), (false, ⟨false, 27242215121143256⟩), (true, ⟨false, 64342082661003024⟩), (true, ⟨false, 46148038125052663⟩), (true, ⟨false, 37051015857077482⟩), (true, ⟨false, 35913888073580584⟩), (true, ⟨false, 35629606127706359⟩), (true, ⟨false, 35487465154769247⟩), (true, ⟨false, 35416394668300691⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48784764187645689⟩), (false, ⟨false, 30748751819575946⟩), (false, ⟨false, 26239748727558510⟩), (false, ⟨false, 23985247181549792⟩), (false, ⟨false, 22857996408545433⟩), (false, ⟨false, 22294371022043253⟩), (false, ⟨false, 22012558328792163⟩), (false, ⟨false, 21942105155479390⟩), (true, ⟨false, 71014516722517364⟩), (true, ⟨false, 52978504354447621⟩), (true, ⟨false, 43960498170412749⟩), (true, ⟨false, 43942884877084555⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14421535], [0, 0, 0, 14121304], [0, 0, 0, 13821074], [0, 0, 0, 13520843], [0, 0, 0, 13220613]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12763387], [0, 0, 0, 12462387], [0, 0, 0, 12161387], [0, 0, 0, 11860387], [0, 0, 0, 11559387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9645175], [0, 0, 0, 9416766], [0, 0, 0, 9188357], [0, 0, 0, 8959948], [0, 0, 0, 8731538]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12747399], [0, 0, 0, 12447168], [0, 0, 0, 12146938], [0, 0, 0, 11846707], [0, 0, 0, 11546477]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9632973], [0, 0, 0, 9405148], [0, 0, 0, 9177323], [0, 0, 0, 8949497], [0, 0, 0, 8721672]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_135 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_136 : SlimCountTreeJ := .split 1 t_bn_p42_134 t_bn_p42_135

private theorem ok_bn_p42_136 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_134 ok_bn_p42_135

private def t_bn_p42_137 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 43614509898918173⟩), (false, ⟨false, 38162696161553401⟩), (false, ⟨false, 35436789292871015⟩), (false, ⟨false, 35096050934285716⟩), (false, ⟨false, 35010866344639391⟩), (false, ⟨false, 34968274049816229⟩), (true, ⟨false, 81889498673633596⟩), (true, ⟨false, 80526545239292403⟩), (true, ⟨false, 79845068522121806⟩)], [(true, ⟨false, 79834919576870974⟩)], .fast⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43458835687262146⟩), (false, ⟨false, 38026481226354377⟩), (false, ⟨false, 35310303995900493⟩), (false, ⟨false, 33952215380673551⟩), (false, ⟨false, 33867334842221867⟩), (false, ⟨false, 33824894572996025⟩), (false, ⟨false, 33803674438383104⟩), (true, ⟨false, 82045172885289623⟩), (true, ⟨false, 79328995654835738⟩), (true, ⟨false, 78989473501029002⟩), (true, ⟨false, 78947033231803160⟩), (true, ⟨false, 78925813097190239⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12914473], [0, 0, 0, 12613473], [0, 0, 0, 12312473], [0, 0, 0, 12011473], [0, 0, 0, 11710473]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41109628098183292⟩), (false, ⟨false, 30832221073637469⟩), (false, ⟨false, 30189883134603355⟩), (false, ⟨false, 29868714165086298⟩), (false, ⟨false, 29848641104491481⟩), (true, ⟨false, 81542016643174120⟩), (true, ⟨false, 76403313130901208⟩), (true, ⟨false, 76383240070306391⟩)], [(true, ⟨false, 76374463006945718⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9824165], [0, 0, 0, 9595756], [0, 0, 0, 9367346], [0, 0, 0, 9138937], [0, 0, 0, 8910528]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43575235366313703⟩), (false, ⟨false, 38128330945524490⟩), (false, ⟨false, 35404878735129883⟩), (false, ⟨false, 34724015682531231⟩), (false, ⟨false, 34383584156231905⟩), (false, ⟨false, 34213368393082242⟩), (false, ⟨false, 34170814452294826⟩), (false, ⟨false, 34149537481901118⟩), (true, ⟨false, 81928773206238067⟩), (true, ⟨false, 79205320995843460⟩), (true, ⟨false, 79120213114268628⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12895809], [0, 0, 0, 12595579], [0, 0, 0, 12295348], [0, 0, 0, 11995117], [0, 0, 0, 11694887]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41231453263953109⟩), (false, ⟨false, 30923589947964831⟩), (false, ⟨false, 30279348490715563⟩), (false, ⟨false, 30239083399637483⟩), (false, ⟨false, 30218950854098443⟩), (true, ⟨false, 81420191477404303⟩), (true, ⟨false, 78843225648407233⟩), (true, ⟨false, 77554742733908698⟩), (true, ⟨false, 76910501276659431⟩), (true, ⟨false, 76588380548034797⟩)], [(true, ⟨false, 76579493916605455⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9809870], [0, 0, 0, 9582045], [0, 0, 0, 9354219], [0, 0, 0, 9126394], [0, 0, 0, 8898568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_137 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_138 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10510740], [0, 0, 0, 10282331], [0, 0, 0, 10053922], [0, 0, 0, 9825513], [0, 0, 0, 9597104]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39730813175137390⟩), (false, ⟨false, 23173805474543795⟩), (false, ⟨false, 14895301624246997⟩), (false, ⟨false, 12825675661672797⟩), (false, ⟨false, 11790862680385697⟩), (false, ⟨false, 11273456189742147⟩), (false, ⟨false, 11014752944420372⟩), (false, ⟨false, 10950077133089928⟩), (false, ⟨false, 10917739227424706⟩), (false, ⟨false, 10901570274592095⟩), (true, ⟨false, 77216103903831304⟩), (true, ⟨false, 60659096203237709⟩), (true, ⟨false, 52380592352940911⟩), (true, ⟨false, 50310966390366711⟩), (true, ⟨false, 49276153409079611⟩), (true, ⟨false, 48758746918436061⟩), (true, ⟨false, 48500043673114286⟩), (true, ⟨false, 48435367861783842⟩), (true, ⟨false, 48419198908951231⟩)], [], .fast⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35291953392011985⟩), (false, ⟨false, 17645976696005992⟩), (false, ⟨false, 13234482522004494⟩), (false, ⟨false, 11028735435003745⟩), (false, ⟨false, 10477298663253557⟩), (false, ⟨false, 10339439470316010⟩), (true, ⟨false, 84507327518151068⟩), (true, ⟨false, 66861350822145075⟩), (true, ⟨false, 62449856648143577⟩), (true, ⟨false, 62174138262268483⟩), (true, ⟨false, 62156905863151289⟩)], [(true, ⟨false, 62150586755857826⟩), (true, ⟨false, 62147427202211094⟩)], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42075741792357756⟩), (false, ⟨false, 24222233094084561⟩), (false, ⟨false, 19758855919516262⟩), (false, ⟨false, 17527167332232113⟩), (false, ⟨false, 16411323038590038⟩), (false, ⟨false, 16132361965179519⟩), (false, ⟨false, 16062621696826889⟩), (false, ⟨false, 16045186629738731⟩), (true, ⟨false, 77723539117805297⟩), (true, ⟨false, 59870030419532102⟩), (true, ⟨false, 55406653244963803⟩), (true, ⟨false, 53174964657679654⟩), (true, ⟨false, 52617042510858616⟩), (true, ⟨false, 52477561974153356⟩), (true, ⟨false, 52407821705800726⟩), (true, ⟨false, 52390386638712568⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39877634104672799⟩), (false, ⟨false, 23261464863525519⟩), (false, ⟨false, 14953380242951879⟩), (false, ⟨false, 12876359087808469⟩), (false, ⟨false, 11837848510236764⟩), (false, ⟨false, 11318593221450911⟩), (true, ⟨false, 77069282974295896⟩), (true, ⟨false, 60453113733148616⟩), (true, ⟨false, 52145029112574976⟩), (true, ⟨false, 50068007957431566⟩), (true, ⟨false, 49029497379859861⟩), (true, ⟨false, 48769869735466934⟩), (true, ⟨false, 48640055913270471⟩), (true, ⟨false, 48607602457721355⟩), (true, ⟨false, 48591375729946797⟩)], [], (.ownSingle 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35439896064617011⟩), (false, ⟨false, 17719948032308505⟩), (false, ⟨false, 13289961024231378⟩), (false, ⟨false, 11074967520192815⟩), (false, ⟨false, 10798093332187994⟩), (false, ⟨false, 10763484058687391⟩), (true, ⟨false, 84359384845546041⟩), (true, ⟨false, 66639436813237535⟩), (true, ⟨false, 64424443309198971⟩), (true, ⟨false, 63316946557179689⟩), (true, ⟨false, 62763198181170048⟩), (true, ⟨false, 62486323993165228⟩), (true, ⟨false, 62451714719664625⟩), (true, ⟨false, 62434410082914324⟩)], [(true, ⟨false, 62427811000247338⟩), (true, ⟨false, 62424511458913845⟩), (true, ⟨false, 62421214334236602⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9605051], [0, 0, 0, 9376642], [0, 0, 0, 9148233], [0, 0, 0, 8919824], [0, 0, 0, 8691414]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12604759], [0, 0, 0, 12303759], [0, 0, 0, 12002759], [0, 0, 0, 11701759], [0, 0, 0, 11400759]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9592780], [0, 0, 0, 9364954], [0, 0, 0, 9137129], [0, 0, 0, 8909303], [0, 0, 0, 8681478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12588496], [0, 0, 0, 12288265], [0, 0, 0, 11988034], [0, 0, 0, 11687804], [0, 0, 0, 11387573]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p42_138 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_138 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_139 : SlimCountTreeJ := .split 1 t_bn_p42_137 t_bn_p42_138

private theorem ok_bn_p42_139 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_137 ok_bn_p42_138

private def t_bn_p42_140 : SlimCountTreeJ := .split 2 t_bn_p42_136 t_bn_p42_139

private theorem ok_bn_p42_140 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_136 ok_bn_p42_139

private def t_bn_p42_141 : SlimCountTreeJ := .split 0 t_bn_p42_133 t_bn_p42_140

private theorem ok_bn_p42_141 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_141 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_133 ok_bn_p42_140

private def t_bn_p42_142 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49054827924494528⟩), (false, ⟨false, 39926456171461487⟩), (false, ⟨false, 35362270294944966⟩), (false, ⟨false, 35326612592784680⟩), (false, ⟨false, 35308783741704537⟩), (true, ⟨false, 64807540815536438⟩), (true, ⟨false, 55679169062503397⟩), (true, ⟨false, 51114983185986876⟩), (true, ⟨false, 51043667781666305⟩), (true, ⟨false, 51025838930586162⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8653613], [0, 0, 0, 8195243], [0, 0, 0, 7736873], [0, 0, 0, 7278504], [0, 0, 0, 6820134]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35710644017462276⟩), (false, ⟨false, 26782983013096707⟩), (false, ⟨false, 22319152510913922⟩), (false, ⟨false, 22249405159317316⟩), (false, ⟨false, 22214531483519013⟩), (true, ⟨false, 78151724722568690⟩), (true, ⟨false, 73687894220385905⟩), (true, ⟨false, 71455978969294513⟩), (true, ⟨false, 70340021343748817⟩), (true, ⟨false, 69782042530975969⟩), (true, ⟨false, 69503053124589545⟩), (true, ⟨false, 69363558421396333⟩), (true, ⟨false, 69293811069799727⟩), (true, ⟨false, 69276374231900575⟩)], [(true, ⟨false, 69269822646566885⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8989864], [0, 0, 0, 8531494], [0, 0, 0, 8073124], [0, 0, 0, 7614754], [0, 0, 0, 7156385]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51507993404187362⟩), (false, ⟨false, 41793260012185840⟩), (false, ⟨false, 39364576664185459⟩), (false, ⟨false, 39212783954935435⟩), (false, ⟨false, 39174835777622929⟩), (false, ⟨false, 39155861688966676⟩), (true, ⟨false, 66812927157108390⟩), (true, ⟨false, 57098193765106868⟩), (true, ⟨false, 54669510417106487⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42891073937207167⟩), (false, ⟨false, 37529689695056271⟩), (false, ⟨false, 34848997573980823⟩), (false, ⟨false, 34178824543711961⟩), (false, ⟨false, 34011281286144745⟩), (false, ⟨false, 33927509657361137⟩), (true, ⟨false, 81166062711922590⟩), (true, ⟨false, 79825716651384866⟩), (true, ⟨false, 79155543621116004⟩), (true, ⟨false, 78820457105981573⟩), (true, ⟨false, 78652913848414357⟩)], [(true, ⟨false, 78643055956550660⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8895151], [0, 0, 0, 8439006], [0, 0, 0, 7982862], [0, 0, 0, 7526717], [0, 0, 0, 7070572]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38194965088821149⟩), (false, ⟨false, 28646223816615861⟩), (false, ⟨false, 26259038498564539⟩), (false, ⟨false, 26109839416186331⟩), (true, ⟨false, 80125955472474603⟩), (true, ⟨false, 75351584836371959⟩), (true, ⟨false, 74157992177346298⟩), (true, ⟨false, 73561195847833467⟩), (true, ⟨false, 73486596306644363⟩), (true, ⟨false, 73467946421347087⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 8943941], [0, 0, 0, 8487796], [0, 0, 0, 8031651], [0, 0, 0, 7575507], [0, 0, 0, 7119362]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_142 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_143 : SlimCountTreeJ := .split 3 t_bn_p42_141 t_bn_p42_142

private theorem ok_bn_p42_143 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_141 ok_bn_p42_142

private def t_bn_p42_144 : SlimCountTreeJ := .split 1 t_bn_p42_126 t_bn_p42_143

private theorem ok_bn_p42_144 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_126 ok_bn_p42_143

private def t_bn_p42_145 : SlimCountTreeJ := .split 2 t_bn_p42_121 t_bn_p42_144

private theorem ok_bn_p42_145 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_145 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_121 ok_bn_p42_144

private def t_bn_p42_146 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p42_146 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_146 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_147 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65753079283329429⟩), (false, ⟨false, 55694209016226368⟩), (false, ⟨false, 54436850232838485⟩), (false, ⟨false, 53808170841144543⟩), (false, ⟨false, 53651000993221057⟩), (false, ⟨false, 53572416069259314⟩), (false, ⟨false, 53533123607278443⟩), (true, ⟨false, 54046201626833623⟩), (true, ⟨false, 43987331359730562⟩), (true, ⟨false, 38957896226179031⟩), (true, ⟨false, 38643556530332060⟩), (true, ⟨false, 38486386682408574⟩), (true, ⟨false, 38407801758446831⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65946203265316198⟩), (false, ⟨false, 55894955496060191⟩), (false, ⟨false, 54638549524903190⟩), (false, ⟨false, 54010346539324689⟩), (false, ⟨false, 53696245046535439⟩), (false, ⟨false, 53617719673338126⟩), (false, ⟨false, 53598088330038798⟩), (true, ⟨false, 53853077644846854⟩), (true, ⟨false, 43801829875590847⟩), (true, ⟨false, 38776205990962843⟩), (true, ⟨false, 38148003005384342⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 99927460569167733⟩), (false, ⟨false, 96730392068744728⟩), (false, ⟨false, 96330758506191852⟩), (false, ⟨false, 96130941724915414⟩), (false, ⟨false, 96105964627255859⟩), (true, ⟨false, 76729644010152108⟩), (true, ⟨false, 63941370008460090⟩), (true, ⟨false, 63541736445907214⟩), (true, ⟨false, 63341919664630776⟩), (true, ⟨false, 63291965469311666⟩), (true, ⟨false, 63266988371652111⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99978281926752957⟩), (false, ⟨false, 96787566096028105⟩), (false, ⟨false, 95989887138346892⟩), (false, ⟨false, 95890177268636740⟩), (true, ⟨false, 76577179937396436⟩), (true, ⟨false, 63814316614497030⟩), (true, ⟨false, 63016637656815817⟩), (true, ⟨false, 62966782721960741⟩), (true, ⟨false, 62941855254533203⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p42_147 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_148 : SlimCountTreeJ := .split 1 t_bn_p42_146 t_bn_p42_147

private theorem ok_bn_p42_148 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_146 ok_bn_p42_147

private def t_bn_p42_149 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62983299408392711⟩), (false, ⟨false, 62564592036878583⟩), (false, ⟨false, 62538422826158950⟩), (true, ⟨false, 100727436265840624⟩), (true, ⟨false, 87328800377388558⟩), (true, ⟨false, 80629482433162525⟩), (true, ⟨false, 77279823461049509⟩), (true, ⟨false, 75604993974993001⟩), (true, ⟨false, 74767579231964747⟩), (true, ⟨false, 74741410021245114⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59472838857702229⟩), (false, ⟨false, 56413338623989580⟩), (false, ⟨false, 55648463565561417⟩), (false, ⟨false, 55266026036347336⟩), (true, ⟨false, 71735897377238257⟩), (true, ⟨false, 68676397143525608⟩), (true, ⟨false, 68580787761222087⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48516447889093335⟩), (false, ⟨false, 45484169896025001⟩), (false, ⟨false, 43968030899490834⟩), (false, ⟨false, 43588996150357292⟩), (false, ⟨false, 43565306478536445⟩), (true, ⟨false, 106950512290393819⟩), (true, ⟨false, 94821400318120485⟩), (true, ⟨false, 88756844331983818⟩), (true, ⟨false, 85724566338915485⟩), (true, ⟨false, 85345531589781943⟩), (true, ⟨false, 85156014215215172⟩), (true, ⟨false, 85061255527931786⟩)], [(true, ⟨false, 85048832330892924⟩)], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_149 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_150 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63145205361264118⟩), (false, ⟨false, 62935542223979732⟩), (false, ⟨false, 62830710655337539⟩), (true, ⟨false, 100605140108466423⟩), (true, ⟨false, 87186699322265754⟩), (true, ⟨false, 80477478929165419⟩), (true, ⟨false, 77122868732615252⟩), (true, ⟨false, 75445563634340168⟩), (true, ⟨false, 75026237359771397⟩), (true, ⟨false, 74816574222487011⟩), (true, ⟨false, 74764158438165914⟩), (true, ⟨false, 74737950546005366⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59653855037401365⟩), (false, ⟨false, 56588822631824825⟩), (false, ⟨false, 55822564530430690⟩), (false, ⟨false, 55631000005082156⟩), (false, ⟨false, 55607054439413589⟩), (true, ⟨false, 71554881197539122⟩), (true, ⟨false, 70022364994750852⟩), (true, ⟨false, 69256106893356717⟩), (true, ⟨false, 68872977842659649⟩), (true, ⟨false, 68681413317311115⟩), (true, ⟨false, 68585631054636848⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p42_150 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_151 : SlimCountTreeJ := .split 0 t_bn_p42_149 t_bn_p42_150

private theorem ok_bn_p42_151 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_151 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_149 ok_bn_p42_150

private def t_bn_p42_152 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48516447889093335⟩), (false, ⟨false, 45484169896025001⟩), (false, ⟨false, 43968030899490834⟩), (false, ⟨false, 43588996150357292⟩), (false, ⟨false, 43565306478536445⟩), (true, ⟨false, 106950512290393819⟩), (true, ⟨false, 94821400318120485⟩), (true, ⟨false, 88756844331983818⟩), (true, ⟨false, 85724566338915485⟩), (true, ⟨false, 85345531589781943⟩), (true, ⟨false, 85156014215215172⟩), (true, ⟨false, 85061255527931786⟩)], [(true, ⟨false, 85048832330892924⟩)], (.coupledZero 14)⟩, [], [6], 3, true⟩))) (.split 1 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48718596086234370⟩), (false, ⟨false, 45673683830844721⟩), (false, ⟨false, 44151227703149897⟩), (false, ⟨false, 44127439326154665⟩), (true, ⟨false, 106849438191823302⟩), (true, ⟨false, 94669789170264709⟩), (true, ⟨false, 88579964659485413⟩), (true, ⟨false, 85535052404095765⟩), (true, ⟨false, 85344745388133912⟩), (true, ⟨false, 85320957011138680⟩)], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_152 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_153 : SlimCountTreeJ := .split 3 t_bn_p42_151 t_bn_p42_152

private theorem ok_bn_p42_153 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_151 ok_bn_p42_152

private def t_bn_p42_154 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10491527], [0, 0, 0, 10264303], [0, 0, 0, 10037078], [0, 0, 0, 9809853], [0, 0, 0, 9582629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54233463595317955⟩), (false, ⟨false, 43747173610999486⟩), (false, ⟨false, 43583325329994509⟩), (false, ⟨false, 43542363259743265⟩), (true, ⟨false, 68418181146039456⟩), (true, ⟨false, 63175036153880221⟩), (true, ⟨false, 60553463657800604⟩), (true, ⟨false, 59242677409760795⟩), (true, ⟨false, 58587284285740891⟩), (true, ⟨false, 58423436004735915⟩), (true, ⟨false, 58341511864233427⟩), (true, ⟨false, 58300549793982183⟩), (true, ⟨false, 58280068758856561⟩)], [], .fast⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54127384858902017⟩), (false, ⟨false, 43654286484827109⟩), (false, ⟨false, 43327002160637268⟩), (true, ⟨false, 68524259882455395⟩), (true, ⟨false, 63287710695417941⟩), (true, ⟨false, 60669436101899214⟩), (true, ⟨false, 59360298805139850⟩), (true, ⟨false, 58705730156760168⟩), (true, ⟨false, 58378445832570327⟩), (true, ⟨false, 58296624751522867⟩), (true, ⟨false, 58255714210999137⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54233463595317955⟩), (false, ⟨false, 43747173610999486⟩), (false, ⟨false, 43583325329994509⟩), (false, ⟨false, 43542363259743265⟩), (true, ⟨false, 68418181146039456⟩), (true, ⟨false, 63175036153880221⟩), (true, ⟨false, 60553463657800604⟩), (true, ⟨false, 59242677409760795⟩), (true, ⟨false, 58587284285740891⟩), (true, ⟨false, 58423436004735915⟩), (true, ⟨false, 58341511864233427⟩), (true, ⟨false, 58300549793982183⟩), (true, ⟨false, 58280068758856561⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_154 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_155 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55582069104915115⟩), (false, ⟨false, 37366859724322285⟩), (false, ⟨false, 28259255034025870⟩), (false, ⟨false, 27690029740882344⟩), (false, ⟨false, 27547723417596462⟩), (false, ⟨false, 27476570255953521⟩), (true, ⟨false, 64217211805247937⟩), (true, ⟨false, 46002002424655107⟩), (true, ⟨false, 36894397734358692⟩), (true, ⟨false, 35755947148071640⟩), (true, ⟨false, 35471334501499877⟩), (true, ⟨false, 35435757920678406⟩), (true, ⟨false, 35417969630267671⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48916778250452421⟩), (false, ⟨false, 30842272573136028⟩), (false, ⟨false, 26323646153806930⟩), (false, ⟨false, 24064332944142381⟩), (false, ⟨false, 22934676339310106⟩), (false, ⟨false, 22369848036893969⟩), (false, ⟨false, 22299244499091951⟩), (false, ⟨false, 22263942730190942⟩), (false, ⟨false, 22246291845740438⟩), (true, ⟨false, 70882502659710632⟩), (true, ⟨false, 52807996982394239⟩), (true, ⟨false, 48289370563065141⟩), (true, ⟨false, 46030057353400592⟩), (true, ⟨false, 44900400748568317⟩), (true, ⟨false, 44335572446152180⟩), (true, ⟨false, 44053158294944111⟩), (true, ⟨false, 44017856526043102⟩), (true, ⟨false, 44000205641592598⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14398875], [0, 0, 0, 14099436], [0, 0, 0, 13799997], [0, 0, 0, 13500558], [0, 0, 0, 13201119]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55706402473908342⟩), (false, ⟨false, 37470683814202366⟩), (false, ⟨false, 28352824484349378⟩), (false, ⟨false, 27782958276233566⟩), (false, ⟨false, 27711725000219089⟩), (false, ⟨false, 27676108362211851⟩), (true, ⟨false, 64092878436254711⟩), (true, ⟨false, 45857159776548735⟩), (true, ⟨false, 36739300446695747⟩), (true, ⟨false, 35599568030464123⟩), (true, ⟨false, 35457101478435170⟩), (true, ⟨false, 35385868202420693⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49047894808553598⟩), (false, ⟨false, 30935602455775595⟩), (false, ⟨false, 26407529367581094⟩), (false, ⟨false, 24143492823483844⟩), (false, ⟨false, 23011474551435219⟩), (false, ⟨false, 22728469983423062⟩), (false, ⟨false, 22586967699416984⟩), (false, ⟨false, 22551592128415464⟩), (false, ⟨false, 22533904342914704⟩), (true, ⟨false, 70751386101609455⟩), (true, ⟨false, 52639093748831452⟩), (true, ⟨false, 48111020660636951⟩), (true, ⟨false, 45846984116539701⟩), (true, ⟨false, 44714965844491076⟩), (true, ⟨false, 44148956708466763⟩), (true, ⟨false, 44078205566463724⟩), (true, ⟨false, 44060517780962964⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14374977], [0, 0, 0, 14076352], [0, 0, 0, 13777727], [0, 0, 0, 13479102], [0, 0, 0, 13180477]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12730316], [0, 0, 0, 12430877], [0, 0, 0, 12131438], [0, 0, 0, 11831999], [0, 0, 0, 11532560]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9619942], [0, 0, 0, 9392718], [0, 0, 0, 9165493], [0, 0, 0, 8938269], [0, 0, 0, 8711044]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12712144], [0, 0, 0, 12413519], [0, 0, 0, 12114893], [0, 0, 0, 11816268], [0, 0, 0, 11517643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49047894808553598⟩), (false, ⟨false, 30935602455775595⟩), (false, ⟨false, 26407529367581094⟩), (false, ⟨false, 24143492823483844⟩), (false, ⟨false, 23011474551435219⟩), (false, ⟨false, 22728469983423062⟩), (false, ⟨false, 22586967699416984⟩), (false, ⟨false, 22551592128415464⟩), (false, ⟨false, 22533904342914704⟩), (true, ⟨false, 70751386101609455⟩), (true, ⟨false, 52639093748831452⟩), (true, ⟨false, 48111020660636951⟩), (true, ⟨false, 45846984116539701⟩), (true, ⟨false, 44714965844491076⟩), (true, ⟨false, 44148956708466763⟩), (true, ⟨false, 44078205566463724⟩), (true, ⟨false, 44060517780962964⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_155 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_155 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_156 : SlimCountTreeJ := .split 1 t_bn_p42_154 t_bn_p42_155

private theorem ok_bn_p42_156 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_156 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_154 ok_bn_p42_155

private def t_bn_p42_157 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43690337863541258⟩), (false, ⟨false, 38229045630598600⟩), (false, ⟨false, 35498399514127271⟩), (false, ⟨false, 34815737985009439⟩), (false, ⟨false, 34645072602729981⟩), (false, ⟨false, 34559739911590252⟩), (false, ⟨false, 34517073566020387⟩), (false, ⟨false, 34495740393235455⟩), (true, ⟨false, 81813670709010511⟩), (true, ⟨false, 80448347650774846⟩), (true, ⟨false, 79765686121657014⟩), (true, ⟨false, 79424355357098098⟩), (true, ⟨false, 79339022665958369⟩), (true, ⟨false, 79296356320388504⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12876196], [0, 0, 0, 12576757], [0, 0, 0, 12277318], [0, 0, 0, 11977879], [0, 0, 0, 11678441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41351922581061882⟩), (false, ⟨false, 31013941935796411⟩), (false, ⟨false, 30690880040631865⟩), (false, ⟨false, 30610114566840728⟩), (false, ⟨false, 30569731829945160⟩), (true, ⟨false, 81299722160295530⟩), (true, ⟨false, 78715226998979162⟩), (true, ⟨false, 77422979418320978⟩), (true, ⟨false, 76776855627991886⟩)], [(true, ⟨false, 76767864159229982⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9794843], [0, 0, 0, 9567619], [0, 0, 0, 9340394], [0, 0, 0, 9113170], [0, 0, 0, 8885945]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43804162738464050⟩), (false, ⟨false, 38328642396156043⟩), (false, ⟨false, 35590882225002040⟩), (false, ⟨false, 34906442182213539⟩), (false, ⟨false, 34820887176864976⟩), (true, ⟨false, 81699845834087720⟩), (true, ⟨false, 80330965748510718⟩), (true, ⟨false, 79646525705722217⟩), (true, ⟨false, 79475415695025091⟩)], [(true, ⟨false, 79465264393120940⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 12855548], [0, 0, 0, 12556923], [0, 0, 0, 12258298], [0, 0, 0, 11959673], [0, 0, 0, 11661048]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41471056464104518⟩), (false, ⟨false, 31103292348078388⟩), (false, ⟨false, 30941296033765479⟩), (false, ⟨false, 30900796955187252⟩), (true, ⟨false, 81180588277252894⟩), (true, ⟨false, 78588647248246361⟩), (true, ⟨false, 77292676733743095⟩), (true, ⟨false, 76968684105117278⟩), (true, ⟨false, 76948434565828164⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9779034], [0, 0, 0, 9552427], [0, 0, 0, 9325820], [0, 0, 0, 9099213], [0, 0, 0, 8872606]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p42_157 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_158 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42215338344798205⟩), (false, ⟨false, 24305826075598906⟩), (false, ⟨false, 19828448008299081⟩), (false, ⟨false, 17589758974649168⟩), (false, ⟨false, 16470414457824212⟩), (false, ⟨false, 16400455425522652⟩), (true, ⟨false, 77583942565364847⟩), (true, ⟨false, 59674430296165548⟩), (true, ⟨false, 55197052228865723⟩), (true, ⟨false, 52958363195215810⟩), (true, ⟨false, 52678527066009571⟩), (true, ⟨false, 52608568033708011⟩), (true, ⟨false, 52573588517557231⟩), (true, ⟨false, 52556098759481841⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40023116704979283⟩), (false, ⟨false, 23348588336624317⟩), (false, ⟨false, 15011324152446834⟩), (false, ⟨false, 12927008106402463⟩), (false, ⟨false, 11884850083380278⟩), (false, ⟨false, 11754580330502504⟩), (false, ⟨false, 11722012892283060⟩), (false, ⟨false, 11705729173173338⟩), (true, ⟨false, 76923800373989412⟩), (true, ⟨false, 60249272005634446⟩), (true, ⟨false, 51912007821456963⟩), (true, ⟨false, 49827691775412592⟩), (true, ⟨false, 48785533752390407⟩), (true, ⟨false, 48752966314170963⟩), (true, ⟨false, 48736682595061241⟩)], [], (.ownSingle 11)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35586196541527033⟩), (false, ⟨false, 17793098270763516⟩), (false, ⟨false, 13344823703072637⟩), (false, ⟨false, 12232755061149917⟩), (false, ⟨false, 11676720740188557⟩), (false, ⟨false, 11398703579707877⟩), (false, ⟨false, 11259694999467537⟩), (false, ⟨false, 11190190709347367⟩), (true, ⟨false, 84213084368636020⟩), (true, ⟨false, 66419986097872503⟩), (true, ⟨false, 64195848814027063⟩), (true, ⟨false, 63083780172104343⟩), (true, ⟨false, 62805763011623663⟩), (true, ⟨false, 62736258721503493⟩), (true, ⟨false, 62701506576443408⟩), (true, ⟨false, 62684130503913365⟩)], [(true, ⟨false, 62680698559900473⟩)], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42353671631716592⟩), (false, ⟨false, 24388916878129843⟩), (false, ⟨false, 19897728189733156⟩), (false, ⟨false, 17652133845534812⟩), (false, ⟨false, 17090735259485226⟩), (false, ⟨false, 16810035966460433⟩), (false, ⟨false, 16774948554832333⟩), (false, ⟨false, 16757404849018283⟩), (true, ⟨false, 77445609278446460⟩), (true, ⟨false, 59480854524859711⟩), (true, ⟨false, 54989665836463024⟩), (true, ⟨false, 52744071492264680⟩), (true, ⟨false, 52708984080636580⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40167284622516097⟩), (false, ⟨false, 23435189269996053⟩), (false, ⟨false, 15069141593736031⟩), (false, ⟨false, 12977629674671025⟩), (false, ⟨false, 12454751694904773⟩), (false, ⟨false, 12193312705021647⟩), (false, ⟨false, 12127952957550865⟩), (false, ⟨false, 12095273083815474⟩), (true, ⟨false, 76779632456452597⟩), (true, ⟨false, 60047537103932553⟩), (true, ⟨false, 51681489427672531⟩), (true, ⟨false, 49589977508607525⟩), (true, ⟨false, 49067099528841273⟩), (true, ⟨false, 48936380033899710⟩), (true, ⟨false, 48903700160164319⟩), (true, ⟨false, 48887360223296623⟩)], [], (.ownSingle 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35730879477844111⟩), (false, ⟨false, 17865439738922055⟩), (false, ⟨false, 13399079804191541⟩), (false, ⟨false, 12282489820508912⟩), (false, ⟨false, 11724194828667598⟩), (false, ⟨false, 11584621080707269⟩), (true, ⟨false, 84068401432318942⟩), (true, ⟨false, 66202961693396886⟩), (true, ⟨false, 63969781726031629⟩), (true, ⟨false, 63411486734190314⟩), (true, ⟨false, 63132339238269657⟩), (true, ⟨false, 62992765490309328⟩), (true, ⟨false, 62957872053319246⟩), (true, ⟨false, 62940425334824205⟩)], [(true, ⟨false, 62933295010908018⟩), (true, ⟨false, 62929729848949925⟩), (true, ⟨false, 62926167298194437⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9579681], [0, 0, 0, 9352457], [0, 0, 0, 9125232], [0, 0, 0, 8898007], [0, 0, 0, 8670783]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9539420], [0, 0, 0, 9312195], [0, 0, 0, 9084971], [0, 0, 0, 8857746], [0, 0, 0, 8630521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42389387143198854⟩), (false, ⟨false, 24400521097348824⟩), (false, ⟨false, 19903304585886316⟩), (false, ⟨false, 17654696330155062⟩), (false, ⟨false, 17373620298188655⟩), (false, ⟨false, 17338485794192854⟩), (false, ⟨false, 17320918542194953⟩), (true, ⟨false, 77409893766964199⟩), (true, ⟨false, 59421027721114169⟩), (true, ⟨false, 54923811209651661⟩), (true, ⟨false, 53799507081786034⟩), (true, ⟨false, 53237355017853220⟩), (true, ⟨false, 53202220513857419⟩), (true, ⟨false, 53184653261859518⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13104851], [0, 0, 0, 12806226], [0, 0, 0, 12507601], [0, 0, 0, 12208976], [0, 0, 0, 11910351]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9525434], [0, 0, 0, 9298827], [0, 0, 0, 9072220], [0, 0, 0, 8845613], [0, 0, 0, 8619006]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p42_158 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_158 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_159 : SlimCountTreeJ := .split 1 t_bn_p42_157 t_bn_p42_158

private theorem ok_bn_p42_159 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_159 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_157 ok_bn_p42_158

private def t_bn_p42_160 : SlimCountTreeJ := .split 2 t_bn_p42_156 t_bn_p42_159

private theorem ok_bn_p42_160 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_160 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_156 ok_bn_p42_159

private def t_bn_p42_161 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 56097808146358015⟩), (false, ⟨false, 50554881893322576⟩), (false, ⟨false, 49169150330063716⟩), (false, ⟨false, 48476284548434286⟩), (false, ⟨false, 48129851657619571⟩), (false, ⟨false, 47956635212212214⟩), (false, ⟨false, 47870026989508535⟩), (true, ⟨false, 69406200426193755⟩), (true, ⟨false, 63863274173158316⟩), (true, ⟨false, 62477542609899456⟩), (true, ⟨false, 62131109719084741⟩), (true, ⟨false, 61957893273677383⟩)], [], .fast⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56197658588814100⟩), (false, ⟨false, 50648717978521266⟩), (false, ⟨false, 49261482825948057⟩), (false, ⟨false, 48567865249661453⟩), (false, ⟨false, 48221056461518151⟩), (false, ⟨false, 48047652067446500⟩), (true, ⟨false, 69306349983737669⟩), (true, ⟨false, 63757409373444835⟩), (true, ⟨false, 62370174220871626⟩), (true, ⟨false, 62023365432728324⟩), (true, ⟨false, 61980014334210411⟩), (true, ⟨false, 61958338784951454⟩)], [], .fast⟩, [], [4], 4, true⟩)) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54338916423764943⟩), (false, ⟨false, 43839716824868265⟩), (false, ⟨false, 43757691828001884⟩), (false, ⟨false, 43716679329568694⟩), (true, ⟨false, 68312728317592468⟩), (true, ⟨false, 63063128518144129⟩), (true, ⟨false, 60438328618419959⟩), (true, ⟨false, 59125928668557874⟩), (true, ⟨false, 58469728693626832⟩), (true, ⟨false, 58305678699894071⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54443759388343833⟩), (false, ⟨false, 43931929639206624⟩), (false, ⟨false, 43890867804249056⟩), (true, ⟨false, 68207885353013578⟩), (true, ⟨false, 62951970478444973⟩), (true, ⟨false, 60324013041160671⟩), (true, ⟨false, 59010034322518520⟩), (true, ⟨false, 58353044963197444⟩), (true, ⟨false, 58311983128239876⟩), (true, ⟨false, 58291452210761092⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_161 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_162 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55830216699353756⟩), (false, ⟨false, 37574639683221610⟩), (false, ⟨false, 28446851175155537⟩), (false, ⟨false, 27876364393401407⟩), (true, ⟨false, 63969064210809297⟩), (true, ⟨false, 45713487194677151⟩), (true, ⟨false, 36585698686611078⟩), (true, ⟨false, 35444725123102818⟩), (true, ⟨false, 35373414275383551⟩), (true, ⟨false, 35355586563453734⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49178134149187386⟩), (false, ⟨false, 31028754630290180⟩), (false, ⟨false, 26491409750565878⟩), (false, ⟨false, 24222737310703727⟩), (false, ⟨false, 23088401090772652⟩), (false, ⟨false, 22804817035789883⟩), (true, ⟨false, 70621146760975667⟩), (true, ⟨false, 52471767242078461⟩), (true, ⟨false, 47934422362354159⟩), (true, ⟨false, 45665749922492008⟩), (true, ⟨false, 44531413702560933⟩), (true, ⟨false, 44247829647578164⟩), (true, ⟨false, 44106037620086779⟩), (true, ⟨false, 44088313616650356⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10889385], [0, 0, 0, 10663412], [0, 0, 0, 10437439], [0, 0, 0, 10211466], [0, 0, 0, 9985494]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55953529930712729⟩), (false, ⟨false, 37678741008810393⟩), (false, ⟨false, 28541346547859225⟩), (false, ⟨false, 28255802970954501⟩), (false, ⟨false, 28113031182502139⟩), (false, ⟨false, 28077338235389048⟩), (false, ⟨false, 28059491761832503⟩), (true, ⟨false, 63845750979450324⟩), (true, ⟨false, 45570962057547988⟩), (true, ⟨false, 36433567596596820⟩), (true, ⟨false, 35862480442787372⟩), (true, ⟨false, 35576936865882648⟩), (true, ⟨false, 35434165077430286⟩), (true, ⟨false, 35362779183204105⟩), (true, ⟨false, 35327086236091014⟩), (true, ⟨false, 35309239762534469⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 49285849116261998⟩), (false, ⟨false, 31123572230092929⟩), (false, ⟨false, 26583003008550662⟩), (false, ⟨false, 24312718397779528⟩), (false, ⟨false, 23177576092393961⟩), (false, ⟨false, 22610004939701178⟩), (false, ⟨false, 22539058545614580⟩), (false, ⟨false, 22503585348571281⟩), (true, ⟨false, 70513431793901054⟩), (true, ⟨false, 52351154907731985⟩), (true, ⟨false, 47810585686189718⟩), (true, ⟨false, 45540301075418584⟩), (true, ⟨false, 44405158770033017⟩), (true, ⟨false, 43837587617340234⟩), (true, ⟨false, 43695694829167038⟩), (true, ⟨false, 43624748435080440⟩), (true, ⟨false, 43589275238037141⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47399874168638386⟩), (false, ⟨false, 30461920387332606⟩), (false, ⟨false, 21992943496679716⟩), (false, ⟨false, 17758455051353271⟩), (false, ⟨false, 17626127287436819⟩), (false, ⟨false, 17559963405478593⟩), (false, ⟨false, 17543422434989036⟩), (true, ⟨false, 69547042910330309⟩), (true, ⟨false, 52609089129024529⟩), (true, ⟨false, 44140112238371639⟩), (true, ⟨false, 39905623793045194⟩), (true, ⟨false, 39640968265212291⟩), (true, ⟨false, 39508640501295839⟩), (true, ⟨false, 39475558560316726⟩), (true, ⟨false, 39459017589827169⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12692888], [0, 0, 0, 12395099], [0, 0, 0, 12097310], [0, 0, 0, 11799521], [0, 0, 0, 11501731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49178134149187386⟩), (false, ⟨false, 31028754630290180⟩), (false, ⟨false, 26491409750565878⟩), (false, ⟨false, 24222737310703727⟩), (false, ⟨false, 23088401090772652⟩), (false, ⟨false, 22804817035789883⟩), (true, ⟨false, 70621146760975667⟩), (true, ⟨false, 52471767242078461⟩), (true, ⟨false, 47934422362354159⟩), (true, ⟨false, 45665749922492008⟩), (true, ⟨false, 44531413702560933⟩), (true, ⟨false, 44247829647578164⟩), (true, ⟨false, 44106037620086779⟩), (true, ⟨false, 44088313616650356⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12671830], [0, 0, 0, 12374915], [0, 0, 0, 12078000], [0, 0, 0, 11781085], [0, 0, 0, 11484170]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49307516274272346⟩), (false, ⟨false, 31121742166105526⟩), (false, ⟨false, 26575298639063821⟩), (false, ⟨false, 24302076875542968⟩), (false, ⟨false, 23165465993782542⟩), (false, ⟨false, 23094427813672515⟩), (false, ⟨false, 23076668268645008⟩), (true, ⟨false, 70491764635890706⟩), (true, ⟨false, 52305990527723886⟩), (true, ⟨false, 47759547000682181⟩), (true, ⟨false, 45486325237161328⟩), (true, ⟨false, 44349714355400902⟩), (true, ⟨false, 44207637995180848⟩), (true, ⟨false, 44136599815070821⟩), (true, ⟨false, 44118840270043314⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p42_162 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_163 : SlimCountTreeJ := .split 1 t_bn_p42_161 t_bn_p42_162

private theorem ok_bn_p42_163 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_161 ok_bn_p42_162

private def t_bn_p42_164 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43916729168206232⟩), (false, ⟨false, 38427138022180453⟩), (false, ⟨false, 35682342449167563⟩), (false, ⟨false, 35339243002540951⟩), (false, ⟨false, 35167693279227645⟩), (false, ⟨false, 35124805848399318⟩), (true, ⟨false, 81587279404345537⟩), (true, ⟨false, 80214881617839092⟩), (true, ⟨false, 79871782171212480⟩), (true, ⟨false, 79700232447899174⟩), (true, ⟨false, 79657345017070847⟩), (true, ⟨false, 79635901301656684⟩)], [(true, ⟨false, 79625655854619204⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9738793], [0, 0, 0, 9512820], [0, 0, 0, 9286847], [0, 0, 0, 9060875], [0, 0, 0, 8834902]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12539734], [0, 0, 0, 12241944], [0, 0, 0, 11944155], [0, 0, 0, 11646366], [0, 0, 0, 11348576]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 44028055956595687⟩), (false, ⟨false, 38524548962021226⟩), (false, ⟨false, 35772795464733995⟩), (false, ⟨false, 35428826277573091⟩), (true, ⟨false, 81475952615956082⟩), (true, ⟨false, 80100075867312466⟩), (true, ⟨false, 79928091273732014⟩), (true, ⟨false, 79842098976941788⟩), (true, ⟨false, 79799102828546675⟩), (true, ⟨false, 79777604754349118⟩)], [(true, ⟨false, 79767270352958739⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9721090], [0, 0, 0, 9495781], [0, 0, 0, 9270472], [0, 0, 0, 9045163], [0, 0, 0, 8819854]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12518656], [0, 0, 0, 12221741], [0, 0, 0, 11924826], [0, 0, 0, 11627912], [0, 0, 0, 11330997]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p42_164 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_165 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42490764015328156⟩), (false, ⟨false, 24471518200141887⟩), (false, ⟨false, 19966706746345320⟩), (false, ⟨false, 17714301019447036⟩), (false, ⟨false, 17151199587722465⟩), (false, ⟨false, 17116005748239679⟩), (false, ⟨false, 17098408828498286⟩), (true, ⟨false, 77308516894834896⟩), (true, ⟨false, 59289271079648627⟩), (true, ⟨false, 54784459625852060⟩), (true, ⟨false, 53658256762402918⟩), (true, ⟨false, 53095155330678347⟩), (true, ⟨false, 52954379972747204⟩), (true, ⟨false, 52883992293781632⟩), (true, ⟨false, 52848798454298846⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40310161099057450⟩), (false, ⟨false, 23521280862733706⟩), (false, ⟨false, 15126840744571834⟩), (false, ⟨false, 13028230715031366⟩), (false, ⟨false, 12503578207646249⟩), (false, ⟨false, 12470787425934679⟩), (false, ⟨false, 12454392035078894⟩), (true, ⟨false, 76636755979911245⟩), (true, ⟨false, 59847875743587501⟩), (true, ⟨false, 51453435625425629⟩), (true, ⟨false, 49354825595885161⟩), (true, ⟨false, 49092499342192602⟩), (true, ⟨false, 49026917778769462⟩), (true, ⟨false, 49010522387913677⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 35873969048854647⟩), (false, ⟨false, 17936984524427323⟩), (false, ⟨false, 13452738393320492⟩), (false, ⟨false, 12331676860543784⟩), (false, ⟨false, 12051411477349607⟩), (false, ⟨false, 11981345131551062⟩), (false, ⟨false, 11963828545101426⟩), (true, ⟨false, 83925311861308406⟩), (true, ⟨false, 65988327336881082⟩), (true, ⟨false, 63746204271327666⟩), (true, ⟨false, 63185673504939312⟩), (true, ⟨false, 63168156918489675⟩)], [(true, ⟨false, 63160775661601962⟩), (true, ⟨false, 63157085033158105⟩)], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42626637478124740⟩), (false, ⟨false, 24553642575043334⟩), (false, ⟨false, 20035393849272982⟩), (false, ⟨false, 17776269486387806⟩), (false, ⟨false, 17493878941027159⟩), (false, ⟨false, 17423281304686997⟩), (false, ⟨false, 17405631895601956⟩), (true, ⟨false, 77172643432038313⟩), (true, ⟨false, 59099648528956907⟩), (true, ⟨false, 54581399803186555⟩), (true, ⟨false, 53451837621743967⟩), (true, ⟨false, 53169447076383320⟩), (true, ⟨false, 53028251803702996⟩), (true, ⟨false, 52992952985532915⟩), (true, ⟨false, 52975303576447874⟩)], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40451768982359802⟩), (false, ⟨false, 23606876142686606⟩), (false, ⟨false, 15184429722850008⟩), (false, ⟨false, 13078818117890858⟩), (false, ⟨false, 12815616667270964⟩), (false, ⟨false, 12799166576607220⟩), (true, ⟨false, 76495148096608893⟩), (true, ⟨false, 59650255256935697⟩), (true, ⟨false, 51227808837099099⟩), (true, ⟨false, 49122197232139949⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36015488961391580⟩), (false, ⟨false, 18007744480695790⟩), (false, ⟨false, 13505808360521842⟩), (false, ⟨false, 12380324330478355⟩), (false, ⟨false, 12345152954539496⟩), (true, ⟨false, 83783791948771473⟩), (true, ⟨false, 65776047468075683⟩), (true, ⟨false, 63525079407988709⟩), (true, ⟨false, 63384393904233273⟩)], [(true, ⟨false, 63380581382036775⟩), (true, ⟨false, 63376769790631829⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42526051599021015⟩), (false, ⟨false, 24482869577358750⟩), (false, ⟨false, 19972074071943184⟩), (false, ⟨false, 17716676319235401⟩), (false, ⟨false, 17681435729349341⟩), (false, ⟨false, 17663815434406311⟩), (true, ⟨false, 77273229311142037⟩), (true, ⟨false, 59230047289479772⟩), (true, ⟨false, 54719251784064206⟩), (true, ⟨false, 53591552907710314⟩), (true, ⟨false, 53450590548166077⟩), (true, ⟨false, 53380109368393959⟩), (true, ⟨false, 53344868778507900⟩), (true, ⟨false, 53327248483564870⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13082623], [0, 0, 0, 12784834], [0, 0, 0, 12487045], [0, 0, 0, 12189255], [0, 0, 0, 11891466]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9510634], [0, 0, 0, 9284661], [0, 0, 0, 9058688], [0, 0, 0, 8832715], [0, 0, 0, 8606743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42661502617831962⟩), (false, ⟨false, 24564743323400657⟩), (false, ⟨false, 20040553499792830⟩), (false, ⟨false, 18909506043890873⟩), (false, ⟨false, 18343982315939895⟩), (false, ⟨false, 18061220451964406⟩), (false, ⟨false, 17990529985970533⟩), (true, ⟨false, 77137778292331090⟩), (true, ⟨false, 59041018997899785⟩), (true, ⟨false, 54516829174291958⟩), (true, ⟨false, 53951305446340979⟩), (true, ⟨false, 53668543582365490⟩), (true, ⟨false, 53527162650377745⟩), (true, ⟨false, 53456472184383873⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9909359], [0, 0, 0, 9684050], [0, 0, 0, 9458741], [0, 0, 0, 9233432], [0, 0, 0, 9008123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9494479], [0, 0, 0, 9269169], [0, 0, 0, 9043860], [0, 0, 0, 8818551], [0, 0, 0, 8593242]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p42_165 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_165 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_166 : SlimCountTreeJ := .split 1 t_bn_p42_164 t_bn_p42_165

private theorem ok_bn_p42_166 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_166 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2262930, 16000000⟩, lamU := ⟨2489223, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨2489223, 16000000⟩, lamU := ⟨2715516, 16000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_164 ok_bn_p42_165

private def t_bn_p42_167 : SlimCountTreeJ := .split 2 t_bn_p42_163 t_bn_p42_166

private theorem ok_bn_p42_167 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_167 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_163 ok_bn_p42_166

private def t_bn_p42_168 : SlimCountTreeJ := .split 0 t_bn_p42_160 t_bn_p42_167

private theorem ok_bn_p42_168 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_168 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_160 ok_bn_p42_167

private def t_bn_p42_169 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52468319450389443⟩), (false, ⟨false, 42540939364656730⟩), (false, ⟨false, 41300016853940141⟩), (false, ⟨false, 40989786226260993⟩), (false, ⟨false, 40834670912421419⟩), (false, ⟨false, 40757113255501632⟩), (false, ⟨false, 40718334427041739⟩), (true, ⟨false, 67330961459773610⟩), (true, ⟨false, 57403581374040897⟩), (true, ⟨false, 56162658863324308⟩), (true, ⟨false, 56007543549484734⟩), (true, ⟨false, 55929985892564947⟩), (true, ⟨false, 55910596478335000⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43842703422871896⟩), (false, ⟨false, 38362365495012909⟩), (false, ⟨false, 35622196531083415⟩), (true, ⟨false, 81661305149679874⟩), (true, ⟨false, 80291220667715127⟩), (true, ⟨false, 80205590387592330⟩)], [(true, ⟨false, 80195242001688818⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8863294], [0, 0, 0, 8409511], [0, 0, 0, 7955729], [0, 0, 0, 7501946], [0, 0, 0, 7048163]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 39059545672034818⟩), (false, ⟨false, 29294659254026113⟩), (false, ⟨false, 28074048451775025⟩), (false, ⟨false, 27463743050649481⟩), (false, ⟨false, 27311166700368095⟩), (false, ⟨false, 27234878525227402⟩), (true, ⟨false, 80739735238128235⟩), (true, ⟨false, 75857292029123882⟩), (true, ⟨false, 74636681226872794⟩)], [(true, ⟨false, 74628635208400924⟩), (true, ⟨false, 74620591154289032⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8915452], [0, 0, 0, 8688227], [0, 0, 0, 8461003], [0, 0, 0, 8233778], [0, 0, 0, 8006553]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39183559617449456⟩), (false, ⟨false, 29387669713087092⟩), (false, ⟨false, 28163183475041796⟩), (false, ⟨false, 27857061915530472⟩), (false, ⟨false, 27704001135774810⟩), (false, ⟨false, 27627470745896979⟩), (false, ⟨false, 27589205550958063⟩), (true, ⟨false, 80615721292713596⟩), (true, ⟨false, 75717776340532414⟩), (true, ⟨false, 75105533221509766⟩), (true, ⟨false, 74952472441754104⟩), (true, ⟨false, 74875942051876273⟩), (true, ⟨false, 74837676856937357⟩), (true, ⟨false, 74818544259467899⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 8901917], [0, 0, 0, 8675310], [0, 0, 0, 8448703], [0, 0, 0, 8222096], [0, 0, 0, 7995489]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 10185288], [0, 0, 0, 9886288], [0, 0, 0, 9587288], [0, 0, 0, 9288288], [0, 0, 0, 8989289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_169 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_170 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52686856934331742⟩), (false, ⟨false, 42732794224285327⟩), (false, ⟨false, 41488536385529525⟩), (false, ⟨false, 41177471925840574⟩), (false, ⟨false, 41099705810918336⟩), (true, ⟨false, 67112423975831311⟩), (true, ⟨false, 57158361265784896⟩), (true, ⟨false, 56536232346406995⟩), (true, ⟨false, 56225167886718044⟩), (true, ⟨false, 56069635656873569⟩), (true, ⟨false, 55991869541951331⟩), (true, ⟨false, 55952986484490212⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 43954911484843198⟩), (false, ⟨false, 38460547549237798⟩), (false, ⟨false, 35713365581435098⟩), (false, ⟨false, 35691903222311639⟩), (true, ⟨false, 81549097087708572⟩), (true, ⟨false, 80175506103807222⟩), (true, ⟨false, 80089656667313387⟩), (true, ⟨false, 80068194308189928⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 8840070], [0, 0, 0, 8614098], [0, 0, 0, 8388125], [0, 0, 0, 8162152], [0, 0, 0, 7936179]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44065885460229638⟩), (false, ⟨false, 38557649777700933⟩), (false, ⟨false, 37180590857068756⟩), (false, ⟨false, 36492061396752668⟩), (false, ⟨false, 36147796666594624⟩), (false, ⟨false, 35975664301515602⟩), (true, ⟨false, 81438123112322131⟩), (true, ⟨false, 80749593652006042⟩), (true, ⟨false, 80405328921847998⟩), (true, ⟨false, 80233196556768976⟩), (true, ⟨false, 80211680011134098⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 8824993], [0, 0, 0, 8599683], [0, 0, 0, 8374374], [0, 0, 0, 8149065], [0, 0, 0, 7923756]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11395280], [0, 0, 0, 11097490], [0, 0, 0, 10799701], [0, 0, 0, 10501912], [0, 0, 0, 10204123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11342054], [0, 0, 0, 11044265], [0, 0, 0, 10746475], [0, 0, 0, 10448686], [0, 0, 0, 10150897]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11377565], [0, 0, 0, 11080650], [0, 0, 0, 10783735], [0, 0, 0, 10486821], [0, 0, 0, 10189906]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11324262], [0, 0, 0, 11027348], [0, 0, 0, 10730433], [0, 0, 0, 10433518], [0, 0, 0, 10136603]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7703217], [0, 0, 0, 7477580], [0, 0, 0, 7251942], [0, 0, 0, 7026304], [0, 0, 0, 6800667]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_170 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_170 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_171 : SlimCountTreeJ := .split 0 t_bn_p42_169 t_bn_p42_170

private theorem ok_bn_p42_171 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_171 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_169 ok_bn_p42_170

private def t_bn_p42_172 : SlimCountTreeJ := .split 3 t_bn_p42_168 t_bn_p42_171

private theorem ok_bn_p42_172 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_172 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_168 ok_bn_p42_171

private def t_bn_p42_173 : SlimCountTreeJ := .split 1 t_bn_p42_153 t_bn_p42_172

private theorem ok_bn_p42_173 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨905172, 8000000⟩, lamU := ⟨1131465, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1131465, 8000000⟩, lamU := ⟨1357758, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_153 ok_bn_p42_172

private def t_bn_p42_174 : SlimCountTreeJ := .split 2 t_bn_p42_148 t_bn_p42_173

private theorem ok_bn_p42_174 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_174 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_148 ok_bn_p42_173

private def t_bn_p42_175 : SlimCountTreeJ := .split 0 t_bn_p42_145 t_bn_p42_174

private theorem ok_bn_p42_175 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_175 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_145 ok_bn_p42_174

private def t_bn_p42_176 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79824255584876539⟩), (false, ⟨false, 73172234286136827⟩), (false, ⟨false, 71509228961451899⟩), (false, ⟨false, 70677726299109435⟩), (false, ⟨false, 70469850633523819⟩), (false, ⟨false, 70365912800731011⟩), (false, ⟨false, 70313943884334607⟩), (true, ⟨false, 100321582673818874⟩), (true, ⟨false, 96995572024449018⟩), (true, ⟨false, 96943603108052614⟩)], [(true, ⟨false, 96924939466446385⟩)], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_176 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_176 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_177 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87263480785094570⟩), (false, ⟨false, 79991524053003355⟩), (false, ⟨false, 78173534869980551⟩), (false, ⟨false, 78145128788995819⟩), (true, ⟨false, 107276247636929680⟩), (true, ⟨false, 105458258453906876⟩), (true, ⟨false, 105003761158151175⟩), (true, ⟨false, 104890136834212249⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6768851], [0, 0, 0, 6317576], [0, 0, 0, 5866301], [0, 0, 0, 5415025], [0, 0, 0, 4963750]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p42_177 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_178 : SlimCountTreeJ := .split 0 t_bn_p42_176 t_bn_p42_177

private theorem ok_bn_p42_178 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_178 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_176 ok_bn_p42_177

private def t_bn_p42_179 : SlimCountTreeJ := .split 3 t_bn_p42_175 t_bn_p42_178

private theorem ok_bn_p42_179 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_175 ok_bn_p42_178

private def t_bn_p42_180 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62991173306200354⟩), (false, ⟨false, 54057878512198368⟩), (false, ⟨false, 49591231115197375⟩), (false, ⟨false, 47357907416696879⟩), (false, ⟨false, 46241245567446631⟩), (false, ⟨false, 45962080105134069⟩), (false, ⟨false, 45892288739555928⟩), (false, ⟨false, 45874840898161393⟩), (true, ⟨false, 51103379941573982⟩), (true, ⟨false, 33236790353570011⟩), (true, ⟨false, 32120128504319762⟩), (true, ⟨false, 31561797579694638⟩), (true, ⟨false, 31422214848538357⟩), (true, ⟨false, 31387319165749286⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60611579387633102⟩), (false, ⟨false, 45014243152358558⟩), (false, ⟨false, 41114909093539922⟩), (false, ⟨false, 39165242064130604⟩), (false, ⟨false, 38677825306778274⟩), (false, ⟨false, 38434116928102109⟩), (false, ⟨false, 38312262738764027⟩), (false, ⟨false, 38251335644094986⟩), (false, ⟨false, 38236103870427725⟩), (true, ⟨false, 47778246197752517⟩), (true, ⟨false, 32180909962477973⟩), (true, ⟨false, 24382241844840701⟩), (true, ⟨false, 24138533466164536⟩), (true, ⟨false, 24016679276826453⟩), (true, ⟨false, 23955752182157412⟩), (true, ⟨false, 23940520408490151⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63200201587662525⟩), (false, ⟨false, 54273088025418664⟩), (false, ⟨false, 49809531244296733⟩), (false, ⟨false, 47577752853735768⟩), (false, ⟨false, 46461863658455285⟩), (false, ⟨false, 46182891359635164⟩), (false, ⟨false, 46043405210225104⟩), (true, ⟨false, 50894351660111810⟩), (true, ⟨false, 33040124535624088⟩), (true, ⟨false, 31924235340343605⟩), (true, ⟨false, 31366290742703363⟩), (true, ⟨false, 31226804593293302⟩), (true, ⟨false, 31209368824617044⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60836713827702089⟩), (false, ⟨false, 45252746777735670⟩), (false, ⟨false, 41356755015244065⟩), (false, ⟨false, 39408759133998263⟩), (false, ⟨false, 38434761193375362⟩), (true, ⟨false, 47553111757683531⟩), (true, ⟨false, 31969144707717112⟩), (true, ⟨false, 24177161182733903⟩), (true, ⟨false, 23933661697578177⟩), (true, ⟨false, 23811911955000314⟩), (true, ⟨false, 23751037083711383⟩), (true, ⟨false, 23720599648066917⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62293683603516994⟩), (false, ⟨false, 53499039134354300⟩), (false, ⟨false, 49101716899772953⟩), (false, ⟨false, 46903055782482279⟩), (false, ⟨false, 46765639462651611⟩), (false, ⟨false, 46731285382693944⟩), (false, ⟨false, 46714108342715110⟩), (true, ⟨false, 50303357253036034⟩), (true, ⟨false, 32714068314710646⟩), (true, ⟨false, 32164403035387977⟩), (true, ⟨false, 32095694875472643⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74889624927986684⟩), (false, ⟨false, 60991888430481575⟩), (false, ⟨false, 54043020181729020⟩), (false, ⟨false, 50568586057352743⟩), (false, ⟨false, 48831368995164604⟩), (false, ⟨false, 48614216862391086⟩), (false, ⟨false, 48505640796004327⟩), (false, ⟨false, 48451352762810948⟩), (false, ⟨false, 48437780754512603⟩), (true, ⟨false, 27795472995010218⟩), (true, ⟨false, 13897736497505109⟩), (true, ⟨false, 6948868248752554⟩), (true, ⟨false, 3474434124376277⟩), (true, ⟨false, 1737217062188138⟩), (true, ⟨false, 868608531094069⟩), (true, ⟨false, 841464514497379⟩)], [(false, ⟨false, 47765966343744534⟩), (false, ⟨false, 47430059138360500⟩), (false, ⟨false, 47262105535668483⟩), (false, ⟨false, 47178128734322474⟩), (false, ⟨false, 47136140333649470⟩), (false, ⟨false, 47115146133312968⟩), (false, ⟨false, 47104649033144717⟩), (false, ⟨false, 47099400483060591⟩), (false, ⟨false, 47096776208018528⟩), (false, ⟨false, 47095464070497497⟩), (false, ⟨false, 47094808001736981⟩), (false, ⟨false, 47094479967356723⟩), (true, ⟨false, 420732257248689⟩), (true, ⟨false, 210366128624344⟩), (true, ⟨false, 105183064312172⟩), (true, ⟨false, 52591532156086⟩), (true, ⟨false, 26295766078043⟩), (true, ⟨false, 13147883039021⟩), (true, ⟨false, 6573941519510⟩), (true, ⟨false, 3286970759755⟩), (true, ⟨false, 1643485379877⟩), (true, ⟨false, 821742689938⟩), (true, ⟨false, 410871344969⟩), (true, ⟨false, 205435672484⟩), (false, ⟨false, 47094315950166594⟩), (false, ⟨false, 47094233941571530⟩), (false, ⟨false, 47094192937273998⟩), (false, ⟨false, 47094172435125232⟩), (false, ⟨false, 47094162184050849⟩), (false, ⟨false, 47094157058513657⟩), (false, ⟨false, 47094154495745061⟩), (false, ⟨false, 47094153214360763⟩), (false, ⟨false, 47094152573668614⟩), (false, ⟨false, 47094152253322540⟩), (false, ⟨false, 47094152093149503⟩), (false, ⟨false, 47094152013062984⟩), (true, ⟨false, 102717836242⟩), (true, ⟨false, 51358918121⟩), (true, ⟨false, 25679459060⟩), (true, ⟨false, 12839729530⟩), (true, ⟨false, 6419864765⟩), (true, ⟨false, 3209932382⟩), (true, ⟨false, 1604966191⟩), (true, ⟨false, 802483095⟩), (true, ⟨false, 401241547⟩), (true, ⟨false, 200620773⟩), (true, ⟨false, 100310386⟩), (true, ⟨false, 50155193⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58288057719770939⟩), (false, ⟨false, 44842079504210958⟩), (false, ⟨false, 38119090396430968⟩), (false, ⟨false, 34757595842540973⟩), (false, ⟨false, 33076848565595975⟩), (false, ⟨false, 32236474927123476⟩), (false, ⟨false, 32026381517505351⟩), (true, ⟨false, 44397040203225963⟩), (true, ⟨false, 30951061987665982⟩), (true, ⟨false, 24228072879885992⟩), (true, ⟨false, 20866578325995997⟩), (true, ⟨false, 19185831049050999⟩), (true, ⟨false, 18345457410578500⟩), (true, ⟨false, 18135364000960375⟩), (true, ⟨false, 18030317296151313⟩), (true, ⟨false, 18004055619949047⟩)], [(false, ⟨false, 31711241403078164⟩), (false, ⟨false, 31553671345864571⟩), (false, ⟨false, 31474886317257774⟩), (false, ⟨false, 31435493802954376⟩), (false, ⟨false, 31415797545802677⟩), (false, ⟨false, 31405949417226827⟩), (false, ⟨false, 31401025352938902⟩), (false, ⟨false, 31398563320794940⟩), (false, ⟨false, 31397332304722959⟩), (false, ⟨false, 31396716796686968⟩), (false, ⟨false, 31396409042668973⟩), (false, ⟨false, 31396255165659975⟩), (true, ⟨false, 17754569696027524⟩), (true, ⟨false, 17629826734066763⟩), (true, ⟨false, 17567455253086382⟩), (true, ⟨false, 17536269512596192⟩), (true, ⟨false, 17520676642351097⟩), (true, ⟨false, 17512880207228549⟩), (true, ⟨false, 17508981989667275⟩), (true, ⟨false, 17507032880886638⟩), (true, ⟨false, 17506058326496320⟩), (true, ⟨false, 17505571049301161⟩), (true, ⟨false, 17505327410703581⟩), (true, ⟨false, 17505205591404791⟩), (false, ⟨false, 31396178227155476⟩), (false, ⟨false, 31396139757903227⟩), (false, ⟨false, 31396120523277102⟩), (false, ⟨false, 31396110905964040⟩), (false, ⟨false, 31396106097307509⟩), (false, ⟨false, 31396103692979243⟩), (false, ⟨false, 31396102490815110⟩), (false, ⟨false, 31396101889733044⟩), (false, ⟨false, 31396101589192011⟩), (false, ⟨false, 31396101438921494⟩), (false, ⟨false, 31396101363786236⟩), (false, ⟨false, 31396101326218607⟩), (true, ⟨false, 17505144681755396⟩), (true, ⟨false, 17505114226930699⟩), (true, ⟨false, 17505098999518350⟩), (true, ⟨false, 17505091385812176⟩), (true, ⟨false, 17505087578959089⟩), (true, ⟨false, 17505085675532545⟩), (true, ⟨false, 17505084723819273⟩), (true, ⟨false, 17505084247962637⟩), (true, ⟨false, 17505084010034319⟩), (true, ⟨false, 17505083891070160⟩), (true, ⟨false, 17505083831588081⟩), (true, ⟨false, 17505083801847041⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_180 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_180 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_181 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63409387416131217⟩), (false, ⟨false, 54489509083181474⟩), (false, ⟨false, 50029569916706603⟩), (false, ⟨false, 47799600333469167⟩), (false, ⟨false, 46684615541850449⟩), (false, ⟨false, 46405869343945769⟩), (false, ⟨false, 46266496244993429⟩), (false, ⟨false, 46196809695517259⟩), (false, ⟨false, 46161966420779174⟩), (false, ⟨false, 46144544783410132⟩), (true, ⟨false, 50685165831643118⟩), (true, ⟨false, 32845409165743633⟩), (true, ⟨false, 31730424374124915⟩), (true, ⟨false, 31172931978315556⟩), (true, ⟨false, 31033558879363216⟩), (true, ⟨false, 30998715604625131⟩), (true, ⟨false, 30981293967256088⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61062020079339464⟩), (false, ⟨false, 45493686888671239⟩), (false, ⟨false, 41601603591004183⟩), (false, ⟨false, 39655561942170655⟩), (false, ⟨false, 38682541117753891⟩), (false, ⟨false, 38560913514701795⟩), (true, ⟨false, 47327805506046155⟩), (true, ⟨false, 31759472315377930⟩), (true, ⟨false, 23975305720043818⟩), (true, ⟨false, 23488795307835436⟩), (true, ⟨false, 23473591857453924⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63618842114378062⟩), (false, ⟨false, 54707250753329047⟩), (false, ⟨false, 50251455072804540⟩), (false, ⟨false, 48023557232542286⟩), (false, ⟨false, 46909608312411159⟩), (false, ⟨false, 46352633852345596⟩), (false, ⟨false, 46213390237329205⟩), (true, ⟨false, 50475711133396273⟩), (true, ⟨false, 32652528411298244⟩), (true, ⟨false, 31538579491167117⟩), (true, ⟨false, 30981605031101553⟩), (true, ⟨false, 30703117801068771⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61287617425217349⟩), (false, ⟨false, 45737177983910778⟩), (false, ⟨false, 41849568123584135⟩), (false, ⟨false, 39905763193420813⟩), (false, ⟨false, 38933860728339152⟩), (false, ⟨false, 38690885112068737⟩), (false, ⟨false, 38660513160034935⟩), (false, ⟨false, 38645327184018034⟩), (true, ⟨false, 47102208160168270⟩), (true, ⟨false, 31551768718861699⟩), (true, ⟨false, 23776548998208413⟩), (true, ⟨false, 23290597765667582⟩), (true, ⟨false, 23169109957532374⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 63386144888484079⟩), (false, ⟨false, 54445459519748370⟩), (false, ⟨false, 49975116835380516⟩), (false, ⟨false, 47739945493196589⟩), (false, ⟨false, 47460549075423598⟩), (false, ⟨false, 47320850866537102⟩), (false, ⟨false, 47251001762093854⟩), (true, ⟨false, 50708408359290256⟩), (true, ⟨false, 32827037621818839⟩), (true, ⟨false, 32268244786272857⟩), (true, ⟨false, 32128546577386361⟩), (true, ⟨false, 32058697472943113⟩), (true, ⟨false, 32041235196832301⟩)], [], (.coupledZero 14)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63594388592371357⟩), (false, ⟨false, 54661961877187181⟩), (false, ⟨false, 50195748519595093⟩), (false, ⟨false, 47962641840799049⟩), (false, ⟨false, 47404365171100038⟩), (false, ⟨false, 47334580587387661⟩), (true, ⟨false, 50500164655402978⟩), (true, ⟨false, 32635311225034626⟩), (true, ⟨false, 32077034555335615⟩), (true, ⟨false, 31797896220486109⟩), (true, ⟨false, 31763003928629920⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58764007299748195⟩), (false, ⟨false, 45351868125829645⟩), (false, ⟨false, 38645798538870370⟩), (false, ⟨false, 35292763745390733⟩), (false, ⟨false, 33616246348650914⟩), (false, ⟨false, 32777987650281005⟩), (false, ⟨false, 32568422975688527⟩), (false, ⟨false, 32463640638392288⟩), (false, ⟨false, 32411249469744169⟩), (false, ⟨false, 32385053885420109⟩), (false, ⟨false, 32371956093258079⟩), (true, ⟨false, 43921090623248708⟩), (true, ⟨false, 30508951449330158⟩), (true, ⟨false, 23802881862370883⟩), (true, ⟨false, 20449847068891246⟩), (true, ⟨false, 18773329672151427⟩), (true, ⟨false, 17935070973781518⟩), (true, ⟨false, 17515941624596563⟩), (true, ⟨false, 17463550455948443⟩), (true, ⟨false, 17450452663786413⟩)], [(false, ⟨false, 32155842522584587⟩), (false, ⟨false, 32047785737247841⟩), (false, ⟨false, 31993757344579468⟩), (false, ⟨false, 31966743148245282⟩), (false, ⟨false, 31953236050078189⟩), (false, ⟨false, 31946482500994642⟩), (false, ⟨false, 31943105726452869⟩), (false, ⟨false, 31941417339181982⟩), (false, ⟨false, 31940573145546539⟩), (false, ⟨false, 31940151048728817⟩), (false, ⟨false, 31939940000319956⟩), (false, ⟨false, 31939834476115526⟩), (true, ⟨false, 17273632469599011⟩), (true, ⟨false, 17185222372505310⟩), (true, ⟨false, 17141017323958459⟩), (true, ⟨false, 17118914799685034⟩), (true, ⟨false, 17107863537548321⟩), (true, ⟨false, 17102337906479965⟩), (true, ⟨false, 17099575090945787⟩), (true, ⟨false, 17098193683178698⟩), (true, ⟨false, 17097502979295153⟩), (true, ⟨false, 17097157627353381⟩), (true, ⟨false, 17096984951382495⟩), (true, ⟨false, 17096898613397052⟩), (false, ⟨false, 31939781714013311⟩), (false, ⟨false, 31939755332962203⟩), (false, ⟨false, 31939742142436649⟩), (false, ⟨false, 31939735547173872⟩), (false, ⟨false, 31939732249542484⟩), (false, ⟨false, 31939730600726790⟩), (false, ⟨false, 31939729776318943⟩), (false, ⟨false, 31939729364115019⟩), (false, ⟨false, 31939729158013057⟩), (false, ⟨false, 31939729054962076⟩), (false, ⟨false, 31939729003436586⟩), (false, ⟨false, 31939728977673841⟩), (true, ⟨false, 17096855444404330⟩), (true, ⟨false, 17096833859907969⟩), (true, ⟨false, 17096823067659789⟩), (true, ⟨false, 17096817671535699⟩), (true, ⟨false, 17096814973473654⟩), (true, ⟨false, 17096813624442631⟩), (true, ⟨false, 17096812949927120⟩), (true, ⟨false, 17096812612669364⟩), (true, ⟨false, 17096812444040486⟩), (true, ⟨false, 17096812359726047⟩), (true, ⟨false, 17096812317568828⟩), (true, ⟨false, 17096812296490218⟩)], .emptySharpBox⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_181 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_181 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_182 : SlimCountTreeJ := .split 0 t_bn_p42_180 t_bn_p42_181

private theorem ok_bn_p42_182 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_182 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_180 ok_bn_p42_181

private def t_bn_p42_183 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58002840417956285⟩), (false, ⟨false, 42558973072411252⟩), (false, ⟨false, 40628489654218122⟩), (false, ⟨false, 39663247945121557⟩), (false, ⟨false, 39602920338303021⟩), (false, ⟨false, 39572756534893753⟩), (true, ⟨false, 46012514067475325⟩), (true, ⟨false, 30568646721930292⟩), (true, ⟨false, 26707679885544033⟩), (true, ⟨false, 25742438176447468⟩), (true, ⟨false, 25712274373038200⟩), (true, ⟨false, 25697192471333566⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_183 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_184 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [3], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 60907181875077986⟩), (false, ⟨false, 44265292644309616⟩), (false, ⟨false, 43225174567386592⟩), (false, ⟨false, 43192670877482747⟩), (false, ⟨false, 43176419032530825⟩), (true, ⟨false, 48229445345884163⟩), (true, ⟨false, 31587556115115793⟩), (true, ⟨false, 29507319961269746⟩), (true, ⟨false, 28467201884346723⟩), (true, ⟨false, 28402194504539034⟩), (true, ⟨false, 28369690814635189⟩), (true, ⟨false, 28353438969683267⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60928124371617347⟩), (false, ⟨false, 45557431457110777⟩), (false, ⟨false, 41714758228484134⟩), (false, ⟨false, 39793421614170813⟩), (false, ⟨false, 38832753307014152⟩), (false, ⟨false, 38352419153435822⟩), (false, ⟨false, 38112252076646657⟩), (false, ⟨false, 38052210307449365⟩), (false, ⟨false, 38022189422850719⟩), (false, ⟨false, 38007178980551396⟩), (true, ⟨false, 46742715106568268⟩), (true, ⟨false, 31372022192061698⟩), (true, ⟨false, 23686675734808413⟩), (true, ⟨false, 22726007427651752⟩), (true, ⟨false, 22605923889257169⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1065347], [0, 0, 0, 1658995], [0, 0, 0, 2252642], [0, 0, 0, 2846290], [0, 0, 0, 3439937]⟩) (.active ⟨[0, 0, 0, 2038774], [0, 0, 0, 1445127], [0, 0, 0, 851479], [0, 0, 0, 257832], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_184 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_184 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_185 : SlimCountTreeJ := .split 0 t_bn_p42_183 t_bn_p42_184

private theorem ok_bn_p42_185 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_185 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_183 ok_bn_p42_184

private def t_bn_p42_186 : SlimCountTreeJ := .split 3 t_bn_p42_182 t_bn_p42_185

private theorem ok_bn_p42_186 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_186 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_182 ok_bn_p42_185

private def t_bn_p42_187 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 43982478702556154⟩), (false, ⟨false, 29345466080549079⟩), (false, ⟨false, 25686212925047310⟩), (false, ⟨false, 23856586347296426⟩), (false, ⟨false, 23399179702858705⟩), (false, ⟨false, 23170476380639844⟩), (false, ⟨false, 23056124719530414⟩), (false, ⟨false, 22998948888975699⟩), (false, ⟨false, 22984654931337020⟩), (true, ⟨false, 62441172698421015⟩), (true, ⟨false, 47804160076413940⟩), (true, ⟨false, 44144906920912171⟩), (true, ⟨false, 42315280343161287⟩), (true, ⟨false, 41400467054285845⟩), (true, ⟨false, 41171763732066984⟩), (true, ⟨false, 41057412070957554⟩), (true, ⟨false, 41000236240402839⟩), (true, ⟨false, 40971648325125481⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13334602], [0, 0, 0, 13032580], [0, 0, 0, 12730557], [0, 0, 0, 12428535], [0, 0, 0, 12126513]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p42_187 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_187 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_188 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_188 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_189 : SlimCountTreeJ := .split 0 t_bn_p42_187 t_bn_p42_188

private theorem ok_bn_p42_189 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_189 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_187 ok_bn_p42_188

private def t_bn_p42_190 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30149425284146596⟩), (false, ⟨false, 15074712642073298⟩), (false, ⟨false, 7537356321036649⟩), (false, ⟨false, 3768678160518324⟩), (false, ⟨false, 1884339080259162⟩), (false, ⟨false, 1413254310194371⟩), (false, ⟨false, 1295483117678173⟩), (false, ⟨false, 1266040319549123⟩), (false, ⟨false, 1251318920484598⟩), (true, ⟨false, 83945127963627740⟩), (true, ⟨false, 68870415321554442⟩), (true, ⟨false, 61333059000517793⟩), (true, ⟨false, 57564380839999468⟩), (true, ⟨false, 55680041759740306⟩), (true, ⟨false, 55444499374707910⟩), (true, ⟨false, 55429777975643385⟩)], [(false, ⟨false, 938489190363448⟩), (false, ⟨false, 860281757833160⟩), (false, ⟨false, 840729899700588⟩), (false, ⟨false, 830953970634302⟩), (false, ⟨false, 830342975067659⟩), (false, ⟨false, 830037477284337⟩), (true, ⟨false, 55021259151602824⟩), (true, ⟨false, 54816999739582544⟩), (true, ⟨false, 54714870033572404⟩), (true, ⟨false, 54663805180567334⟩), (true, ⟨false, 54638272754064799⟩), (true, ⟨false, 54625506540813531⟩), (true, ⟨false, 54619123434187897⟩), (true, ⟨false, 54615931880875080⟩), (true, ⟨false, 54614336104218672⟩), (true, ⟨false, 54613538215890468⟩), (true, ⟨false, 54613139271726366⟩), (false, ⟨false, 726282792623794⟩), (false, ⟨false, 674405450293523⟩), (false, ⟨false, 648466779128387⟩), (false, ⟨false, 635497443545819⟩), (false, ⟨false, 632255109650177⟩), (false, ⟨false, 632052463781699⟩), (true, ⟨false, 54510959697695713⟩), (true, ⟨false, 54459869910680386⟩), (true, ⟨false, 54434325017172723⟩), (true, ⟨false, 54421552570418891⟩), (true, ⟨false, 54415166347041975⟩), (true, ⟨false, 54411973235353517⟩), (true, ⟨false, 54410376679509288⟩), (true, ⟨false, 54409578401587174⟩), (true, ⟨false, 54409179262626117⟩), (true, ⟨false, 54408979693145588⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 28336465109683434⟩), (false, ⟨false, 14168232554841717⟩), (false, ⟨false, 10626174416131287⟩), (false, ⟨false, 9740659881453679⟩), (false, ⟨false, 9712987552245003⟩), (true, ⟨false, 78087186291293736⟩), (true, ⟨false, 63918953736452019⟩), (true, ⟨false, 62147924667096804⟩), (true, ⟨false, 61926546033427402⟩), (true, ⟨false, 61912709868823064⟩)], [(true, ⟨false, 61532647722347665⟩), (true, ⟨false, 61342616649109965⟩), (true, ⟨false, 61247601112491115⟩), (true, ⟨false, 61200093344181690⟩), (true, ⟨false, 61176339460026978⟩), (true, ⟨false, 61164462517949622⟩), (true, ⟨false, 61158524046910944⟩), (true, ⟨false, 61155554811391605⟩)], (.ownSingle 10)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p42_190 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_54 spec_bn_p42 6
      { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_191 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37704898924518501⟩), (false, ⟨false, 22288917879595134⟩), (false, ⟨false, 14580927357133450⟩), (false, ⟨false, 10726932095902608⟩), (false, ⟨false, 8799934465287187⟩), (false, ⟨false, 7836435649979477⟩), (false, ⟨false, 7354686242325622⟩), (false, ⟨false, 7113811538498694⟩), (false, ⟨false, 7053592862541962⟩), (false, ⟨false, 7023483524563596⟩), (true, ⟨false, 76389654323255834⟩), (true, ⟨false, 60973673278332467⟩), (true, ⟨false, 53265682755870783⟩), (true, ⟨false, 49411687494639941⟩), (true, ⟨false, 47484689864024520⟩), (true, ⟨false, 46521191048716810⟩), (true, ⟨false, 46039441641062955⟩), (true, ⟨false, 45798566937236027⟩), (true, ⟨false, 45678129585322563⟩)], [(false, ⟨false, 6948210179617681⟩), (false, ⟨false, 6910573507144724⟩), (false, ⟨false, 6891755170908245⟩), (false, ⟨false, 6882346002790006⟩), (false, ⟨false, 6877641418730886⟩), (false, ⟨false, 6875289126701326⟩), (false, ⟨false, 6874112980686546⟩), (false, ⟨false, 6873524907679156⟩), (false, ⟨false, 6873230871175461⟩), (false, ⟨false, 6873083852923614⟩), (false, ⟨false, 6873010343797690⟩), (false, ⟨false, 6872973589234728⟩), (true, ⟨false, 45617910909365831⟩), (true, ⟨false, 45587801571387465⟩), (true, ⟨false, 45572746902398282⟩), (true, ⟨false, 45565219567903691⟩), (true, ⟨false, 45561455900656395⟩), (true, ⟨false, 45559574067032747⟩), (true, ⟨false, 45558633150220923⟩), (true, ⟨false, 45558162691815011⟩), (true, ⟨false, 45557927462612055⟩), (true, ⟨false, 45557809848010577⟩), (true, ⟨false, 45557751040709838⟩), (true, ⟨false, 45557721637059469⟩), (false, ⟨false, 6872955211953247⟩), (false, ⟨false, 6872946023312507⟩), (false, ⟨false, 6872941428992137⟩), (false, ⟨false, 6872939131831952⟩), (false, ⟨false, 6872937983251859⟩), (false, ⟨false, 6872937408961813⟩), (false, ⟨false, 6872937121816790⟩), (false, ⟨false, 6872936978244278⟩), (false, ⟨false, 6872936906458022⟩), (false, ⟨false, 6872936870564894⟩), (false, ⟨false, 6872936852618330⟩), (false, ⟨false, 6872936843645048⟩), (true, ⟨false, 45557706935234284⟩), (true, ⟨false, 45557699584321692⟩), (true, ⟨false, 45557695908865396⟩), (true, ⟨false, 45557694071137248⟩), (true, ⟨false, 45557693152273174⟩), (true, ⟨false, 45557692692841137⟩), (true, ⟨false, 45557692463125118⟩), (true, ⟨false, 45557692348267109⟩), (true, ⟨false, 45557692290838104⟩), (true, ⟨false, 45557692262123602⟩), (true, ⟨false, 45557692247766351⟩), (true, ⟨false, 45557692240587725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30471956154398527⟩), (false, ⟨false, 15235978077199263⟩), (false, ⟨false, 7617989038599631⟩), (false, ⟨false, 3808994519299815⟩), (false, ⟨false, 2856745889474861⟩), (false, ⟨false, 2380621574562384⟩), (false, ⟨false, 2261590495834264⟩), (false, ⟨false, 2202074956470204⟩), (false, ⟨false, 2187196071629189⟩), (true, ⟨false, 83622597093375809⟩), (true, ⟨false, 68386619016176545⟩), (true, ⟨false, 60768629977576913⟩), (true, ⟨false, 56959635458277097⟩), (true, ⟨false, 56007386828452143⟩), (true, ⟨false, 55992507943611128⟩)], [(false, ⟨false, 2118846194390776⟩), (false, ⟨false, 2084671255771570⟩), (false, ⟨false, 2067583786461967⟩), (false, ⟨false, 2065447852798266⟩), (false, ⟨false, 2064379885966416⟩), (false, ⟨false, 2063845902550491⟩), (true, ⟨false, 55637274568031897⟩), (true, ⟨false, 55459657880242281⟩), (true, ⟨false, 55370849536347473⟩), (true, ⟨false, 55326445364400069⟩), (true, ⟨false, 55304243278426367⟩), (true, ⟨false, 55293142235439516⟩), (true, ⟨false, 55287591713946091⟩), (true, ⟨false, 55284816453199378⟩), (true, ⟨false, 55283428822826022⟩), (true, ⟨false, 55282735007639344⟩), (false, ⟨false, 1934855533641085⟩), (false, ⟨false, 1902607941413733⟩), (false, ⟨false, 1898576992385314⟩), (false, ⟨false, 1896561517871104⟩), (false, ⟨false, 1895553780613999⟩), (true, ⟨false, 55149479128347965⟩), (true, ⟨false, 55116165158525120⟩), (true, ⟨false, 55107836666069408⟩), (true, ⟨false, 55103672419841552⟩), (true, ⟨false, 55101590296727624⟩), (true, ⟨false, 55100549235170660⟩), (true, ⟨false, 55100028704392178⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37704898924518501⟩), (false, ⟨false, 22288917879595134⟩), (false, ⟨false, 14580927357133450⟩), (false, ⟨false, 10726932095902608⟩), (false, ⟨false, 8799934465287187⟩), (false, ⟨false, 7836435649979477⟩), (false, ⟨false, 7354686242325622⟩), (false, ⟨false, 7113811538498694⟩), (false, ⟨false, 7053592862541962⟩), (false, ⟨false, 7023483524563596⟩), (true, ⟨false, 76389654323255834⟩), (true, ⟨false, 60973673278332467⟩), (true, ⟨false, 53265682755870783⟩), (true, ⟨false, 49411687494639941⟩), (true, ⟨false, 47484689864024520⟩), (true, ⟨false, 46521191048716810⟩), (true, ⟨false, 46039441641062955⟩), (true, ⟨false, 45798566937236027⟩), (true, ⟨false, 45678129585322563⟩)], [(false, ⟨false, 6948210179617681⟩), (false, ⟨false, 6910573507144724⟩), (false, ⟨false, 6891755170908245⟩), (false, ⟨false, 6882346002790006⟩), (false, ⟨false, 6877641418730886⟩), (false, ⟨false, 6875289126701326⟩), (false, ⟨false, 6874112980686546⟩), (false, ⟨false, 6873524907679156⟩), (false, ⟨false, 6873230871175461⟩), (false, ⟨false, 6873083852923614⟩), (false, ⟨false, 6873010343797690⟩), (false, ⟨false, 6872973589234728⟩), (true, ⟨false, 45617910909365831⟩), (true, ⟨false, 45587801571387465⟩), (true, ⟨false, 45572746902398282⟩), (true, ⟨false, 45565219567903691⟩), (true, ⟨false, 45561455900656395⟩), (true, ⟨false, 45559574067032747⟩), (true, ⟨false, 45558633150220923⟩), (true, ⟨false, 45558162691815011⟩), (true, ⟨false, 45557927462612055⟩), (true, ⟨false, 45557809848010577⟩), (true, ⟨false, 45557751040709838⟩), (true, ⟨false, 45557721637059469⟩), (false, ⟨false, 6872955211953247⟩), (false, ⟨false, 6872946023312507⟩), (false, ⟨false, 6872941428992137⟩), (false, ⟨false, 6872939131831952⟩), (false, ⟨false, 6872937983251859⟩), (false, ⟨false, 6872937408961813⟩), (false, ⟨false, 6872937121816790⟩), (false, ⟨false, 6872936978244278⟩), (false, ⟨false, 6872936906458022⟩), (false, ⟨false, 6872936870564894⟩), (false, ⟨false, 6872936852618330⟩), (false, ⟨false, 6872936843645048⟩), (true, ⟨false, 45557706935234284⟩), (true, ⟨false, 45557699584321692⟩), (true, ⟨false, 45557695908865396⟩), (true, ⟨false, 45557694071137248⟩), (true, ⟨false, 45557693152273174⟩), (true, ⟨false, 45557692692841137⟩), (true, ⟨false, 45557692463125118⟩), (true, ⟨false, 45557692348267109⟩), (true, ⟨false, 45557692290838104⟩), (true, ⟨false, 45557692262123602⟩), (true, ⟨false, 45557692247766351⟩), (true, ⟨false, 45557692240587725⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30471956154398527⟩), (false, ⟨false, 15235978077199263⟩), (false, ⟨false, 7617989038599631⟩), (false, ⟨false, 3808994519299815⟩), (false, ⟨false, 2856745889474861⟩), (false, ⟨false, 2380621574562384⟩), (false, ⟨false, 2261590495834264⟩), (false, ⟨false, 2202074956470204⟩), (false, ⟨false, 2187196071629189⟩), (true, ⟨false, 83622597093375809⟩), (true, ⟨false, 68386619016176545⟩), (true, ⟨false, 60768629977576913⟩), (true, ⟨false, 56959635458277097⟩), (true, ⟨false, 56007386828452143⟩), (true, ⟨false, 55992507943611128⟩)], [(false, ⟨false, 2118846194390776⟩), (false, ⟨false, 2084671255771570⟩), (false, ⟨false, 2067583786461967⟩), (false, ⟨false, 2065447852798266⟩), (false, ⟨false, 2064379885966416⟩), (false, ⟨false, 2063845902550491⟩), (true, ⟨false, 55637274568031897⟩), (true, ⟨false, 55459657880242281⟩), (true, ⟨false, 55370849536347473⟩), (true, ⟨false, 55326445364400069⟩), (true, ⟨false, 55304243278426367⟩), (true, ⟨false, 55293142235439516⟩), (true, ⟨false, 55287591713946091⟩), (true, ⟨false, 55284816453199378⟩), (true, ⟨false, 55283428822826022⟩), (true, ⟨false, 55282735007639344⟩), (false, ⟨false, 1934855533641085⟩), (false, ⟨false, 1902607941413733⟩), (false, ⟨false, 1898576992385314⟩), (false, ⟨false, 1896561517871104⟩), (false, ⟨false, 1895553780613999⟩), (true, ⟨false, 55149479128347965⟩), (true, ⟨false, 55116165158525120⟩), (true, ⟨false, 55107836666069408⟩), (true, ⟨false, 55103672419841552⟩), (true, ⟨false, 55101590296727624⟩), (true, ⟨false, 55100549235170660⟩), (true, ⟨false, 55100028704392178⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_191 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_55 spec_bn_p42 6
      { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_191 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_192 : SlimCountTreeJ := .split 0 t_bn_p42_190 t_bn_p42_191

private theorem ok_bn_p42_192 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_192 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨168, 400⟩, pU := ⟨169, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨169, 400⟩, pU := ⟨170, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_54_eq pc_bn_p42_55_eq ok_bn_p42_190 ok_bn_p42_191

private def t_bn_p42_193 : SlimCountTreeJ := .split 2 t_bn_p42_189 t_bn_p42_192

private theorem ok_bn_p42_193 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_189 ok_bn_p42_192

private def t_bn_p42_194 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 45508913605058296⟩), (false, ⟨false, 29568955335077251⟩), (false, ⟨false, 28572707943203435⟩), (false, ⟨false, 28074584247266527⟩), (false, ⟨false, 27825522399298073⟩), (false, ⟨false, 27700991475313846⟩), (false, ⟨false, 27685425109815817⟩), (true, ⟨false, 62620318071094174⟩), (true, ⟨false, 46680359801113129⟩), (true, ⟨false, 44687865017365498⟩), (true, ⟨false, 44563334093381271⟩), (true, ⟨false, 44501068631389157⟩), (true, ⟨false, 44469935900393100⟩), (true, ⟨false, 44454369534895072⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41968769863490175⟩), (false, ⟨false, 28338611661016090⟩), (false, ⟨false, 21523532559779047⟩), (false, ⟨false, 19819762784469786⟩), (false, ⟨false, 19713277173512957⟩), (false, ⟨false, 19660034368034542⟩), (false, ⟨false, 19633412965295335⟩), (false, ⟨false, 19620102263925731⟩), (true, ⟨false, 60427463859355036⟩), (true, ⟨false, 46797305656880951⟩), (true, ⟨false, 39982226555643908⟩), (true, ⟨false, 38278456780334647⟩), (true, ⟨false, 37852514336507332⟩), (true, ⟨false, 37639543114593674⟩)], [(false, ⟨false, 19466613238757489⟩), (false, ⟨false, 19428240982465428⟩), (false, ⟨false, 19409054854319398⟩), (false, ⟨false, 19404258322282890⟩), (false, ⟨false, 19401860056264636⟩), (false, ⟨false, 19400660923255509⟩), (false, ⟨false, 19399515364792444⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 47979458874962289⟩), (false, ⟨false, 39421062573557601⟩), (false, ⟨false, 35141864422855257⟩), (false, ⟨false, 33002265347504085⟩), (false, ⟨false, 31932465809828499⟩), (false, ⟨false, 31665015925409602⟩), (false, ⟨false, 31631584689857240⟩), (true, ⟨false, 64605380027891483⟩), (true, ⟨false, 56046983726486795⟩), (true, ⟨false, 51767785575784451⟩), (true, ⟨false, 49628186500433279⟩), (true, ⟨false, 48558386962757693⟩), (true, ⟨false, 48290937078338796⟩), (true, ⟨false, 48157212136129348⟩), (true, ⟨false, 48090349665024624⟩), (true, ⟨false, 48056918429472262⟩), (true, ⟨false, 48040202811696081⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9120903], [0, 0, 0, 8664759], [0, 0, 0, 8208614], [0, 0, 0, 7752469], [0, 0, 0, 7296325]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 7, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44456462654220715⟩), (false, ⟨false, 29645426259052668⟩), (false, ⟨false, 25942667160260656⟩), (false, ⟨false, 24091287610864650⟩), (false, ⟨false, 23975576389027399⟩), (false, ⟨false, 23946648583568086⟩), (false, ⟨false, 23932184680838430⟩), (true, ⟨false, 62392428105837487⟩), (true, ⟨false, 47581391710669440⟩), (true, ⟨false, 43878632611877428⟩), (true, ⟨false, 42027253062481422⟩), (true, ⟨false, 41564408175132420⟩), (true, ⟨false, 41448696953295169⟩), (true, ⟨false, 41434233050565512⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 31009314689727172⟩), (false, ⟨false, 15504657344863586⟩), (false, ⟨false, 14535616260809611⟩), (false, ⟨false, 14505333726932924⟩), (true, ⟨false, 77119916986425297⟩), (true, ⟨false, 69367588313993504⟩), (true, ⟨false, 65491423977777607⟩), (true, ⟨false, 64522382893723633⟩), (true, ⟨false, 64037862351696646⟩), (true, ⟨false, 63916732216189899⟩), (true, ⟨false, 63856167148436525⟩), (true, ⟨false, 63841025881498181⟩)], [(true, ⟨false, 63702506947241930⟩), (true, ⟨false, 63667877213677867⟩), (true, ⟨false, 63650562346895836⟩), (true, ⟨false, 63641904913504820⟩), (true, ⟨false, 63637576196809312⟩), (true, ⟨false, 63629018104084648⟩), (true, ⟨false, 63624739057722316⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9041861], [0, 0, 0, 8583491], [0, 0, 0, 8125122], [0, 0, 0, 7666752], [0, 0, 0, 7208382]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 26322756270617455⟩), (false, ⟨false, 13161378135308727⟩), (false, ⟨false, 9871033601481545⟩), (false, ⟨false, 8225861334567954⟩), (false, ⟨false, 7403275201111158⟩), (false, ⟨false, 6991982134382760⟩), (false, ⟨false, 6940570501041710⟩), (false, ⟨false, 6927717592706447⟩), (true, ⟨false, 76073477452227757⟩), (true, ⟨false, 62912099316919029⟩), (true, ⟨false, 59621754783091847⟩), (true, ⟨false, 58799168649635051⟩), (true, ⟨false, 58593522116270852⟩), (true, ⟨false, 58542110482929802⟩), (true, ⟨false, 58516404666259277⟩)], [(true, ⟨false, 57968549448468716⟩), (true, ⟨false, 57694621839573435⟩), (true, ⟨false, 57557658035125795⟩), (true, ⟨false, 57523417084013885⟩), (true, ⟨false, 57506296608457930⟩), (true, ⟨false, 57497736370679952⟩), (true, ⟨false, 57493456251790963⟩), (true, ⟨false, 57491316192346469⟩), (true, ⟨false, 57487536604938882⟩), (true, ⟨false, 57485646811235089⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 33513573334722336⟩), (false, ⟨false, 25135180001041752⟩), (false, ⟨false, 20945983334201460⟩), (false, ⟨false, 18851385000781314⟩), (false, ⟨false, 18589560209103795⟩), (false, ⟨false, 18458647813265036⟩), (false, ⟨false, 18425919714305346⟩), (false, ⟨false, 18409555664825501⟩), (true, ⟨false, 79071265568131436⟩), (true, ⟨false, 70692872234450852⟩), (true, ⟨false, 68598273901030706⟩), (true, ⟨false, 68074624317675669⟩), (true, ⟨false, 68009168119756289⟩)], [(true, ⟨false, 67998205485046158⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 6948087], [0, 0, 0, 6595726], [0, 0, 0, 6243365], [0, 0, 0, 5891004], [0, 0, 0, 5538643]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 28846678893403054⟩), (false, ⟨false, 14423339446701527⟩), (false, ⟨false, 12620422015863836⟩), (false, ⟨false, 11718963300444990⟩), (false, ⟨false, 11268233942735567⟩), (false, ⟨false, 11042869263880856⟩), (false, ⟨false, 10930186924453500⟩), (false, ⟨false, 10873845754739822⟩), (true, ⟨false, 78002211866655148⟩), (true, ⟨false, 63578872419953621⟩), (true, ⟨false, 63128143062244198⟩), (true, ⟨false, 62902778383389486⟩), (true, ⟨false, 62790096043962130⟩), (true, ⟨false, 62761925459105291⟩), (true, ⟨false, 62747840166676871⟩)], [(true, ⟨false, 62323080566882346⟩), (true, ⟨false, 62216890666933715⟩), (true, ⟨false, 62163795716959399⟩), (true, ⟨false, 62137248241972241⟩), (true, ⟨false, 62123974504478662⟩), (true, ⟨false, 62120656070105267⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 9047738], [0, 0, 0, 8591593], [0, 0, 0, 8135448], [0, 0, 0, 7679304], [0, 0, 0, 7223159]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p42_194 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_194 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_195 : SlimCountTreeJ := .split 3 t_bn_p42_193 t_bn_p42_194

private theorem ok_bn_p42_195 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_195 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_193 ok_bn_p42_194

private def t_bn_p42_196 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 41686490511555187⟩), (false, ⟨false, 28692270577940336⟩), (false, ⟨false, 22195160611132910⟩), (false, ⟨false, 18946605627729197⟩), (false, ⟨false, 18895846956113514⟩), (false, ⟨false, 18870467620305672⟩), (true, ⟨false, 60998607411441715⟩), (true, ⟨false, 48004387477826864⟩), (true, ⟨false, 41507277511019438⟩), (true, ⟨false, 38258722527615725⟩), (true, ⟨false, 37852653154690261⟩), (true, ⟨false, 37827273818882419⟩)], [(false, ⟨false, 18077363376310625⟩), (false, ⟨false, 17879087315311863⟩), (false, ⟨false, 17779949284812482⟩), (false, ⟨false, 17730380269562791⟩), (false, ⟨false, 17705595761937946⟩), (false, ⟨false, 17693203508125523⟩), (false, ⟨false, 17687007381219312⟩), (false, ⟨false, 17683909317766206⟩), (false, ⟨false, 17682360286039653⟩), (false, ⟨false, 17681585770176377⟩), (true, ⟨false, 37122997250214817⟩), (true, ⟨false, 36946928108047916⟩), (true, ⟨false, 36858893536964466⟩), (true, ⟨false, 36814876251422741⟩), (true, ⟨false, 36792867608651878⟩), (true, ⟨false, 36781863287266447⟩), (true, ⟨false, 36776361126573731⟩), (true, ⟨false, 36773610046227373⟩), (true, ⟨false, 36772234506054194⟩), (true, ⟨false, 36771546735967605⟩), (false, ⟨false, 17433643879445015⟩), (false, ⟨false, 17371658406762174⟩), (false, ⟨false, 17340665670420754⟩), (false, ⟨false, 17325169302250044⟩), (false, ⟨false, 17317421118164689⟩), (false, ⟨false, 17313547026122011⟩), (false, ⟨false, 17311609980100672⟩), (false, ⟨false, 17310641457090003⟩), (false, ⟨false, 17310157195584668⟩), (true, ⟨false, 36661460536482880⟩), (true, ⟨false, 36633938986611699⟩), (true, ⟨false, 36620178211676108⟩), (true, ⟨false, 36613297824208313⟩), (true, ⟨false, 36609857630474415⟩), (true, ⟨false, 36608137533607466⟩), (true, ⟨false, 36607277485173992⟩), (true, ⟨false, 36606847460957255⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p42_196 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_197 : SlimCountTreeJ := .split 1 t_bn_p42_195 t_bn_p42_196

private theorem ok_bn_p42_197 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_195 ok_bn_p42_196

private def t_bn_p42_198 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_198 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_199 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_199 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_199 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_200 : SlimCountTreeJ := .split 0 t_bn_p42_198 t_bn_p42_199

private theorem ok_bn_p42_200 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_200 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_198 ok_bn_p42_199

private def t_bn_p42_201 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38005032134662473⟩), (false, ⟨false, 22468750327872766⟩), (false, ⟨false, 14700609424477912⟩), (false, ⟨false, 10816538972780485⟩), (false, ⟨false, 8874503746931772⟩), (false, ⟨false, 8388994940469593⟩), (false, ⟨false, 8146240537238504⟩), (false, ⟨false, 8024863335622959⟩), (true, ⟨false, 76089521113111863⟩), (true, ⟨false, 60553239306322156⟩), (true, ⟨false, 52785098402927302⟩), (true, ⟨false, 48901027951229875⟩), (true, ⟨false, 46958992725381162⟩), (true, ⟨false, 46473483918918983⟩), (true, ⟨false, 46230729515687894⟩), (true, ⟨false, 46109352314072349⟩), (true, ⟨false, 46048663713264577⟩), (true, ⟨false, 46018319412860691⟩)], [(false, ⟨false, 7751764631987984⟩), (false, ⟨false, 7615215280170496⟩), (false, ⟨false, 7546940604261752⟩), (false, ⟨false, 7512803266307380⟩), (false, ⟨false, 7495734597330194⟩), (false, ⟨false, 7487200262841601⟩), (false, ⟨false, 7482933095597305⟩), (false, ⟨false, 7480799511975157⟩), (false, ⟨false, 7479732720164083⟩), (false, ⟨false, 7479199324258546⟩), (false, ⟨false, 7478932626305777⟩), (true, ⟨false, 45517638456196570⟩), (true, ⟨false, 45392468217030539⟩), (true, ⟨false, 45329883097447524⟩), (true, ⟨false, 45314236817551770⟩), (true, ⟨false, 45310325247577831⟩), (true, ⟨false, 45308369462590862⟩), (true, ⟨false, 45307391570097377⟩), (true, ⟨false, 45306902623850635⟩), (true, ⟨false, 45306658150727264⟩), (false, ⟨false, 7342316600000097⟩), (false, ⟨false, 7274008586847257⟩), (false, ⟨false, 7239854580270837⟩), (false, ⟨false, 7222777576982627⟩), (false, ⟨false, 7214239075338522⟩), (false, ⟨false, 7209969824516470⟩), (false, ⟨false, 7207835199105444⟩), (false, ⟨false, 7206767886399931⟩), (false, ⟨false, 7206234230047174⟩), (false, ⟨false, 7205967401870796⟩), (false, ⟨false, 7205833987782607⟩), (true, ⟨false, 45234232987928560⟩), (true, ⟨false, 45216126697228884⟩), (true, ⟨false, 45207073551879046⟩), (true, ⟨false, 45202546979204127⟩), (true, ⟨false, 45200283692866667⟩), (true, ⟨false, 45199152049697937⟩), (true, ⟨false, 45198586228113572⟩), (true, ⟨false, 45198303317321390⟩), (true, ⟨false, 45198161861925299⟩), (true, ⟨false, 45198091134227253⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30787384749159906⟩), (false, ⟨false, 15393692374579953⟩), (false, ⟨false, 7696846187289976⟩), (false, ⟨false, 3848423093644988⟩), (false, ⟨false, 3367370206939364⟩), (false, ⟨false, 3126843763586552⟩), (false, ⟨false, 3066712152748349⟩), (true, ⟨false, 83307168498614429⟩), (true, ⟨false, 67913476124034476⟩), (true, ⟨false, 60216629936744499⟩), (true, ⟨false, 58292418389922005⟩), (true, ⟨false, 57330312616510758⟩), (true, ⟨false, 56849259729805134⟩), (true, ⟨false, 56608733286452322⟩), (true, ⟨false, 56548601675614119⟩), (true, ⟨false, 56518535870195017⟩), (true, ⟨false, 56503502967485466⟩)], [(true, ⟨false, 56005538065231598⟩), (true, ⟨false, 55881046839668131⟩), (true, ⟨false, 55818801226886397⟩), (true, ⟨false, 55787678420495530⟩), (true, ⟨false, 55772117017300097⟩), (true, ⟨false, 55764336315702380⟩), (true, ⟨false, 55760445964903522⟩), (true, ⟨false, 55758500789504093⟩), (true, ⟨false, 55757528201804378⟩), (false, ⟨false, 3060722480575012⟩), (false, ⟨false, 3057727644488343⟩), (true, ⟨false, 55732233323270394⟩), (true, ⟨false, 55725909603636898⟩), (true, ⟨false, 55724328673728524⟩), (true, ⟨false, 55723538208774337⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38005032134662473⟩), (false, ⟨false, 22468750327872766⟩), (false, ⟨false, 14700609424477912⟩), (false, ⟨false, 10816538972780485⟩), (false, ⟨false, 8874503746931772⟩), (false, ⟨false, 8388994940469593⟩), (false, ⟨false, 8146240537238504⟩), (false, ⟨false, 8024863335622959⟩), (true, ⟨false, 76089521113111863⟩), (true, ⟨false, 60553239306322156⟩), (true, ⟨false, 52785098402927302⟩), (true, ⟨false, 48901027951229875⟩), (true, ⟨false, 46958992725381162⟩), (true, ⟨false, 46473483918918983⟩), (true, ⟨false, 46230729515687894⟩), (true, ⟨false, 46109352314072349⟩), (true, ⟨false, 46048663713264577⟩), (true, ⟨false, 46018319412860691⟩)], [(false, ⟨false, 7751764631987984⟩), (false, ⟨false, 7615215280170496⟩), (false, ⟨false, 7546940604261752⟩), (false, ⟨false, 7512803266307380⟩), (false, ⟨false, 7495734597330194⟩), (false, ⟨false, 7487200262841601⟩), (false, ⟨false, 7482933095597305⟩), (false, ⟨false, 7480799511975157⟩), (false, ⟨false, 7479732720164083⟩), (false, ⟨false, 7479199324258546⟩), (false, ⟨false, 7478932626305777⟩), (true, ⟨false, 45517638456196570⟩), (true, ⟨false, 45392468217030539⟩), (true, ⟨false, 45329883097447524⟩), (true, ⟨false, 45314236817551770⟩), (true, ⟨false, 45310325247577831⟩), (true, ⟨false, 45308369462590862⟩), (true, ⟨false, 45307391570097377⟩), (true, ⟨false, 45306902623850635⟩), (true, ⟨false, 45306658150727264⟩), (false, ⟨false, 7342316600000097⟩), (false, ⟨false, 7274008586847257⟩), (false, ⟨false, 7239854580270837⟩), (false, ⟨false, 7222777576982627⟩), (false, ⟨false, 7214239075338522⟩), (false, ⟨false, 7209969824516470⟩), (false, ⟨false, 7207835199105444⟩), (false, ⟨false, 7206767886399931⟩), (false, ⟨false, 7206234230047174⟩), (false, ⟨false, 7205967401870796⟩), (false, ⟨false, 7205833987782607⟩), (true, ⟨false, 45234232987928560⟩), (true, ⟨false, 45216126697228884⟩), (true, ⟨false, 45207073551879046⟩), (true, ⟨false, 45202546979204127⟩), (true, ⟨false, 45200283692866667⟩), (true, ⟨false, 45199152049697937⟩), (true, ⟨false, 45198586228113572⟩), (true, ⟨false, 45198303317321390⟩), (true, ⟨false, 45198161861925299⟩), (true, ⟨false, 45198091134227253⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30787384749159906⟩), (false, ⟨false, 15393692374579953⟩), (false, ⟨false, 7696846187289976⟩), (false, ⟨false, 3848423093644988⟩), (false, ⟨false, 3367370206939364⟩), (false, ⟨false, 3126843763586552⟩), (false, ⟨false, 3066712152748349⟩), (true, ⟨false, 83307168498614429⟩), (true, ⟨false, 67913476124034476⟩), (true, ⟨false, 60216629936744499⟩), (true, ⟨false, 58292418389922005⟩), (true, ⟨false, 57330312616510758⟩), (true, ⟨false, 56849259729805134⟩), (true, ⟨false, 56608733286452322⟩), (true, ⟨false, 56548601675614119⟩), (true, ⟨false, 56518535870195017⟩), (true, ⟨false, 56503502967485466⟩)], [(true, ⟨false, 56005538065231598⟩), (true, ⟨false, 55881046839668131⟩), (true, ⟨false, 55818801226886397⟩), (true, ⟨false, 55787678420495530⟩), (true, ⟨false, 55772117017300097⟩), (true, ⟨false, 55764336315702380⟩), (true, ⟨false, 55760445964903522⟩), (true, ⟨false, 55758500789504093⟩), (true, ⟨false, 55757528201804378⟩), (false, ⟨false, 3060722480575012⟩), (false, ⟨false, 3057727644488343⟩), (true, ⟨false, 55732233323270394⟩), (true, ⟨false, 55725909603636898⟩), (true, ⟨false, 55724328673728524⟩), (true, ⟨false, 55723538208774337⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_201 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_67 spec_bn_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_202 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38299817673859591⟩), (false, ⟨false, 22646468420702545⟩), (false, ⟨false, 14819793794124022⟩), (false, ⟨false, 10906456480834760⟩), (false, ⟨false, 8949787824190129⟩), (false, ⟨false, 8888641928669984⟩), (true, ⟨false, 75794735573914744⟩), (true, ⟨false, 60141386320757698⟩), (true, ⟨false, 52314711694179175⟩), (true, ⟨false, 48401374380889913⟩), (true, ⟨false, 46444705724245282⟩), (true, ⟨false, 46322413933204992⟩), (true, ⟨false, 46307127459324955⟩)], [(false, ⟨false, 8651701583529423⟩), (false, ⟨false, 8592466497244282⟩), (false, ⟨false, 8562848954101712⟩), (false, ⟨false, 8548040182530427⟩), (false, ⟨false, 8544337989637605⟩), (false, ⟨false, 8543412441414399⟩), (false, ⟨false, 8542949667302796⟩), (true, ⟨false, 46193434309842186⟩), (true, ⟨false, 46136587735100801⟩), (true, ⟨false, 46108164447730109⟩), (true, ⟨false, 46093952804044763⟩), (true, ⟨false, 46086846982202090⟩), (true, ⟨false, 46083294071280753⟩), (true, ⟨false, 46081517615820085⟩), (true, ⟨false, 46080629388089751⟩), (true, ⟨false, 46080185274224584⟩), (false, ⟨false, 8494517464185380⟩), (false, ⟨false, 8482409413406026⟩), (false, ⟨false, 8476355388016349⟩), (false, ⟨false, 8473328375321510⟩), (false, ⟨false, 8472571622147800⟩), (true, ⟨false, 46030430642767586⟩), (true, ⟨false, 46017991984903336⟩), (true, ⟨false, 46011772655971211⟩), (true, ⟨false, 46008662991505149⟩), (true, ⟨false, 46007108159272118⟩), (true, ⟨false, 46006330743155602⟩), (true, ⟨false, 46005942035097344⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 31095921667786788⟩), (false, ⟨false, 15547960833893394⟩), (false, ⟨false, 7773980416946697⟩), (false, ⟨false, 5830485312710022⟩), (false, ⟨false, 4858737760591685⟩), (false, ⟨false, 4372863984532516⟩), (false, ⟨false, 4129927096502932⟩), (false, ⟨false, 4008458652488140⟩), (false, ⟨false, 3947724430480744⟩), (false, ⟨false, 3917357319477046⟩), (false, ⟨false, 3902173763975197⟩), (true, ⟨false, 82998631579987548⟩), (true, ⟨false, 67450670746094154⟩), (true, ⟨false, 59676690329147457⟩), (true, ⟨false, 57733195224910782⟩), (true, ⟨false, 57247321448851613⟩), (true, ⟨false, 57004384560822029⟩), (true, ⟨false, 56974017449818331⟩), (true, ⟨false, 56958833894316482⟩)], [(true, ⟨false, 56642826145434249⟩), (true, ⟨false, 56484822270993132⟩), (true, ⟨false, 56405820333772574⟩), (true, ⟨false, 56366319365162295⟩), (true, ⟨false, 56346568880857155⟩), (true, ⟨false, 56336693638704585⟩), (true, ⟨false, 56331756017628300⟩), (true, ⟨false, 56329287207090158⟩), (true, ⟨false, 56328052801821087⟩), (true, ⟨false, 56310766306158507⟩), (true, ⟨false, 56302123058327217⟩), (true, ⟨false, 56297801434411572⟩), (true, ⟨false, 56295640622453750⟩), (true, ⟨false, 56294560216474839⟩)], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38299817673859591⟩), (false, ⟨false, 22646468420702545⟩), (false, ⟨false, 14819793794124022⟩), (false, ⟨false, 10906456480834760⟩), (false, ⟨false, 8949787824190129⟩), (false, ⟨false, 8888641928669984⟩), (true, ⟨false, 75794735573914744⟩), (true, ⟨false, 60141386320757698⟩), (true, ⟨false, 52314711694179175⟩), (true, ⟨false, 48401374380889913⟩), (true, ⟨false, 46444705724245282⟩), (true, ⟨false, 46322413933204992⟩), (true, ⟨false, 46307127459324955⟩)], [(false, ⟨false, 8651701583529423⟩), (false, ⟨false, 8592466497244282⟩), (false, ⟨false, 8562848954101712⟩), (false, ⟨false, 8548040182530427⟩), (false, ⟨false, 8544337989637605⟩), (false, ⟨false, 8543412441414399⟩), (false, ⟨false, 8542949667302796⟩), (true, ⟨false, 46193434309842186⟩), (true, ⟨false, 46136587735100801⟩), (true, ⟨false, 46108164447730109⟩), (true, ⟨false, 46093952804044763⟩), (true, ⟨false, 46086846982202090⟩), (true, ⟨false, 46083294071280753⟩), (true, ⟨false, 46081517615820085⟩), (true, ⟨false, 46080629388089751⟩), (true, ⟨false, 46080185274224584⟩), (false, ⟨false, 8494517464185380⟩), (false, ⟨false, 8482409413406026⟩), (false, ⟨false, 8476355388016349⟩), (false, ⟨false, 8473328375321510⟩), (false, ⟨false, 8472571622147800⟩), (true, ⟨false, 46030430642767586⟩), (true, ⟨false, 46017991984903336⟩), (true, ⟨false, 46011772655971211⟩), (true, ⟨false, 46008662991505149⟩), (true, ⟨false, 46007108159272118⟩), (true, ⟨false, 46006330743155602⟩), (true, ⟨false, 46005942035097344⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7384758], [0, 0, 0, 7210458], [0, 0, 0, 7036158], [0, 0, 0, 6861859], [0, 0, 0, 6687559]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_202 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_68 spec_bn_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_202 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_203 : SlimCountTreeJ := .split 0 t_bn_p42_201 t_bn_p42_202

private theorem ok_bn_p42_203 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_203 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_67_eq pc_bn_p42_68_eq ok_bn_p42_201 ok_bn_p42_202

private def t_bn_p42_204 : SlimCountTreeJ := .split 2 t_bn_p42_200 t_bn_p42_203

private theorem ok_bn_p42_204 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_204 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_200 ok_bn_p42_203

private def t_bn_p42_205 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 48427128766500583⟩), (false, ⟨false, 39786580835416968⟩), (false, ⟨false, 35466306869875160⟩), (false, ⟨false, 33306169887104256⟩), (false, ⟨false, 32766135641411530⟩), (false, ⟨false, 32496118518565167⟩), (false, ⟨false, 32462366378209371⟩), (false, ⟨false, 32445490308031473⟩), (true, ⟨false, 64573496724022758⟩), (true, ⟨false, 55932948792939143⟩), (true, ⟨false, 51612674827397335⟩), (true, ⟨false, 49452537844626431⟩), (true, ⟨false, 48912503598933705⟩), (true, ⟨false, 48642486476087342⟩), (true, ⟨false, 48507477914664160⟩), (true, ⟨false, 48439973633952569⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 45485112092483853⟩), (false, ⟨false, 30223894470742679⟩), (false, ⟨false, 26408590065307385⟩), (false, ⟨false, 25931677014627973⟩), (false, ⟨false, 25812448751958120⟩), (false, ⟨false, 25752834620623193⟩), (false, ⟨false, 25723027554955730⟩), (false, ⟨false, 25708124022121998⟩), (true, ⟨false, 62904713492901766⟩), (true, ⟨false, 47643495871160592⟩), (true, ⟨false, 43828191465725298⟩), (true, ⟨false, 42874365364366474⟩), (true, ⟨false, 42814751233031547⟩), (true, ⟨false, 42784944167364084⟩), (true, ⟨false, 42770040634530352⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9146692], [0, 0, 0, 8692909], [0, 0, 0, 8239126], [0, 0, 0, 7785343], [0, 0, 0, 7331560]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 49211050102232451⟩), (false, ⟨false, 40404847160447088⟩), (false, ⟨false, 36001745689554407⟩), (false, ⟨false, 33800194954108066⟩), (false, ⟨false, 33731396493625367⟩), (true, ⟨false, 64883503145541884⟩), (true, ⟨false, 56077300203756521⟩), (true, ⟨false, 51674198732863840⟩), (true, ⟨false, 49472647997417499⟩), (true, ⟨false, 49335051076452102⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 45740268150788730⟩), (false, ⟨false, 30416818711045415⟩), (false, ⟨false, 26585956351109586⟩), (false, ⟨false, 26346527453613596⟩), (false, ⟨false, 26226813004865601⟩), (false, ⟨false, 26196884392678602⟩), (true, ⟨false, 62649557434596890⟩), (true, ⟨false, 47326107994853575⟩), (true, ⟨false, 43495245634917746⟩), (true, ⟨false, 43016387839925767⟩), (true, ⟨false, 42896673391177772⟩), (true, ⟨false, 42836816166803775⟩), (true, ⟨false, 42806887554616776⟩), (true, ⟨false, 42791923248523277⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_205 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_206 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38005032134662473⟩), (false, ⟨false, 22468750327872766⟩), (false, ⟨false, 14700609424477912⟩), (false, ⟨false, 10816538972780485⟩), (false, ⟨false, 8874503746931772⟩), (false, ⟨false, 8388994940469593⟩), (false, ⟨false, 8146240537238504⟩), (false, ⟨false, 8024863335622959⟩), (true, ⟨false, 76089521113111863⟩), (true, ⟨false, 60553239306322156⟩), (true, ⟨false, 52785098402927302⟩), (true, ⟨false, 48901027951229875⟩), (true, ⟨false, 46958992725381162⟩), (true, ⟨false, 46473483918918983⟩), (true, ⟨false, 46230729515687894⟩), (true, ⟨false, 46109352314072349⟩), (true, ⟨false, 46048663713264577⟩), (true, ⟨false, 46018319412860691⟩)], [(false, ⟨false, 7751764631987984⟩), (false, ⟨false, 7615215280170496⟩), (false, ⟨false, 7546940604261752⟩), (false, ⟨false, 7512803266307380⟩), (false, ⟨false, 7495734597330194⟩), (false, ⟨false, 7487200262841601⟩), (false, ⟨false, 7482933095597305⟩), (false, ⟨false, 7480799511975157⟩), (false, ⟨false, 7479732720164083⟩), (false, ⟨false, 7479199324258546⟩), (false, ⟨false, 7478932626305777⟩), (true, ⟨false, 45517638456196570⟩), (true, ⟨false, 45392468217030539⟩), (true, ⟨false, 45329883097447524⟩), (true, ⟨false, 45314236817551770⟩), (true, ⟨false, 45310325247577831⟩), (true, ⟨false, 45308369462590862⟩), (true, ⟨false, 45307391570097377⟩), (true, ⟨false, 45306902623850635⟩), (true, ⟨false, 45306658150727264⟩), (false, ⟨false, 7342316600000097⟩), (false, ⟨false, 7274008586847257⟩), (false, ⟨false, 7239854580270837⟩), (false, ⟨false, 7222777576982627⟩), (false, ⟨false, 7214239075338522⟩), (false, ⟨false, 7209969824516470⟩), (false, ⟨false, 7207835199105444⟩), (false, ⟨false, 7206767886399931⟩), (false, ⟨false, 7206234230047174⟩), (false, ⟨false, 7205967401870796⟩), (false, ⟨false, 7205833987782607⟩), (true, ⟨false, 45234232987928560⟩), (true, ⟨false, 45216126697228884⟩), (true, ⟨false, 45207073551879046⟩), (true, ⟨false, 45202546979204127⟩), (true, ⟨false, 45200283692866667⟩), (true, ⟨false, 45199152049697937⟩), (true, ⟨false, 45198586228113572⟩), (true, ⟨false, 45198303317321390⟩), (true, ⟨false, 45198161861925299⟩), (true, ⟨false, 45198091134227253⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 30787384749159906⟩), (false, ⟨false, 15393692374579953⟩), (false, ⟨false, 7696846187289976⟩), (false, ⟨false, 3848423093644988⟩), (false, ⟨false, 3367370206939364⟩), (false, ⟨false, 3126843763586552⟩), (false, ⟨false, 3066712152748349⟩), (true, ⟨false, 83307168498614429⟩), (true, ⟨false, 67913476124034476⟩), (true, ⟨false, 60216629936744499⟩), (true, ⟨false, 58292418389922005⟩), (true, ⟨false, 57330312616510758⟩), (true, ⟨false, 56849259729805134⟩), (true, ⟨false, 56608733286452322⟩), (true, ⟨false, 56548601675614119⟩), (true, ⟨false, 56518535870195017⟩), (true, ⟨false, 56503502967485466⟩)], [(true, ⟨false, 56005538065231598⟩), (true, ⟨false, 55881046839668131⟩), (true, ⟨false, 55818801226886397⟩), (true, ⟨false, 55787678420495530⟩), (true, ⟨false, 55772117017300097⟩), (true, ⟨false, 55764336315702380⟩), (true, ⟨false, 55760445964903522⟩), (true, ⟨false, 55758500789504093⟩), (true, ⟨false, 55757528201804378⟩), (false, ⟨false, 3060722480575012⟩), (false, ⟨false, 3057727644488343⟩), (true, ⟨false, 55732233323270394⟩), (true, ⟨false, 55725909603636898⟩), (true, ⟨false, 55724328673728524⟩), (true, ⟨false, 55723538208774337⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7780976], [0, 0, 0, 7554085], [0, 0, 0, 7327193], [0, 0, 0, 7100302], [0, 0, 0, 6873410]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 6050784], [0, 0, 0, 5875516], [0, 0, 0, 5700248], [0, 0, 0, 5524979], [0, 0, 0, 5349711]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38299817673859591⟩), (false, ⟨false, 22646468420702545⟩), (false, ⟨false, 14819793794124022⟩), (false, ⟨false, 10906456480834760⟩), (false, ⟨false, 8949787824190129⟩), (false, ⟨false, 8888641928669984⟩), (true, ⟨false, 75794735573914744⟩), (true, ⟨false, 60141386320757698⟩), (true, ⟨false, 52314711694179175⟩), (true, ⟨false, 48401374380889913⟩), (true, ⟨false, 46444705724245282⟩), (true, ⟨false, 46322413933204992⟩), (true, ⟨false, 46307127459324955⟩)], [(false, ⟨false, 8651701583529423⟩), (false, ⟨false, 8592466497244282⟩), (false, ⟨false, 8562848954101712⟩), (false, ⟨false, 8548040182530427⟩), (false, ⟨false, 8544337989637605⟩), (false, ⟨false, 8543412441414399⟩), (false, ⟨false, 8542949667302796⟩), (true, ⟨false, 46193434309842186⟩), (true, ⟨false, 46136587735100801⟩), (true, ⟨false, 46108164447730109⟩), (true, ⟨false, 46093952804044763⟩), (true, ⟨false, 46086846982202090⟩), (true, ⟨false, 46083294071280753⟩), (true, ⟨false, 46081517615820085⟩), (true, ⟨false, 46080629388089751⟩), (true, ⟨false, 46080185274224584⟩), (false, ⟨false, 8494517464185380⟩), (false, ⟨false, 8482409413406026⟩), (false, ⟨false, 8476355388016349⟩), (false, ⟨false, 8473328375321510⟩), (false, ⟨false, 8472571622147800⟩), (true, ⟨false, 46030430642767586⟩), (true, ⟨false, 46017991984903336⟩), (true, ⟨false, 46011772655971211⟩), (true, ⟨false, 46008662991505149⟩), (true, ⟨false, 46007108159272118⟩), (true, ⟨false, 46006330743155602⟩), (true, ⟨false, 46005942035097344⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11408680], [0, 0, 0, 11111332], [0, 0, 0, 10813984], [0, 0, 0, 10516637], [0, 0, 0, 10219289]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 7754750], [0, 0, 0, 7529112], [0, 0, 0, 7303474], [0, 0, 0, 7077837], [0, 0, 0, 6852199]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 30192918876360112⟩), (false, ⟨false, 15096459438180056⟩), (false, ⟨false, 14152930723293802⟩), (false, ⟨false, 13681166365850675⟩), (false, ⟨false, 13563225276489893⟩), (false, ⟨false, 13548482640319795⟩), (true, ⟨false, 78196906709025507⟩), (true, ⟨false, 70648676989935479⟩), (true, ⟨false, 66874562130390465⟩), (true, ⟨false, 64987504700617958⟩), (true, ⟨false, 64869563611257176⟩), (true, ⟨false, 64854820975087078⟩)], [(true, ⟨false, 64591526707236739⟩), (true, ⟨false, 64525703140274154⟩), (true, ⟨false, 64517475194403830⟩), (true, ⟨false, 64513361221468668⟩), (true, ⟨false, 64509330612731167⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 8081062], [0, 0, 0, 7855424], [0, 0, 0, 7629786], [0, 0, 0, 7404149], [0, 0, 0, 7178511]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p42_206 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_206 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_207 : SlimCountTreeJ := .split 2 t_bn_p42_205 t_bn_p42_206

private theorem ok_bn_p42_207 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_207 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_205 ok_bn_p42_206

private def t_bn_p42_208 : SlimCountTreeJ := .split 3 t_bn_p42_204 t_bn_p42_207

private theorem ok_bn_p42_208 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_208 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_204 ok_bn_p42_207

private def t_bn_p42_209 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 42230668924064611⟩), (false, ⟨false, 29100266700010078⟩), (false, ⟨false, 22535065587982811⟩), (false, ⟨false, 20893765309975994⟩), (false, ⟨false, 20483440240474290⟩), (false, ⟨false, 20278277705723438⟩), (false, ⟨false, 20175696438348012⟩), (false, ⟨false, 20162873779926083⟩), (true, ⟨false, 60454428998932291⟩), (true, ⟨false, 47324026774877758⟩), (true, ⟨false, 40758825662850491⟩), (true, ⟨false, 39117525384843674⟩), (true, ⟨false, 38296875245840266⟩), (true, ⟨false, 38091712711089414⟩), (true, ⟨false, 38040422077401701⟩), (true, ⟨false, 38027599418979772⟩)], [(false, ⟨false, 19638747616929765⟩), (false, ⟨false, 19507716076180685⟩), (false, ⟨false, 19442200305806145⟩), (false, ⟨false, 19409442420618875⟩), (false, ⟨false, 19393063478025240⟩), (false, ⟨false, 19384874006728423⟩), (false, ⟨false, 19380779271080014⟩), (false, ⟨false, 19378731903255810⟩), (false, ⟨false, 19377708219343708⟩), (true, ⟨false, 37787975989719987⟩), (true, ⟨false, 37668164275090095⟩), (true, ⟨false, 37608258417775149⟩), (true, ⟨false, 37578305489117676⟩), (true, ⟨false, 37563329024788939⟩), (true, ⟨false, 37555840792624571⟩), (true, ⟨false, 37552096676542387⟩), (true, ⟨false, 37550224618501295⟩), (true, ⟨false, 37549288589480749⟩), (false, ⟨false, 19271213102362827⟩), (false, ⟨false, 19244589323117607⟩), (false, ⟨false, 19231277433494997⟩), (false, ⟨false, 19224621488683692⟩), (false, ⟨false, 19221293516278039⟩), (false, ⟨false, 19219629530075213⟩), (false, ⟨false, 19218797536973800⟩), (true, ⟨false, 37496856338876725⟩), (true, ⟨false, 37483748276225719⟩), (true, ⟨false, 37480471260562967⟩), (true, ⟨false, 37478832752731591⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8030415796369072⟩), (false, ⟨false, 7628895006550618⟩), (false, ⟨false, 7528514809096004⟩), (false, ⟨false, 7478324710368697⟩), (false, ⟨false, 7453229661005044⟩), (false, ⟨false, 7440682136323217⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 60926935781877723⟩), (true, ⟨false, 60826555584423109⟩)], [(true, ⟨false, 60230548162036341⟩), (true, ⟨false, 59932544450842957⟩), (true, ⟨false, 59783542595246265⟩), (true, ⟨false, 59709041667447919⟩), (true, ⟨false, 59671791203548746⟩), (true, ⟨false, 59653165971599160⟩), (true, ⟨false, 59643853355624367⟩), (true, ⟨false, 59639197047636970⟩), (true, ⟨false, 59636868893643272⟩), (true, ⟨false, 59506455892590015⟩), (true, ⟨false, 59441249392063386⟩), (true, ⟨false, 59408646141800072⟩), (true, ⟨false, 59392344516668415⟩), (true, ⟨false, 59384193704102586⟩), (true, ⟨false, 59380118297819672⟩), (true, ⟨false, 59378080594678215⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[(false, ⟨false, 25697330548381033⟩), (false, ⟨false, 12848665274190516⟩), (false, ⟨false, 9636498955642887⟩), (false, ⟨false, 8833457376005979⟩), (false, ⟨false, 8431936586187525⟩), (false, ⟨false, 8231176191278298⟩), (false, ⟨false, 8130795993823685⟩), (false, ⟨false, 8080605895096378⟩), (false, ⟨false, 8055510845732725⟩), (false, ⟨false, 8042963321050898⟩), (true, ⟨false, 76987767374615869⟩), (true, ⟨false, 64139102100425352⟩), (true, ⟨false, 62533018941151537⟩), (true, ⟨false, 61729977361514630⟩), (true, ⟨false, 61629597164060016⟩), (true, ⟨false, 61579407065332709⟩)], [(true, ⟨false, 60936346425389091⟩), (true, ⟨false, 60614816105417282⟩), (true, ⟨false, 60454050945431378⟩), (true, ⟨false, 60373668365438426⟩), (true, ⟨false, 60333477075441950⟩), (true, ⟨false, 60313381430443712⟩), (true, ⟨false, 60303333607944593⟩), (true, ⟨false, 60298309696695033⟩), (true, ⟨false, 60295797741070253⟩), (true, ⟨false, 60155088976775949⟩), (true, ⟨false, 60137500381239161⟩), (true, ⟨false, 60128706083470767⟩), (true, ⟨false, 60124308934586570⟩), (true, ⟨false, 60122110360144471⟩)], (.ownSingle 10)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p42_209 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_209 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_210 : SlimCountTreeJ := .split 1 t_bn_p42_208 t_bn_p42_209

private theorem ok_bn_p42_210 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_210 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_208 ok_bn_p42_209

private def t_bn_p42_211 : SlimCountTreeJ := .split 0 t_bn_p42_197 t_bn_p42_210

private theorem ok_bn_p42_211 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_211 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_197 ok_bn_p42_210

private def t_bn_p42_212 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43661674298047100⟩), (false, ⟨false, 28609613580740104⟩), (false, ⟨false, 27668859785908416⟩), (false, ⟨false, 27198482888492572⟩), (false, ⟨false, 26963294439784650⟩), (false, ⟨false, 26845700215430689⟩), (false, ⟨false, 26816301659342199⟩), (false, ⟨false, 26801602381297954⟩), (true, ⟨false, 60353680187384510⟩), (true, ⟨false, 45301619470077514⟩), (true, ⟨false, 43420111880414139⟩), (true, ⟨false, 43184923431706217⟩), (true, ⟨false, 43155524875617726⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 29320508178137916⟩), (false, ⟨false, 14660254089068958⟩), (false, ⟨false, 14202121148785553⟩), (false, ⟨false, 14087587913714701⟩), (false, ⟨false, 14073271259330844⟩), (true, ⟨false, 74694846307293694⟩), (true, ⟨false, 67364719262759215⟩), (true, ⟨false, 63699655740491975⟩), (true, ⟨false, 62783389859925165⟩), (true, ⟨false, 62668856624854313⟩), (true, ⟨false, 62640223316086600⟩)], [(true, ⟨false, 62370443860040805⟩), (true, ⟨false, 62235554132017908⟩), (true, ⟨false, 62168109268006459⟩), (true, ⟨false, 62134386836000735⟩), (true, ⟨false, 62117525619997873⟩), (true, ⟨false, 62109095011996442⟩), (true, ⟨false, 62104879707995726⟩), (true, ⟨false, 62072202868974554⟩), (true, ⟨false, 62055864449463968⟩), (true, ⟨false, 62047695239708675⟩), (true, ⟨false, 62043610634831028⟩)], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43039283676913705⟩), (false, ⟨false, 28298418270173407⟩), (false, ⟨false, 26455810094330869⟩), (false, ⟨false, 25995158050370234⟩), (false, ⟨false, 25879995039380075⟩), (false, ⟨false, 25851204286632535⟩), (false, ⟨false, 25836808910258765⟩), (true, ⟨false, 59731289566251115⟩), (true, ⟨false, 44990424159510817⟩), (true, ⟨false, 43147815983668279⟩), (true, ⟨false, 42226511895747010⟩), (true, ⟨false, 42168930390251930⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p42_212 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_212 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_213 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42991603219662833⟩), (false, ⟨false, 28977140034332169⟩), (false, ⟨false, 21969908441666837⟩), (false, ⟨false, 21750932454396045⟩), (false, ⟨false, 21696188457578347⟩), (false, ⟨false, 21668816459169498⟩), (true, ⟨false, 60411204620080746⟩), (true, ⟨false, 46396741434750082⟩), (true, ⟨false, 39389509842084750⟩), (true, ⟨false, 38951557867543166⟩), (true, ⟨false, 38732581880272374⟩), (true, ⟨false, 38705209881863525⟩), (true, ⟨false, 38691523882659100⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45380775097188728⟩), (false, ⟨false, 30237072184245414⟩), (false, ⟨false, 26451146456009585⟩), (false, ⟨false, 25977905739980106⟩), (false, ⟨false, 25741285381965367⟩), (false, ⟨false, 25622975202957997⟩), (true, ⟨false, 62290064380996888⟩), (true, ⟨false, 47146361468053574⟩), (true, ⟨false, 43360435739817745⟩), (true, ⟨false, 42413954307758788⟩), (true, ⟨false, 42295644128751418⟩), (true, ⟨false, 42236489039247733⟩), (true, ⟨false, 42206911494495890⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 32149813283959938⟩), (false, ⟨false, 24112359962969953⟩), (false, ⟨false, 20093633302474961⟩), (false, ⟨false, 18084269972227465⟩), (false, ⟨false, 17958684764086996⟩), (false, ⟨false, 17927288462051879⟩), (false, ⟨false, 17911590311034320⟩), (true, ⟨false, 76986813937002212⟩), (true, ⟨false, 68949360616012227⟩), (true, ⟨false, 66939997285764731⟩), (true, ⟨false, 66688826869483794⟩), (true, ⟨false, 66626034265413559⟩)], [(true, ⟨false, 66455807440316908⟩), (true, ⟨false, 66413250734042745⟩), (true, ⟨false, 66391972380905663⟩), (true, ⟨false, 66381333204337122⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 7182868], [0, 0, 0, 6729085], [0, 0, 0, 6275303], [0, 0, 0, 5821520], [0, 0, 0, 5367737]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34547761876601244⟩), (false, ⟨false, 25910821407450933⟩), (false, ⟨false, 23751586290163355⟩), (false, ⟨false, 22671968731519566⟩), (false, ⟨false, 22132159952197671⟩), (false, ⟨false, 21862255562536724⟩), (false, ⟨false, 21727303367706250⟩), (false, ⟨false, 21659827270291013⟩), (false, ⟨false, 21626089221583395⟩), (true, ⟨false, 78859135260600072⟩), (true, ⟨false, 74540665026024916⟩), (true, ⟨false, 72381429908737338⟩), (true, ⟨false, 71301812350093549⟩), (true, ⟨false, 70762003570771655⟩), (true, ⟨false, 70627051375941181⟩), (true, ⟨false, 70559575278525944⟩), (true, ⟨false, 70525837229818326⟩), (true, ⟨false, 70508968205464517⟩)], [(true, ⟨false, 70502572308291307⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 7140977], [0, 0, 0, 6689701], [0, 0, 0, 6238426], [0, 0, 0, 5787151], [0, 0, 0, 5335876]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44711454750128870⟩), (false, ⟨false, 29252252761793358⟩), (false, ⟨false, 28769152699657873⟩), (false, ⟨false, 28708765191890937⟩), (false, ⟨false, 28678571438007469⟩), (false, ⟨false, 28663474561065735⟩), (true, ⟨false, 60459319566003575⟩), (true, ⟨false, 45000117577668063⟩), (true, ⟨false, 44517017515532578⟩), (true, ⟨false, 44275467484464835⟩), (true, ⟨false, 44215079976697899⟩)], [], (.coupledZero 14)⟩, [], [3], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41861260686189266⟩), (false, ⟨false, 28915562581072405⟩), (false, ⟨false, 22442713528513975⟩), (false, ⟨false, 20824501265374367⟩), (false, ⟨false, 20015395133804563⟩), (false, ⟨false, 19610842068019661⟩), (false, ⟨false, 19509703801573435⟩), (false, ⟨false, 19497061518267656⟩), (true, ⟨false, 60085020761056946⟩), (true, ⟨false, 47139322655940085⟩), (true, ⟨false, 40666473603381655⟩), (true, ⟨false, 37430049077102440⟩), (true, ⟨false, 37404764510490883⟩), (true, ⟨false, 37392122227185105⟩)], [(false, ⟨false, 19056161887978642⟩), (false, ⟨false, 18835712072834135⟩), (false, ⟨false, 18725487165261881⟩), (false, ⟨false, 18670374711475754⟩), (false, ⟨false, 18642818484582691⟩), (false, ⟨false, 18629040371136159⟩), (false, ⟨false, 18622151314412893⟩), (false, ⟨false, 18618706786051260⟩), (false, ⟨false, 18616984521870444⟩), (false, ⟨false, 18616123389780036⟩), (true, ⟨false, 36992310017639870⟩), (true, ⟨false, 36792403912867252⟩), (true, ⟨false, 36692450860480943⟩), (true, ⟨false, 36642474334287789⟩), (true, ⟨false, 36617486071191212⟩), (true, ⟨false, 36604991939642923⟩), (true, ⟨false, 36598744873868779⟩), (true, ⟨false, 36595621340981707⟩), (true, ⟨false, 36594059574538171⟩), (true, ⟨false, 36593278691316403⟩), (false, ⟨false, 18450732207666005⟩), (false, ⟨false, 18368036616608989⟩), (false, ⟨false, 18326688821080481⟩), (false, ⟨false, 18306014923316227⟩), (false, ⟨false, 18295677974434100⟩), (false, ⟨false, 18290509499993037⟩), (false, ⟨false, 18287925262772505⟩), (false, ⟨false, 18286633144162239⟩), (false, ⟨false, 18285987084857106⟩), (true, ⟨false, 36518289499425991⟩), (true, ⟨false, 36480794903480785⟩), (true, ⟨false, 36471421254494483⟩), (true, ⟨false, 36469077842247907⟩), (true, ⟨false, 36467906136124619⟩), (true, ⟨false, 36467320283062975⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25327922310505688⟩), (false, ⟨false, 12663961155252844⟩), (false, ⟨false, 9497970866439633⟩), (false, ⟨false, 7914975722033027⟩), (false, ⟨false, 7717101328982201⟩), (false, ⟨false, 7618164132456788⟩), (false, ⟨false, 7568695534194081⟩), (false, ⟨false, 7543961235062728⟩), (false, ⟨false, 7531594085497051⟩), (true, ⟨false, 76618359136740524⟩), (true, ⟨false, 63954397981487680⟩), (true, ⟨false, 62371402837081074⟩), (true, ⟨false, 61579905264877771⟩), (true, ⟨false, 61184156478776120⟩), (true, ⟨false, 60986282085725294⟩), (true, ⟨false, 60936813487462587⟩)], [(true, ⟨false, 60333914946135852⟩), (true, ⟨false, 60032465675472485⟩), (true, ⟨false, 59881741040140801⟩), (true, ⟨false, 59806378722474959⟩), (true, ⟨false, 59768697563642038⟩), (true, ⟨false, 59749856984225578⟩), (true, ⟨false, 59740436694517348⟩), (true, ⟨false, 59735726549663233⟩), (true, ⟨false, 59733371477236175⟩), (true, ⟨false, 59601450623314279⟩), (true, ⟨false, 59535490196353331⟩), (true, ⟨false, 59502509982872857⟩), (true, ⟨false, 59486019876132620⟩), (true, ⟨false, 59477774822762501⟩), (true, ⟨false, 59473652296077442⟩), (true, ⟨false, 59471591032734912⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p42_213 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_214 : SlimCountTreeJ := .split 0 t_bn_p42_212 t_bn_p42_213

private theorem ok_bn_p42_214 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_214 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_212 ok_bn_p42_213

private def t_bn_p42_215 : SlimCountTreeJ := .split 3 t_bn_p42_211 t_bn_p42_214

private theorem ok_bn_p42_215 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_215 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_211 ok_bn_p42_214

private def t_bn_p42_216 : SlimCountTreeJ := .split 2 t_bn_p42_186 t_bn_p42_215

private theorem ok_bn_p42_216 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_186 ok_bn_p42_215

private def t_bn_p42_217 : SlimCountTreeJ := .split 1 t_bn_p42_179 t_bn_p42_216

private theorem ok_bn_p42_217 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_217 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_179 ok_bn_p42_216

private def t_bn_p42_218 : SlimCountTreeJ := .split 3 t_bn_p42_120 t_bn_p42_217

private theorem ok_bn_p42_218 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_218 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_120 ok_bn_p42_217

private def t_bn_p42_219 : SlimCountTreeJ := .split 1 t_bn_p42_47 t_bn_p42_218

private theorem ok_bn_p42_219 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_219 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_47 ok_bn_p42_218

private def t_bn_p42_220 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p42_220 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_220 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_221 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93479658231397985⟩), (false, ⟨false, 90533394929836430⟩), (false, ⟨false, 90165112017141235⟩), (false, ⟨false, 89980970560793638⟩), (false, ⟨false, 89957952878750188⟩), (true, ⟨false, 70710319237477302⟩), (true, ⟨false, 58925266031231085⟩), (true, ⟨false, 58188700205840696⟩), (true, ⟨false, 58096629477666897⟩), (true, ⟨false, 58050594113579997⟩)], [(false, ⟨false, 89941549408563462⟩)], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68727782399438972⟩), (false, ⟨false, 63000467199485724⟩), (false, ⟨false, 61568638399497412⟩), (false, ⟨false, 61210681199500334⟩), (false, ⟨false, 61031702599501795⟩), (false, ⟨false, 60942213299502525⟩), (false, ⟨false, 60897468649502890⟩), (false, ⟨false, 60875096324503073⟩), (true, ⟨false, 94140503844077429⟩), (true, ⟨false, 93424589444083273⟩), (true, ⟨false, 93066632244086195⟩), (true, ⟨false, 92887653644087656⟩), (true, ⟨false, 92842908994088021⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68854097777368954⟩), (false, ⟨false, 63116256295921541⟩), (false, ⟨false, 61681795925559687⟩), (false, ⟨false, 61502488379264455⟩), (false, ⟨false, 61480074935977551⟩), (true, ⟨false, 93668800627955914⟩), (true, ⟨false, 93310185535365450⟩), (true, ⟨false, 93130877989070218⟩), (true, ⟨false, 93041224215922602⟩), (true, ⟨false, 92996397329348794⟩), (true, ⟨false, 92973983886061890⟩)], [(true, ⟨false, 92957343436590338⟩)], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81455603491904209⟩), (false, ⟨false, 74667636534245525⟩), (false, ⟨false, 74243388599391857⟩), (false, ⟨false, 74190357607535148⟩), (false, ⟨false, 74163842111606794⟩), (true, ⟨false, 101307365772373776⟩), (true, ⟨false, 100458869902666440⟩), (true, ⟨false, 100246745935239606⟩), (true, ⟨false, 100193714943382897⟩)], [], .fast⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))))

private theorem ok_bn_p42_221 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_221 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_222 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2628522], [0, 0, 0, 3061345], [0, 0, 0, 2608889], [0, 0, 0, 2156433], [0, 0, 0, 1703977]⟩) (.active ⟨[0, 0, 0, 475600], [0, 0, 0, 42777], [0, 0, 0, 495233], [0, 0, 0, 947689], [0, 0, 0, 1400145]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_222 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_222 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_223 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p42_223 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_224 : SlimCountTreeJ := .split 3 t_bn_p42_222 t_bn_p42_223

private theorem ok_bn_p42_224 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_224 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_222 ok_bn_p42_223

private def t_bn_p42_225 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[(true, ⟨false, 94498392366752768⟩), (true, ⟨false, 89909189965754036⟩), (true, ⟨false, 87614588765254670⟩), (true, ⟨false, 86467288165004987⟩), (true, ⟨false, 85893637864880145⟩), (true, ⟨false, 85750225289848934⟩), (true, ⟨false, 85714372146091131⟩)], [(true, ⟨false, 85700830931883777⟩)], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 5, true⟩) (.leaf ⟨⟨[(true, ⟨false, 68205804577589154⟩), (true, ⟨false, 61879763606786048⟩), (true, ⟨false, 60298253364085271⟩), (true, ⟨false, 60100564583747674⟩), (true, ⟨false, 60001720193578875⟩), (true, ⟨false, 59952297998494476⟩)], [(true, ⟨false, 59720245348137257⟩), (true, ⟨false, 59604219022958648⟩), (true, ⟨false, 59546205860369343⟩), (true, ⟨false, 59517199279074691⟩), (true, ⟨false, 59502695988427365⟩), (true, ⟨false, 59495444343103702⟩), (true, ⟨false, 59466883907956892⟩)], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2855572], [0, 0, 0, 2741318], [0, 0, 0, 2627065], [0, 0, 0, 2512812], [0, 0, 0, 2398558]⟩) (.active ⟨[0, 0, 0, 261617], [0, 0, 0, 375870], [0, 0, 0, 490124], [0, 0, 0, 604377], [0, 0, 0, 718631]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))

private theorem ok_bn_p42_225 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_39 spec_bn_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_225 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_226 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.split 3 (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 7, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.leaf ⟨⟨[(true, ⟨false, 63973878476472836⟩), (true, ⟨false, 58235051328616122⟩), (true, ⟨false, 56800344541651943⟩), (true, ⟨false, 56441667844910898⟩), (true, ⟨false, 56262329496540376⟩), (true, ⟨false, 56217494909447745⟩), (true, ⟨false, 56195077615901430⟩), (true, ⟨false, 56183868969128272⟩)], [(true, ⟨false, 55767572822568963⟩), (true, ⟨false, 55663498785929136⟩), (true, ⟨false, 55637480276769179⟩), (true, ⟨false, 55624471022189200⟩), (true, ⟨false, 55617966394899211⟩), (true, ⟨false, 55611599927417383⟩)], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 90993298076018336⟩), (true, ⟨false, 86603842184112208⟩), (true, ⟨false, 84409114238159144⟩), (true, ⟨false, 83311750265182612⟩), (true, ⟨false, 83174579768560545⟩), (true, ⟨false, 83105994520249512⟩), (true, ⟨false, 83071701896093995⟩)], [(true, ⟨false, 83058632856468320⟩)], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(true, ⟨false, 65100203305039930⟩), (true, ⟨false, 59173655352422033⟩), (true, ⟨false, 57692018364267559⟩), (true, ⟨false, 57506813740748249⟩), (true, ⟨false, 57414211428988594⟩), (true, ⟨false, 57367910273108767⟩)], [(true, ⟨false, 56933113481174763⟩), (true, ⟨false, 56878763882183012⟩), (true, ⟨false, 56851589082687137⟩), (true, ⟨false, 56844795382813168⟩)], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[(true, ⟨false, 92157790208329967⟩), (true, ⟨false, 87685156306973008⟩), (true, ⟨false, 85448839356294529⟩), (true, ⟨false, 84330680880955289⟩), (true, ⟨false, 84190911071537884⟩), (true, ⟨false, 84155968619183532⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))

private theorem ok_bn_p42_226 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_227 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))

private theorem ok_bn_p42_227 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_228 : SlimCountTreeJ := .split 3 t_bn_p42_226 t_bn_p42_227

private theorem ok_bn_p42_228 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_228 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_226 ok_bn_p42_227

private def t_bn_p42_229 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 21238158312163389⟩), (false, ⟨false, 10619079156081694⟩), (false, ⟨false, 5309539578040847⟩), (false, ⟨false, 2654769789020423⟩), (false, ⟨false, 1991077341765317⟩), (false, ⟨false, 1825154229951540⟩), (false, ⟨false, 1814784035463179⟩), (true, ⟨false, 72528595138398225⟩), (true, ⟨false, 61909515982316530⟩), (true, ⟨false, 56599976404275683⟩), (true, ⟨false, 53945206615255259⟩), (true, ⟨false, 53779283503441482⟩), (true, ⟨false, 53696321947534594⟩), (true, ⟨false, 53685951753046233⟩)], [(false, ⟨false, 907392017731589⟩), (false, ⟨false, 793968015515140⟩), (false, ⟨false, 737256014406915⟩), (false, ⟨false, 723078014129859⟩), (true, ⟨false, 52488194289640534⟩), (true, ⟨false, 51889315557937685⟩), (true, ⟨false, 51589876192086260⟩), (true, ⟨false, 51515016350623404⟩), (true, ⟨false, 51477586429891976⟩), (true, ⟨false, 51468228949709119⟩), (true, ⟨false, 51463550209617690⟩), (true, ⟨false, 51461210839571976⟩), (true, ⟨false, 51460041154549119⟩), (true, ⟨false, 51459456312037690⟩), (false, ⟨false, 361539007064929⟩), (false, ⟨false, 180769503532464⟩), (false, ⟨false, 169471409561685⟩), (false, ⟨false, 163822362576295⟩), (false, ⟨false, 160997839083600⟩), (false, ⟨false, 159585577337253⟩), (false, ⟨false, 158879446464079⟩), (false, ⟨false, 158702913745785⟩), (true, ⟨false, 51458135847304855⟩), (true, ⟨false, 51457475614938437⟩), (true, ⟨false, 51457145498755228⟩), (true, ⟨false, 51456980440663624⟩), (true, ⟨false, 51456897911617822⟩), (true, ⟨false, 51456856647094921⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p42_229 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_229 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_230 : SlimCountTreeJ := .split 1 t_bn_p42_228 t_bn_p42_229

private theorem ok_bn_p42_230 :
    checkJointSubtreeFast sqN_bn_p42 pc_bn_p42_40 spec_bn_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_230 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1357758, 8000000⟩, lamU := ⟨1584051, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨1584051, 8000000⟩, lamU := ⟨1810344, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_228 ok_bn_p42_229

private def t_bn_p42_231 : SlimCountTreeJ := .split 0 t_bn_p42_225 t_bn_p42_230

private theorem ok_bn_p42_231 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_231 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p42_39_eq pc_bn_p42_40_eq ok_bn_p42_225 ok_bn_p42_230

private def t_bn_p42_232 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56543052699001356⟩), (false, ⟨false, 51831131640751243⟩), (false, ⟨false, 50653151376188714⟩), (false, ⟨false, 50634745434554924⟩), (true, ⟨false, 96216453568272101⟩), (true, ⟨false, 91504532510021988⟩), (true, ⟨false, 89148571980896931⟩), (true, ⟨false, 87970591716334403⟩), (true, ⟨false, 87381601584053139⟩), (true, ⟨false, 87344789700785560⟩), (true, ⟨false, 87326383759151770⟩)], [(true, ⟨false, 87312448987421696⟩)], (.coupledZero 17)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 21470194949709700⟩), (false, ⟨false, 10735097474854850⟩), (false, ⟨false, 5367548737427425⟩), (false, ⟨false, 2683774368713712⟩), (false, ⟨false, 2348302572624498⟩), (false, ⟨false, 2180566674579891⟩), (false, ⟨false, 2138632700068739⟩), (true, ⟨false, 72760631775944536⟩), (true, ⟨false, 62025534301089686⟩), (true, ⟨false, 56657985563662261⟩), (true, ⟨false, 55316098379305404⟩), (true, ⟨false, 54645154787126976⟩), (true, ⟨false, 54309682991037762⟩), (true, ⟨false, 54141947092993155⟩), (true, ⟨false, 54100013118482003⟩)], [(false, ⟨false, 1603974525051554⟩), (false, ⟨false, 1336645437542961⟩), (false, ⟨false, 1202980893788665⟩), (false, ⟨false, 1169564757850091⟩), (false, ⟨false, 1152856689880804⟩), (false, ⟨false, 1148679672888482⟩), (false, ⟨false, 1146591164392321⟩), (false, ⟨false, 1145546910144240⟩), (true, ⟨false, 52695224972358419⟩), (true, ⟨false, 52344027935827523⟩), (true, ⟨false, 52168429417562075⟩), (true, ⟨false, 52080630158429351⟩), (true, ⟨false, 52036730528862989⟩), (true, ⟨false, 52014780714079808⟩), (true, ⟨false, 52003805806688217⟩), (true, ⟨false, 51998318352992422⟩), (true, ⟨false, 51995574626144524⟩), (true, ⟨false, 51994202762720575⟩), (true, ⟨false, 51993516831008601⟩), (false, ⟨false, 859160182608180⟩), (false, ⟨false, 715966818840150⟩), (false, ⟨false, 644370136956135⟩), (false, ⟨false, 626470966485131⟩), (false, ⟨false, 621996173867380⟩), (false, ⟨false, 619758777558504⟩), (false, ⟨false, 618640079404066⟩), (true, ⟨false, 51949574330710240⟩), (true, ⟨false, 51927603080561060⟩), (true, ⟨false, 51922110268023765⟩), (true, ⟨false, 51920737064889441⟩), (true, ⟨false, 51920050463322279⟩), (true, ⟨false, 51919707162538698⟩), (true, ⟨false, 51919535512146907⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_232 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_232 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_233 : SlimCountTreeJ := .split 3 t_bn_p42_231 t_bn_p42_232

private theorem ok_bn_p42_233 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_233 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_231 ok_bn_p42_232

private def t_bn_p42_234 : SlimCountTreeJ := .split 2 t_bn_p42_224 t_bn_p42_233

private theorem ok_bn_p42_234 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_234 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_224 ok_bn_p42_233

private def t_bn_p42_235 : SlimCountTreeJ := .split 1 t_bn_p42_221 t_bn_p42_234

private theorem ok_bn_p42_235 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_235 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_221 ok_bn_p42_234

private def t_bn_p42_236 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p42_236 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_236 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_237 : SlimCountTreeJ := .split 3 t_bn_p42_235 t_bn_p42_236

private theorem ok_bn_p42_237 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_237 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_235 ok_bn_p42_236

private def t_bn_p42_238 : SlimCountTreeJ := .split 1 t_bn_p42_220 t_bn_p42_237

private theorem ok_bn_p42_238 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_238 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_220 ok_bn_p42_237

private def t_bn_p42_239 : SlimCountTreeJ := .split 3 t_bn_p42_219 t_bn_p42_238

private theorem ok_bn_p42_239 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_239 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_219 ok_bn_p42_238

private def t_bn_p42_240 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_240 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_240 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_241 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_241 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_241 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_242 : SlimCountTreeJ := .split 3 t_bn_p42_240 t_bn_p42_241

private theorem ok_bn_p42_242 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_240 ok_bn_p42_241

private def t_bn_p42_243 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_243 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_243 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_244 : SlimCountTreeJ := .split 1 t_bn_p42_242 t_bn_p42_243

private theorem ok_bn_p42_244 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_244 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_242 ok_bn_p42_243

private def t_bn_p42_245 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_245 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_245 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_246 : SlimCountTreeJ := .split 2 t_bn_p42_244 t_bn_p42_245

private theorem ok_bn_p42_246 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_244 ok_bn_p42_245

private def t_bn_p42_247 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_247 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_248 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p42_248 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_248 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_249 : SlimCountTreeJ := .split 3 t_bn_p42_247 t_bn_p42_248

private theorem ok_bn_p42_249 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_247 ok_bn_p42_248

private def t_bn_p42_250 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_250 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_250 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_251 : SlimCountTreeJ := .split 1 t_bn_p42_249 t_bn_p42_250

private theorem ok_bn_p42_251 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_251 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_249 ok_bn_p42_250

private def t_bn_p42_252 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_252 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_252 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_253 : SlimCountTreeJ := .split 2 t_bn_p42_251 t_bn_p42_252

private theorem ok_bn_p42_253 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_253 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_251 ok_bn_p42_252

private def t_bn_p42_254 : SlimCountTreeJ := .split 3 t_bn_p42_246 t_bn_p42_253

private theorem ok_bn_p42_254 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_254 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_246 ok_bn_p42_253

private def t_bn_p42_255 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_255 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_255 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_256 : SlimCountTreeJ := .split 1 t_bn_p42_254 t_bn_p42_255

private theorem ok_bn_p42_256 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_256 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_254 ok_bn_p42_255

private def t_bn_p42_257 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63298476565303764⟩), (false, ⟨false, 61394882011389235⟩), (false, ⟨false, 60443084734431970⟩), (false, ⟨false, 60324110074812312⟩), (true, ⟨false, 15228756431316233⟩), (true, ⟨false, 14752857792837600⟩), (true, ⟨false, 14514908473598284⟩), (true, ⟨false, 14455421143788455⟩), (true, ⟨false, 14440549311335997⟩)], [(false, ⟨false, 59703211069922221⟩), (false, ⟨false, 59547986318699698⟩), (false, ⟨false, 59470373943088436⟩), (false, ⟨false, 59431567755282805⟩), (false, ⟨false, 59412164661379990⟩), (false, ⟨false, 59402463114428582⟩), (false, ⟨false, 59397612340952878⟩), (false, ⟨false, 59379114029993284⟩), (false, ⟨false, 59369864874513487⟩), (false, ⟨false, 59365240296773589⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63672752085145892⟩), (false, ⟨false, 61737967904577852⟩), (false, ⟨false, 61254271859435842⟩), (false, ⟨false, 61012423836864837⟩), (false, ⟨false, 60891499825579334⟩), (false, ⟨false, 60831037819936583⟩), (false, ⟨false, 60815922318525895⟩), (true, ⟨false, 15478273444544318⟩), (true, ⟨false, 14994577399402308⟩), (true, ⟨false, 14873653388116805⟩), (true, ⟨false, 14843422385295429⟩), (true, ⟨false, 14835864634590085⟩)], [(false, ⟨false, 60179654181019755⟩), (false, ⟨false, 60020587146643220⟩), (false, ⟨false, 59941053629454952⟩), (false, ⟨false, 59901286870860818⟩), (false, ⟨false, 59881403491563751⟩), (false, ⟨false, 59871461801915218⟩), (false, ⟨false, 59866490957090951⟩), (false, ⟨false, 59857012856974368⟩), (false, ⟨false, 59852273806916076⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_257 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_257 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_258 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_258 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_259 : SlimCountTreeJ := .split 1 t_bn_p42_257 t_bn_p42_258

private theorem ok_bn_p42_259 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_259 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨905172, 4000000⟩, lamU := ⟨1131465, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨1131465, 4000000⟩, lamU := ⟨1357758, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_257 ok_bn_p42_258

private def t_bn_p42_260 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_260 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_260 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_261 : SlimCountTreeJ := .split 2 t_bn_p42_259 t_bn_p42_260

private theorem ok_bn_p42_261 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_261 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_259 ok_bn_p42_260

private def t_bn_p42_262 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.split 3 (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63610292911819837⟩), (false, ⟨false, 61680713662362301⟩), (false, ⟨false, 61198318849997917⟩), (false, ⟨false, 60957121443815725⟩), (false, ⟨false, 60836522740724629⟩), (false, ⟨false, 60776223389179081⟩), (false, ⟨false, 60746073713406307⟩), (false, ⟨false, 60738536294463113⟩), (true, ⟨false, 15436633995660281⟩), (true, ⟨false, 14954239183295897⟩), (true, ⟨false, 14833640480204801⟩), (true, ⟨false, 14773341128659253⟩)], [(false, ⟨false, 60104686470208934⟩), (false, ⟨false, 59946224014145389⟩), (false, ⟨false, 59866992786113617⟩), (false, ⟨false, 59827377172097731⟩), (false, ⟨false, 59807569365089788⟩), (false, ⟨false, 59797665461585816⟩), (false, ⟨false, 59792713509833830⟩), (false, ⟨false, 59773829357889001⟩), (false, ⟨false, 59769108319902793⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 59625068320281620⟩), (false, ⟨false, 58613689450483728⟩), (false, ⟨false, 58108000015584782⟩), (false, ⟨false, 57855155298135309⟩), (false, ⟨false, 57728732939410573⟩), (false, ⟨false, 57712930144569981⟩), (false, ⟨false, 57705028747149685⟩), (true, ⟨false, 24273092875149393⟩), (true, ⟨false, 20227577395957827⟩), (true, ⟨false, 18204819656362044⟩), (true, ⟨false, 17193440786564153⟩), (true, ⟨false, 16687751351665207⟩), (true, ⟨false, 16671948556824614⟩)], [(false, ⟨false, 57355762289305662⟩), (false, ⟨false, 57181129060383650⟩), (false, ⟨false, 57093812445922644⟩), (false, ⟨false, 57050154138692141⟩), (false, ⟨false, 57028324985076890⟩), (false, ⟨false, 57017410408269264⟩), (false, ⟨false, 57011953119865451⟩), (false, ⟨false, 56969648475969487⟩), (false, ⟨false, 56948496154021505⟩), (false, ⟨false, 56937919993047514⟩), (false, ⟨false, 56932631912560519⟩)], (.coupledZero 19)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66082365654674008⟩), (false, ⟨false, 65454822702022547⟩), (false, ⟨false, 65141051225696817⟩), (false, ⟨false, 65062608356615384⟩), (false, ⟨false, 65023386922074668⟩), (false, ⟨false, 65003776204804310⟩), (true, ⟨false, 30122061727270083⟩), (true, ⟨false, 25101718106058402⟩), (true, ⟨false, 22591546295452562⟩), (true, ⟨false, 22434660557289697⟩), (true, ⟨false, 22356217688208264⟩)], [(false, ⟨false, 64549971950469928⟩), (false, ⟨false, 64323069823302737⟩), (false, ⟨false, 64209618759719142⟩), (false, ⟨false, 64181255993823243⟩), (false, ⟨false, 64167074610875293⟩), (false, ⟨false, 64159983919401318⟩)], (.coupledZero 23)⟩, [], [4, 6], 5, true⟩)))) .leafJointInward) .leafJointInward)

private theorem ok_bn_p42_262 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_262 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_263 : SlimCountTreeJ := .split 3 t_bn_p42_261 t_bn_p42_262

private theorem ok_bn_p42_263 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_261 ok_bn_p42_262

private def t_bn_p42_264 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p42_264 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_264 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_265 : SlimCountTreeJ := .split 1 t_bn_p42_263 t_bn_p42_264

private theorem ok_bn_p42_265 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_265 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 2000000⟩, lamU := ⟨678879, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 2000000⟩, lamU := ⟨905172, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_263 ok_bn_p42_264

private def t_bn_p42_266 : SlimCountTreeJ := .split 3 t_bn_p42_256 t_bn_p42_265

private theorem ok_bn_p42_266 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_266 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_256 ok_bn_p42_265

private def t_bn_p42_267 : SlimCountTreeJ := .split 1 t_bn_p42_239 t_bn_p42_266

private theorem ok_bn_p42_267 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 6
      spec_bn_p42.rootBoxShift t_bn_p42_267 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_239 ok_bn_p42_266

private def t_bn_p42_268 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leafRhoFloor ⟨69002382, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩))

private theorem ok_bn_p42_268 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_269 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p42_269 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_270 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52064565734663057⟩), (false, ⟨false, 48619821660327710⟩), (false, ⟨false, 46897449623160037⟩), (false, ⟨false, 46682153118514077⟩), (false, ⟨false, 46574504866191097⟩), (false, ⟨false, 46547592803110352⟩), (false, ⟨false, 46534136771569979⟩), (false, ⟨false, 46527408755799793⟩), (true, ⟨false, 13778976297341386⟩), (true, ⟨false, 12056604260173712⟩), (true, ⟨false, 11195418241589875⟩), (true, ⟨false, 11181962210049502⟩), (true, ⟨false, 11175234194279316⟩)], [(false, ⟨false, 46054555397451392⟩), (false, ⟨false, 45818128718277192⟩), (false, ⟨false, 45759022048483642⟩), (false, ⟨false, 45729468713586867⟩), (false, ⟨false, 45714692046138479⟩), (false, ⟨false, 45707303712414285⟩), (false, ⟨false, 45703609545552188⟩), (false, ⟨false, 45689637369520057⟩), (false, ⟨false, 45686144325512024⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 51132264823024600⟩), (false, ⟨false, 49107794701577299⟩), (false, ⟨false, 48095559640853649⟩), (false, ⟨false, 47842500875672736⟩), (false, ⟨false, 47715971493082280⟩), (false, ⟨false, 47684339147434666⟩), (false, ⟨false, 47668522974610859⟩), (true, ⟨false, 24293641457367605⟩), (true, ⟨false, 20244701214473004⟩), (true, ⟨false, 18220231093025703⟩), (true, ⟨false, 17207996032302053⟩), (true, ⟨false, 16701878501940228⟩), (true, ⟨false, 16448819736759315⟩), (true, ⟨false, 16322290354168859⟩), (true, ⟨false, 16259025662873631⟩), (true, ⟨false, 16251117576461727⟩)], [(false, ⟨false, 47343055793220954⟩), (false, ⟨false, 47180322202526002⟩), (false, ⟨false, 47098955407178526⟩), (false, ⟨false, 47058272009504788⟩), (false, ⟨false, 47048101160086353⟩)], (.ownSingle 10)⟩, [], [], 0, true⟩)))

private theorem ok_bn_p42_270 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_271 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 17957914754341303⟩), (false, ⟨false, 14964928961951086⟩), (false, ⟨false, 14590805737902308⟩), (false, ⟨false, 14544040334896210⟩), (false, ⟨false, 14538194659520447⟩), (true, ⟨false, 52968082298553316⟩), (true, ⟨false, 52593959074504538⟩), (true, ⟨false, 52500428268492343⟩), (true, ⟨false, 52453662865486246⟩), (true, ⟨false, 52430280163983197⟩), (true, ⟨false, 52418588813231673⟩), (true, ⟨false, 52412743137855911⟩)], [(true, ⟨false, 52140827894205225⟩), (true, ⟨false, 52106838488748889⟩), (true, ⟨false, 52089843786020721⟩), (true, ⟨false, 52085595110338679⟩)], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 21874282856108249⟩), (false, ⟨false, 18228569046756874⟩), (false, ⟨false, 17772854820587952⟩), (false, ⟨false, 17765734285804062⟩), (true, ⟨false, 51415198445440800⟩), (true, ⟨false, 50503769993102956⟩), (true, ⟨false, 50389841436560725⟩), (true, ⟨false, 50332877158289610⟩)], [(true, ⟨false, 50170439958532132⟩), (true, ⟨false, 50089221358653393⟩), (true, ⟨false, 50048612058714024⟩), (true, ⟨false, 50028307408744339⟩), (true, ⟨false, 50018155083759497⟩), (true, ⟨false, 50013078921267076⟩), (true, ⟨false, 49993086574263233⟩)], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p42_271 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_272 : SlimCountTreeJ := .split 2 t_bn_p42_270 t_bn_p42_271

private theorem ok_bn_p42_272 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_272 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_270 ok_bn_p42_271

private def t_bn_p42_273 : SlimCountTreeJ := .split 1 t_bn_p42_269 t_bn_p42_272

private theorem ok_bn_p42_273 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨452586, 4000000⟩, lamU := ⟨678879, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨678879, 4000000⟩, lamU := ⟨905172, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_269 ok_bn_p42_272

private def t_bn_p42_274 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [], 0, true⟩)))

private theorem ok_bn_p42_274 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_274 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_275 : SlimCountTreeJ := .split 3 t_bn_p42_273 t_bn_p42_274

private theorem ok_bn_p42_275 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_275 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_273 ok_bn_p42_274

private def t_bn_p42_276 : SlimCountTreeJ := .split 1 t_bn_p42_268 t_bn_p42_275

private theorem ok_bn_p42_276 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_276 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨226293, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 2000000⟩, lamU := ⟨452586, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_268 ok_bn_p42_275

private def t_bn_p42_277 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_277 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_277 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_278 : SlimCountTreeJ := .split 3 t_bn_p42_276 t_bn_p42_277

private theorem ok_bn_p42_278 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_278 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_276 ok_bn_p42_277

private def t_bn_p42_279 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 53764749587166542⟩), (false, ⟨false, 52224679530764487⟩), (false, ⟨false, 51454644502563460⟩), (false, ⟨false, 51406517313300895⟩), (false, ⟨false, 51400501414643074⟩), (true, ⟨false, 12320560451216437⟩), (true, ⟨false, 11935542937115923⟩), (true, ⟨false, 11743034180065666⟩), (true, ⟨false, 11694906990803101⟩), (true, ⟨false, 11670843396171819⟩), (true, ⟨false, 11658811598856178⟩)], [(false, ⟨false, 50896857898883661⟩), (false, ⟨false, 50770947019943808⟩), (false, ⟨false, 50739469300208844⟩), (false, ⟨false, 50731599870275103⟩), (false, ⟨false, 50727665155308232⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p42_279 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ } t_bn_p42_279 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_280 : SlimCountTreeJ := .split 1 t_bn_p42_278 t_bn_p42_279

private theorem ok_bn_p42_280 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 7
      spec_bn_p42.rootBoxShift t_bn_p42_280 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨226293, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨226293, 1000000⟩, lamU := ⟨452586, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨79169, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p42_278 ok_bn_p42_279

private def t_bn_p42_281 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_281 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 8
      spec_bn_p42.rootBoxShift t_bn_p42_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_282 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_282 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 9
      spec_bn_p42.rootBoxShift t_bn_p42_282 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_283 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_283 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 10
      spec_bn_p42.rootBoxShift t_bn_p42_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_284 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_284 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 11
      spec_bn_p42.rootBoxShift t_bn_p42_284 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_285 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_285 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 12
      spec_bn_p42.rootBoxShift t_bn_p42_285 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_286 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_286 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 13
      spec_bn_p42.rootBoxShift t_bn_p42_286 = true := by
  prawitz_kernel_rfl

private def t_bn_p42_287 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p42_287 :
    checkJointSubtreeFast sqN_bn_p42 rc0_bn_p42 spec_bn_p42 14
      spec_bn_p42.rootBoxShift t_bn_p42_287 = true := by
  prawitz_kernel_rfl

private def roots_bn_p42 : List SlimCountTreeJ :=
  [t_bn_p42_1, t_bn_p42_2, t_bn_p42_3, t_bn_p42_4, t_bn_p42_5, t_bn_p42_36, t_bn_p42_267, t_bn_p42_280, t_bn_p42_281, t_bn_p42_282, t_bn_p42_283, t_bn_p42_284, t_bn_p42_285, t_bn_p42_286, t_bn_p42_287]

private theorem roots_bn_p42_ok :
    checkJointCountForestFast spec_bn_p42 roots_bn_p42 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p42_eq rc0_bn_p42_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p42_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p42_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p42_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p42_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p42_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p42_36
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p42_267
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p42_280
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p42_281
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p42_282
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p42_283
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p42_284
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p42_285
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p42_286
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p42_287
    (by decide))))))))))))))))

theorem bn_p42_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p42 P H) :
    Real.sqrt (spec_bn_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p42.n H - gaussianCDF (H / Real.sqrt (spec_bn_p42.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p42_ok

end BerryEsseen.Data.Finite12To14.N14

end
