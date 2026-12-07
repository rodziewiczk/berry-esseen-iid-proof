module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p42 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    lamMax := ⟨35943, 125000⟩, d0 := ⟨20751, 200000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨391651, 1000000⟩, outer1 := ⟨123823, 250000⟩,
    hMinus := ⟨378443, 250000⟩, hPlus := ⟨378443, 250000⟩,
    dCap := ⟨457701, 500000⟩,
    bCharge := ⟨3, 100000⟩, gCharge := ⟨220561, 25000⟩, hCharge := ⟨1591711, 500000⟩,
    gapA := ⟨625327, 1000000⟩, gapB := ⟨229619, 250000⟩,
    quads := [
    { a := ⟨false, 350479, 500000⟩, fPlus := ⟨false, 37643, 125000⟩, fMinus := ⟨false, 511419, 1000000⟩, qBudget := ⟨440837, 1000000⟩ },
    { a := ⟨false, 758353, 1000000⟩, fPlus := ⟨false, 37643, 125000⟩, fMinus := ⟨false, 511419, 1000000⟩, qBudget := ⟨131523, 250000⟩ },
    { a := ⟨false, 701203, 1000000⟩, fPlus := ⟨false, 75271, 250000⟩, fMinus := ⟨false, 102317, 200000⟩, qBudget := ⟨110271, 250000⟩ },
    { a := ⟨false, 94829, 125000⟩, fPlus := ⟨false, 75271, 250000⟩, fMinus := ⟨false, 102317, 200000⟩, qBudget := ⟨131589, 250000⟩ },
    { a := ⟨false, 289919, 500000⟩, fPlus := ⟨false, 747, 2500⟩, fMinus := ⟨false, 517851, 1000000⟩, qBudget := ⟨450413, 1000000⟩ },
    { a := ⟨false, 5037, 8000⟩, fPlus := ⟨false, 747, 2500⟩, fMinus := ⟨false, 517851, 1000000⟩, qBudget := ⟨268161, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 429, 5000⟩, ⟨false, 199937, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p42 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p42_eq :
    sqN_b0_p42 = sqrtCheckedF (DInterval.ofNat spec_b0_p42.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p42 : ProbSlabCache :=
  { n := 14, pL := ⟨42, 100⟩, pU := ⟨43, 100⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 562071609876050⟩), (⟨false, 4653388956562682⟩, ⟨false, 5698243217364096⟩), (⟨false, 22817933567706459⟩, ⟨false, 26821041350696502⟩), (⟨false, 68854115327114208⟩, ⟨false, 77688533567534708⟩), (⟨false, 142842090130372633⟩, ⟨false, 154707338397418807⟩), (⟨false, 215516135986177026⟩, ⟨false, 224058903885917100⟩), (⟨false, 243374326634700261⟩, ⟨false, 243887740830916182⟩), (⟨false, 201413235835612944⟩, ⟨false, 210256871356519416⟩), (⟨false, 127619593395840546⟩, ⟨false, 138787978680510159⟩), (⟨false, 61609458880749780⟩, ⟨false, 69799802143415344⟩), (⟨false, 22306873043030576⟩, ⟨false, 26327995545323472⟩), (⟨false, 5873910142992164⟩, ⟨false, 7222352844969080⟩), (⟨false, 1063380284507177⟩, ⟨false, 1362110404972317⟩), (⟨false, 118466769096284⟩, ⟨false, 158085688026476⟩), (⟨false, 6127591504980⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 562071609876050⟩, ⟨false, 6260314827240146⟩, ⟨false, 33081356177936648⟩, ⟨false, 110769889745471356⟩, ⟨false, 265477228142890163⟩, ⟨false, 489536132028807263⟩, ⟨false, 732910458663510527⟩, ⟨false, 934323694499126903⟩, ⟨false, 1061943287894970452⟩, ⟨false, 1123552746775722234⟩, ⟨false, 1145859619818753811⟩, ⟨false, 1151733529961746339⟩, ⟨false, 1152796910246253607⟩, ⟨false, 1152915377015349919⟩, ⟨false, 1152921504606854900⟩],
    cdfMidTbl := [⟨⟨false, 497908528817747⟩, ⟨false, 497908528817748⟩⟩, ⟨⟨false, 5650179392236167⟩, ⟨false, 5650179392236196⟩⟩, ⟨⟨false, 30403480714311584⟩, ⟨false, 30403480714311795⟩⟩, ⟨⟨false, 103587154188273908⟩, ⟨false, 103587154188274483⟩⟩, ⟨⟨false, 252340925271218936⟩, ⟨false, 252340925271220512⟩⟩, ⟨⟨false, 472237804263397324⟩, ⟨false, 472237804263400902⟩⟩, ⟨⟨false, 716036517928638058⟩, ⟨false, 716036517928644639⟩⟩, ⟨⟨false, 921978288478158778⟩, ⟨false, 921978288478168791⟩⟩, ⟨⟨false, 1055168890083556114⟩, ⟨false, 1055168890083569130⟩⟩, ⟨⟨false, 1120799041599258888⟩, ⟨false, 1120799041599273906⟩⟩, ⟨⟨false, 1145053662811583391⟩, ⟨false, 1145053662811599410⟩⟩, ⟨⟨false, 1151572691437820791⟩, ⟨false, 1151572691437837174⟩⟩, ⟨⟨false, 1152777294553538520⟩, ⟨false, 1152777294553554994⟩⟩, ⟨⟨false, 1152914272834255588⟩, ⟨false, 1152914272834272076⟩⟩, ⟨⟨false, 1152921504606840029⟩, ⟨false, 1152921504606856518⟩⟩] }

private theorem rc0_b0_p42_eq :
    rc0_b0_p42 = buildProbSlabCache spec_b0_p42.n
      spec_b0_p42.rootBoxShift.pL spec_b0_p42.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_1 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 0
      spec_b0_p42.rootBoxShift t_b0_p42_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_2 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 1
      spec_b0_p42.rootBoxShift t_b0_p42_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_3 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 2
      spec_b0_p42.rootBoxShift t_b0_p42_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_4 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 3
      spec_b0_p42.rootBoxShift t_b0_p42_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_5 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 4
      spec_b0_p42.rootBoxShift t_b0_p42_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_6 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p42_7 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_8 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5748290], [0, 0, 0, 6345452], [0, 0, 0, 6942614], [0, 0, 0, 7539776], [0, 0, 0, 8136938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 38199620410326202⟩), (false, ⟨false, 33920022561058693⟩), (false, ⟨false, 32850123098741815⟩), (false, ⟨false, 32315173367583376⟩), (false, ⟨false, 32047698502004157⟩), (false, ⟨false, 32014264143806754⟩), (false, ⟨false, 31997546964708053⟩), (false, ⟨false, 31989188375158702⟩), (true, ⟨false, 8559195698535018⟩), (true, ⟨false, 4279597849267509⟩), (true, ⟨false, 2139798924633754⟩), (true, ⟨false, 1872324059054534⟩), (true, ⟨false, 1738586626264924⟩), (true, ⟨false, 1734407331490248⟩)], [(false, ⟨false, 31401997459316822⟩), (false, ⟨false, 31255199730356352⟩), (false, ⟨false, 31181800865876117⟩), (false, ⟨false, 31163451149756058⟩), (false, ⟨false, 31154276291696028⟩), (false, ⟨false, 31149688862666013⟩), (false, ⟨false, 31147395148151006⟩), (false, ⟨false, 31146248290893502⟩), (false, ⟨false, 31145674862264750⟩), (true, ⟨false, 1517606415053967⟩), (true, ⟨false, 1463406185944896⟩), (true, ⟨false, 1456631157306262⟩), (false, ⟨false, 31139794978864462⟩), (false, ⟨false, 31136855037164318⟩), (false, ⟨false, 31135385066314246⟩), (false, ⟨false, 31134650080889210⟩), (false, ⟨false, 31134282588176692⟩), (true, ⟨false, 1453786174577148⟩), (true, ⟨false, 1453430551736008⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 27871298813722794⟩), (false, ⟨false, 23815790977458458⟩), (false, ⟨false, 22801914018392374⟩), (false, ⟨false, 22294975538859332⟩), (false, ⟨false, 22231608228917701⟩), (false, ⟨false, 22215766401432293⟩), (false, ⟨false, 22211805944560941⟩), (true, ⟨false, 18887517295138426⟩), (true, ⟨false, 14832009458874090⟩), (true, ⟨false, 13818132499808006⟩), (true, ⟨false, 13311194020274964⟩), (true, ⟨false, 13057724780508443⟩), (true, ⟨false, 12930990160625182⟩), (true, ⟨false, 12923069246882478⟩)], [(false, ⟨false, 22058585769350514⟩), (false, ⟨false, 21981975681745301⟩), (false, ⟨false, 21943670637942694⟩), (false, ⟨false, 21924518116041391⟩), (false, ⟨false, 21914941855090739⟩), (false, ⟨false, 21910153724615413⟩), (false, ⟨false, 21907759659377750⟩), (false, ⟨false, 21906562626758919⟩), (false, ⟨false, 21905964110449503⟩), (true, ⟨false, 12889529127753216⟩), (true, ⟨false, 12872759068188585⟩), (true, ⟨false, 12868566553297427⟩), (true, ⟨false, 12866470295851848⟩), (true, ⟨false, 12865422167129059⟩), (true, ⟨false, 12864898102767664⟩), (false, ⟨false, 21872437845304887⟩), (false, ⟨false, 21864056279018733⟩), (false, ⟨false, 21859865495875656⟩), (false, ⟨false, 21857770104304117⟩), (false, ⟨false, 21856722408518348⟩), (false, ⟨false, 21856198560625463⟩), (true, ⟨false, 12856740304017047⟩), (true, ⟨false, 12852661404641738⟩), (true, ⟨false, 12851641679797911⟩), (true, ⟨false, 12851131817375997⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_8 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_9 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17542977217119380⟩), (false, ⟨false, 13711559393858218⟩), (false, ⟨false, 13232632165950572⟩), (false, ⟨false, 13225148928014515⟩), (true, ⟨false, 29215838891741840⟩), (true, ⟨false, 25384421068480678⟩), (true, ⟨false, 24905493840573032⟩), (true, ⟨false, 24785762033596120⟩), (true, ⟨false, 24725896130107664⟩), (true, ⟨false, 24710929654235550⟩)], [(false, ⟨false, 13212082493024603⟩), (false, ⟨false, 13205549275529647⟩), (false, ⟨false, 13204732623342777⟩), (false, ⟨false, 13203920955605290⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p42_9 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_10 : SlimCountTreeJ := .split 2 t_b0_p42_8 t_b0_p42_9

private theorem ok_b0_p42_10 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_8 ok_b0_p42_9

private def t_b0_p42_11 : SlimCountTreeJ := .split 1 t_b0_p42_7 t_b0_p42_10

private theorem ok_b0_p42_11 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_7 ok_b0_p42_10

private def t_b0_p42_12 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p42_12 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_13 : SlimCountTreeJ := .split 3 t_b0_p42_11 t_b0_p42_12

private theorem ok_b0_p42_13 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_11 ok_b0_p42_12

private def t_b0_p42_14 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49083974245960626⟩), (false, ⟨false, 44097329690954605⟩), (false, ⟨false, 42850668552203099⟩), (false, ⟨false, 42539003267515222⟩), (false, ⟨false, 42519524187222229⟩), (false, ⟨false, 42509784647075733⟩), (false, ⟨false, 42504914877002485⟩), (true, ⟨false, 9973289110012042⟩), (true, ⟨false, 4986644555006021⟩), (true, ⟨false, 2493322277503010⟩), (true, ⟨false, 2473843197210017⟩), (true, ⟨false, 2464103657063521⟩), (true, ⟨false, 2459233886990273⟩)], [(false, ⟨false, 41656357441739009⟩), (false, ⟨false, 41444218082923140⟩), (false, ⟨false, 41338148403515205⟩), (false, ⟨false, 41285113563811238⟩), (false, ⟨false, 41258596143959254⟩), (false, ⟨false, 41245337434033262⟩), (false, ⟨false, 41238708079070266⟩), (false, ⟨false, 41235393401588768⟩), (false, ⟨false, 41233736062848019⟩), (false, ⟨false, 41232907393477645⟩), (true, ⟨false, 2151829651116488⟩), (true, ⟨false, 2074978592148042⟩), (true, ⟨false, 2036553062663819⟩), (true, ⟨false, 2017340297921707⟩), (true, ⟨false, 2007733915550651⟩), (true, ⟨false, 2002930724365123⟩), (true, ⟨false, 2000529128772359⟩), (true, ⟨false, 1999328330975977⟩), (true, ⟨false, 1998727932077786⟩), (false, ⟨false, 41199747670703753⟩), (false, ⟨false, 41183167809316807⟩), (false, ⟨false, 41174877878623334⟩), (false, ⟨false, 41170732913276597⟩), (false, ⟨false, 41168660430603229⟩), (false, ⟨false, 41167624189266545⟩), (false, ⟨false, 41167106068598203⟩), (true, ⟨false, 1983112870108428⟩), (true, ⟨false, 1981160987362258⟩), (true, ⟨false, 1980185045989173⟩), (true, ⟨false, 1979697075302630⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 24 (.active ⟨[0, 0, 0, 2013625], [0, 0, 0, 2150343], [0, 0, 0, 2287061], [0, 0, 0, 2423780], [0, 0, 0, 2560498]⟩) (.active ⟨[0, 0, 0, 1114112], [0, 0, 0, 977393], [0, 0, 0, 840675], [0, 0, 0, 703957], [0, 0, 0, 567238]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p42_14 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_15 : SlimCountTreeJ := .split 1 t_b0_p42_13 t_b0_p42_14

private theorem ok_b0_p42_15 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_13 ok_b0_p42_14

private def t_b0_p42_16 : SlimCountTreeJ := .split 3 t_b0_p42_6 t_b0_p42_15

private theorem ok_b0_p42_16 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 5
      spec_b0_p42.rootBoxShift t_b0_p42_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_6 ok_b0_p42_15

private def t_b0_p42_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p42_17 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_18 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63622030700043831⟩), (false, ⟨false, 60836727778540524⟩), (false, ⟨false, 59444076317788871⟩), (false, ⟨false, 59269994885194914⟩), (false, ⟨false, 59182954168897935⟩), (false, ⟨false, 59139433810749446⟩), (true, ⟨false, 33423635058039675⟩), (true, ⟨false, 27853029215033062⟩), (true, ⟨false, 25067726293529756⟩), (true, ⟨false, 24371400563153929⟩), (true, ⟨false, 24197319130559972⟩), (true, ⟨false, 24153798772411483⟩), (true, ⟨false, 24132038593337238⟩), (true, ⟨false, 24121158503800116⟩)], [(false, ⟨false, 59132368127602779⟩)], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p42_18 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_19 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p42_19 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_20 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63482537967490588⟩), (false, ⟨false, 60662361862848971⟩), (false, ⟨false, 59957317836688566⟩), (false, ⟨false, 59604795823608364⟩), (false, ⟨false, 59560730571973338⟩), (false, ⟨false, 59538697946155825⟩), (false, ⟨false, 59527681633247069⟩), (true, ⟨false, 33842113255699404⟩), (true, ⟨false, 28201761046416170⟩), (true, ⟨false, 25381584941774553⟩), (true, ⟨false, 25029062928694350⟩), (true, ⟨false, 24852801922154249⟩), (true, ⟨false, 24841785609245492⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38883985907204376⟩), (false, ⟨false, 38636637122165658⟩), (false, ⟨false, 38605718524035818⟩), (false, ⟨false, 38590259224970898⟩), (false, ⟨false, 38582529575438438⟩), (true, ⟨false, 28402907468855947⟩), (true, ⟨false, 27413512328701078⟩), (true, ⟨false, 26918814758623643⟩), (true, ⟨false, 26671465973584926⟩), (true, ⟨false, 26547791581065567⟩), (true, ⟨false, 26540061931533107⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63622030700043831⟩), (false, ⟨false, 60836727778540524⟩), (false, ⟨false, 59444076317788871⟩), (false, ⟨false, 59269994885194914⟩), (false, ⟨false, 59182954168897935⟩), (false, ⟨false, 59139433810749446⟩), (true, ⟨false, 33423635058039675⟩), (true, ⟨false, 27853029215033062⟩), (true, ⟨false, 25067726293529756⟩), (true, ⟨false, 24371400563153929⟩), (true, ⟨false, 24197319130559972⟩), (true, ⟨false, 24153798772411483⟩), (true, ⟨false, 24132038593337238⟩), (true, ⟨false, 24121158503800116⟩)], [(false, ⟨false, 59132368127602779⟩)], (.normalized 12 (.active ⟨[0, 0, 0, 30404586], [0, 0, 0, 29299957], [0, 0, 0, 28195328], [0, 0, 0, 27090699], [0, 0, 0, 25986070]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39256381570672590⟩), (false, ⟨false, 39009995000113520⟩), (false, ⟨false, 38886801714833985⟩), (false, ⟨false, 38825205072194217⟩), (false, ⟨false, 38817505491864246⟩), (true, ⟨false, 28030511805387733⟩), (true, ⟨false, 27044965523151453⟩), (true, ⟨false, 26552192382033313⟩), (true, ⟨false, 26305805811474243⟩), (true, ⟨false, 26182612526194708⟩), (true, ⟨false, 26121015883554941⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_b0_p42_20 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_21 : SlimCountTreeJ := .split 1 t_b0_p42_19 t_b0_p42_20

private theorem ok_b0_p42_21 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_19 ok_b0_p42_20

private def t_b0_p42_22 : SlimCountTreeJ := .split 3 t_b0_p42_18 t_b0_p42_21

private theorem ok_b0_p42_22 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_18 ok_b0_p42_21

private def t_b0_p42_23 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_23 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_24 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p42_24 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_25 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))) (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward))))

private theorem ok_b0_p42_25 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_26 : SlimCountTreeJ := .split 1 t_b0_p42_24 t_b0_p42_25

private theorem ok_b0_p42_26 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_24 ok_b0_p42_25

private def t_b0_p42_27 : SlimCountTreeJ := .split 3 t_b0_p42_23 t_b0_p42_26

private theorem ok_b0_p42_27 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_23 ok_b0_p42_26

private def t_b0_p42_28 : SlimCountTreeJ := .split 2 t_b0_p42_22 t_b0_p42_27

private theorem ok_b0_p42_28 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_22 ok_b0_p42_27

private def t_b0_p42_29 : SlimCountTreeJ := .split 1 t_b0_p42_17 t_b0_p42_28

private theorem ok_b0_p42_29 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_17 ok_b0_p42_28

private def t_b0_p42_30 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p42_30 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_30 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_31 : ProbSlabCache :=
  { n := 14, pL := ⟨84, 200⟩, pU := ⟨85, 200⟩,
    massTbl := [(⟨false, 497908528817747⟩, ⟨false, 562071609876050⟩), (⟨false, 5152270863418420⟩, ⟨false, 5698243217364096⟩), (⟨false, 24753301322075417⟩, ⟨false, 26821041350696502⟩), (⟨false, 73183673473962324⟩, ⟨false, 77688533567534708⟩), (⟨false, 148753771082945028⟩, ⟨false, 154707338397418807⟩), (⟨false, 219896878992178388⟩, ⟨false, 224058903885917100⟩), (⟨false, 243374326634700261⟩, ⟨false, 243798713665243737⟩), (⟨false, 201413235835612944⟩, ⟨false, 205941770549524152⟩), (⟨false, 127619593395840546⟩, ⟨false, 133190601605400339⟩), (⟨false, 61609458880749780⟩, ⟨false, 65630151515704776⟩), (⟨false, 22306873043030576⟩, ⟨false, 24254621212325504⟩), (⟨false, 5873910142992164⟩, ⟨false, 6519028626237764⟩), (⟨false, 1063380284507177⟩, ⟨false, 1204603115717820⟩), (⟨false, 118466769096284⟩, ⟨false, 136978280717082⟩), (⟨false, 6127591504980⟩, ⟨false, 7231772584442⟩)],
    cumHiTbl := [⟨false, 562071609876050⟩, ⟨false, 6260314827240146⟩, ⟨false, 33081356177936648⟩, ⟨false, 110769889745471356⟩, ⟨false, 265477228142890163⟩, ⟨false, 489536132028807263⟩, ⟨false, 732910458663510527⟩, ⟨false, 934323694499126903⟩, ⟨false, 1061943287894970452⟩, ⟨false, 1123552746775722234⟩, ⟨false, 1145859619818753811⟩, ⟨false, 1151733529961746339⟩, ⟨false, 1152796910246253607⟩, ⟨false, 1152915377015349919⟩, ⟨false, 1152921504606854900⟩],
    cdfMidTbl := [⟨⟨false, 529087595687676⟩, ⟨false, 529087595687678⟩⟩, ⟨⟨false, 5948227212125076⟩, ⟨false, 5948227212125106⟩⟩, ⟨⟨false, 31718464738776512⟩, ⟨false, 31718464738776724⟩⟩, ⟨⟨false, 107132666331921108⟩, ⟨false, 107132666331921684⟩⟩, ⟨⟨false, 258858857632413917⟩, ⟨false, 258858857632415494⟩⟩, ⟨⟨false, 480865146201965403⟩, ⟨false, 480865146201968982⟩⟩, ⟨⟨false, 724495423917903516⟩, ⟨false, 724495423917910098⟩⟩, ⟨⟨false, 928198661686578732⟩, ⟨false, 928198661686588746⟩⟩, ⟨⟨false, 1058599597985463984⟩, ⟨false, 1058599597985477001⟩⟩, ⟨⟨false, 1122200631851297448⟩, ⟨false, 1122200631851312467⟩⟩, ⟨⟨false, 1145465945105249217⟩, ⟨false, 1145465945105266238⟩⟩, ⟨⟨false, 1151655379091739517⟩, ⟨false, 1151655379091756902⟩⟩, ⟨⟨false, 1152787429247277182⟩, ⟨false, 1152787429247294749⟩⟩, ⟨⟨false, 1152914846147900474⟩, ⟨false, 1152914846147918055⟩⟩, ⟨⟨false, 1152921504606838425⟩, ⟨false, 1152921504606856008⟩⟩] }

private theorem pc_b0_p42_31_eq :
    pc_b0_p42_31 = buildProbSlabCache spec_b0_p42.n ⟨84, 200⟩ ⟨85, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_32 : ProbSlabCache :=
  { n := 14, pL := ⟨85, 200⟩, pU := ⟨86, 200⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 497908528817748⟩), (⟨false, 4653388956562682⟩, ⟨false, 5152270863418448⟩), (⟨false, 22817933567706459⟩, ⟨false, 24753301322075599⟩), (⟨false, 68854115327114208⟩, ⟨false, 73183673473962688⟩), (⟨false, 142842090130372633⟩, ⟨false, 148753771082946029⟩), (⟨false, 215516135986177026⟩, ⟨false, 219896878992180390⟩), (⟨false, 243798713665240734⟩, ⟨false, 243887740830916182⟩), (⟨false, 205941770549520720⟩, ⟨false, 210256871356519416⟩), (⟨false, 133190601605397336⟩, ⟨false, 138787978680510159⟩), (⟨false, 65630151515702774⟩, ⟨false, 69799802143415344⟩), (⟨false, 24254621212324503⟩, ⟨false, 26327995545323472⟩), (⟨false, 6519028626237400⟩, ⟨false, 7222352844969080⟩), (⟨false, 1204603115717729⟩, ⟨false, 1362110404972317⟩), (⟨false, 136978280717068⟩, ⟨false, 158085688026476⟩), (⟨false, 7231772584441⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 497908528817748⟩, ⟨false, 5650179392236196⟩, ⟨false, 30403480714311795⟩, ⟨false, 103587154188274483⟩, ⟨false, 252340925271220512⟩, ⟨false, 472237804263400902⟩, ⟨false, 716036517928644639⟩, ⟨false, 921978288478168791⟩, ⟨false, 1055168890083569130⟩, ⟨false, 1120799041599273906⟩, ⟨false, 1145053662811599410⟩, ⟨false, 1151572691437837174⟩, ⟨false, 1152777294553554994⟩, ⟨false, 1152914272834272076⟩, ⟨false, 1152921504606856518⟩],
    cdfMidTbl := [⟨⟨false, 468442849408253⟩, ⟨false, 468442849408255⟩⟩, ⟨⟨false, 5365613947588859⟩, ⟨false, 5365613947588889⟩⟩, ⟨⟨false, 29135071046399919⟩, ⟨false, 29135071046400131⟩⟩, ⟨⟨false, 100132052075163163⟩, ⟨false, 100132052075163739⟩⟩, ⟨⟨false, 245923887572000693⟩, ⟨false, 245923887572002270⟩⟩, ⟨⟨false, 463656672462473545⟩, ⟨false, 463656672462477124⟩⟩, ⟨⟨false, 707536407503548678⟩, ⟨false, 707536407503555260⟩⟩, ⟨⟨false, 915663342959687806⟩, ⟨false, 915663342959697820⟩⟩, ⟨⟨false, 1051650210722242615⟩, ⟨false, 1051650210722255632⟩⟩, ⟨⟨false, 1119346730045085025⟩, ⟨false, 1119346730045100044⟩⟩, ⟨⟨false, 1144622068045534562⟩, ⟨false, 1144622068045551583⟩⟩, ⟨⟨false, 1151485240412468718⟩, ⟨false, 1151485240412486467⟩⟩, ⟨⟨false, 1152766465821579820⟩, ⟨false, 1152766465821597660⟩⟩, ⟨⟨false, 1152913653960617774⟩, ⟨false, 1152913653960635628⟩⟩, ⟨⟨false, 1152921504606835955⟩, ⟨false, 1152921504606853811⟩⟩] }

private theorem pc_b0_p42_32_eq :
    pc_b0_p42_32 = buildProbSlabCache spec_b0_p42.n ⟨85, 200⟩ ⟨86, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_33 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 75400175762530811⟩), (false, ⟨false, 72707312342440425⟩), (false, ⟨false, 72370704414929126⟩), (false, ⟨false, 72328628423990213⟩), (false, ⟨false, 72307590428520757⟩), (true, ⟨false, 86420835735685714⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20512265], [0, 0, 0, 19396510], [0, 0, 0, 18280754], [0, 0, 0, 17164998], [0, 0, 0, 16049242]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p42_33 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_34 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75522351778708007⟩), (false, ⟨false, 72825124929468435⟩), (false, ⟨false, 72487971573313488⟩), (false, ⟨false, 72319394895236015⟩), (false, ⟨false, 72277250725716646⟩), (false, ⟨false, 72256178640956962⟩), (true, ⟨false, 86403382019088972⟩), (true, ⟨false, 86234805341011498⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20428169], [0, 0, 0, 19320301], [0, 0, 0, 18212433], [0, 0, 0, 17104564], [0, 0, 0, 15996696]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩)))))))

private theorem ok_b0_p42_34 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_35 : SlimCountTreeJ := .split 0 t_b0_p42_33 t_b0_p42_34

private theorem ok_b0_p42_35 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_35 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_31_eq pc_b0_p42_32_eq ok_b0_p42_33 ok_b0_p42_34

private def t_b0_p42_36 : SlimCountTreeJ := .split 1 t_b0_p42_30 t_b0_p42_35

private theorem ok_b0_p42_36 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_30 ok_b0_p42_35

private def t_b0_p42_37 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 32476374], [0, 0, 0, 30155877], [0, 0, 0, 27835381], [0, 0, 0, 25514884], [0, 0, 0, 23194388]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 91461963937964164⟩), (false, ⟨false, 84928966513823866⟩), (false, ⟨false, 84520654174815097⟩), (false, ⟨false, 84316498005310712⟩), (false, ⟨false, 84214419920558520⟩), (true, ⟨false, 95177937710777880⟩), (true, ⟨false, 91911438998707731⟩), (true, ⟨false, 90278189642672656⟩), (true, ⟨false, 89461564964655119⟩), (true, ⟨false, 89257408795150734⟩), (true, ⟨false, 89155330710398542⟩), (true, ⟨false, 89129811189210494⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 32929706], [0, 0, 0, 30620474], [0, 0, 0, 28311242], [0, 0, 0, 26002009], [0, 0, 0, 23692777]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p42_37 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_38 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18142277], [0, 0, 0, 16982029], [0, 0, 0, 15821781], [0, 0, 0, 14661532], [0, 0, 0, 13501284]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18168657], [0, 0, 0, 17012335], [0, 0, 0, 15856013], [0, 0, 0, 14699692], [0, 0, 0, 13543370]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15866024], [0, 0, 0, 14285783], [0, 0, 0, 12705541], [0, 0, 0, 11125300], [0, 0, 0, 9545059]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩)))

private theorem ok_b0_p42_38 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_39 : SlimCountTreeJ := .split 3 t_b0_p42_37 t_b0_p42_38

private theorem ok_b0_p42_39 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_37 ok_b0_p42_38

private def t_b0_p42_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p42_40 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_40 = true := by
  prawitz_kernel_rfl

private def pc_b0_p42_41 : ProbSlabCache :=
  { n := 14, pL := ⟨170, 400⟩, pU := ⟨171, 400⟩,
    massTbl := [(⟨false, 468442849408253⟩, ⟨false, 497908528817748⟩), (⟨false, 4897171098180606⟩, ⟨false, 5152270863418448⟩), (⟨false, 23769457098811060⟩, ⟨false, 24753301322075599⟩), (⟨false, 70996981028763244⟩, ⟨false, 73183673473962688⟩), (⟨false, 145791835496837530⟩, ⟨false, 148753771082946029⟩), (⟨false, 217732784890472852⟩, ⟨false, 219896878992180390⟩), (⟨false, 243798713665240734⟩, ⟨false, 243879735041078136⟩), (⟨false, 205941770549520720⟩, ⟨false, 208126935456142560⟩), (⟨false, 133190601605397336⟩, ⟨false, 135986867762557812⟩), (⟨false, 65630151515702774⟩, ⟨false, 67696519322844412⟩), (⟨false, 24254621212324503⟩, ⟨false, 25275338000451539⟩), (⟨false, 6519028626237400⟩, ⟨false, 6863172366934884⟩), (⟨false, 1204603115717729⟩, ⟨false, 1281225409111193⟩), (⟨false, 136978280717068⟩, ⟨false, 147188139037968⟩), (⟨false, 7231772584441⟩, ⟨false, 7850646218183⟩)],
    cumHiTbl := [⟨false, 497908528817748⟩, ⟨false, 5650179392236196⟩, ⟨false, 30403480714311795⟩, ⟨false, 103587154188274483⟩, ⟨false, 252340925271220512⟩, ⟨false, 472237804263400902⟩, ⟨false, 716036517928644639⟩, ⟨false, 921978288478168791⟩, ⟨false, 1055168890083569130⟩, ⟨false, 1120799041599273906⟩, ⟨false, 1145053662811599410⟩, ⟨false, 1151572691437837174⟩, ⟨false, 1152777294553554994⟩, ⟨false, 1152914272834272076⟩, ⟨false, 1152921504606856518⟩],
    cdfMidTbl := [⟨⟨false, 482967068981087⟩, ⟨false, 482967068981088⟩⟩, ⟨⟨false, 5506245472719003⟩, ⟨false, 5506245472719032⟩⟩, ⟨⟨false, 29763536500791105⟩, ⟨false, 29763536500791316⟩⟩, ⟨⟨false, 101848383913188561⟩, ⟨false, 101848383913189136⟩⟩, ⟨⟨false, 249119768795488239⟩, ⟨false, 249119768795489815⟩⟩, ⟨⟨false, 467941303631498345⟩, ⟨false, 467941303631501923⟩⟩, ⟨⟨false, 711791445393193814⟩, ⟨false, 711791445393200395⟩⟩, ⟨⟨false, 918832586608851134⟩, ⟨false, 918832586608861147⟩⟩, ⟨⟨false, 1053420605149637945⟩, ⟨false, 1053420605149650961⟩⟩, ⟨⟨false, 1120079304238103429⟩, ⟨false, 1120079304238118447⟩⟩, ⟨⟨false, 1144840324269875453⟩, ⟨false, 1144840324269891472⟩⟩, ⟨⟨false, 1151529575868872693⟩, ⟨false, 1151529575868889076⟩⟩, ⟨⟨false, 1152771969548207137⟩, ⟨false, 1152771969548223611⟩⟩, ⟨⟨false, 1152913969295032353⟩, ⟨false, 1152913969295048841⟩⟩, ⟨⟨false, 1152921504606838671⟩, ⟨false, 1152921504606855160⟩⟩] }

private theorem pc_b0_p42_41_eq :
    pc_b0_p42_41 = buildProbSlabCache spec_b0_p42.n ⟨170, 400⟩ ⟨171, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p42_42 : ProbSlabCache :=
  { n := 14, pL := ⟨171, 400⟩, pU := ⟨172, 400⟩,
    massTbl := [(⟨false, 440603273295803⟩, ⟨false, 468442849408255⟩), (⟨false, 4653388956562682⟩, ⟨false, 4897171098180634⟩), (⟨false, 22817933567706459⟩, ⟨false, 23769457098811242⟩), (⟨false, 68854115327114208⟩, ⟨false, 70996981028763608⟩), (⟨false, 142842090130372633⟩, ⟨false, 145791835496838531⟩), (⟨false, 215516135986177026⟩, ⟨false, 217732784890474854⟩), (⟨false, 243873522300146739⟩, ⟨false, 243887740830916182⟩), (⟨false, 208126935456139128⟩, ⟨false, 210256871356519416⟩), (⟨false, 135986867762554809⟩, ⟨false, 138787978680510159⟩), (⟨false, 67696519322842410⟩, ⟨false, 69799802143415344⟩), (⟨false, 25275338000449537⟩, ⟨false, 26327995545323472⟩), (⟨false, 6863172366934156⟩, ⟨false, 7222352844969080⟩), (⟨false, 1281225409111102⟩, ⟨false, 1362110404972317⟩), (⟨false, 147188139037954⟩, ⟨false, 158085688026476⟩), (⟨false, 7850646218181⟩, ⟨false, 8518401735763⟩)],
    cumHiTbl := [⟨false, 468442849408255⟩, ⟨false, 5365613947588889⟩, ⟨false, 29135071046400131⟩, ⟨false, 100132052075163739⟩, ⟨false, 245923887572002270⟩, ⟨false, 463656672462477124⟩, ⟨false, 707536407503555260⟩, ⟨false, 915663342959697820⟩, ⟨false, 1051650210722255632⟩, ⟨false, 1119346730045100044⟩, ⟨false, 1144622068045551583⟩, ⟨false, 1151485240412486467⟩, ⟨false, 1152766465821597660⟩, ⟨false, 1152913653960635628⟩, ⟨false, 1152921504606853811⟩],
    cdfMidTbl := [⟨⟨false, 454325091714019⟩, ⟨false, 454325091714020⟩⟩, ⟨⟨false, 5228218068542715⟩, ⟨false, 5228218068542744⟩⟩, ⟨⟨false, 28517921332961943⟩, ⟨false, 28517921332962063⟩⟩, ⟨⟨false, 98437993277782859⟩, ⟨false, 98437993277783343⟩⟩, ⟨⟨false, 242753327767831581⟩, ⟨false, 242753327767833066⟩⟩, ⟨⟨false, 459384223741952209⟩, ⟨false, 459384223741955696⟩⟩, ⟨⟨false, 703271742294874453⟩, ⟨false, 703271742294880943⟩⟩, ⟨⟨false, 912470664117073333⟩, ⟨false, 912470664117083255⟩⟩, ⟨⟨false, 1049857592808292540⟩, ⟨false, 1049857592808305465⟩⟩, ⟨⟨false, 1118601161796022176⟩, ⟨false, 1118601161796037103⟩⟩, ⟨⟨false, 1144398803111985693⟩, ⟨false, 1144398803112001621⟩⟩, ⟨⟨false, 1151439655287339053⟩, ⟨false, 1151439655287355709⟩⟩, ⟨⟨false, 1152760777987637909⟩, ⟨false, 1152760777987654656⟩⟩, ⟨⟨false, 1152913326409183933⟩, ⟨false, 1152913326409200708⟩⟩, ⟨⟨false, 1152921504606837932⟩, ⟨false, 1152921504606854709⟩⟩] }

private theorem pc_b0_p42_42_eq :
    pc_b0_p42_42 = buildProbSlabCache spec_b0_p42.n ⟨171, 400⟩ ⟨172, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p42_43 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [10], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p42_43 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_41 spec_b0_p42 6
      { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_44 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22831764], [0, 0, 0, 21689473], [0, 0, 0, 20547183], [0, 0, 0, 19404892], [0, 0, 0, 18262601]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 10933862], [0, 0, 0, 10543183], [0, 0, 0, 10152504], [0, 0, 0, 9761824], [0, 0, 0, 9371145]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7691514], [0, 0, 0, 7416478], [0, 0, 0, 7141442], [0, 0, 0, 6866407], [0, 0, 0, 6591371]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩))))

private theorem ok_b0_p42_44 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_42 spec_b0_p42 6
      { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_45 : SlimCountTreeJ := .split 0 t_b0_p42_43 t_b0_p42_44

private theorem ok_b0_p42_45 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_45 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨170, 400⟩, pU := ⟨171, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨171, 400⟩, pU := ⟨172, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_41_eq pc_b0_p42_42_eq ok_b0_p42_43 ok_b0_p42_44

private def t_b0_p42_46 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23049737], [0, 0, 0, 20765156], [0, 0, 0, 18480575], [0, 0, 0, 16195994], [0, 0, 0, 13911412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p42_46 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨35943, 2000000⟩, lamU := ⟨71886, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_47 : SlimCountTreeJ := .split 1 t_b0_p42_45 t_b0_p42_46

private theorem ok_b0_p42_47 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨35943, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨35943, 2000000⟩, lamU := ⟨71886, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_45 ok_b0_p42_46

private def t_b0_p42_48 : SlimCountTreeJ := .split 3 t_b0_p42_40 t_b0_p42_47

private theorem ok_b0_p42_48 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_40 ok_b0_p42_47

private def t_b0_p42_49 : SlimCountTreeJ := .split 0 t_b0_p42_39 t_b0_p42_48

private theorem ok_b0_p42_49 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_49 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_31_eq pc_b0_p42_32_eq ok_b0_p42_39 ok_b0_p42_48

private def t_b0_p42_50 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22563724], [0, 0, 0, 20983483], [0, 0, 0, 19403241], [0, 0, 0, 17823000], [0, 0, 0, 16242759]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11414893], [0, 0, 0, 10299137], [0, 0, 0, 9183382], [0, 0, 0, 8067626], [0, 0, 0, 6951870]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 23764135], [0, 0, 0, 21473576], [0, 0, 0, 19183018], [0, 0, 0, 16892459], [0, 0, 0, 14601901]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 32507947], [0, 0, 0, 30217388], [0, 0, 0, 27926830], [0, 0, 0, 25636271], [0, 0, 0, 23345713]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 22433222], [0, 0, 0, 20868740], [0, 0, 0, 19304257], [0, 0, 0, 17739775], [0, 0, 0, 16175293]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))))))

private theorem ok_b0_p42_50 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_51 : SlimCountTreeJ := .split 1 t_b0_p42_49 t_b0_p42_50

private theorem ok_b0_p42_51 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨35943, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 1000000⟩, lamU := ⟨71886, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_49 ok_b0_p42_50

private def t_b0_p42_52 : SlimCountTreeJ := .split 3 t_b0_p42_36 t_b0_p42_51

private theorem ok_b0_p42_52 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_36 ok_b0_p42_51

private def t_b0_p42_53 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 35776439], [0, 0, 0, 34211957], [0, 0, 0, 32647475], [0, 0, 0, 31082993], [0, 0, 0, 29518510]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p42_53 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_54 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21190452], [0, 0, 0, 20074696], [0, 0, 0, 18958940], [0, 0, 0, 17843184], [0, 0, 0, 16727429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21099845], [0, 0, 0, 19995216], [0, 0, 0, 18890587], [0, 0, 0, 17785959], [0, 0, 0, 16681330]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_b0_p42_54 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_55 : SlimCountTreeJ := .split 1 t_b0_p42_53 t_b0_p42_54

private theorem ok_b0_p42_55 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_53 ok_b0_p42_54

private def t_b0_p42_56 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23173000], [0, 0, 0, 21592758], [0, 0, 0, 20012517], [0, 0, 0, 18432276], [0, 0, 0, 16852035]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16923049], [0, 0, 0, 15342808], [0, 0, 0, 13762566], [0, 0, 0, 12182325], [0, 0, 0, 10602084]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23024626], [0, 0, 0, 21460143], [0, 0, 0, 19895661], [0, 0, 0, 18331179], [0, 0, 0, 16766697]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16836959], [0, 0, 0, 15272477], [0, 0, 0, 13707995], [0, 0, 0, 12143513], [0, 0, 0, 10579030]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16789236], [0, 0, 0, 14557724], [0, 0, 0, 12326213], [0, 0, 0, 10094701], [0, 0, 0, 7863189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_b0_p42_56 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_57 : SlimCountTreeJ := .split 3 t_b0_p42_55 t_b0_p42_56

private theorem ok_b0_p42_57 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_55 ok_b0_p42_56

private def t_b0_p42_58 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 20533533], [0, 0, 0, 19414466], [0, 0, 0, 18295399], [0, 0, 0, 17176333], [0, 0, 0, 16057266]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14861993], [0, 0, 0, 14053466], [0, 0, 0, 13244940], [0, 0, 0, 12436413], [0, 0, 0, 11627887]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15027373], [0, 0, 0, 14214903], [0, 0, 0, 13402432], [0, 0, 0, 12589962], [0, 0, 0, 11777492]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p42_58 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_59 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p42_59 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_60 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 28845366], [0, 0, 0, 27284966], [0, 0, 0, 25724566], [0, 0, 0, 24164167], [0, 0, 0, 22603767]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 6, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p42_60 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_61 : SlimCountTreeJ := .split 3 t_b0_p42_59 t_b0_p42_60

private theorem ok_b0_p42_61 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_59 ok_b0_p42_60

private def t_b0_p42_62 : SlimCountTreeJ := .split 0 t_b0_p42_58 t_b0_p42_61

private theorem ok_b0_p42_62 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_62 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_31_eq pc_b0_p42_32_eq ok_b0_p42_58 ok_b0_p42_61

private def t_b0_p42_63 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18479917], [0, 0, 0, 17669850], [0, 0, 0, 16859783], [0, 0, 0, 16049717], [0, 0, 0, 15239650]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_b0_p42_63 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_31 spec_b0_p42 6
      { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_64 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18381263], [0, 0, 0, 17579275], [0, 0, 0, 16777286], [0, 0, 0, 15975298], [0, 0, 0, 15173310]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 7, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) .leafJointInward)) (.split 3 (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) .leafJointInward)))

private theorem ok_b0_p42_64 :
    checkJointSubtreeFast sqN_b0_p42 pc_b0_p42_32 spec_b0_p42 6
      { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_65 : SlimCountTreeJ := .split 0 t_b0_p42_63 t_b0_p42_64

private theorem ok_b0_p42_65 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_65 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨84, 200⟩, pU := ⟨85, 200⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨85, 200⟩, pU := ⟨86, 200⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p42_31_eq pc_b0_p42_32_eq ok_b0_p42_63 ok_b0_p42_64

private def t_b0_p42_66 : SlimCountTreeJ := .split 1 t_b0_p42_62 t_b0_p42_65

private theorem ok_b0_p42_66 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨71886, 1000000⟩, lamU := ⟨107829, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨107829, 1000000⟩, lamU := ⟨143772, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_62 ok_b0_p42_65

private def t_b0_p42_67 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16631075], [0, 0, 0, 15050834], [0, 0, 0, 13470592], [0, 0, 0, 11890351], [0, 0, 0, 10310110]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16163575], [0, 0, 0, 15058946], [0, 0, 0, 13954317], [0, 0, 0, 12849688], [0, 0, 0, 11745060]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16542429], [0, 0, 0, 14977946], [0, 0, 0, 13413464], [0, 0, 0, 11848982], [0, 0, 0, 10284500]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16636249], [0, 0, 0, 14404738], [0, 0, 0, 12173226], [0, 0, 0, 9941715], [0, 0, 0, 7710203]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 16527018], [0, 0, 0, 14317760], [0, 0, 0, 12108502], [0, 0, 0, 9899244], [0, 0, 0, 7689987]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11886994], [0, 0, 0, 10283018], [0, 0, 0, 8679041], [0, 0, 0, 7075065], [0, 0, 0, 5471088]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_b0_p42_67 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_68 : SlimCountTreeJ := .split 3 t_b0_p42_66 t_b0_p42_67

private theorem ok_b0_p42_68 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_66 ok_b0_p42_67

private def t_b0_p42_69 : SlimCountTreeJ := .split 2 t_b0_p42_57 t_b0_p42_68

private theorem ok_b0_p42_69 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_57 ok_b0_p42_68

private def t_b0_p42_70 : SlimCountTreeJ := .split 1 t_b0_p42_52 t_b0_p42_69

private theorem ok_b0_p42_70 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_52 ok_b0_p42_69

private def t_b0_p42_71 : SlimCountTreeJ := .split 3 t_b0_p42_29 t_b0_p42_70

private theorem ok_b0_p42_71 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_29 ok_b0_p42_70

private def t_b0_p42_72 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49460614751006086⟩), (false, ⟨false, 44285649943477335⟩), (false, ⟨false, 43638779342536241⟩), (false, ⟨false, 43477061692300967⟩), (false, ⟨false, 43396202867183330⟩), (false, ⟨false, 43386095514043625⟩), (true, ⟨false, 10349929615057502⟩), (true, ⟨false, 5174964807528751⟩), (true, ⟨false, 3881223605646563⟩), (true, ⟨false, 3234353004705469⟩), (true, ⟨false, 3153494179587832⟩), (true, ⟨false, 3133279473308422⟩), (true, ⟨false, 3123172120168717⟩), (true, ⟨false, 3118118443598865⟩)], [(false, ⟨false, 42851669216781744⟩), (false, ⟨false, 42584456068150804⟩), (false, ⟨false, 42450849493835334⟩), (false, ⟨false, 42384046206677599⟩), (false, ⟨false, 42350644563098731⟩), (false, ⟨false, 42333943741309297⟩), (false, ⟨false, 42325593330414580⟩), (false, ⟨false, 42321418124967222⟩), (false, ⟨false, 42319330522243543⟩), (false, ⟨false, 42318286720881703⟩), (true, ⟨false, 3020677242236400⟩), (true, ⟨false, 2971956641555167⟩), (true, ⟨false, 2947596341214551⟩), (true, ⟨false, 2935416191044243⟩), (true, ⟨false, 2929326115959089⟩), (true, ⟨false, 2926281078416512⟩), (true, ⟨false, 2924758559645223⟩), (true, ⟨false, 2923997300259579⟩), (false, ⟨false, 42218049171352543⟩), (false, ⟨false, 42167930396587963⟩), (false, ⟨false, 42142871009205673⟩), (false, ⟨false, 42130341315514528⟩), (false, ⟨false, 42124076468668955⟩), (false, ⟨false, 42120944045246169⟩), (false, ⟨false, 42119377833534776⟩), (false, ⟨false, 42118594727679079⟩), (true, ⟨false, 2878309842443023⟩), (true, ⟨false, 2872598910215953⟩), (true, ⟨false, 2869743444102418⟩), (true, ⟨false, 2868315711045651⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49826957643003889⟩), (false, ⟨false, 44835164281474039⟩), (false, ⟨false, 43587215941091576⟩), (false, ⟨false, 42963241770900345⟩), (false, ⟨false, 42807248228352537⟩), (false, ⟨false, 42768249842715585⟩), (false, ⟨false, 42763375044510966⟩), (true, ⟨false, 9983586723059700⟩), (true, ⟨false, 4991793361529850⟩), (true, ⟨false, 2495896680764925⟩), (true, ⟨false, 2183909595669309⟩), (true, ⟨false, 2144911210032357⟩), (true, ⟨false, 2125412017213881⟩)], [(false, ⟨false, 42033374013369271⟩), (false, ⟨false, 41668373497798424⟩), (false, ⟨false, 41485873240013000⟩), (false, ⟨false, 41440248175566644⟩), (false, ⟨false, 41417435643343466⟩), (false, ⟨false, 41406029377231877⟩), (false, ⟨false, 41400326244176082⟩), (false, ⟨false, 41397474677648185⟩), (false, ⟨false, 41396048894384236⟩), (false, ⟨false, 41395336002752262⟩), (true, ⟨false, 1594059012910410⟩), (true, ⟨false, 1527639887372476⟩), (true, ⟨false, 1494430324603509⟩), (true, ⟨false, 1490279129257388⟩), (true, ⟨false, 1489241330420857⟩), (true, ⟨false, 1488722431002592⟩), (false, ⟨false, 41389273639147542⟩), (false, ⟨false, 41386242457345182⟩), (false, ⟨false, 41384726866444002⟩), (false, ⟨false, 41384347968718707⟩), (true, ⟨false, 1485814770004540⟩), (true, ⟨false, 1485451312379783⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49460614751006086⟩), (false, ⟨false, 44285649943477335⟩), (false, ⟨false, 43638779342536241⟩), (false, ⟨false, 43477061692300967⟩), (false, ⟨false, 43396202867183330⟩), (false, ⟨false, 43386095514043625⟩), (true, ⟨false, 10349929615057502⟩), (true, ⟨false, 5174964807528751⟩), (true, ⟨false, 3881223605646563⟩), (true, ⟨false, 3234353004705469⟩), (true, ⟨false, 3153494179587832⟩), (true, ⟨false, 3133279473308422⟩), (true, ⟨false, 3123172120168717⟩), (true, ⟨false, 3118118443598865⟩)], [(false, ⟨false, 42851669216781744⟩), (false, ⟨false, 42584456068150804⟩), (false, ⟨false, 42450849493835334⟩), (false, ⟨false, 42384046206677599⟩), (false, ⟨false, 42350644563098731⟩), (false, ⟨false, 42333943741309297⟩), (false, ⟨false, 42325593330414580⟩), (false, ⟨false, 42321418124967222⟩), (false, ⟨false, 42319330522243543⟩), (false, ⟨false, 42318286720881703⟩), (true, ⟨false, 3020677242236400⟩), (true, ⟨false, 2971956641555167⟩), (true, ⟨false, 2947596341214551⟩), (true, ⟨false, 2935416191044243⟩), (true, ⟨false, 2929326115959089⟩), (true, ⟨false, 2926281078416512⟩), (true, ⟨false, 2924758559645223⟩), (true, ⟨false, 2923997300259579⟩), (false, ⟨false, 42218049171352543⟩), (false, ⟨false, 42167930396587963⟩), (false, ⟨false, 42142871009205673⟩), (false, ⟨false, 42130341315514528⟩), (false, ⟨false, 42124076468668955⟩), (false, ⟨false, 42120944045246169⟩), (false, ⟨false, 42119377833534776⟩), (false, ⟨false, 42118594727679079⟩), (true, ⟨false, 2878309842443023⟩), (true, ⟨false, 2872598910215953⟩), (true, ⟨false, 2869743444102418⟩), (true, ⟨false, 2868315711045651⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49826957643003889⟩), (false, ⟨false, 44835164281474039⟩), (false, ⟨false, 43587215941091576⟩), (false, ⟨false, 42963241770900345⟩), (false, ⟨false, 42807248228352537⟩), (false, ⟨false, 42768249842715585⟩), (false, ⟨false, 42763375044510966⟩), (true, ⟨false, 9983586723059700⟩), (true, ⟨false, 4991793361529850⟩), (true, ⟨false, 2495896680764925⟩), (true, ⟨false, 2183909595669309⟩), (true, ⟨false, 2144911210032357⟩), (true, ⟨false, 2125412017213881⟩)], [(false, ⟨false, 42033374013369271⟩), (false, ⟨false, 41668373497798424⟩), (false, ⟨false, 41485873240013000⟩), (false, ⟨false, 41440248175566644⟩), (false, ⟨false, 41417435643343466⟩), (false, ⟨false, 41406029377231877⟩), (false, ⟨false, 41400326244176082⟩), (false, ⟨false, 41397474677648185⟩), (false, ⟨false, 41396048894384236⟩), (false, ⟨false, 41395336002752262⟩), (true, ⟨false, 1594059012910410⟩), (true, ⟨false, 1527639887372476⟩), (true, ⟨false, 1494430324603509⟩), (true, ⟨false, 1490279129257388⟩), (true, ⟨false, 1489241330420857⟩), (true, ⟨false, 1488722431002592⟩), (false, ⟨false, 41389273639147542⟩), (false, ⟨false, 41386242457345182⟩), (false, ⟨false, 41384726866444002⟩), (false, ⟨false, 41384347968718707⟩), (true, ⟨false, 1485814770004540⟩), (true, ⟨false, 1485451312379783⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p42_72 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_73 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49460614751006086⟩), (false, ⟨false, 44285649943477335⟩), (false, ⟨false, 43638779342536241⟩), (false, ⟨false, 43477061692300967⟩), (false, ⟨false, 43396202867183330⟩), (false, ⟨false, 43386095514043625⟩), (true, ⟨false, 10349929615057502⟩), (true, ⟨false, 5174964807528751⟩), (true, ⟨false, 3881223605646563⟩), (true, ⟨false, 3234353004705469⟩), (true, ⟨false, 3153494179587832⟩), (true, ⟨false, 3133279473308422⟩), (true, ⟨false, 3123172120168717⟩), (true, ⟨false, 3118118443598865⟩)], [(false, ⟨false, 42851669216781744⟩), (false, ⟨false, 42584456068150804⟩), (false, ⟨false, 42450849493835334⟩), (false, ⟨false, 42384046206677599⟩), (false, ⟨false, 42350644563098731⟩), (false, ⟨false, 42333943741309297⟩), (false, ⟨false, 42325593330414580⟩), (false, ⟨false, 42321418124967222⟩), (false, ⟨false, 42319330522243543⟩), (false, ⟨false, 42318286720881703⟩), (true, ⟨false, 3020677242236400⟩), (true, ⟨false, 2971956641555167⟩), (true, ⟨false, 2947596341214551⟩), (true, ⟨false, 2935416191044243⟩), (true, ⟨false, 2929326115959089⟩), (true, ⟨false, 2926281078416512⟩), (true, ⟨false, 2924758559645223⟩), (true, ⟨false, 2923997300259579⟩), (false, ⟨false, 42218049171352543⟩), (false, ⟨false, 42167930396587963⟩), (false, ⟨false, 42142871009205673⟩), (false, ⟨false, 42130341315514528⟩), (false, ⟨false, 42124076468668955⟩), (false, ⟨false, 42120944045246169⟩), (false, ⟨false, 42119377833534776⟩), (false, ⟨false, 42118594727679079⟩), (true, ⟨false, 2878309842443023⟩), (true, ⟨false, 2872598910215953⟩), (true, ⟨false, 2869743444102418⟩), (true, ⟨false, 2868315711045651⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49826957643003889⟩), (false, ⟨false, 44835164281474039⟩), (false, ⟨false, 43587215941091576⟩), (false, ⟨false, 42963241770900345⟩), (false, ⟨false, 42807248228352537⟩), (false, ⟨false, 42768249842715585⟩), (false, ⟨false, 42763375044510966⟩), (true, ⟨false, 9983586723059700⟩), (true, ⟨false, 4991793361529850⟩), (true, ⟨false, 2495896680764925⟩), (true, ⟨false, 2183909595669309⟩), (true, ⟨false, 2144911210032357⟩), (true, ⟨false, 2125412017213881⟩)], [(false, ⟨false, 42033374013369271⟩), (false, ⟨false, 41668373497798424⟩), (false, ⟨false, 41485873240013000⟩), (false, ⟨false, 41440248175566644⟩), (false, ⟨false, 41417435643343466⟩), (false, ⟨false, 41406029377231877⟩), (false, ⟨false, 41400326244176082⟩), (false, ⟨false, 41397474677648185⟩), (false, ⟨false, 41396048894384236⟩), (false, ⟨false, 41395336002752262⟩), (true, ⟨false, 1594059012910410⟩), (true, ⟨false, 1527639887372476⟩), (true, ⟨false, 1494430324603509⟩), (true, ⟨false, 1490279129257388⟩), (true, ⟨false, 1489241330420857⟩), (true, ⟨false, 1488722431002592⟩), (false, ⟨false, 41389273639147542⟩), (false, ⟨false, 41386242457345182⟩), (false, ⟨false, 41384726866444002⟩), (false, ⟨false, 41384347968718707⟩), (true, ⟨false, 1485814770004540⟩), (true, ⟨false, 1485451312379783⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49826957643003889⟩), (false, ⟨false, 44835164281474039⟩), (false, ⟨false, 43587215941091576⟩), (false, ⟨false, 42963241770900345⟩), (false, ⟨false, 42807248228352537⟩), (false, ⟨false, 42768249842715585⟩), (false, ⟨false, 42763375044510966⟩), (true, ⟨false, 9983586723059700⟩), (true, ⟨false, 4991793361529850⟩), (true, ⟨false, 2495896680764925⟩), (true, ⟨false, 2183909595669309⟩), (true, ⟨false, 2144911210032357⟩), (true, ⟨false, 2125412017213881⟩)], [(false, ⟨false, 42033374013369271⟩), (false, ⟨false, 41668373497798424⟩), (false, ⟨false, 41485873240013000⟩), (false, ⟨false, 41440248175566644⟩), (false, ⟨false, 41417435643343466⟩), (false, ⟨false, 41406029377231877⟩), (false, ⟨false, 41400326244176082⟩), (false, ⟨false, 41397474677648185⟩), (false, ⟨false, 41396048894384236⟩), (false, ⟨false, 41395336002752262⟩), (true, ⟨false, 1594059012910410⟩), (true, ⟨false, 1527639887372476⟩), (true, ⟨false, 1494430324603509⟩), (true, ⟨false, 1490279129257388⟩), (true, ⟨false, 1489241330420857⟩), (true, ⟨false, 1488722431002592⟩), (false, ⟨false, 41389273639147542⟩), (false, ⟨false, 41386242457345182⟩), (false, ⟨false, 41384726866444002⟩), (false, ⟨false, 41384347968718707⟩), (true, ⟨false, 1485814770004540⟩), (true, ⟨false, 1485451312379783⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p42_73 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_74 : SlimCountTreeJ := .split 3 t_b0_p42_72 t_b0_p42_73

private theorem ok_b0_p42_74 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_72 ok_b0_p42_73

private def t_b0_p42_75 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_75 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_75 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_76 : SlimCountTreeJ := .split 2 t_b0_p42_74 t_b0_p42_75

private theorem ok_b0_p42_76 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_74 ok_b0_p42_75

private def t_b0_p42_77 : SlimCountTreeJ := .split 1 t_b0_p42_71 t_b0_p42_76

private theorem ok_b0_p42_77 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_71 ok_b0_p42_76

private def t_b0_p42_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5099978], [0, 0, 0, 5342028], [0, 0, 0, 6929289], [0, 0, 0, 8516549], [0, 0, 0, 10103810]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p42_78 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_79 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7554409], [0, 0, 0, 7656372], [0, 0, 0, 9842607], [0, 0, 0, 12028841], [0, 0, 0, 14215076]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3240091], [0, 0, 0, 3235854], [0, 0, 0, 4127459], [0, 0, 0, 5019064], [0, 0, 0, 5910670]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2516129], [0, 0, 0, 2504404], [0, 0, 0, 3200375], [0, 0, 0, 3896345], [0, 0, 0, 4592315]⟩) (.active ⟨[0, 0, 0, 658893], [0, 0, 0, 670618], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5336345], [0, 0, 0, 5714758], [0, 0, 0, 7302019], [0, 0, 0, 8889280], [0, 0, 0, 10476541]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p42_79 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_79 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_80 : SlimCountTreeJ := .split 1 t_b0_p42_78 t_b0_p42_79

private theorem ok_b0_p42_80 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨35943, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 500000⟩, lamU := ⟨71886, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_78 ok_b0_p42_79

private def t_b0_p42_81 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p42_81 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_81 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_82 : SlimCountTreeJ := .split 3 t_b0_p42_80 t_b0_p42_81

private theorem ok_b0_p42_82 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_82 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_80 ok_b0_p42_81

private def t_b0_p42_83 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p42_83 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_84 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward)

private theorem ok_b0_p42_84 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_85 : SlimCountTreeJ := .split 3 t_b0_p42_83 t_b0_p42_84

private theorem ok_b0_p42_85 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_83 ok_b0_p42_84

private def t_b0_p42_86 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p42_86 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_87 : SlimCountTreeJ := .split 2 t_b0_p42_85 t_b0_p42_86

private theorem ok_b0_p42_87 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_85 ok_b0_p42_86

private def t_b0_p42_88 : SlimCountTreeJ := .split 1 t_b0_p42_82 t_b0_p42_87

private theorem ok_b0_p42_88 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_88 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_82 ok_b0_p42_87

private def t_b0_p42_89 : SlimCountTreeJ := .split 3 t_b0_p42_77 t_b0_p42_88

private theorem ok_b0_p42_89 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 6
      spec_b0_p42.rootBoxShift t_b0_p42_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_77 ok_b0_p42_88

private def t_b0_p42_90 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_b0_p42_90 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_90 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_91 : SlimCountTreeJ :=
  (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p42_91 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_91 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_92 : SlimCountTreeJ := .split 1 t_b0_p42_90 t_b0_p42_91

private theorem ok_b0_p42_92 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨35943, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨35943, 250000⟩, lamU := ⟨71886, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_90 ok_b0_p42_91

private def t_b0_p42_93 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_93 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ } t_b0_p42_93 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_94 : SlimCountTreeJ := .split 3 t_b0_p42_92 t_b0_p42_93

private theorem ok_b0_p42_94 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 7
      spec_b0_p42.rootBoxShift t_b0_p42_94 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ }) (rBox := { pL := ⟨42, 100⟩, pU := ⟨43, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨35943, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨20751, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p42_92 ok_b0_p42_93

private def t_b0_p42_95 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_95 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 8
      spec_b0_p42.rootBoxShift t_b0_p42_95 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_96 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_96 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 9
      spec_b0_p42.rootBoxShift t_b0_p42_96 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_97 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_97 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 10
      spec_b0_p42.rootBoxShift t_b0_p42_97 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_98 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_98 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 11
      spec_b0_p42.rootBoxShift t_b0_p42_98 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_99 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_99 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 12
      spec_b0_p42.rootBoxShift t_b0_p42_99 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_100 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_100 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 13
      spec_b0_p42.rootBoxShift t_b0_p42_100 = true := by
  prawitz_kernel_rfl

private def t_b0_p42_101 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p42_101 :
    checkJointSubtreeFast sqN_b0_p42 rc0_b0_p42 spec_b0_p42 14
      spec_b0_p42.rootBoxShift t_b0_p42_101 = true := by
  prawitz_kernel_rfl

private def roots_b0_p42 : List SlimCountTreeJ :=
  [t_b0_p42_1, t_b0_p42_2, t_b0_p42_3, t_b0_p42_4, t_b0_p42_5, t_b0_p42_16, t_b0_p42_89, t_b0_p42_94, t_b0_p42_95, t_b0_p42_96, t_b0_p42_97, t_b0_p42_98, t_b0_p42_99, t_b0_p42_100, t_b0_p42_101]

private theorem roots_b0_p42_ok :
    checkJointCountForestFast spec_b0_p42 roots_b0_p42 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p42_eq rc0_b0_p42_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p42_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p42_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p42_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p42_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p42_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p42_16
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p42_89
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p42_94
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p42_95
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p42_96
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p42_97
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p42_98
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p42_99
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p42_100
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p42_101
    (by decide))))))))))))))))

theorem b0_p42_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p42 P H) :
    Real.sqrt (spec_b0_p42.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p42.n H - gaussianCDF (H / Real.sqrt (spec_b0_p42.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p42_ok

end BerryEsseen.Data.Finite12To14.N14

end
