module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p37 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨9573, 31250⟩, d0 := ⟨49197, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨377449, 1000000⟩, outer1 := ⟨238129, 500000⟩,
    hMinus := ⟨1579949, 1000000⟩, hPlus := ⟨1540943, 1000000⟩,
    dCap := ⟨928171, 1000000⟩,
    bCharge := ⟨35441, 1000000⟩, gCharge := ⟨1814613, 200000⟩, hCharge := ⟨2914217, 1000000⟩,
    gapA := ⟨547983, 1000000⟩, gapB := ⟨522859, 500000⟩,
    quads := [
    { a := ⟨false, 820197, 1000000⟩, fPlus := ⟨false, 62997, 250000⟩, fMinus := ⟨false, 309503, 500000⟩, qBudget := ⟨254473, 500000⟩ },
    { a := ⟨false, 830233, 1000000⟩, fPlus := ⟨false, 62997, 250000⟩, fMinus := ⟨false, 309503, 500000⟩, qBudget := ⟨522651, 1000000⟩ },
    { a := ⟨false, 205129, 250000⟩, fPlus := ⟨false, 251861, 1000000⟩, fMinus := ⟨false, 309629, 500000⟩, qBudget := ⟨509207, 1000000⟩ },
    { a := ⟨false, 415279, 500000⟩, fPlus := ⟨false, 251861, 1000000⟩, fMinus := ⟨false, 309629, 500000⟩, qBudget := ⟨104583, 200000⟩ },
    { a := ⟨false, 173613, 250000⟩, fPlus := ⟨false, 247063, 1000000⟩, fMinus := ⟨false, 628771, 1000000⟩, qBudget := ⟨51907, 100000⟩ },
    { a := ⟨false, 703283, 1000000⟩, fPlus := ⟨false, 247063, 1000000⟩, fMinus := ⟨false, 628771, 1000000⟩, qBudget := ⟨532881, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 22071, 125000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p37 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p37_eq :
    sqN_b0_p37 = sqrtCheckedF (DInterval.ofNat spec_b0_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p37 : ProbSlabCache :=
  { n := 14, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1788823255187205⟩), (⟨false, 12268835277162646⟩, ⟨false, 14708102320428132⟩), (⟨false, 48877456668696292⟩, ⟨false, 56147596953380387⟩), (⟨false, 119828603445836012⟩, ⟨false, 131902291255560280⟩), (⟨false, 201969178388545568⟩, ⟨false, 213032668813544580⟩), (⟨false, 247575121895637536⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 227609386258893639⟩), (⟨false, 147959526787190976⟩, ⟨false, 159431459499318864⟩), (⟨false, 76034756821194171⟩, ⟨false, 85501548844392681⟩), (⟨false, 29770222247451686⟩, ⟨false, 34936116732118602⟩), (⟨false, 8742049390124050⟩, ⟨false, 10706229321133346⟩), (⟨false, 1866988902941344⟩, ⟨false, 2386139086235268⟩), (⟨false, 274121386542913⟩, ⟨false, 365618085794143⟩), (⟨false, 24767988527674⟩, ⟨false, 34475154491750⟩), (⟨false, 1039019926898⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1599999999999999⟩, ⟨false, 1600000000000001⟩⟩, ⟨⟨false, 15039999999999985⟩, ⟨false, 15040000000000015⟩⟩, ⟨⟨false, 67455999999999894⟩, ⟨false, 67456000000000106⟩⟩, ⟨⟨false, 193254399999999530⟩, ⟨false, 193254400000000470⟩⟩, ⟨⟨false, 400821759999998529⟩, ⟨false, 400821760000001471⟩⟩, ⟨⟨false, 649902591999996527⟩, ⟨false, 649902592000003473⟩⟩, ⟨⟨false, 874075340799993524⟩, ⟨false, 874075340800006476⟩⟩, ⟨⟨false, 1027793797119990092⟩, ⟨false, 1027793797120009908⟩⟩, ⟨⟨false, 1108495986687987089⟩, ⟨false, 1108495986688012911⟩⟩, ⟨⟨false, 1140776862515185087⟩, ⟨false, 1140776862515214913⟩⟩, ⟨⟨false, 1150461125263344086⟩, ⟨false, 1150461125263375914⟩⟩, ⟨⟨false, 1152574055317487722⟩, ⟨false, 1152574055317520278⟩⟩, ⟨⟨false, 1152890994825609231⟩, ⟨false, 1152890994825641969⟩⟩, ⟨⟨false, 1152920250780205057⟩, ⟨false, 1152920250780237823⟩⟩, ⟨⟨false, 1152921504606830592⟩, ⟨false, 1152921504606863360⟩⟩] }

private theorem rc0_b0_p37_eq :
    rc0_b0_p37 = buildProbSlabCache spec_b0_p37.n
      spec_b0_p37.rootBoxShift.pL spec_b0_p37.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_1 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 0
      spec_b0_p37.rootBoxShift t_b0_p37_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_2 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 1
      spec_b0_p37.rootBoxShift t_b0_p37_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_3 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 2
      spec_b0_p37.rootBoxShift t_b0_p37_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_4 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 3
      spec_b0_p37.rootBoxShift t_b0_p37_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_5 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p37_5 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      spec_b0_p37.rootBoxShift t_b0_p37_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p37_6 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p37_7 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_8 : ProbSlabCache :=
  { n := 14, pL := ⟨74, 200⟩, pU := ⟨75, 200⟩,
    massTbl := [(⟨false, 1600000000000000⟩, ⟨false, 1788823255187205⟩), (⟨false, 13440000000000000⟩, ⟨false, 14708102320428132⟩), (⟨false, 52416000000000000⟩, ⟨false, 56147596953380387⟩), (⟨false, 125798400000000000⟩, ⟨false, 131902291255560280⟩), (⟨false, 207567360000000000⟩, ⟨false, 213032668813544580⟩), (⟨false, 249080832000000000⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 224172748800000000⟩), (⟨false, 147959526787190976⟩, ⟨false, 153718456320000000⟩), (⟨false, 76034756821194171⟩, ⟨false, 80702189568000000⟩), (⟨false, 29770222247451686⟩, ⟨false, 32280875827200000⟩), (⟨false, 8742049390124050⟩, ⟨false, 9684262748160000⟩), (⟨false, 1866988902941344⟩, ⟨false, 2112930054144000⟩), (⟨false, 274121386542913⟩, ⟨false, 316939508121600⟩), (⟨false, 24767988527674⟩, ⟨false, 29255954595840⟩), (⟨false, 1039019926898⟩, ⟨false, 1253826625536⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1691967286909447⟩, ⟨false, 1691967286909448⟩⟩, ⟨⟨false, 15753496213176801⟩, ⟨false, 15753496213176816⟩⟩, ⟨⟨false, 70010829938634664⟩, ⟨false, 70010829938634770⟩⟩, ⟨⟨false, 198844976952072348⟩, ⟨false, 198844976952072818⟩⟩, ⟨⟨false, 409162872325602292⟩, ⟨false, 409162872325603763⟩⟩, ⟨⟨false, 658863003087800408⟩, ⟨false, 658863003087803881⟩⟩, ⟨⟨false, 881205549802346666⟩, ⟨false, 881205549802353142⟩⟩, ⟨⟨false, 1032049212684384506⟩, ⟨false, 1032049212684394414⟩⟩, ⟨⟨false, 1110400776621616091⟩, ⟨false, 1110400776621629002⟩⟩, ⟨⟨false, 1141408434062910625⟩, ⟨false, 1141408434062925538⟩⟩, ⟨⟨false, 1150611902108235178⟩, ⟨false, 1150611902108251092⟩⟩, ⟨⟨false, 1152598597854346254⟩, ⟨false, 1152598597854362532⟩⟩, ⟨⟨false, 1152893436167265131⟩, ⟨false, 1152893436167281500⟩⟩, ⟨⟨false, 1152920362865778713⟩, ⟨false, 1152920362865795096⟩⟩, ⟨⟨false, 1152921504606836915⟩, ⟨false, 1152921504606853299⟩⟩] }

private theorem pc_b0_p37_8_eq :
    pc_b0_p37_8 = buildProbSlabCache spec_b0_p37.n ⟨74, 200⟩ ⟨75, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_9 : ProbSlabCache :=
  { n := 14, pL := ⟨75, 200⟩, pU := ⟨76, 200⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1600000000000000⟩), (⟨false, 12268835277162646⟩, ⟨false, 13440000000000000⟩), (⟨false, 48877456668696292⟩, ⟨false, 52416000000000000⟩), (⟨false, 119828603445836012⟩, ⟨false, 125798400000000000⟩), (⟨false, 201969178388545568⟩, ⟨false, 207567360000000000⟩), (⟨false, 247575121895637536⟩, ⟨false, 249080832000000000⟩), (⟨false, 224172748800000000⟩, ⟨false, 227609386258893639⟩), (⟨false, 153718456320000000⟩, ⟨false, 159431459499318864⟩), (⟨false, 80702189568000000⟩, ⟨false, 85501548844392681⟩), (⟨false, 32280875827200000⟩, ⟨false, 34936116732118602⟩), (⟨false, 9684262748160000⟩, ⟨false, 10706229321133346⟩), (⟨false, 2112930054144000⟩, ⟨false, 2386139086235268⟩), (⟨false, 316939508121600⟩, ⟨false, 365618085794143⟩), (⟨false, 29255954595840⟩, ⟨false, 34475154491750⟩), (⟨false, 1253826625536⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1600000000000000⟩, ⟨false, 15040000000000000⟩, ⟨false, 67456000000000000⟩, ⟨false, 193254400000000000⟩, ⟨false, 400821760000000000⟩, ⟨false, 649902592000000000⟩, ⟨false, 874075340800000000⟩, ⟨false, 1027793797120000000⟩, ⟨false, 1108495986688000000⟩, ⟨false, 1140776862515200000⟩, ⟨false, 1150461125263360000⟩, ⟨false, 1152574055317504000⟩, ⟨false, 1152890994825625600⟩, ⟨false, 1152920250780221440⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 1512692733149113⟩, ⟨false, 1512692733149115⟩⟩, ⟨⟨false, 14355393286872909⟩, ⟨false, 14355393286872925⟩⟩, ⟨⟨false, 64978327397233976⟩, ⟨false, 64978327397234083⟩⟩, ⟨⟨false, 187774520982206156⟩, ⟨false, 187774520982206627⟩⟩, ⟨⟨false, 392558132974814805⟩, ⟨false, 392558132974816277⟩⟩, ⟨⟨false, 640930224628500805⟩, ⟨false, 640930224628504279⟩⟩, ⟨⟨false, 866859054988177249⟩, ⟨false, 866859054988183726⟩⟩, ⟨⟨false, 1023440826115249969⟩, ⟨false, 1023440826115259878⟩⟩, ⟨⟨false, 1106526635393018266⟩, ⟨false, 1106526635393031178⟩⟩, ⟨⟨false, 1140116882249626708⟩, ⟨false, 1140116882249641622⟩⟩, ⟨⟨false, 1150301876778436809⟩, ⟨false, 1150301876778452724⟩⟩, ⟨⟨false, 1152547855856713925⟩, ⟨false, 1152547855856730568⟩⟩, ⟨⟨false, 1152888360716974763⟩, ⟨false, 1152888360716991588⟩⟩, ⟨⟨false, 1152920128547620041⟩, ⟨false, 1152920128547636894⟩⟩, ⟨⟨false, 1152921504606836173⟩, ⟨false, 1152921504606853027⟩⟩] }

private theorem pc_b0_p37_9_eq :
    pc_b0_p37_9 = buildProbSlabCache spec_b0_p37.n ⟨75, 200⟩ ⟨76, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p37_10 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_11 : ProbSlabCache :=
  { n := 14, pL := ⟨148, 400⟩, pU := ⟨149, 400⟩,
    massTbl := [(⟨false, 1691967286909447⟩, ⟨false, 1788823255187205⟩), (⟨false, 14061528926267354⟩, ⟨false, 14708102320428132⟩), (⟨false, 54257333725457863⟩, ⟨false, 56147596953380387⟩), (⟨false, 128834147013437684⟩, ⟨false, 131902291255560280⟩), (⟨false, 210317895373529944⟩, ⟨false, 213032668813544580⟩), (⟨false, 249700130762198116⟩, ⟨false, 250228849082576364⟩), (⟨false, 220439700382268367⟩, ⟨false, 222342546714549261⟩), (⟨false, 147959526787190976⟩, ⟨false, 150843662882041272⟩), (⟨false, 76034756821194171⟩, ⟨false, 78351563937234588⟩), (⟨false, 29770222247451686⟩, ⟨false, 31007657441296536⟩), (⟨false, 8742049390124050⟩, ⟨false, 9203468045325554⟩), (⟨false, 1866988902941344⟩, ⟨false, 1986695746111440⟩), (⟨false, 274121386542913⟩, ⟨false, 294838312918968⟩), (⟨false, 24767988527674⟩, ⟨false, 26926698513596⟩), (⟨false, 1039019926898⟩, ⟨false, 1141741058203⟩)],
    cumHiTbl := [⟨false, 1788823255187205⟩, ⟨false, 16496925575615337⟩, ⟨false, 72644522528995724⟩, ⟨false, 204546813784556004⟩, ⟨false, 417579482598100584⟩, ⟨false, 667808331680676948⟩, ⟨false, 888248032062948318⟩, ⟨false, 1036207558850142726⟩, ⟨false, 1112242315671339900⟩, ⟨false, 1142012537918793588⟩, ⟨false, 1150754587308918639⟩, ⟨false, 1152621576211860347⟩, ⟨false, 1152895697598403442⟩, ⟨false, 1152920465586931144⟩, ⟨false, 1152921504606858043⟩],
    cdfMidTbl := [⟨⟨false, 1739769499207401⟩, ⟨false, 1739769499207402⟩⟩, ⟨⟨false, 16121402854484477⟩, ⟨false, 16121402854484506⟩⟩, ⟨⟨false, 71317711388008089⟩, ⟨false, 71317711388008209⟩⟩, ⟨⟨false, 201681955001976453⟩, ⟨false, 201681955001976937⟩⟩, ⟨⟨false, 413361867470582034⟩, ⟨false, 413361867470583519⟩⟩, ⟨⟨false, 663337748198913792⟩, ⟨false, 663337748198919281⟩⟩, ⟨⟨false, 884737857273409143⟩, ⟨false, 884737857273420638⟩⟩, ⟨⟨false, 1034140486969801215⟩, ⟨false, 1034140486969819574⟩⟩, ⟨⟨false, 1111329370453597299⟩, ⟨false, 1111329370453618661⟩⟩, ⟨⟨false, 1141713861367696621⟩, ⟨false, 1141713861367719985⟩⟩, ⟨⟨false, 1150684232939751514⟩, ⟨false, 1150684232939775879⟩⟩, ⟨⟨false, 1152610276935341774⟩, ⟨false, 1152610276935366503⟩⟩, ⟨⟨false, 1152894588598706685⟩, ⟨false, 1152894588598731505⟩⟩, ⟨⟨false, 1152920415350203651⟩, ⟨false, 1152920415350228513⟩⟩, ⟨⟨false, 1152921504606834523⟩, ⟨false, 1152921504606859386⟩⟩] }

private theorem pc_b0_p37_11_eq :
    pc_b0_p37_11 = buildProbSlabCache spec_b0_p37.n ⟨148, 400⟩ ⟨149, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_12 : ProbSlabCache :=
  { n := 14, pL := ⟨149, 400⟩, pU := ⟨150, 400⟩,
    massTbl := [(⟨false, 1600000000000000⟩, ⟨false, 1691967286909448⟩), (⟨false, 13440000000000000⟩, ⟨false, 14061528926267368⟩), (⟨false, 52416000000000000⟩, ⟨false, 54257333725457954⟩), (⟨false, 125798400000000000⟩, ⟨false, 128834147013438048⟩), (⟨false, 207567360000000000⟩, ⟨false, 210317895373530945⟩), (⟨false, 249080832000000000⟩, ⟨false, 249700130762200118⟩), (⟨false, 222342546714546258⟩, ⟨false, 224172748800000000⟩), (⟨false, 150843662882037840⟩, ⟨false, 153718456320000000⟩), (⟨false, 78351563937231585⟩, ⟨false, 80702189568000000⟩), (⟨false, 31007657441294534⟩, ⟨false, 32280875827200000⟩), (⟨false, 9203468045324553⟩, ⟨false, 9684262748160000⟩), (⟨false, 1986695746111076⟩, ⟨false, 2112930054144000⟩), (⟨false, 294838312918877⟩, ⟨false, 316939508121600⟩), (⟨false, 26926698513582⟩, ⟨false, 29255954595840⟩), (⟨false, 1141741058202⟩, ⟨false, 1253826625536⟩)],
    cumHiTbl := [⟨false, 1691967286909448⟩, ⟨false, 15753496213176816⟩, ⟨false, 70010829938634770⟩, ⟨false, 198844976952072818⟩, ⟨false, 409162872325603763⟩, ⟨false, 658863003087803881⟩, ⟨false, 881205549802353142⟩, ⟨false, 1032049212684394414⟩, ⟨false, 1110400776621629002⟩, ⟨false, 1141408434062925538⟩, ⟨false, 1150611902108251092⟩, ⟨false, 1152598597854362532⟩, ⟨false, 1152893436167281500⟩, ⟨false, 1152920362865795096⟩, ⟨false, 1152921504606853299⟩],
    cdfMidTbl := [⟨⟨false, 1645387084928410⟩, ⟨false, 1645387084928411⟩⟩, ⟨⟨false, 15393072389340224⟩, ⟨false, 15393072389340253⟩⟩, ⟨⟨false, 68723663984398820⟩, ⟨false, 68723663984398940⟩⟩, ⟨⟨false, 196035814778191512⟩, ⟨false, 196035814778191996⟩⟩, ⟨⟨false, 404982752882374791⟩, ⟨false, 404982752882376276⟩⟩, ⟨⟨false, 654384487385970465⟩, ⟨false, 654384487385973952⟩⟩, ⟨⟨false, 877651309591285353⟩, ⟨false, 877651309591291843⟩⟩, ⟨⟨false, 1029933670217206593⟩, ⟨false, 1029933670217216515⟩⟩, ⟨⟨false, 1109456370015123969⟩, ⟨false, 1109456370015136894⟩⟩, ⟨⟨false, 1141096140127668563⟩, ⟨false, 1141096140127683490⟩⟩, ⟨⟨false, 1150537548574425850⟩, ⟨false, 1150537548574441778⟩⟩, ⟨⟨false, 1152586527798218442⟩, ⟨false, 1152586527798234734⟩⟩, ⟨⟨false, 1152892238770231343⟩, ⟨false, 1152892238770247817⟩⟩, ⟨⟨false, 1152920308041114759⟩, ⟨false, 1152920308041131261⟩⟩, ⟨⟨false, 1152921504606839615⟩, ⟨false, 1152921504606856118⟩⟩] }

private theorem pc_b0_p37_12_eq :
    pc_b0_p37_12 = buildProbSlabCache spec_b0_p37.n ⟨149, 400⟩ ⟨150, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_13 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_13 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_11 spec_b0_p37 5
      { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_14 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14413216], [0, 0, 0, 13854377], [0, 0, 0, 13295539], [0, 0, 0, 12736700], [0, 0, 0, 12177862]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩))))) (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21337302], [0, 0, 0, 19106691], [0, 0, 0, 16876079], [0, 0, 0, 14645468], [0, 0, 0, 12414856]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p37_14 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_12 spec_b0_p37 5
      { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_15 : SlimCountTreeJ := .split 0 t_b0_p37_13 t_b0_p37_14

private theorem ok_b0_p37_15 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨148, 400⟩, pU := ⟨149, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨149, 400⟩, pU := ⟨150, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_11_eq pc_b0_p37_12_eq ok_b0_p37_13 ok_b0_p37_14

private def t_b0_p37_16 : SlimCountTreeJ := .split 3 t_b0_p37_10 t_b0_p37_15

private theorem ok_b0_p37_16 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_10 ok_b0_p37_15

private def t_b0_p37_17 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_b0_p37_17 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨9573, 500000⟩, lamU := ⟨19146, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_18 : SlimCountTreeJ := .split 1 t_b0_p37_16 t_b0_p37_17

private theorem ok_b0_p37_18 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_8 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨9573, 500000⟩, lamU := ⟨19146, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_16 ok_b0_p37_17

private def t_b0_p37_19 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p37_19 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_9 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_19 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_20 : ProbSlabCache :=
  { n := 14, pL := ⟨150, 400⟩, pU := ⟨151, 400⟩,
    massTbl := [(⟨false, 1512692733149113⟩, ⟨false, 1600000000000000⟩), (⟨false, 12842700553723796⟩, ⟨false, 13440000000000000⟩), (⟨false, 50622934110361067⟩, ⟨false, 52416000000000000⟩), (⟨false, 122796193584972180⟩, ⟨false, 125798400000000000⟩), (⟨false, 204783611992608649⟩, ⟨false, 207567360000000000⟩), (⟨false, 248372091653686000⟩, ⟨false, 249080832000000000⟩), (⟨false, 224172748800000000⟩, ⟨false, 225928830359679447⟩), (⟨false, 153718456320000000⟩, ⟨false, 156581771127076152⟩), (⟨false, 80702189568000000⟩, ⟨false, 83085809277771300⟩), (⟨false, 32280875827200000⟩, ⟨false, 33590246856610444⟩), (⟨false, 9684262748160000⟩, ⟨false, 10184994528811102⟩), (⟨false, 2112930054144000⟩, ⟨false, 2245979078277844⟩), (⟨false, 316939508121600⟩, ⟨false, 340504860261020⟩), (⟨false, 29255954595840⟩, ⟨false, 31767830645306⟩), (⟨false, 1253826625536⟩, ⟨false, 1376059216133⟩)],
    cumHiTbl := [⟨false, 1600000000000000⟩, ⟨false, 15040000000000000⟩, ⟨false, 67456000000000000⟩, ⟨false, 193254400000000000⟩, ⟨false, 400821760000000000⟩, ⟨false, 649902592000000000⟩, ⟨false, 874075340800000000⟩, ⟨false, 1027793797120000000⟩, ⟨false, 1108495986688000000⟩, ⟨false, 1140776862515200000⟩, ⟨false, 1150461125263360000⟩, ⟨false, 1152574055317504000⟩, ⟨false, 1152890994825625600⟩, ⟨false, 1152920250780221440⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 1555777766323404⟩, ⟨false, 1555777766323405⟩⟩, ⟨⟨false, 14694149524413220⟩, ⟨false, 14694149524413249⟩⟩, ⟨⟨false, 66207625165100007⟩, ⟨false, 66207625165100218⟩⟩, ⟨⟨false, 190500660578700879⟩, ⟨false, 190500660578701818⟩⟩, ⟨⟨false, 396680139664087686⟩, ⟨false, 396680139664089626⟩⟩, ⟨⟨false, 645417707618803526⟩, ⟨false, 645417707618807468⟩⟩, ⟨⟨false, 870477851770212092⟩, ⟨false, 870477851770219037⟩⟩, ⟨⟨false, 1025629534311464060⟩, ⟨false, 1025629534311474437⟩⟩, ⟨⟨false, 1107519462947339420⟩, ⟨false, 1107519462947352800⟩⟩, ⟨⟨false, 1140450483013335472⟩, ⟨false, 1140450483013350854⟩⟩, ⟨⟨false, 1150382584255684758⟩, ⟨false, 1150382584255701141⟩⟩, ⟨⟨false, 1152561168678309550⟩, ⟨false, 1152561168678326661⟩⟩, ⟨⟨false, 1152889702701961839⟩, ⟨false, 1152889702701979132⟩⟩, ⟨⟨false, 1152920190983484685⟩, ⟨false, 1152920190983501992⟩⟩, ⟨⟨false, 1152921504606836871⟩, ⟨false, 1152921504606854180⟩⟩] }

private theorem pc_b0_p37_20_eq :
    pc_b0_p37_20 = buildProbSlabCache spec_b0_p37.n ⟨150, 400⟩ ⟨151, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_21 : ProbSlabCache :=
  { n := 14, pL := ⟨151, 400⟩, pU := ⟨152, 400⟩,
    massTbl := [(⟨false, 1429826667639255⟩, ⟨false, 1512692733149115⟩), (⟨false, 12268835277162646⟩, ⟨false, 12842700553723810⟩), (⟨false, 48877456668696292⟩, ⟨false, 50622934110361158⟩), (⟨false, 119828603445836012⟩, ⟨false, 122796193584972544⟩), (⟨false, 201969178388545568⟩, ⟨false, 204783611992609650⟩), (⟨false, 247575121895637536⟩, ⟨false, 248372091653688002⟩), (⟨false, 225928830359676444⟩, ⟨false, 227609386258893639⟩), (⟨false, 156581771127072720⟩, ⟨false, 159431459499318864⟩), (⟨false, 83085809277768297⟩, ⟨false, 85501548844392681⟩), (⟨false, 33590246856608442⟩, ⟨false, 34936116732118602⟩), (⟨false, 10184994528810101⟩, ⟨false, 10706229321133346⟩), (⟨false, 2245979078277116⟩, ⟨false, 2386139086235268⟩), (⟨false, 340504860260838⟩, ⟨false, 365618085794143⟩), (⟨false, 31767830645278⟩, ⟨false, 34475154491750⟩), (⟨false, 1376059216132⟩, ⟨false, 1509280957013⟩)],
    cumHiTbl := [⟨false, 1512692733149115⟩, ⟨false, 14355393286872925⟩, ⟨false, 64978327397234083⟩, ⟨false, 187774520982206627⟩, ⟨false, 392558132974816277⟩, ⟨false, 640930224628504279⟩, ⟨false, 866859054988183726⟩, ⟨false, 1023440826115259878⟩, ⟨false, 1106526635393031178⟩, ⟨false, 1140116882249641622⟩, ⟨false, 1150301876778452724⟩, ⟨false, 1152547855856730568⟩, ⟨false, 1152888360716991588⟩, ⟨false, 1152920128547636894⟩, ⟨false, 1152921504606853027⟩],
    cdfMidTbl := [⟨⟨false, 1470717852588160⟩, ⟨false, 1470717852588161⟩⟩, ⟨⟨false, 14023605439467380⟩, ⟨false, 14023605439467395⟩⟩, ⟨⟨false, 63767895383850869⟩, ⟨false, 63767895383851066⟩⟩, ⟨⟨false, 185075902250234661⟩, ⟨false, 185075902250235222⟩⟩, ⟨⟨false, 388455976136379817⟩, ⟨false, 388455976136381379⟩⟩, ⟨⟨false, 636440533027735101⟩, ⟨false, 636440533027738665⟩⟩, ⟨⟨false, 863219167046087517⟩, ⟨false, 863219167046094084⟩⟩, ⟨⟨false, 1021227620297162229⟩, ⟨false, 1021227620297172228⟩⟩, ⟨⟨false, 1105517340957504426⟩, ⟨false, 1105517340957517428⟩⟩, ⟨⟨false, 1139775939696717274⟩, ⟨false, 1139775939696732278⟩⟩, ⟨⟨false, 1150218953195692331⟩, ⟨false, 1150218953195708336⟩⟩, ⟨⟨false, 1152534104532944539⟩, ⟨false, 1152534104532960908⟩⟩, ⟨⟨false, 1152886967136157477⟩, ⟨false, 1152886967136173937⟩⟩, ⟨⟨false, 1152920063365463617⟩, ⟨false, 1152920063365480105⟩⟩, ⟨⟨false, 1152921504606837541⟩, ⟨false, 1152921504606854030⟩⟩] }

private theorem pc_b0_p37_21_eq :
    pc_b0_p37_21 = buildProbSlabCache spec_b0_p37.n ⟨151, 400⟩ ⟨152, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_22 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p37_22 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_20 spec_b0_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_23 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩))))

private theorem ok_b0_p37_23 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_20 spec_b0_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_24 : SlimCountTreeJ := .split 3 t_b0_p37_22 t_b0_p37_23

private theorem ok_b0_p37_24 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_20 spec_b0_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_22 ok_b0_p37_23

private def t_b0_p37_25 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21270836], [0, 0, 0, 20162627], [0, 0, 0, 19054418], [0, 0, 0, 17946209], [0, 0, 0, 16838000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21237841], [0, 0, 0, 20134930], [0, 0, 0, 19032019], [0, 0, 0, 17929109], [0, 0, 0, 16826198]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16854149], [0, 0, 0, 15749406], [0, 0, 0, 14644663], [0, 0, 0, 13539921], [0, 0, 0, 12435178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)))

private theorem ok_b0_p37_25 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_20 spec_b0_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨9573, 1000000⟩, lamU := ⟨19146, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_26 : SlimCountTreeJ := .split 1 t_b0_p37_24 t_b0_p37_25

private theorem ok_b0_p37_26 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_20 spec_b0_p37 5
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨9573, 1000000⟩, lamU := ⟨19146, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_24 ok_b0_p37_25

private def t_b0_p37_27 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p37_27 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_21 spec_b0_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_28 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16704176], [0, 0, 0, 15606627], [0, 0, 0, 14509077], [0, 0, 0, 13411528], [0, 0, 0, 12313978]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 9)⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 9)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16689191], [0, 0, 0, 15597064], [0, 0, 0, 14504937], [0, 0, 0, 13412810], [0, 0, 0, 12320683]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩))))

private theorem ok_b0_p37_28 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_21 spec_b0_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_29 : SlimCountTreeJ := .split 3 t_b0_p37_27 t_b0_p37_28

private theorem ok_b0_p37_29 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_21 spec_b0_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨14, 32⟩, uShiftU := ⟨15, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨15, 32⟩, uShiftU := ⟨16, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_27 ok_b0_p37_28

private def t_b0_p37_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21202711], [0, 0, 0, 20105162], [0, 0, 0, 19007612], [0, 0, 0, 17910063], [0, 0, 0, 16812514]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96158044361436491⟩), (false, ⟨false, 92723828491385187⟩), (false, ⟨false, 91865274523872361⟩), (false, ⟨false, 91435997540115948⟩), (false, ⟨false, 91221359048237741⟩), (false, ⟨false, 91114039802298638⟩), (false, ⟨false, 91060380179329086⟩), (true, ⟨false, 96158044361436491⟩), (true, ⟨false, 92723828491385187⟩), (true, ⟨false, 91865274523872361⟩), (true, ⟨false, 91435997540115948⟩), (true, ⟨false, 91221359048237741⟩), (true, ⟨false, 91114039802298638⟩), (true, ⟨false, 91060380179329086⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 21736391], [0, 0, 0, 20644264], [0, 0, 0, 19552137], [0, 0, 0, 18460010], [0, 0, 0, 17367883]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16824677], [0, 0, 0, 15730747], [0, 0, 0, 14636818], [0, 0, 0, 13542889], [0, 0, 0, 12448960]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p37_30 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_21 spec_b0_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨9573, 1000000⟩, lamU := ⟨19146, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_31 : SlimCountTreeJ := .split 1 t_b0_p37_29 t_b0_p37_30

private theorem ok_b0_p37_31 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_21 spec_b0_p37 5
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨9573, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨9573, 1000000⟩, lamU := ⟨19146, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_29 ok_b0_p37_30

private def t_b0_p37_32 : SlimCountTreeJ := .split 0 t_b0_p37_26 t_b0_p37_31

private theorem ok_b0_p37_32 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_9 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_32 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_20_eq pc_b0_p37_21_eq ok_b0_p37_26 ok_b0_p37_31

private def t_b0_p37_33 : SlimCountTreeJ := .split 3 t_b0_p37_19 t_b0_p37_32

private theorem ok_b0_p37_33 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_9 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_19 ok_b0_p37_32

private def t_b0_p37_34 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21416051], [0, 0, 0, 19228192], [0, 0, 0, 17040334], [0, 0, 0, 14852476], [0, 0, 0, 12664617]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p37_34 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_9 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨9573, 500000⟩, lamU := ⟨19146, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_35 : SlimCountTreeJ := .split 1 t_b0_p37_33 t_b0_p37_34

private theorem ok_b0_p37_35 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_9 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 500000⟩, lamU := ⟨9573, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨9573, 500000⟩, lamU := ⟨19146, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_33 ok_b0_p37_34

private def t_b0_p37_36 : SlimCountTreeJ := .split 0 t_b0_p37_18 t_b0_p37_35

private theorem ok_b0_p37_36 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_36 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_8_eq pc_b0_p37_9_eq ok_b0_p37_18 ok_b0_p37_35

private def t_b0_p37_37 : SlimCountTreeJ := .split 3 t_b0_p37_7 t_b0_p37_36

private theorem ok_b0_p37_37 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_7 ok_b0_p37_36

private def t_b0_p37_38 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward) .leafJointInward)))

private theorem ok_b0_p37_38 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 250000⟩, lamU := ⟨19146, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_39 : SlimCountTreeJ := .split 1 t_b0_p37_37 t_b0_p37_38

private theorem ok_b0_p37_39 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 250000⟩, lamU := ⟨19146, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_37 ok_b0_p37_38

private def t_b0_p37_40 : SlimCountTreeJ := .split 3 t_b0_p37_6 t_b0_p37_39

private theorem ok_b0_p37_40 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_6 ok_b0_p37_39

private def t_b0_p37_41 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_41 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 125000⟩, lamU := ⟨19146, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_42 : SlimCountTreeJ := .split 1 t_b0_p37_40 t_b0_p37_41

private theorem ok_b0_p37_42 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 125000⟩, lamU := ⟨19146, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_40 ok_b0_p37_41

private def t_b0_p37_43 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [8], 5, true⟩))) (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [10], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8678747], [0, 0, 0, 10213495], [0, 0, 0, 13486633], [0, 0, 0, 16759770], [0, 0, 0, 20032908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p37_43 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_44 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4674544], [0, 0, 0, 5374452], [0, 0, 0, 7052334], [0, 0, 0, 8730217], [0, 0, 0, 10408099]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))

private theorem ok_b0_p37_44 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 250000⟩, lamU := ⟨19146, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_45 : SlimCountTreeJ := .split 1 t_b0_p37_43 t_b0_p37_44

private theorem ok_b0_p37_45 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨9573, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 250000⟩, lamU := ⟨19146, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_43 ok_b0_p37_44

private def t_b0_p37_46 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩))))

private theorem ok_b0_p37_46 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_46 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_47 : SlimCountTreeJ := .split 3 t_b0_p37_45 t_b0_p37_46

private theorem ok_b0_p37_47 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_45 ok_b0_p37_46

private def t_b0_p37_48 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_48 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 125000⟩, lamU := ⟨19146, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_49 : SlimCountTreeJ := .split 1 t_b0_p37_47 t_b0_p37_48

private theorem ok_b0_p37_49 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 125000⟩, lamU := ⟨9573, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 125000⟩, lamU := ⟨19146, 125000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_47 ok_b0_p37_48

private def t_b0_p37_50 : SlimCountTreeJ := .split 3 t_b0_p37_42 t_b0_p37_49

private theorem ok_b0_p37_50 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_42 ok_b0_p37_49

private def t_b0_p37_51 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_51 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 62500⟩, lamU := ⟨19146, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_52 : SlimCountTreeJ := .split 1 t_b0_p37_50 t_b0_p37_51

private theorem ok_b0_p37_52 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      spec_b0_p37.rootBoxShift t_b0_p37_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 62500⟩, lamU := ⟨19146, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_50 ok_b0_p37_51

private def t_b0_p37_53 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 18697285], [0, 0, 0, 17027085], [0, 0, 0, 15356885], [0, 0, 0, 13686685], [0, 0, 0, 12016484]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward))

private theorem ok_b0_p37_53 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_54 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_54 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 6
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 62500⟩, lamU := ⟨19146, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ } t_b0_p37_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_55 : SlimCountTreeJ := .split 1 t_b0_p37_53 t_b0_p37_54

private theorem ok_b0_p37_55 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 6
      spec_b0_p37.rootBoxShift t_b0_p37_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 62500⟩, lamU := ⟨9573, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨9573, 62500⟩, lamU := ⟨19146, 62500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨49197, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_53 ok_b0_p37_54

private def t_b0_p37_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_56 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 7
      spec_b0_p37.rootBoxShift t_b0_p37_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_57 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_57 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 8
      spec_b0_p37.rootBoxShift t_b0_p37_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_58 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_58 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 9
      spec_b0_p37.rootBoxShift t_b0_p37_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_59 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 10
      spec_b0_p37.rootBoxShift t_b0_p37_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_60 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 11
      spec_b0_p37.rootBoxShift t_b0_p37_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_61 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_61 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 12
      spec_b0_p37.rootBoxShift t_b0_p37_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_62 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 13
      spec_b0_p37.rootBoxShift t_b0_p37_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_63 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 14
      spec_b0_p37.rootBoxShift t_b0_p37_63 = true := by
  prawitz_kernel_rfl

private def roots_b0_p37 : List SlimCountTreeJ :=
  [t_b0_p37_1, t_b0_p37_2, t_b0_p37_3, t_b0_p37_4, t_b0_p37_5, t_b0_p37_52, t_b0_p37_55, t_b0_p37_56, t_b0_p37_57, t_b0_p37_58, t_b0_p37_59, t_b0_p37_60, t_b0_p37_61, t_b0_p37_62, t_b0_p37_63]

private theorem roots_b0_p37_ok :
    checkJointCountForestFast spec_b0_p37 roots_b0_p37 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p37_eq rc0_b0_p37_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p37_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p37_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p37_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p37_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p37_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p37_52
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p37_55
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p37_56
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p37_57
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p37_58
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p37_59
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p37_60
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p37_61
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p37_62
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p37_63
    (by decide))))))))))))))))

theorem b0_p37_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p37 P H) :
    Real.sqrt (spec_b0_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p37.n H - gaussianCDF (H / Real.sqrt (spec_b0_p37.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p37_ok

end BerryEsseen.Data.Finite12To14.N14

end
