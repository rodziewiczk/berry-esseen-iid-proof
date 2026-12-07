module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p45 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    lamMax := ⟨967, 3125⟩, d0 := ⟨22259, 200000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨21, 10⟩,
    outer0 := ⟨471767, 1000000⟩, outer1 := ⟨267697, 500000⟩,
    hMinus := ⟨1680313, 1000000⟩, hPlus := ⟨1581789, 1000000⟩,
    dCap := ⟨970503, 1000000⟩,
    bCharge := ⟨2763, 125000⟩, gCharge := ⟨8521513, 1000000⟩, hCharge := ⟨766223, 250000⟩,
    gapA := ⟨331307, 500000⟩, gapB := ⟨836767, 1000000⟩,
    quads := [
    { a := ⟨false, 10943, 15625⟩, fPlus := ⟨false, 73319, 200000⟩, fMinus := ⟨false, 57801, 125000⟩, qBudget := ⟨51167, 100000⟩ },
    { a := ⟨false, 744901, 1000000⟩, fPlus := ⟨false, 73319, 200000⟩, fMinus := ⟨false, 57801, 125000⟩, qBudget := ⟨143061, 250000⟩ },
    { a := ⟨false, 350293, 500000⟩, fPlus := ⟨false, 45823, 125000⟩, fMinus := ⟨false, 115633, 250000⟩, qBudget := ⟨255967, 500000⟩ },
    { a := ⟨false, 745161, 1000000⟩, fPlus := ⟨false, 45823, 125000⟩, fMinus := ⟨false, 115633, 250000⟩, qBudget := ⟨14313, 25000⟩ },
    { a := ⟨false, 627831, 1000000⟩, fPlus := ⟨false, 14653, 40000⟩, fMinus := ⟨false, 465351, 1000000⟩, qBudget := ⟨25897, 50000⟩ },
    { a := ⟨false, 167363, 250000⟩, fPlus := ⟨false, 14653, 40000⟩, fMinus := ⟨false, 465351, 1000000⟩, qBudget := ⟨578799, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 11501, 500000⟩, ⟨false, 73749, 500000⟩)),
    useAlloc := false }

private def sqN_bn_p45 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p45_eq :
    sqN_bn_p45 = sqrtCheckedF (DInterval.ofNat spec_bn_p45.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p45 : ProbSlabCache :=
  { n := 13, pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    massTbl := [(⟨false, 382753012491949⟩, ⟨false, 485863979835084⟩), (⟨false, 4238635212410833⟩, ⟨false, 5167825967336799⟩), (⟨false, 21664135530099816⟩, ⟨false, 25369327476016992⟩), (⟨false, 67666991223645242⟩, ⟨false, 76107982428051002⟩), (⟨false, 144105629457762830⟩, ⟨false, 155675418602831985⟩), (⟨false, 220961965168569339⟩, ⟨false, 229267434669625638⟩), (⟨false, 250109928730498980⟩, ⟨false, 250969145623562652⟩), (⟨false, 204635396234044776⟩, ⟨false, 213788531457108036⟩), (⟨false, 125571720416344488⟩, ⟨false, 136587117319819452⟩), (⟨false, 57078054734702430⟩, ⟨false, 64639993793330670⟩), (⟨false, 18680090640448094⟩, ⟨false, 22025479366616440⟩), (⟨false, 4168284688364394⟩, ⟨false, 5117030559920994⟩), (⟨false, 568402457504232⟩, ⟨false, 726491993075212⟩), (⟨false, 35773581241525⟩, ⟨false, 47604888435128⟩)],
    cumHiTbl := [⟨false, 485863979835084⟩, ⟨false, 5653689947171883⟩, ⟨false, 31023017423188875⟩, ⟨false, 107130999851239877⟩, ⟨false, 262806418454071862⟩, ⟨false, 492073853123697500⟩, ⟨false, 742183781854198196⟩, ⟨false, 946819178088244688⟩, ⟨false, 1072390898504591750⟩, ⟨false, 1129468953239294895⟩, ⟨false, 1148149043879743275⟩, ⟨false, 1152317328568107747⟩, ⟨false, 1152885731025612005⟩, ⟨false, 1152921504606853531⟩],
    cdfMidTbl := [⟨⟨false, 431473640901235⟩, ⟨false, 431473640901237⟩⟩, ⟨⟨false, 5114348110499053⟩, ⟨false, 5114348110499068⟩⟩, ⟨⟨false, 28571682609585307⟩, ⟨false, 28571682609585478⟩⟩, ⟨⟨false, 100378385464586421⟩, ⟨false, 100378385464586878⟩⟩, ⟨⟨false, 250250173533510771⟩, ⟨false, 250250173533511943⟩⟩, ⟨⟨false, 475470346796719752⟩, ⟨false, 475470346796722211⟩⟩, ⟨⟨false, 726174148227325704⟩, ⟨false, 726174148227329879⟩⟩, ⟨⟨false, 935477321898748392⟩, ⟨false, 935477321898754283⟩⟩, ⟨⟨false, 1066531832018699238⟩, ⟨false, 1066531832018706416⟩⟩, ⟨⟨false, 1127316543644160633⟩, ⟨false, 1127316543644168526⟩⟩, ⟨⟨false, 1147615291379635699⟩, ⟨false, 1147615291379643878⟩⟩, ⟨⟨false, 1152237108003309325⟩, ⟨false, 1152237108003317582⟩⟩, ⟨⟨false, 1152880204811802139⟩, ⟨false, 1152880204811810409⟩⟩, ⟨⟨false, 1152921504606842961⟩, ⟨false, 1152921504606851233⟩⟩] }

private theorem rc0_bn_p45_eq :
    rc0_bn_p45 = buildProbSlabCache spec_bn_p45.n
      spec_bn_p45.rootBoxShift.pL spec_bn_p45.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p45_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_1 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 0
      spec_bn_p45.rootBoxShift t_bn_p45_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_2 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 1
      spec_bn_p45.rootBoxShift t_bn_p45_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_3 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 2
      spec_bn_p45.rootBoxShift t_bn_p45_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_4 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 3
      spec_bn_p45.rootBoxShift t_bn_p45_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_5 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 4
      spec_bn_p45.rootBoxShift t_bn_p45_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 1 .leafRhoVarEmpty (.split 3 (.split 2 (.leafRhoFloor ⟨114919522, 1000000000⟩ ⟨⟨[(false, ⟨false, 31666704399959132⟩), (false, ⟨false, 31454486979437486⟩), (false, ⟨false, 31427959801872280⟩), (false, ⟨false, 31414696213089677⟩), (false, ⟨false, 31408064418698375⟩), (true, ⟨false, 10186436185039000⟩), (true, ⟨false, 9337566502952416⟩), (true, ⟨false, 8913131661909124⟩), (true, ⟨false, 8899868073126521⟩)], [(false, ⟨false, 31362652170386064⟩), (false, ⟨false, 31339946046229909⟩), (false, ⟨false, 31334269515190870⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 30)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p45_6 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_7 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 21)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩))) .leafJointInward)) .leafJointInward)))

private theorem ok_bn_p45_7 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_8 : SlimCountTreeJ := .split 1 t_bn_p45_6 t_bn_p45_7

private theorem ok_bn_p45_8 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 5
      spec_bn_p45.rootBoxShift t_bn_p45_8 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_6 ok_bn_p45_7

private def t_bn_p45_9 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p45_9 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 12500⟩, lamU := ⟨967, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_10 : SlimCountTreeJ :=
  (.split 1 (.leafRhoFloor ⟨114919522, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41482993634269025⟩), (false, ⟨false, 36947751546462307⟩), (false, ⟨false, 34680130502558948⟩), (false, ⟨false, 34113225241583108⟩), (false, ⟨false, 33829772611095188⟩), (false, ⟨false, 33758909453473208⟩), (false, ⟨false, 33723477874662218⟩), (false, ⟨false, 33705762085256723⟩), (false, ⟨false, 33696904190553975⟩), (true, ⟨false, 30693573568521265⟩), (true, ⟨false, 21623089392907829⟩), (true, ⟨false, 21339636762419909⟩), (true, ⟨false, 21268773604797929⟩), (true, ⟨false, 21251057815392434⟩)], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41834951636326449⟩), (false, ⟨false, 32803592779847253⟩), (true, ⟨false, 30341615566463840⟩), (true, ⟨false, 21310256709984644⟩), (true, ⟨false, 20181336852924744⟩), (true, ⟨false, 19899106888659769⟩)], [], (.ownSingle 9)⟩, [], [4], 3, true⟩)))))))

private theorem ok_bn_p45_10 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p45_11 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 25000⟩, lamU := ⟨2901, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_12 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p45_12 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_12 = true := by
  prawitz_kernel_rfl

private def pc_bn_p45_13 : ProbSlabCache :=
  { n := 13, pL := ⟨90, 200⟩, pU := ⟨91, 200⟩,
    massTbl := [(⟨false, 431473640901235⟩, ⟨false, 485863979835084⟩), (⟨false, 4682874469597818⟩, ⟨false, 5167825967336799⟩), (⟨false, 23457334499086254⟩, ⟨false, 25369327476016992⟩), (⟨false, 71806702855001114⟩, ⟨false, 76107982428051002⟩), (⟨false, 149871788068924350⟩, ⟨false, 155675418602831985⟩), (⟨false, 225220173263208981⟩, ⟨false, 229267434669625638⟩), (⟨false, 250109928730498980⟩, ⟨false, 250703801430607668⟩), (⟨false, 204635396234044776⟩, ⟨false, 209303173671424404⟩), (⟨false, 125571720416344488⟩, ⟨false, 131054510119952133⟩), (⟨false, 57078054734702430⟩, ⟨false, 60784711625462110⟩), (⟨false, 18680090640448094⟩, ⟨false, 20298747735475352⟩), (⟨false, 4168284688364394⟩, ⟨false, 4621816623673704⟩), (⟨false, 568402457504232⟩, ⟨false, 643096808492827⟩), (⟨false, 35773581241525⟩, ⟨false, 41299795040824⟩)],
    cumHiTbl := [⟨false, 485863979835084⟩, ⟨false, 5653689947171883⟩, ⟨false, 31023017423188875⟩, ⟨false, 107130999851239877⟩, ⟨false, 262806418454071862⟩, ⟨false, 492073853123697500⟩, ⟨false, 742183781854198196⟩, ⟨false, 946819178088244688⟩, ⟨false, 1072390898504591750⟩, ⟨false, 1129468953239294895⟩, ⟨false, 1148149043879743275⟩, ⟨false, 1152317328568107747⟩, ⟨false, 1152885731025612005⟩, ⟨false, 1152921504606853531⟩],
    cdfMidTbl := [⟨⟨false, 457923936531158⟩, ⟨false, 457923936531160⟩⟩, ⟨⟨false, 5377992533142183⟩, ⟨false, 5377992533142211⟩⟩, ⟨⟨false, 29776140916336587⟩, ⟨false, 29776140916336693⟩⟩, ⟨⟨false, 103713299867539277⟩, ⟨false, 103713299867539669⟩⟩, ⟨⟨false, 256483000440229192⟩, ⟨false, 256483000440230299⟩⟩, ⟨⟨false, 483754089237408619⟩, ⟨false, 483754089237411013⟩⟩, ⟨⟨false, 734201986176767023⟩, ⟨false, 734201986176771133⟩⟩, ⟨⟨false, 941193170405185327⟩, ⟨false, 941193170405191153⟩⟩, ⟨⟨false, 1069499349670061797⟩, ⟨false, 1069499349670068910⟩⟩, ⟨⟨false, 1128412131118419062⟩, ⟨false, 1128412131118426890⟩⟩, ⟨⟨false, 1147888320053857726⟩, ⟨false, 1147888320053865840⟩⟩, ⟨⟨false, 1152278345206179496⟩, ⟨false, 1152278345206187688⟩⟩, ⟨⟨false, 1152883059477541931⟩, ⟨false, 1152883059477550149⟩⟩, ⟨⟨false, 1152921504606841755⟩, ⟨false, 1152921504606849975⟩⟩] }

private theorem pc_bn_p45_13_eq :
    pc_bn_p45_13 = buildProbSlabCache spec_bn_p45.n ⟨90, 200⟩ ⟨91, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p45_14 : ProbSlabCache :=
  { n := 13, pL := ⟨91, 200⟩, pU := ⟨92, 200⟩,
    massTbl := [(⟨false, 382753012491949⟩, ⟨false, 431473640901237⟩), (⟨false, 4238635212410833⟩, ⟨false, 4682874469597831⟩), (⟨false, 21664135530099816⟩, ⟨false, 23457334499086410⟩), (⟨false, 67666991223645242⟩, ⟨false, 71806702855001400⟩), (⟨false, 144105629457762830⟩, ⟨false, 149871788068925065⟩), (⟨false, 220961965168569339⟩, ⟨false, 225220173263210268⟩), (⟨false, 250703801430605952⟩, ⟨false, 250969145623562652⟩), (⟨false, 209303173671422688⟩, ⟨false, 213788531457108036⟩), (⟨false, 131054510119950846⟩, ⟨false, 136587117319819452⟩), (⟨false, 60784711625461395⟩, ⟨false, 64639993793330670⟩), (⟨false, 20298747735475066⟩, ⟨false, 22025479366616440⟩), (⟨false, 4621816623673626⟩, ⟨false, 5117030559920994⟩), (⟨false, 643096808492814⟩, ⟨false, 726491993075212⟩), (⟨false, 41299795040822⟩, ⟨false, 47604888435128⟩)],
    cumHiTbl := [⟨false, 431473640901237⟩, ⟨false, 5114348110499068⟩, ⟨false, 28571682609585478⟩, ⟨false, 100378385464586878⟩, ⟨false, 250250173533511943⟩, ⟨false, 475470346796722211⟩, ⟨false, 726174148227329879⟩, ⟨false, 935477321898754283⟩, ⟨false, 1066531832018706416⟩, ⟨false, 1127316543644168526⟩, ⟨false, 1147615291379643878⟩, ⟨false, 1152237108003317582⟩, ⟨false, 1152880204811810409⟩, ⟨false, 1152921504606851233⟩],
    cdfMidTbl := [⟨⟨false, 406439953126373⟩, ⟨false, 406439953126375⟩⟩, ⟨⟨false, 4862295476110901⟩, ⟨false, 4862295476110916⟩⟩, ⟨⟨false, 27408513744484181⟩, ⟨false, 27408513744484352⟩⟩, ⟨⟨false, 97125161016735303⟩, ⟨false, 97125161016735760⟩⟩, ⟨⟨false, 244108415058462978⟩, ⟨false, 244108415058464150⟩⟩, ⟨⟨false, 467224930640698539⟩, ⟨false, 467224930640700998⟩⟩, ⟨⟨false, 718102487332243179⟩, ⟨false, 718102487332247354⟩⟩, ⟨⟨false, 929672039749537107⟩, ⟨false, 929672039749542998⟩⟩, ⟨⟨false, 1063487344216235247⟩, ⟨false, 1063487344216242425⟩⟩, ⟨⟨false, 1126181150456393197⟩, ⟨false, 1126181150456401090⟩⟩, ⟨⟨false, 1147329475879340491⟩, ⟨false, 1147329475879348670⟩⟩, ⟨⟨false, 1152193502128690291⟩, ⟨false, 1152193502128698626⟩⟩, ⟨⟨false, 1152877155587700293⟩, ⟨false, 1152877155587708641⟩⟩, ⟨⟨false, 1152921504606842026⟩, ⟨false, 1152921504606850376⟩⟩] }

private theorem pc_bn_p45_14_eq :
    pc_bn_p45_14 = buildProbSlabCache spec_bn_p45.n ⟨91, 200⟩ ⟨92, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p45_15 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p45_15 :
    checkJointSubtreeFast sqN_bn_p45 pc_bn_p45_13 spec_bn_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_16 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p45_16 :
    checkJointSubtreeFast sqN_bn_p45 pc_bn_p45_14 spec_bn_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_17 : SlimCountTreeJ := .split 0 t_bn_p45_15 t_bn_p45_16

private theorem ok_bn_p45_17 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_17 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p45_13_eq pc_bn_p45_14_eq ok_bn_p45_15 ok_bn_p45_16

private def t_bn_p45_18 : SlimCountTreeJ := .split 3 t_bn_p45_12 t_bn_p45_17

private theorem ok_bn_p45_18 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_12 ok_bn_p45_17

private def t_bn_p45_19 : SlimCountTreeJ := .split 1 t_bn_p45_11 t_bn_p45_18

private theorem ok_bn_p45_19 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 25000⟩, lamU := ⟨2901, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_11 ok_bn_p45_18

private def t_bn_p45_20 : SlimCountTreeJ := .split 2 t_bn_p45_10 t_bn_p45_19

private theorem ok_bn_p45_20 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_10 ok_bn_p45_19

private def t_bn_p45_21 : SlimCountTreeJ :=
  (.split 1 (.leafRhoFloor ⟨114919522, 1000000000⟩ ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p45_21 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_22 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.leafRhoFloor ⟨99607341, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leafRhoFloor ⟨104491833, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p45_22 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 25000⟩, lamU := ⟨2901, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_23 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12956959732230306⟩), (false, ⟨false, 6478479866115153⟩), (false, ⟨false, 3239239933057576⟩), (false, ⟨false, 1619619966528788⟩), (false, ⟨false, 809809983264394⟩), (false, ⟨false, 404904991632197⟩), (false, ⟨false, 202452495816098⟩), (false, ⟨false, 151839371862073⟩), (true, ⟨false, 57385430155532074⟩), (true, ⟨false, 50906950289416921⟩), (true, ⟨false, 47667710356359344⟩), (true, ⟨false, 46048090389830556⟩), (true, ⟨false, 45238280406566162⟩), (true, ⟨false, 44833375414933965⟩), (true, ⟨false, 44630922919117866⟩), (true, ⟨false, 44624596278623612⟩)], [(false, ⟨false, 75919685931036⟩), (false, ⟨false, 37959842965518⟩), (false, ⟨false, 18979921482759⟩), (false, ⟨false, 9489960741379⟩), (false, ⟨false, 4744980370689⟩), (false, ⟨false, 2372490185344⟩), (false, ⟨false, 1186245092672⟩), (false, ⟨false, 593122546336⟩), (false, ⟨false, 296561273168⟩), (false, ⟨false, 148280636584⟩), (false, ⟨false, 74140318292⟩), (false, ⟨false, 37070159146⟩), (true, ⟨false, 44526533350962690⟩), (true, ⟨false, 44477501887132229⟩), (true, ⟨false, 44452986155216998⟩), (true, ⟨false, 44440728289259383⟩), (true, ⟨false, 44434599356280575⟩), (true, ⟨false, 44431534889791171⟩), (true, ⟨false, 44430002656546469⟩), (true, ⟨false, 44429236539924118⟩), (true, ⟨false, 44428853481612943⟩), (true, ⟨false, 44428661952457355⟩), (true, ⟨false, 44428566187879561⟩), (true, ⟨false, 44428518305590664⟩), (false, ⟨false, 18535079573⟩), (false, ⟨false, 9267539786⟩), (false, ⟨false, 4633769893⟩), (false, ⟨false, 2316884946⟩), (false, ⟨false, 1158442473⟩), (false, ⟨false, 579221236⟩), (false, ⟨false, 289610618⟩), (false, ⟨false, 144805309⟩), (false, ⟨false, 72402654⟩), (false, ⟨false, 36201327⟩), (false, ⟨false, 18100663⟩), (false, ⟨false, 9050331⟩), (true, ⟨false, 44428494364446216⟩), (true, ⟨false, 44428482393873992⟩), (true, ⟨false, 44428476408587880⟩), (true, ⟨false, 44428473415944824⟩), (true, ⟨false, 44428471919623296⟩), (true, ⟨false, 44428471171462532⟩), (true, ⟨false, 44428470797382150⟩), (true, ⟨false, 44428470610341959⟩), (true, ⟨false, 44428470516821863⟩), (true, ⟨false, 44428470470061815⟩), (true, ⟨false, 44428470446681791⟩), (true, ⟨false, 44428470434991779⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 13840087638387486⟩), (false, ⟨false, 6920043819193743⟩), (false, ⟨false, 3460021909596871⟩), (false, ⟨false, 1730010954798435⟩), (false, ⟨false, 1513759585448630⟩), (false, ⟨false, 1486728164279904⟩), (false, ⟨false, 1473212453695541⟩), (false, ⟨false, 1466454598403360⟩), (true, ⟨false, 57774205898917871⟩), (true, ⟨false, 50854162079724128⟩), (true, ⟨false, 47394140170127256⟩), (true, ⟨false, 46529134692728038⟩), (true, ⟨false, 46096631954028429⟩), (true, ⟨false, 45880380584678624⟩), (true, ⟨false, 45826317742341173⟩), (true, ⟨false, 45819559887048991⟩)], [(false, ⟨false, 1283147773602940⟩), (false, ⟨false, 1237321067402835⟩), (false, ⟨false, 1214407714302782⟩), (false, ⟨false, 1202951037752756⟩), (false, ⟨false, 1197222699477743⟩), (false, ⟨false, 1194358530340236⟩), (false, ⟨false, 1192926445771483⟩), (false, ⟨false, 1192210403487106⟩), (false, ⟨false, 1191852382344918⟩), (true, ⟨false, 45348199480419339⟩), (true, ⟨false, 45112519277104513⟩), (true, ⟨false, 45053599226275806⟩), (true, ⟨false, 45024139200861453⟩), (true, ⟨false, 45009409188154276⟩), (true, ⟨false, 45002044181800688⟩), (true, ⟨false, 44998361678623894⟩), (true, ⟨false, 44996520427035497⟩), (true, ⟨false, 44995599801241298⟩), (true, ⟨false, 44995139488344199⟩), (false, ⟨false, 1042870834551803⟩), (false, ⟨false, 1005625447603524⟩), (false, ⟨false, 1003297610919256⟩), (false, ⟨false, 1003006631333722⟩), (true, ⟨false, 44978561031659608⟩), (true, ⟨false, 44974416417488460⟩), (true, ⟨false, 44973380263945673⟩), (true, ⟨false, 44973121225559976⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p45_23 :
    checkJointSubtreeFast sqN_bn_p45 pc_bn_p45_13 spec_bn_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_24 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩) (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14352605329114630⟩), (false, ⟨false, 7176302664557315⟩), (false, ⟨false, 3588151332278657⟩), (false, ⟨false, 2691113499208992⟩), (false, ⟨false, 2242594582674160⟩), (false, ⟨false, 2186529718107306⟩), (false, ⟨false, 2172513501965592⟩), (false, ⟨false, 2165505393894735⟩), (true, ⟨false, 57802710453759996⟩), (true, ⟨false, 50626407789202681⟩), (true, ⟨false, 47038256456924023⟩), (true, ⟨false, 46589737540389190⟩), (true, ⟨false, 46365478082121774⟩), (true, ⟨false, 46253348352988066⟩), (true, ⟨false, 46225315920704639⟩)], [(false, ⟨false, 2131669372115129⟩), (false, ⟨false, 2114751361225326⟩), (false, ⟨false, 2106292355780425⟩), (false, ⟨false, 2102062853057974⟩), (true, ⟨false, 45878414571197229⟩), (true, ⟨false, 45704963896443524⟩), (true, ⟨false, 45618238559066672⟩), (true, ⟨false, 45574875890378246⟩), (true, ⟨false, 45553194556034033⟩), (true, ⟨false, 45542353888861926⟩), (true, ⟨false, 45536933555275873⟩), (true, ⟨false, 45534223388482846⟩), (true, ⟨false, 45532868305086333⟩), (true, ⟨false, 45532190763388076⟩), (false, ⟨false, 1970683924741850⟩), (false, ⟨false, 1954261558702334⟩), (false, ⟨false, 1950155967192455⟩), (false, ⟨false, 1948103171437515⟩), (false, ⟨false, 1947076773560045⟩), (false, ⟨false, 1946563574621310⟩), (true, ⟨false, 45499658175282721⟩), (true, ⟨false, 45483391881230043⟩), (true, ⟨false, 45475258734203704⟩), (true, ⟨false, 45471192160690535⟩), (true, ⟨false, 45469158873933950⟩), (true, ⟨false, 45468142230555658⟩), (true, ⟨false, 45467633908866512⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 14600212357760607⟩), (false, ⟨false, 7300106178880303⟩), (false, ⟨false, 3650053089440151⟩), (false, ⟨false, 2737539817080113⟩), (false, ⟨false, 2509411498990103⟩), (false, ⟨false, 2452379419467600⟩), (false, ⟨false, 2423863379706349⟩), (false, ⟨false, 2409605359825723⟩), (false, ⟨false, 2402476349885410⟩), (true, ⟨false, 57576354845029683⟩), (true, ⟨false, 50276248666149379⟩), (true, ⟨false, 46626195576709227⟩), (true, ⟨false, 46169938940529208⟩), (true, ⟨false, 46112906861006705⟩), (true, ⟨false, 46084390821245454⟩), (true, ⟨false, 46070132801364828⟩), (true, ⟨false, 46063003791424515⟩)], [(true, ⟨false, 45677146128405085⟩), (true, ⟨false, 45484217296895370⟩), (true, ⟨false, 45387752881140512⟩), (true, ⟨false, 45363636777201797⟩), (true, ⟨false, 45351578725232440⟩), (true, ⟨false, 45345549699247761⟩), (true, ⟨false, 45342535186255422⟩), (true, ⟨false, 45341027929759252⟩), (true, ⟨false, 45340274301511167⟩), (false, ⟨false, 2327398963951490⟩), (false, ⟨false, 2289860270984530⟩), (false, ⟨false, 2271090924501050⟩), (false, ⟨false, 2266398587880180⟩), (false, ⟨false, 2265225503724962⟩), (true, ⟨false, 45335656856561475⟩), (true, ⟨false, 45333348134086629⟩), (true, ⟨false, 45332193772849206⟩), (true, ⟨false, 45331616592230494⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p45_24 :
    checkJointSubtreeFast sqN_bn_p45 pc_bn_p45_14 spec_bn_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_25 : SlimCountTreeJ := .split 0 t_bn_p45_23 t_bn_p45_24

private theorem ok_bn_p45_25 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p45_13_eq pc_bn_p45_14_eq ok_bn_p45_23 ok_bn_p45_24

private def t_bn_p45_26 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))

private theorem ok_bn_p45_26 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_27 : SlimCountTreeJ := .split 3 t_bn_p45_25 t_bn_p45_26

private theorem ok_bn_p45_27 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_25 ok_bn_p45_26

private def t_bn_p45_28 : SlimCountTreeJ := .split 1 t_bn_p45_22 t_bn_p45_27

private theorem ok_bn_p45_28 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 25000⟩, lamU := ⟨2901, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 25000⟩, lamU := ⟨3868, 25000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_22 ok_bn_p45_27

private def t_bn_p45_29 : SlimCountTreeJ := .split 2 t_bn_p45_21 t_bn_p45_28

private theorem ok_bn_p45_29 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_21 ok_bn_p45_28

private def t_bn_p45_30 : SlimCountTreeJ := .split 3 t_bn_p45_20 t_bn_p45_29

private theorem ok_bn_p45_30 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_20 ok_bn_p45_29

private def t_bn_p45_31 : SlimCountTreeJ := .split 1 t_bn_p45_9 t_bn_p45_30

private theorem ok_bn_p45_31 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 12500⟩, lamU := ⟨967, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 12500⟩, lamU := ⟨1934, 12500⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_9 ok_bn_p45_30

private def t_bn_p45_32 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p45_32 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_33 : SlimCountTreeJ := .split 3 t_bn_p45_31 t_bn_p45_32

private theorem ok_bn_p45_33 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_31 ok_bn_p45_32

private def t_bn_p45_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p45_34 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_35 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p45_35 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_36 : SlimCountTreeJ := .split 3 t_bn_p45_34 t_bn_p45_35

private theorem ok_bn_p45_36 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_34 ok_bn_p45_35

private def t_bn_p45_37 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p45_37 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 12500⟩, lamU := ⟨3868, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_38 : SlimCountTreeJ := .split 1 t_bn_p45_36 t_bn_p45_37

private theorem ok_bn_p45_38 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 12500⟩, lamU := ⟨3868, 12500⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_36 ok_bn_p45_37

private def t_bn_p45_39 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24453218179031575⟩), (false, ⟨false, 18836930994480227⟩), (false, ⟨false, 16028787402204553⟩), (false, ⟨false, 15326751504135634⟩), (false, ⟨false, 15151242529618404⟩), (false, ⟨false, 15063488042359789⟩), (false, ⟨false, 15041549420545135⟩), (false, ⟨false, 15036064765091471⟩), (true, ⟨false, 39594451204385943⟩), (true, ⟨false, 33978164019834595⟩), (true, ⟨false, 31170020427558921⟩), (true, ⟨false, 30467984529490002⟩), (true, ⟨false, 30116966580455543⟩), (true, ⟨false, 29941457605938313⟩), (true, ⟨false, 29919518984123659⟩), (true, ⟨false, 29914034328669995⟩)], [(false, ⟨false, 14582209526300823⟩), (false, ⟨false, 14355281906905499⟩), (false, ⟨false, 14241818097207837⟩), (false, ⟨false, 14185086192359006⟩), (false, ⟨false, 14156720239934590⟩), (false, ⟨false, 14142537263722382⟩), (false, ⟨false, 14135445775616278⟩), (false, ⟨false, 14131900031563226⟩), (false, ⟨false, 14130127159536700⟩), (false, ⟨false, 14129240723523437⟩), (false, ⟨false, 14128797505516806⟩), (true, ⟨false, 29137955581976621⟩), (true, ⟨false, 28943935895303277⟩), (true, ⟨false, 28895430973634941⟩), (true, ⟨false, 28871178512800773⟩), (true, ⟨false, 28859052282383689⟩), (true, ⟨false, 28856020724779418⟩), (true, ⟨false, 28855262835378350⟩), (false, ⟨false, 13901759081619824⟩), (false, ⟨false, 13788239869671333⟩), (false, ⟨false, 13731480263697088⟩), (false, ⟨false, 13703100460709965⟩), (false, ⟨false, 13688910559216404⟩), (false, ⟨false, 13681815608469623⟩), (false, ⟨false, 13678268133096233⟩), (false, ⟨false, 13676494395409538⟩), (false, ⟨false, 13675607526566190⟩), (false, ⟨false, 13675164092144516⟩), (false, ⟨false, 13674942374933679⟩), (true, ⟨false, 28731916335354574⟩), (true, ⟨false, 28670243085342686⟩), (true, ⟨false, 28654824772839714⟩), (true, ⟨false, 28652897483776842⟩), (true, ⟨false, 28651933839245406⟩), (true, ⟨false, 28651452016979688⟩), (true, ⟨false, 28651211105846829⟩), (true, ⟨false, 28651090650280400⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10752427065246322⟩), (false, ⟨false, 8064320298934741⟩), (false, ⟨false, 7392293607356846⟩), (false, ⟨false, 7224286934462372⟩), (false, ⟨false, 7140283598015135⟩), (false, ⟨false, 7098281929791516⟩), (false, ⟨false, 7077281095679707⟩), (true, ⟨false, 53295242318171195⟩), (true, ⟨false, 51951188935015404⟩), (true, ⟨false, 51615175589226456⟩), (true, ⟨false, 51447168916331982⟩), (true, ⟨false, 51405167248108363⟩), (true, ⟨false, 51394666831052458⟩)], [(true, ⟨false, 50841426107419483⟩), (true, ⟨false, 50703115926511239⟩), (true, ⟨false, 50633960836057117⟩), (true, ⟨false, 50599383290830056⟩), (true, ⟨false, 50582094518216526⟩), (true, ⟨false, 50573450131909761⟩), (true, ⟨false, 50569127938756378⟩), (true, ⟨false, 50566966842179687⟩), (true, ⟨false, 50559130756643305⟩), (true, ⟨false, 50557171735259209⟩)], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 10020042340164988⟩), (false, ⟨false, 7515031755123741⟩), (false, ⟨false, 6262526462603117⟩), (false, ⟨false, 5636273816342805⟩), (false, ⟨false, 5597133025951535⟩), (true, ⟨false, 51806232480590969⟩), (true, ⟨false, 49301221895549722⟩), (true, ⟨false, 48988095572419566⟩), (true, ⟨false, 48909813991637027⟩), (true, ⟨false, 48870673201245757⟩), (true, ⟨false, 48860888003647939⟩), (true, ⟨false, 48855995404849030⟩)], [(true, ⟨false, 48414132575822589⟩), (true, ⟨false, 48193201161309368⟩), (true, ⟨false, 48082735454052758⟩), (true, ⟨false, 48027502600424453⟩), (true, ⟨false, 47999886173610300⟩), (true, ⟨false, 47992982066906762⟩), (true, ⟨false, 47989530013554993⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24507848926701108⟩), (false, ⟨false, 18864246368314994⟩), (false, ⟨false, 16042445089121937⟩), (false, ⟨false, 15336994769323672⟩), (false, ⟨false, 15248813479348889⟩), (false, ⟨false, 15204722834361497⟩), (false, ⟨false, 15182677511867801⟩), (false, ⟨false, 15171654850620953⟩), (false, ⟨false, 15166143519997529⟩), (true, ⟨false, 39649081952055476⟩), (true, ⟨false, 34005479393669362⟩), (true, ⟨false, 31183678114476305⟩), (true, ⟨false, 30478227794678040⟩), (true, ⟨false, 30125502634778908⟩), (true, ⟨false, 30037321344804125⟩), (true, ⟨false, 30031810014180701⟩)], [(false, ⟨false, 14679768592480366⟩), (false, ⟨false, 14436581128721785⟩), (false, ⟨false, 14314987396842494⟩), (false, ⟨false, 14254190530902849⟩), (false, ⟨false, 14223792097933026⟩), (false, ⟨false, 14208592881448115⟩), (false, ⟨false, 14200993273205659⟩), (false, ⟨false, 14197193469084431⟩), (false, ⟨false, 14195293567023817⟩), (false, ⟨false, 14194343615993510⟩), (false, ⟨false, 14193868640478357⟩), (true, ⟨false, 29614326719456337⟩), (true, ⟨false, 29405585072094155⟩), (true, ⟨false, 29301214248413064⟩), (true, ⟨false, 29249028836572519⟩), (true, ⟨false, 29222936130652246⟩), (true, ⟨false, 29209889777692110⟩), (true, ⟨false, 29203366601212042⟩), (true, ⟨false, 29200105012972008⟩), (true, ⟨false, 29198474218851991⟩), (true, ⟨false, 29197658821791982⟩), (true, ⟨false, 29197251123261978⟩), (false, ⟨false, 13950562432840987⟩), (false, ⟨false, 13828909329022302⟩), (false, ⟨false, 13798496053067631⟩), (false, ⟨false, 13783289415090295⟩), (false, ⟨false, 13775686096101627⟩), (false, ⟨false, 13771884436607293⟩), (false, ⟨false, 13769983606860126⟩), (false, ⟨false, 13769033191986543⟩), (false, ⟨false, 13768557984549751⟩), (false, ⟨false, 13768320380831355⟩), (true, ⟨false, 28988407551267295⟩), (true, ⟨false, 28883985765269954⟩), (true, ⟨false, 28831774872271283⟩), (true, ⟨false, 28818722149021615⟩), (true, ⟨false, 28812195787396781⟩), (true, ⟨false, 28810564196990572⟩), (true, ⟨false, 28810156299389020⟩), (true, ⟨false, 28809952350588244⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10684276579522736⟩), (false, ⟨false, 8013207434642052⟩), (false, ⟨false, 6677672862201710⟩), (false, ⟨false, 6343789219091624⟩), (false, ⟨false, 6176847397536581⟩), (false, ⟨false, 6093376486759060⟩), (false, ⟨false, 6082942622911869⟩), (false, ⟨false, 6077725690988274⟩), (true, ⟨false, 53472654299233849⟩), (true, ⟨false, 50801585154353165⟩), (true, ⟨false, 50467701511243079⟩), (true, ⟨false, 50425966055854318⟩), (true, ⟨false, 50415532192007127⟩), (true, ⟨false, 50410315260083532⟩)], [(true, ⟨false, 49933944163810255⟩), (true, ⟨false, 49695758615673617⟩), (true, ⟨false, 49576665841605298⟩), (true, ⟨false, 49517119454571138⟩), (true, ⟨false, 49502232857812598⟩), (true, ⟨false, 49498511208622963⟩), (true, ⟨false, 49496650384028145⟩), (true, ⟨false, 49495012622147208⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24865940792987275⟩), (false, ⟨false, 19149175796911280⟩), (false, ⟨false, 16290793298873283⟩), (false, ⟨false, 15576197674363783⟩), (false, ⟨false, 15218899862109033⟩), (false, ⟨false, 15040250955981658⟩), (false, ⟨false, 14950926502917971⟩), (false, ⟨false, 14939760946285010⟩), (false, ⟨false, 14934178167968529⟩), (true, ⟨false, 39290990085769310⟩), (true, ⟨false, 33574225089693315⟩), (true, ⟨false, 30715842591655318⟩), (true, ⟨false, 29286651342636319⟩), (true, ⟨false, 29197326889572631⟩), (true, ⟨false, 29152664663040787⟩), (true, ⟨false, 29147081884724306⟩)], [(false, ⟨false, 14183294484401907⟩), (false, ⟨false, 13807852642618596⟩), (false, ⟨false, 13713992182172768⟩), (false, ⟨false, 13667061951949854⟩), (false, ⟨false, 13643596836838397⟩), (false, ⟨false, 13631864279282669⟩), (false, ⟨false, 13625998000504805⟩), (false, ⟨false, 13623064861115873⟩), (false, ⟨false, 13621598291421407⟩), (false, ⟨false, 13620865006574174⟩), (false, ⟨false, 13620498364150557⟩), (true, ⟨false, 28502270989170813⟩), (true, ⟨false, 28179865541394067⟩), (true, ⟨false, 28018662817505694⟩), (true, ⟨false, 27938061455561507⟩), (true, ⟨false, 27897760774589414⟩), (true, ⟨false, 27877610434103367⟩), (true, ⟨false, 27867535263860344⟩), (true, ⟨false, 27862497678738832⟩), (true, ⟨false, 27859978886178076⟩), (true, ⟨false, 27858719489897698⟩), (true, ⟨false, 27858089791757509⟩), (true, ⟨false, 27857774942687415⟩), (false, ⟨false, 13526454582492921⟩), (false, ⟨false, 13479432691664103⟩), (false, ⟨false, 13455921746249694⟩), (false, ⟨false, 13444166273542490⟩), (false, ⟨false, 13438288537188888⟩), (false, ⟨false, 13435349669012087⟩), (false, ⟨false, 13433880234923686⟩), (false, ⟨false, 13433145517879486⟩), (false, ⟨false, 13432778159357386⟩), (false, ⟨false, 13432594480096336⟩), (false, ⟨false, 13432502640465811⟩), (false, ⟨false, 13432456720650548⟩), (true, ⟨false, 27857617518152368⟩), (true, ⟨false, 27857538805884844⟩), (true, ⟨false, 27857499449751082⟩), (true, ⟨false, 27857479771684201⟩), (true, ⟨false, 27857469932650761⟩), (true, ⟨false, 27857465013134041⟩), (true, ⟨false, 27857462553375681⟩), (true, ⟨false, 27857461323496501⟩), (true, ⟨false, 27857460708556911⟩), (true, ⟨false, 27857460401087116⟩), (true, ⟨false, 27857460247352218⟩), (true, ⟨false, 27857460170484769⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 11149336196365564⟩), (false, ⟨false, 8362002147274173⟩), (false, ⟨false, 6968335122728477⟩), (false, ⟨false, 6619918366592053⟩), (false, ⟨false, 6614474354777421⟩), (true, ⟨false, 53007594682391020⟩), (true, ⟨false, 50220260633299629⟩), (true, ⟨false, 50176708538782576⟩), (true, ⟨false, 50171264526967944⟩)], [(true, ⟨false, 49651701649409038⟩), (true, ⟨false, 49391920210629585⟩), (true, ⟨false, 49326974850934722⟩), (true, ⟨false, 49294502171087290⟩), (true, ⟨false, 49290443086106361⟩), (true, ⟨false, 49288413543615896⟩), (true, ⟨false, 49286599540916288⟩)], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))) .leafJointInward)

private theorem ok_bn_p45_39 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_40 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24221149940640201⟩), (false, ⟨false, 18720896875284540⟩), (false, ⟨false, 15970770342606710⟩), (false, ⟨false, 14595707076267795⟩), (false, ⟨false, 14509765622121612⟩), (false, ⟨false, 14488280258585066⟩), (false, ⟨false, 14482908917700929⟩), (true, ⟨false, 39362382965994569⟩), (true, ⟨false, 33862129900638908⟩), (true, ⟨false, 31112003367961078⟩), (true, ⟨false, 29736940101622163⟩), (true, ⟨false, 29565057193329798⟩), (true, ⟨false, 29479115739183616⟩), (true, ⟨false, 29436145012110525⟩), (true, ⟨false, 29430773671226388⟩)], [(false, ⟨false, 13851776363814904⟩), (false, ⟨false, 13536210086871892⟩), (false, ⟨false, 13378426948400386⟩), (false, ⟨false, 13299535379164633⟩), (false, ⟨false, 13260089594546756⟩), (false, ⟨false, 13240366702237818⟩), (false, ⟨false, 13230505256083349⟩), (false, ⟨false, 13225574533006114⟩), (false, ⟨false, 13223109171467497⟩), (false, ⟨false, 13221876490698188⟩), (false, ⟨false, 13221260150313534⟩), (false, ⟨false, 13220951980121207⟩), (true, ⟨false, 28896325253254818⟩), (true, ⟨false, 28629101044269033⟩), (true, ⟨false, 28495488939776140⟩), (true, ⟨false, 28428682887529694⟩), (true, ⟨false, 28395279861406471⟩), (true, ⟨false, 28378578348344859⟩), (true, ⟨false, 28370227591814053⟩), (true, ⟨false, 28366052213548650⟩), (true, ⟨false, 28363964524415949⟩), (true, ⟨false, 28362920679849598⟩), (true, ⟨false, 28362398757566423⟩), (true, ⟨false, 28362137796424835⟩), (false, ⟨false, 13220797895025043⟩), (false, ⟨false, 13220720852476961⟩), (false, ⟨false, 13220682331202920⟩), (false, ⟨false, 13220663070565900⟩), (false, ⟨false, 13220653440247390⟩), (false, ⟨false, 13220648625088135⟩), (false, ⟨false, 13220646217508507⟩), (false, ⟨false, 13220645013718693⟩), (false, ⟨false, 13220644411823786⟩), (false, ⟨false, 13220644110876333⟩), (false, ⟨false, 13220643960402606⟩), (false, ⟨false, 13220643885165743⟩), (true, ⟨false, 28362007315854041⟩), (true, ⟨false, 28361942075568644⟩), (true, ⟨false, 28361909455425946⟩), (true, ⟨false, 28361893145354597⟩), (true, ⟨false, 28361884990318922⟩), (true, ⟨false, 28361880912801085⟩), (true, ⟨false, 28361878874042166⟩), (true, ⟨false, 28361877854662707⟩), (true, ⟨false, 28361877344972977⟩), (true, ⟨false, 28361877090128112⟩), (true, ⟨false, 28361876962705680⟩), (true, ⟨false, 28361876898994464⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 10397577593461828⟩), (false, ⟨false, 7798183195096371⟩), (false, ⟨false, 6498485995913642⟩), (false, ⟨false, 5848637396322278⟩), (false, ⟨false, 5686175246424437⟩), (false, ⟨false, 5604944171475516⟩), (false, ⟨false, 5594790287106901⟩), (false, ⟨false, 5589713344922593⟩), (true, ⟨false, 53185955313172941⟩), (true, ⟨false, 50586560914807484⟩), (true, ⟨false, 49936712315216119⟩), (true, ⟨false, 49855481240267198⟩), (true, ⟨false, 49814865702792738⟩), (true, ⟨false, 49809788760608430⟩)], [(true, ⟨false, 49370950570552347⟩), (true, ⟨false, 49151531475524306⟩), (true, ⟨false, 49041821928010285⟩), (true, ⟨false, 48986967154253275⟩), (true, ⟨false, 48959539767374770⟩), (true, ⟨false, 48945826073935517⟩), (true, ⟨false, 48938969227215891⟩), (true, ⟨false, 48935540803856078⟩), (true, ⟨false, 48933826592176171⟩), (true, ⟨false, 48909820932518104⟩), (true, ⟨false, 48897818102689070⟩), (true, ⟨false, 48891816687774553⟩), (true, ⟨false, 48890316334045924⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 24865940792987275⟩), (false, ⟨false, 19149175796911280⟩), (false, ⟨false, 16290793298873283⟩), (false, ⟨false, 15576197674363783⟩), (false, ⟨false, 15218899862109033⟩), (false, ⟨false, 15040250955981658⟩), (false, ⟨false, 14950926502917971⟩), (false, ⟨false, 14939760946285010⟩), (false, ⟨false, 14934178167968529⟩), (true, ⟨false, 39290990085769310⟩), (true, ⟨false, 33574225089693315⟩), (true, ⟨false, 30715842591655318⟩), (true, ⟨false, 29286651342636319⟩), (true, ⟨false, 29197326889572631⟩), (true, ⟨false, 29152664663040787⟩), (true, ⟨false, 29147081884724306⟩)], [(false, ⟨false, 14183294484401907⟩), (false, ⟨false, 13807852642618596⟩), (false, ⟨false, 13713992182172768⟩), (false, ⟨false, 13667061951949854⟩), (false, ⟨false, 13643596836838397⟩), (false, ⟨false, 13631864279282669⟩), (false, ⟨false, 13625998000504805⟩), (false, ⟨false, 13623064861115873⟩), (false, ⟨false, 13621598291421407⟩), (false, ⟨false, 13620865006574174⟩), (false, ⟨false, 13620498364150557⟩), (true, ⟨false, 28502270989170813⟩), (true, ⟨false, 28179865541394067⟩), (true, ⟨false, 28018662817505694⟩), (true, ⟨false, 27938061455561507⟩), (true, ⟨false, 27897760774589414⟩), (true, ⟨false, 27877610434103367⟩), (true, ⟨false, 27867535263860344⟩), (true, ⟨false, 27862497678738832⟩), (true, ⟨false, 27859978886178076⟩), (true, ⟨false, 27858719489897698⟩), (true, ⟨false, 27858089791757509⟩), (true, ⟨false, 27857774942687415⟩), (false, ⟨false, 13526454582492921⟩), (false, ⟨false, 13479432691664103⟩), (false, ⟨false, 13455921746249694⟩), (false, ⟨false, 13444166273542490⟩), (false, ⟨false, 13438288537188888⟩), (false, ⟨false, 13435349669012087⟩), (false, ⟨false, 13433880234923686⟩), (false, ⟨false, 13433145517879486⟩), (false, ⟨false, 13432778159357386⟩), (false, ⟨false, 13432594480096336⟩), (false, ⟨false, 13432502640465811⟩), (false, ⟨false, 13432456720650548⟩), (true, ⟨false, 27857617518152368⟩), (true, ⟨false, 27857538805884844⟩), (true, ⟨false, 27857499449751082⟩), (true, ⟨false, 27857479771684201⟩), (true, ⟨false, 27857469932650761⟩), (true, ⟨false, 27857465013134041⟩), (true, ⟨false, 27857462553375681⟩), (true, ⟨false, 27857461323496501⟩), (true, ⟨false, 27857460708556911⟩), (true, ⟨false, 27857460401087116⟩), (true, ⟨false, 27857460247352218⟩), (true, ⟨false, 27857460170484769⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 11149336196365564⟩), (false, ⟨false, 8362002147274173⟩), (false, ⟨false, 6968335122728477⟩), (false, ⟨false, 6619918366592053⟩), (false, ⟨false, 6614474354777421⟩), (true, ⟨false, 53007594682391020⟩), (true, ⟨false, 50220260633299629⟩), (true, ⟨false, 50176708538782576⟩), (true, ⟨false, 50171264526967944⟩)], [(true, ⟨false, 49651701649409038⟩), (true, ⟨false, 49391920210629585⟩), (true, ⟨false, 49326974850934722⟩), (true, ⟨false, 49294502171087290⟩), (true, ⟨false, 49290443086106361⟩), (true, ⟨false, 49288413543615896⟩), (true, ⟨false, 49286599540916288⟩)], (.ownSingle 10)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8058008305805710⟩), (false, ⟨false, 4029004152902855⟩), (false, ⟨false, 3021753114677141⟩), (false, ⟨false, 2518127595564284⟩), (false, ⟨false, 2455174405675176⟩), (false, ⟨false, 2439436108202899⟩), (true, ⟨false, 50600823558730583⟩), (true, ⟨false, 46571819405827728⟩), (true, ⟨false, 46068193886714871⟩), (true, ⟨false, 45816381127158442⟩), (true, ⟨false, 45690474747380228⟩), (true, ⟨false, 45674736449907951⟩), (true, ⟨false, 45666867301171812⟩), (true, ⟨false, 45662932726803743⟩)], [(false, ⟨false, 2363203729821558⟩), (false, ⟨false, 2344145635226222⟩), (false, ⟨false, 2342954504314013⟩), (false, ⟨false, 2342358938857909⟩), (true, ⟨false, 45272918042568884⟩), (true, ⟨false, 45077910700451454⟩), (true, ⟨false, 44980407029392739⟩), (true, ⟨false, 44931655193863382⟩), (true, ⟨false, 44907279276098703⟩), (true, ⟨false, 44895091317216364⟩), (true, ⟨false, 44888997337775194⟩), (true, ⟨false, 44885950348054609⟩), (true, ⟨false, 44884426853194317⟩), (true, ⟨false, 44883665105764171⟩), (false, ⟨false, 2195961505179289⟩), (false, ⟨false, 2177661825969461⟩), (false, ⟨false, 2173086906167004⟩), (false, ⟨false, 2170799446265775⟩), (false, ⟨false, 2170227581290468⟩), (true, ⟨false, 44810513547862942⟩), (true, ⟨false, 44792225658387635⟩), (true, ⟨false, 44783081713649981⟩), (true, ⟨false, 44778509741281154⟩), (true, ⟨false, 44776223755096741⟩), (true, ⟨false, 44775080762004534⟩), (true, ⟨false, 44774509265458431⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9428641428538073⟩), (false, ⟨false, 4714320714269036⟩), (false, ⟨false, 4640659453108582⟩), (false, ⟨false, 4603828822528355⟩), (false, ⟨false, 4585413507238241⟩), (false, ⟨false, 4580809678415712⟩), (true, ⟨false, 51214831568964054⟩), (true, ⟨false, 48857671211829535⟩), (true, ⟨false, 47679091033262276⟩), (true, ⟨false, 47605429772101822⟩), (true, ⟨false, 47600825943279293⟩)], [(true, ⟨false, 47237411205600961⟩), (true, ⟨false, 47055703836761795⟩), (true, ⟨false, 46964850152342212⟩), (true, ⟨false, 46919423310132420⟩), (true, ⟨false, 46896709889027524⟩), (true, ⟨false, 46885353178475076⟩), (true, ⟨false, 46879674823198852⟩), (true, ⟨false, 46876835645560740⟩), (true, ⟨false, 46875416056741684⟩), (true, ⟨false, 46795896901799251⟩), (true, ⟨false, 46756137324328034⟩), (true, ⟨false, 46736257535592426⟩), (true, ⟨false, 46726317641224622⟩), (true, ⟨false, 46723832667632671⟩), (true, ⟨false, 46722590180836695⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p45_40 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_41 : SlimCountTreeJ := .split 3 t_bn_p45_39 t_bn_p45_40

private theorem ok_bn_p45_41 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_39 ok_bn_p45_40

private def t_bn_p45_42 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p45_42 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 12500⟩, lamU := ⟨3868, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_43 : SlimCountTreeJ := .split 1 t_bn_p45_41 t_bn_p45_42

private theorem ok_bn_p45_43 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨1934, 12500⟩, lamU := ⟨2901, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨2901, 12500⟩, lamU := ⟨3868, 12500⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_41 ok_bn_p45_42

private def t_bn_p45_44 : SlimCountTreeJ := .split 2 t_bn_p45_38 t_bn_p45_43

private theorem ok_bn_p45_44 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_38 ok_bn_p45_43

private def t_bn_p45_45 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57722343825827437⟩), (false, ⟨false, 57224641854470068⟩), (false, ⟨false, 56975790868791383⟩), (false, ⟨false, 56851365375952041⟩), (false, ⟨false, 56820259002742205⟩), (false, ⟨false, 56812482409439746⟩), (true, ⟨false, 27871310396012651⟩), (true, ⟨false, 25880502510583176⟩), (true, ⟨false, 24885098567868438⟩), (true, ⟨false, 24387396596511069⟩), (true, ⟨false, 24262971103671727⟩), (true, ⟨false, 24200758357252056⟩), (true, ⟨false, 24169651984042220⟩), (true, ⟨false, 24154098797437302⟩), (true, ⟨false, 24146322204134843⟩)], [(false, ⟨false, 56753990884424571⟩), (false, ⟨false, 56724745121916984⟩), (false, ⟨false, 56717433681290087⟩)], (.coupledZero 17)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward) (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 2, true⟩)))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p45_45 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_46 : SlimCountTreeJ := .split 3 t_bn_p45_44 t_bn_p45_45

private theorem ok_bn_p45_46 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ } t_bn_p45_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_44 ok_bn_p45_45

private def t_bn_p45_47 : SlimCountTreeJ := .split 1 t_bn_p45_33 t_bn_p45_46

private theorem ok_bn_p45_47 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 6
      spec_bn_p45.rootBoxShift t_bn_p45_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 6250⟩, lamU := ⟨967, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨967, 6250⟩, lamU := ⟨1934, 6250⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨22259, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p45_33 ok_bn_p45_46

private def t_bn_p45_48 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 .leafRhoVarEmpty (.split 3 (.split 2 (.leafRhoFloor ⟨114919522, 1000000000⟩ ⟨⟨[(false, ⟨false, 32481900349170347⟩), (false, ⟨false, 32368513103648709⟩), (false, ⟨false, 32311819480887890⟩), (true, ⟨false, 10885175570077185⟩), (true, ⟨false, 9978077605904086⟩), (true, ⟨false, 9751303114860811⟩), (true, ⟨false, 9694609492099992⟩), (true, ⟨false, 9666262680719582⟩), (true, ⟨false, 9662719329297030⟩)], [(false, ⟨false, 32262876939363902⟩), (false, ⟨false, 32250641303982905⟩), (false, ⟨false, 32244523486292406⟩), (false, ⟨false, 32241464577447157⟩), (false, ⟨false, 32238422845092005⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.ownSingle 6)⟩, [], [6], 4, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))

private theorem ok_bn_p45_48 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 7
      spec_bn_p45.rootBoxShift t_bn_p45_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_49 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_49 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 8
      spec_bn_p45.rootBoxShift t_bn_p45_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_50 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 9
      spec_bn_p45.rootBoxShift t_bn_p45_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_51 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 10
      spec_bn_p45.rootBoxShift t_bn_p45_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_52 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 11
      spec_bn_p45.rootBoxShift t_bn_p45_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_53 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 12
      spec_bn_p45.rootBoxShift t_bn_p45_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p45_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p45_54 :
    checkJointSubtreeFast sqN_bn_p45 rc0_bn_p45 spec_bn_p45 13
      spec_bn_p45.rootBoxShift t_bn_p45_54 = true := by
  prawitz_kernel_rfl

private def roots_bn_p45 : List SlimCountTreeJ :=
  [t_bn_p45_1, t_bn_p45_2, t_bn_p45_3, t_bn_p45_4, t_bn_p45_5, t_bn_p45_8, t_bn_p45_47, t_bn_p45_48, t_bn_p45_49, t_bn_p45_50, t_bn_p45_51, t_bn_p45_52, t_bn_p45_53, t_bn_p45_54]

private theorem roots_bn_p45_ok :
    checkJointCountForestFast spec_bn_p45 roots_bn_p45 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p45_eq rc0_bn_p45_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p45_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p45_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p45_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p45_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p45_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p45_8
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p45_47
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p45_48
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p45_49
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p45_50
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p45_51
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p45_52
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p45_53
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p45_54
    (by decide)))))))))))))))

theorem bn_p45_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p45 P H) :
    Real.sqrt (spec_bn_p45.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p45.n H - gaussianCDF (H / Real.sqrt (spec_bn_p45.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p45_ok

end BerryEsseen.Data.Finite12To14.N13

end
