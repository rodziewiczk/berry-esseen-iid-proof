module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p45 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    lamMax := ⟨235097, 1000000⟩, d0 := ⟨83971, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨207051, 500000⟩, outer1 := ⟨47659, 100000⟩,
    hMinus := ⟨375599, 250000⟩, hPlus := ⟨93639, 62500⟩,
    dCap := ⟨403247, 500000⟩,
    bCharge := ⟨22603, 1000000⟩, gCharge := ⟨2333831, 250000⟩, hCharge := ⟨3334337, 1000000⟩,
    gapA := ⟨721421, 1000000⟩, gapB := ⟨287, 320⟩,
    quads := [
    { a := ⟨false, 557637, 1000000⟩, fPlus := ⟨false, 36743, 125000⟩, fMinus := ⟨false, 400333, 1000000⟩, qBudget := ⟨444621, 1000000⟩ },
    { a := ⟨false, 312207, 500000⟩, fPlus := ⟨false, 36743, 125000⟩, fMinus := ⟨false, 400333, 1000000⟩, qBudget := ⟨554619, 1000000⟩ },
    { a := ⟨false, 278901, 500000⟩, fPlus := ⟨false, 1837, 6250⟩, fMinus := ⟨false, 400443, 1000000⟩, qBudget := ⟨6951, 15625⟩ },
    { a := ⟨false, 624617, 1000000⟩, fPlus := ⟨false, 1837, 6250⟩, fMinus := ⟨false, 400443, 1000000⟩, qBudget := ⟨554883, 1000000⟩ },
    { a := ⟨false, 445107, 1000000⟩, fPlus := ⟨false, 293013, 1000000⟩, fMinus := ⟨false, 404599, 1000000⟩, qBudget := ⟨454011, 1000000⟩ },
    { a := ⟨false, 125689, 250000⟩, fPlus := ⟨false, 293013, 1000000⟩, fMinus := ⟨false, 404599, 1000000⟩, qBudget := ⟨564849, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 767, 20000⟩, ⟨false, 134709, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p45 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p45_eq :
    sqN_b0_p45 = sqrtCheckedF (DInterval.ofNat spec_b0_p45.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p45 : ProbSlabCache :=
  { n := 13, pL := ⟨45, 100⟩, pU := ⟨46, 100⟩,
    massTbl := [(⟨false, 382753012491949⟩, ⟨false, 485863979835084⟩), (⟨false, 4238635212410833⟩, ⟨false, 5167825967336799⟩), (⟨false, 21664135530099816⟩, ⟨false, 25369327476016992⟩), (⟨false, 67666991223645242⟩, ⟨false, 76107982428051002⟩), (⟨false, 144105629457762830⟩, ⟨false, 155675418602831985⟩), (⟨false, 220961965168569339⟩, ⟨false, 229267434669625638⟩), (⟨false, 250109928730498980⟩, ⟨false, 250969145623562652⟩), (⟨false, 204635396234044776⟩, ⟨false, 213788531457108036⟩), (⟨false, 125571720416344488⟩, ⟨false, 136587117319819452⟩), (⟨false, 57078054734702430⟩, ⟨false, 64639993793330670⟩), (⟨false, 18680090640448094⟩, ⟨false, 22025479366616440⟩), (⟨false, 4168284688364394⟩, ⟨false, 5117030559920994⟩), (⟨false, 568402457504232⟩, ⟨false, 726491993075212⟩), (⟨false, 35773581241525⟩, ⟨false, 47604888435128⟩)],
    cumHiTbl := [⟨false, 485863979835084⟩, ⟨false, 5653689947171883⟩, ⟨false, 31023017423188875⟩, ⟨false, 107130999851239877⟩, ⟨false, 262806418454071862⟩, ⟨false, 492073853123697500⟩, ⟨false, 742183781854198196⟩, ⟨false, 946819178088244688⟩, ⟨false, 1072390898504591750⟩, ⟨false, 1129468953239294895⟩, ⟨false, 1148149043879743275⟩, ⟨false, 1152317328568107747⟩, ⟨false, 1152885731025612005⟩, ⟨false, 1152921504606853531⟩],
    cdfMidTbl := [⟨⟨false, 431473640901235⟩, ⟨false, 431473640901237⟩⟩, ⟨⟨false, 5114348110499053⟩, ⟨false, 5114348110499068⟩⟩, ⟨⟨false, 28571682609585307⟩, ⟨false, 28571682609585478⟩⟩, ⟨⟨false, 100378385464586421⟩, ⟨false, 100378385464586878⟩⟩, ⟨⟨false, 250250173533510771⟩, ⟨false, 250250173533511943⟩⟩, ⟨⟨false, 475470346796719752⟩, ⟨false, 475470346796722211⟩⟩, ⟨⟨false, 726174148227325704⟩, ⟨false, 726174148227329879⟩⟩, ⟨⟨false, 935477321898748392⟩, ⟨false, 935477321898754283⟩⟩, ⟨⟨false, 1066531832018699238⟩, ⟨false, 1066531832018706416⟩⟩, ⟨⟨false, 1127316543644160633⟩, ⟨false, 1127316543644168526⟩⟩, ⟨⟨false, 1147615291379635699⟩, ⟨false, 1147615291379643878⟩⟩, ⟨⟨false, 1152237108003309325⟩, ⟨false, 1152237108003317582⟩⟩, ⟨⟨false, 1152880204811802139⟩, ⟨false, 1152880204811810409⟩⟩, ⟨⟨false, 1152921504606842961⟩, ⟨false, 1152921504606851233⟩⟩] }

private theorem rc0_b0_p45_eq :
    rc0_b0_p45 = buildProbSlabCache spec_b0_p45.n
      spec_b0_p45.rootBoxShift.pL spec_b0_p45.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_1 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 0
      spec_b0_p45.rootBoxShift t_b0_p45_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_2 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 1
      spec_b0_p45.rootBoxShift t_b0_p45_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_3 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 2
      spec_b0_p45.rootBoxShift t_b0_p45_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_4 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 3
      spec_b0_p45.rootBoxShift t_b0_p45_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_5 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 4
      spec_b0_p45.rootBoxShift t_b0_p45_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_6 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_7 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_b0_p45_7 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_8 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)))

private theorem ok_b0_p45_8 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_9 : SlimCountTreeJ := .split 1 t_b0_p45_7 t_b0_p45_8

private theorem ok_b0_p45_9 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_7 ok_b0_p45_8

private def t_b0_p45_10 : SlimCountTreeJ := .split 3 t_b0_p45_6 t_b0_p45_9

private theorem ok_b0_p45_10 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 5
      spec_b0_p45.rootBoxShift t_b0_p45_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_6 ok_b0_p45_9

private def t_b0_p45_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p45_11 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_12 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_b0_p45_12 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_b0_p45_13 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_14 : SlimCountTreeJ := .split 2 t_b0_p45_12 t_b0_p45_13

private theorem ok_b0_p45_14 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_12 ok_b0_p45_13

private def t_b0_p45_15 : SlimCountTreeJ := .split 1 t_b0_p45_11 t_b0_p45_14

private theorem ok_b0_p45_15 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_15 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_11 ok_b0_p45_14

private def t_b0_p45_16 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p45_16 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_16 = true := by
  prawitz_kernel_rfl

private def pc_b0_p45_17 : ProbSlabCache :=
  { n := 13, pL := ⟨90, 200⟩, pU := ⟨91, 200⟩,
    massTbl := [(⟨false, 431473640901235⟩, ⟨false, 485863979835084⟩), (⟨false, 4682874469597818⟩, ⟨false, 5167825967336799⟩), (⟨false, 23457334499086254⟩, ⟨false, 25369327476016992⟩), (⟨false, 71806702855001114⟩, ⟨false, 76107982428051002⟩), (⟨false, 149871788068924350⟩, ⟨false, 155675418602831985⟩), (⟨false, 225220173263208981⟩, ⟨false, 229267434669625638⟩), (⟨false, 250109928730498980⟩, ⟨false, 250703801430607668⟩), (⟨false, 204635396234044776⟩, ⟨false, 209303173671424404⟩), (⟨false, 125571720416344488⟩, ⟨false, 131054510119952133⟩), (⟨false, 57078054734702430⟩, ⟨false, 60784711625462110⟩), (⟨false, 18680090640448094⟩, ⟨false, 20298747735475352⟩), (⟨false, 4168284688364394⟩, ⟨false, 4621816623673704⟩), (⟨false, 568402457504232⟩, ⟨false, 643096808492827⟩), (⟨false, 35773581241525⟩, ⟨false, 41299795040824⟩)],
    cumHiTbl := [⟨false, 485863979835084⟩, ⟨false, 5653689947171883⟩, ⟨false, 31023017423188875⟩, ⟨false, 107130999851239877⟩, ⟨false, 262806418454071862⟩, ⟨false, 492073853123697500⟩, ⟨false, 742183781854198196⟩, ⟨false, 946819178088244688⟩, ⟨false, 1072390898504591750⟩, ⟨false, 1129468953239294895⟩, ⟨false, 1148149043879743275⟩, ⟨false, 1152317328568107747⟩, ⟨false, 1152885731025612005⟩, ⟨false, 1152921504606853531⟩],
    cdfMidTbl := [⟨⟨false, 457923936531158⟩, ⟨false, 457923936531160⟩⟩, ⟨⟨false, 5377992533142183⟩, ⟨false, 5377992533142211⟩⟩, ⟨⟨false, 29776140916336587⟩, ⟨false, 29776140916336693⟩⟩, ⟨⟨false, 103713299867539277⟩, ⟨false, 103713299867539669⟩⟩, ⟨⟨false, 256483000440229192⟩, ⟨false, 256483000440230299⟩⟩, ⟨⟨false, 483754089237408619⟩, ⟨false, 483754089237411013⟩⟩, ⟨⟨false, 734201986176767023⟩, ⟨false, 734201986176771133⟩⟩, ⟨⟨false, 941193170405185327⟩, ⟨false, 941193170405191153⟩⟩, ⟨⟨false, 1069499349670061797⟩, ⟨false, 1069499349670068910⟩⟩, ⟨⟨false, 1128412131118419062⟩, ⟨false, 1128412131118426890⟩⟩, ⟨⟨false, 1147888320053857726⟩, ⟨false, 1147888320053865840⟩⟩, ⟨⟨false, 1152278345206179496⟩, ⟨false, 1152278345206187688⟩⟩, ⟨⟨false, 1152883059477541931⟩, ⟨false, 1152883059477550149⟩⟩, ⟨⟨false, 1152921504606841755⟩, ⟨false, 1152921504606849975⟩⟩] }

private theorem pc_b0_p45_17_eq :
    pc_b0_p45_17 = buildProbSlabCache spec_b0_p45.n ⟨90, 200⟩ ⟨91, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p45_18 : ProbSlabCache :=
  { n := 13, pL := ⟨91, 200⟩, pU := ⟨92, 200⟩,
    massTbl := [(⟨false, 382753012491949⟩, ⟨false, 431473640901237⟩), (⟨false, 4238635212410833⟩, ⟨false, 4682874469597831⟩), (⟨false, 21664135530099816⟩, ⟨false, 23457334499086410⟩), (⟨false, 67666991223645242⟩, ⟨false, 71806702855001400⟩), (⟨false, 144105629457762830⟩, ⟨false, 149871788068925065⟩), (⟨false, 220961965168569339⟩, ⟨false, 225220173263210268⟩), (⟨false, 250703801430605952⟩, ⟨false, 250969145623562652⟩), (⟨false, 209303173671422688⟩, ⟨false, 213788531457108036⟩), (⟨false, 131054510119950846⟩, ⟨false, 136587117319819452⟩), (⟨false, 60784711625461395⟩, ⟨false, 64639993793330670⟩), (⟨false, 20298747735475066⟩, ⟨false, 22025479366616440⟩), (⟨false, 4621816623673626⟩, ⟨false, 5117030559920994⟩), (⟨false, 643096808492814⟩, ⟨false, 726491993075212⟩), (⟨false, 41299795040822⟩, ⟨false, 47604888435128⟩)],
    cumHiTbl := [⟨false, 431473640901237⟩, ⟨false, 5114348110499068⟩, ⟨false, 28571682609585478⟩, ⟨false, 100378385464586878⟩, ⟨false, 250250173533511943⟩, ⟨false, 475470346796722211⟩, ⟨false, 726174148227329879⟩, ⟨false, 935477321898754283⟩, ⟨false, 1066531832018706416⟩, ⟨false, 1127316543644168526⟩, ⟨false, 1147615291379643878⟩, ⟨false, 1152237108003317582⟩, ⟨false, 1152880204811810409⟩, ⟨false, 1152921504606851233⟩],
    cdfMidTbl := [⟨⟨false, 406439953126373⟩, ⟨false, 406439953126375⟩⟩, ⟨⟨false, 4862295476110901⟩, ⟨false, 4862295476110916⟩⟩, ⟨⟨false, 27408513744484181⟩, ⟨false, 27408513744484352⟩⟩, ⟨⟨false, 97125161016735303⟩, ⟨false, 97125161016735760⟩⟩, ⟨⟨false, 244108415058462978⟩, ⟨false, 244108415058464150⟩⟩, ⟨⟨false, 467224930640698539⟩, ⟨false, 467224930640700998⟩⟩, ⟨⟨false, 718102487332243179⟩, ⟨false, 718102487332247354⟩⟩, ⟨⟨false, 929672039749537107⟩, ⟨false, 929672039749542998⟩⟩, ⟨⟨false, 1063487344216235247⟩, ⟨false, 1063487344216242425⟩⟩, ⟨⟨false, 1126181150456393197⟩, ⟨false, 1126181150456401090⟩⟩, ⟨⟨false, 1147329475879340491⟩, ⟨false, 1147329475879348670⟩⟩, ⟨⟨false, 1152193502128690291⟩, ⟨false, 1152193502128698626⟩⟩, ⟨⟨false, 1152877155587700293⟩, ⟨false, 1152877155587708641⟩⟩, ⟨⟨false, 1152921504606842026⟩, ⟨false, 1152921504606850376⟩⟩] }

private theorem pc_b0_p45_18_eq :
    pc_b0_p45_18 = buildProbSlabCache spec_b0_p45.n ⟨91, 200⟩ ⟨92, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p45_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30151782], [0, 0, 0, 28006583], [0, 0, 0, 25861385], [0, 0, 0, 23716187], [0, 0, 0, 21570988]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30152643], [0, 0, 0, 28016381], [0, 0, 0, 25880119], [0, 0, 0, 23743857], [0, 0, 0, 21607595]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11613910], [0, 0, 0, 10881310], [0, 0, 0, 10148710], [0, 0, 0, 9416110], [0, 0, 0, 8683511]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8215822], [0, 0, 0, 7700713], [0, 0, 0, 7185603], [0, 0, 0, 6670494], [0, 0, 0, 6155384]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p45_19 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_20 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p45_20 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨235097, 8000000⟩, lamU := ⟨470194, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_21 : SlimCountTreeJ := .split 1 t_b0_p45_19 t_b0_p45_20

private theorem ok_b0_p45_21 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨235097, 8000000⟩, lamU := ⟨470194, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_19 ok_b0_p45_20

private def t_b0_p45_22 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30042416], [0, 0, 0, 27915689], [0, 0, 0, 25788962], [0, 0, 0, 23662235], [0, 0, 0, 21535507]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [10], 4, true⟩)))))

private theorem ok_b0_p45_22 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_23 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p45_23 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_24 : SlimCountTreeJ := .split 3 t_b0_p45_22 t_b0_p45_23

private theorem ok_b0_p45_24 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_22 ok_b0_p45_23

private def t_b0_p45_25 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20839274], [0, 0, 0, 17942045], [0, 0, 0, 15044816], [0, 0, 0, 12147587], [0, 0, 0, 9250358]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21959204], [0, 0, 0, 19838288], [0, 0, 0, 17717371], [0, 0, 0, 15596455], [0, 0, 0, 13475538]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p45_25 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨235097, 8000000⟩, lamU := ⟨470194, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_26 : SlimCountTreeJ := .split 1 t_b0_p45_24 t_b0_p45_25

private theorem ok_b0_p45_26 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨235097, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨235097, 8000000⟩, lamU := ⟨470194, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_24 ok_b0_p45_25

private def t_b0_p45_27 : SlimCountTreeJ := .split 0 t_b0_p45_21 t_b0_p45_26

private theorem ok_b0_p45_27 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_27 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_17_eq pc_b0_p45_18_eq ok_b0_p45_21 ok_b0_p45_26

private def t_b0_p45_28 : SlimCountTreeJ := .split 3 t_b0_p45_16 t_b0_p45_27

private theorem ok_b0_p45_28 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_16 ok_b0_p45_27

private def t_b0_p45_29 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 33319516], [0, 0, 0, 30422287], [0, 0, 0, 27525058], [0, 0, 0, 24627829], [0, 0, 0, 21730600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p45_29 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_30 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21944741], [0, 0, 0, 19047512], [0, 0, 0, 16150283], [0, 0, 0, 13253054], [0, 0, 0, 10355825]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21767828], [0, 0, 0, 18870599], [0, 0, 0, 15973370], [0, 0, 0, 13076141], [0, 0, 0, 10178912]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p45_30 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_31 : SlimCountTreeJ := .split 3 t_b0_p45_29 t_b0_p45_30

private theorem ok_b0_p45_31 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_29 ok_b0_p45_30

private def t_b0_p45_32 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19066848], [0, 0, 0, 18032320], [0, 0, 0, 16997791], [0, 0, 0, 15963262], [0, 0, 0, 14928734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19008465], [0, 0, 0, 17978246], [0, 0, 0, 16948027], [0, 0, 0, 15917808], [0, 0, 0, 14887589]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p45_32 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨470194, 8000000⟩, lamU := ⟨705291, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_33 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17084713], [0, 0, 0, 16333620], [0, 0, 0, 15582526], [0, 0, 0, 14831433], [0, 0, 0, 14080339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33751029323684127⟩), (false, ⟨false, 31665248900736204⟩), (false, ⟨false, 31143803794999223⟩), (false, ⟨false, 31078623156782100⟩), (false, ⟨false, 31070475577004959⟩), (true, ⟨false, 43351606769786380⟩), (true, ⟨false, 41265826346838457⟩), (true, ⟨false, 40744381241101476⟩), (true, ⟨false, 40711790921992914⟩), (true, ⟨false, 40695495762438633⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17156988], [0, 0, 0, 16409024], [0, 0, 0, 15661059], [0, 0, 0, 14913094], [0, 0, 0, 14165130]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19282567], [0, 0, 0, 18250896], [0, 0, 0, 17219226], [0, 0, 0, 16187555], [0, 0, 0, 15155884]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_b0_p45_33 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨705291, 8000000⟩, lamU := ⟨940388, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_34 : SlimCountTreeJ := .split 1 t_b0_p45_32 t_b0_p45_33

private theorem ok_b0_p45_34 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_17 spec_b0_p45 6
      { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨470194, 8000000⟩, lamU := ⟨705291, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨705291, 8000000⟩, lamU := ⟨940388, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_32 ok_b0_p45_33

private def t_b0_p45_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18953612], [0, 0, 0, 17927991], [0, 0, 0, 16902370], [0, 0, 0, 15876750], [0, 0, 0, 14851129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18902199], [0, 0, 0, 17881461], [0, 0, 0, 16860722], [0, 0, 0, 15839984], [0, 0, 0, 14819245]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)))))

private theorem ok_b0_p45_35 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨470194, 8000000⟩, lamU := ⟨705291, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_36 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 34000382336609932⟩), (false, ⟨false, 31900981528906564⟩), (false, ⟨false, 31376131326980722⟩), (false, ⟨false, 31113706226017801⟩), (false, ⟨false, 30982493675536340⟩), (false, ⟨false, 30974292891131248⟩), (true, ⟨false, 43301728383464983⟩), (true, ⟨false, 41202327575761615⟩), (true, ⟨false, 40677477373835773⟩), (true, ⟨false, 40415052272872852⟩), (true, ⟨false, 40349445997632121⟩), (true, ⟨false, 40333044428821938⟩), (true, ⟨false, 40324843644416847⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17119167], [0, 0, 0, 16374541], [0, 0, 0, 15629915], [0, 0, 0, 14885288], [0, 0, 0, 14140662]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19310560], [0, 0, 0, 18287742], [0, 0, 0, 17264923], [0, 0, 0, 16242105], [0, 0, 0, 15219286]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13929260], [0, 0, 0, 13186668], [0, 0, 0, 12444076], [0, 0, 0, 11701485], [0, 0, 0, 10958893]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p45_36 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨705291, 8000000⟩, lamU := ⟨940388, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_37 : SlimCountTreeJ := .split 1 t_b0_p45_35 t_b0_p45_36

private theorem ok_b0_p45_37 :
    checkJointSubtreeFast sqN_b0_p45 pc_b0_p45_18 spec_b0_p45 6
      { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨470194, 8000000⟩, lamU := ⟨705291, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨705291, 8000000⟩, lamU := ⟨940388, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_35 ok_b0_p45_36

private def t_b0_p45_38 : SlimCountTreeJ := .split 0 t_b0_p45_34 t_b0_p45_37

private theorem ok_b0_p45_38 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨90, 200⟩, pU := ⟨91, 200⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨91, 200⟩, pU := ⟨92, 200⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p45_17_eq pc_b0_p45_18_eq ok_b0_p45_34 ok_b0_p45_37

private def t_b0_p45_39 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 21172024], [0, 0, 0, 18249720], [0, 0, 0, 15327416], [0, 0, 0, 12405112], [0, 0, 0, 9482809]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15195887], [0, 0, 0, 13132546], [0, 0, 0, 11069204], [0, 0, 0, 9005863], [0, 0, 0, 6942521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14874550], [0, 0, 0, 12828913], [0, 0, 0, 10783276], [0, 0, 0, 8737639], [0, 0, 0, 6692002]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15119714], [0, 0, 0, 13074077], [0, 0, 0, 11028440], [0, 0, 0, 8982803], [0, 0, 0, 6937166]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))

private theorem ok_b0_p45_39 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_40 : SlimCountTreeJ := .split 3 t_b0_p45_38 t_b0_p45_39

private theorem ok_b0_p45_40 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_38 ok_b0_p45_39

private def t_b0_p45_41 : SlimCountTreeJ := .split 2 t_b0_p45_31 t_b0_p45_40

private theorem ok_b0_p45_41 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_31 ok_b0_p45_40

private def t_b0_p45_42 : SlimCountTreeJ := .split 1 t_b0_p45_28 t_b0_p45_41

private theorem ok_b0_p45_42 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨235097, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 4000000⟩, lamU := ⟨470194, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_28 ok_b0_p45_41

private def t_b0_p45_43 : SlimCountTreeJ := .split 3 t_b0_p45_15 t_b0_p45_42

private theorem ok_b0_p45_43 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_15 ok_b0_p45_42

private def t_b0_p45_44 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 29636482422602435⟩), (false, ⟨false, 26261335337352145⟩), (false, ⟨false, 24573761794727000⟩), (false, ⟨false, 23729975023414428⟩), (false, ⟨false, 23308081637758142⟩), (false, ⟨false, 23281713301154624⟩), (false, ⟨false, 23268529132852865⟩), (true, ⟨false, 18768985058456050⟩), (true, ⟨false, 15393837973205760⟩), (true, ⟨false, 13706264430580615⟩), (true, ⟨false, 12862477659268043⟩), (true, ⟨false, 12440584273611757⟩), (true, ⟨false, 12387847600404721⟩), (true, ⟨false, 12361479263801203⟩), (true, ⟨false, 12348295095499444⟩), (true, ⟨false, 12344999053424004⟩)], [(false, ⟨false, 23077358692477360⟩), (false, ⟨false, 22981773472289608⟩), (false, ⟨false, 22933980862195732⟩), (false, ⟨false, 22910084557148794⟩), (false, ⟨false, 22898136404625325⟩), (false, ⟨false, 22892162328363590⟩), (false, ⟨false, 22889175290232723⟩), (false, ⟨false, 22887681771167289⟩), (false, ⟨false, 22886935011634572⟩), (false, ⟨false, 22886561631868214⟩), (false, ⟨false, 22886374941985035⟩), (false, ⟨false, 22886281597043445⟩), (true, ⟨false, 12181844970689737⟩), (true, ⟨false, 12100267929322604⟩), (true, ⟨false, 12059479408639037⟩), (true, ⟨false, 12039085148297254⟩), (true, ⟨false, 12028888018126362⟩), (true, ⟨false, 12023789453040916⟩), (true, ⟨false, 12021240170498193⟩), (true, ⟨false, 12019965529226832⟩), (true, ⟨false, 12019328208591151⟩), (true, ⟨false, 12019009548273311⟩), (true, ⟨false, 12018850218114391⟩), (true, ⟨false, 12018770553034931⟩), (false, ⟨false, 22886234924572650⟩), (false, ⟨false, 22886211588337253⟩), (false, ⟨false, 22886199920219554⟩), (false, ⟨false, 22886194086160705⟩), (false, ⟨false, 22886191169131280⟩), (false, ⟨false, 22886189710616568⟩), (false, ⟨false, 22886188981359212⟩), (false, ⟨false, 22886188616730534⟩), (false, ⟨false, 22886188434416195⟩), (false, ⟨false, 22886188343259025⟩), (false, ⟨false, 22886188297680440⟩), (false, ⟨false, 22886188274891148⟩), (true, ⟨false, 12018730720495201⟩), (true, ⟨false, 12018710804225336⟩), (true, ⟨false, 12018700846090403⟩), (true, ⟨false, 12018695867022937⟩), (true, ⟨false, 12018693377489204⟩), (true, ⟨false, 12018692132722337⟩), (true, ⟨false, 12018691510338904⟩), (true, ⟨false, 12018691199147187⟩), (true, ⟨false, 12018691043551329⟩), (true, ⟨false, 12018690965753400⟩), (true, ⟨false, 12018690926854435⟩), (true, ⟨false, 12018690907404953⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_b0_p45_44 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_45 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 29587709715582618⟩), (false, ⟨false, 26236948983842237⟩), (false, ⟨false, 24561568617972046⟩), (false, ⟨false, 23723878435036951⟩), (false, ⟨false, 23305033343569403⟩), (false, ⟨false, 23200322070702516⟩), (false, ⟨false, 23147966434269072⟩), (false, ⟨false, 23144694206991981⟩), (true, ⟨false, 18720212351436233⟩), (true, ⟨false, 15369451619695852⟩), (true, ⟨false, 13694071253825661⟩), (true, ⟨false, 12856381070890566⟩), (true, ⟨false, 12437535979423018⟩), (true, ⟨false, 12332824706556131⟩), (true, ⟨false, 12280469070122687⟩), (true, ⟨false, 12254291251905965⟩), (true, ⟨false, 12241202342797604⟩), (true, ⟨false, 12237930115520514⟩)], [(false, ⟨false, 23015441229546918⟩), (false, ⟨false, 22950814740824387⟩), (false, ⟨false, 22918501496463121⟩), (false, ⟨false, 22902344874282488⟩), (false, ⟨false, 22894266563192172⟩), (false, ⟨false, 22890227407647014⟩), (false, ⟨false, 22888207829874435⟩), (false, ⟨false, 22887198040988145⟩), (false, ⟨false, 22886693146545000⟩), (false, ⟨false, 22886440699323428⟩), (false, ⟨false, 22886314475712642⟩), (false, ⟨false, 22886251363907249⟩), (true, ⟨false, 12128310501737992⟩), (true, ⟨false, 12073500694846731⟩), (true, ⟨false, 12046095791401101⟩), (true, ⟨false, 12032393339678286⟩), (true, ⟨false, 12025542113816878⟩), (true, ⟨false, 12022116500886174⟩), (true, ⟨false, 12020403694420822⟩), (true, ⟨false, 12019547291188146⟩), (true, ⟨false, 12019119089571808⟩), (true, ⟨false, 12018904988763639⟩), (true, ⟨false, 12018797938359555⟩), (true, ⟨false, 12018744413157513⟩), (false, ⟨false, 22886219808004552⟩), (false, ⟨false, 22886204030053204⟩), (false, ⟨false, 22886196141077530⟩), (false, ⟨false, 22886192196589693⟩), (false, ⟨false, 22886190224345774⟩), (false, ⟨false, 22886189238223815⟩), (false, ⟨false, 22886188745162835⟩), (false, ⟨false, 22886188498632345⟩), (false, ⟨false, 22886188375367100⟩), (false, ⟨false, 22886188313734478⟩), (false, ⟨false, 22886188282918167⟩), (false, ⟨false, 22886188267510011⟩), (true, ⟨false, 12018717650556492⟩), (true, ⟨false, 12018704269255981⟩), (true, ⟨false, 12018697578605726⟩), (true, ⟨false, 12018694233280598⟩), (true, ⟨false, 12018692560618034⟩), (true, ⟨false, 12018691724286752⟩), (true, ⟨false, 12018691306121111⟩), (true, ⟨false, 12018691097038291⟩), (true, ⟨false, 12018690992496881⟩), (true, ⟨false, 12018690940226176⟩), (true, ⟨false, 12018690914090823⟩), (true, ⟨false, 12018690901023147⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_b0_p45_45 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_46 : SlimCountTreeJ := .split 3 t_b0_p45_44 t_b0_p45_45

private theorem ok_b0_p45_46 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_44 ok_b0_p45_45

private def t_b0_p45_47 : SlimCountTreeJ :=
  (.split 3 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17657313811316292⟩), (false, ⟨false, 16103758889999950⟩), (false, ⟨false, 15715370159670864⟩), (false, ⟨false, 15521175794506321⟩), (false, ⟨false, 15424078611924050⟩), (false, ⟨false, 15399804316278482⟩), (false, ⟨false, 15393735742367090⟩), (false, ⟨false, 15390701455411394⟩), (true, ⟨false, 30251601461176309⟩), (true, ⟨false, 28698046539859967⟩), (true, ⟨false, 27921269079201796⟩), (true, ⟨false, 27727074714037253⟩), (true, ⟨false, 27721006140125861⟩), (true, ⟨false, 27717971853170165⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 16409752860834495⟩), (false, ⟨false, 13978914750901660⟩), (false, ⟨false, 12763495695935243⟩), (false, ⟨false, 12155786168452034⟩), (false, ⟨false, 11851931404710430⟩), (false, ⟨false, 11700004022839628⟩), (false, ⟨false, 11624040331904227⟩), (false, ⟨false, 11586058486436526⟩), (false, ⟨false, 11576563025069601⟩), (false, ⟨false, 11571815294386138⟩), (false, ⟨false, 11569441429044407⟩), (true, ⟨false, 28637782106908017⟩), (true, ⟨false, 26206943996975182⟩), (true, ⟨false, 24991524942008765⟩), (true, ⟨false, 24383815414525556⟩), (true, ⟨false, 24079960650783952⟩), (true, ⟨false, 23928033268913150⟩), (true, ⟨false, 23852069577977749⟩), (true, ⟨false, 23814087732510048⟩), (true, ⟨false, 23795096809776198⟩)], [(false, ⟨false, 11558759035006616⟩), (false, ⟨false, 11553417837987721⟩), (false, ⟨false, 11550747239478273⟩), (false, ⟨false, 11549411940223549⟩), (false, ⟨false, 11548744290596187⟩), (false, ⟨false, 11548410465782506⟩), (false, ⟨false, 11548243553375666⟩), (false, ⟨false, 11548160097172246⟩), (false, ⟨false, 11548118369070536⟩), (false, ⟨false, 11548097505019681⟩), (false, ⟨false, 11548087072994253⟩), (false, ⟨false, 11548081856981539⟩), (true, ⟨false, 23785601348409273⟩), (true, ⟨false, 23780853617725810⟩), (true, ⟨false, 23778479752384079⟩), (true, ⟨false, 23777292819713213⟩), (true, ⟨false, 23776699353377780⟩), (true, ⟨false, 23776402620210064⟩), (true, ⟨false, 23776254253626206⟩), (true, ⟨false, 23776180070334277⟩), (true, ⟨false, 23776142978688312⟩), (true, ⟨false, 23776124432865330⟩), (true, ⟨false, 23776115159953839⟩), (true, ⟨false, 23776110523498093⟩), (false, ⟨false, 11548079248975182⟩), (false, ⟨false, 11548077944972004⟩), (false, ⟨false, 11548077292970415⟩), (false, ⟨false, 11548076966969620⟩), (false, ⟨false, 11548076803969223⟩), (false, ⟨false, 11548076722469024⟩), (false, ⟨false, 11548076681718925⟩), (false, ⟨false, 11548076661343875⟩), (false, ⟨false, 11548076651156350⟩), (false, ⟨false, 11548076646062588⟩), (false, ⟨false, 11548076643515707⟩), (false, ⟨false, 11548076642242266⟩), (true, ⟨false, 23776108205270220⟩), (true, ⟨false, 23776107046156284⟩), (true, ⟨false, 23776106466599316⟩), (true, ⟨false, 23776106176820832⟩), (true, ⟨false, 23776106031931590⟩), (true, ⟨false, 23776105959486969⟩), (true, ⟨false, 23776105923264658⟩), (true, ⟨false, 23776105905153503⟩), (true, ⟨false, 23776105896097925⟩), (true, ⟨false, 23776105891570136⟩), (true, ⟨false, 23776105889306242⟩), (true, ⟨false, 23776105888174295⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7037532102884242⟩), (false, ⟨false, 5864610085736868⟩), (false, ⟨false, 5278149077163181⟩), (false, ⟨false, 4984918572876338⟩), (false, ⟨false, 4838303320732916⟩), (false, ⟨false, 4764995694661205⟩), (false, ⟨false, 4746668788143277⟩), (false, ⟨false, 4737505334884313⟩), (false, ⟨false, 4732923608254831⟩), (true, ⟨false, 42701690933447764⟩), (true, ⟨false, 41528768916300390⟩), (true, ⟨false, 41382153664156968⟩), (true, ⟨false, 41345499851121112⟩)], [(true, ⟨false, 41256728897674899⟩), (true, ⟨false, 41212343420951793⟩), (true, ⟨false, 41190150682590240⟩), (true, ⟨false, 41179054313409463⟩), (true, ⟨false, 41173506128819075⟩), (true, ⟨false, 41170732036523881⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 17905589915599234⟩), (false, ⟨false, 16289965968212157⟩), (false, ⟨false, 16088012974788772⟩), (false, ⟨false, 15987036478077079⟩), (false, ⟨false, 15936548229721233⟩), (false, ⟨false, 15930237198676752⟩), (false, ⟨false, 15927081683154511⟩), (true, ⟨false, 30499877565459251⟩), (true, ⟨false, 28884253618072174⟩), (true, ⟨false, 28480347631225404⟩), (true, ⟨false, 28278394637802019⟩), (true, ⟨false, 28253150513624096⟩), (true, ⟨false, 28246839482579615⟩), (true, ⟨false, 28243683967057374⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 18088719117492482⟩), (false, ⟨false, 16453558498361568⟩), (false, ⟨false, 15635978188796111⟩), (false, ⟨false, 15533780650100428⟩), (false, ⟨false, 15482681880752587⟩), (false, ⟨false, 15457132496078666⟩), (false, ⟨false, 15450745149910186⟩), (false, ⟨false, 15447551476825946⟩), (true, ⟨false, 30316748363566004⟩), (true, ⟨false, 28681587744435090⟩), (true, ⟨false, 27864007434869633⟩), (true, ⟨false, 27455217280086904⟩), (true, ⟨false, 27429667895412983⟩), (true, ⟨false, 27423280549244503⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward))))

private theorem ok_b0_p45_47 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨470194, 4000000⟩, lamU := ⟨705291, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_48 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p45_48 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨705291, 4000000⟩, lamU := ⟨940388, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_49 : SlimCountTreeJ := .split 1 t_b0_p45_47 t_b0_p45_48

private theorem ok_b0_p45_49 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨470194, 4000000⟩, lamU := ⟨705291, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨705291, 4000000⟩, lamU := ⟨940388, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_47 ok_b0_p45_48

private def t_b0_p45_50 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 17856817208579417⟩), (false, ⟨false, 16253386437947294⟩), (false, ⟨false, 15852528745289263⟩), (false, ⟨false, 15827475139498136⟩), (false, ⟨false, 15824343438774245⟩), (true, ⟨false, 30451104858439434⟩), (true, ⟨false, 28847674087807311⟩), (true, ⟨false, 28446816395149280⟩), (true, ⟨false, 28246387548820265⟩), (true, ⟨false, 28146173125655757⟩), (true, ⟨false, 28139909724207975⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12754430], [0, 0, 0, 11640690], [0, 0, 0, 10526950], [0, 0, 0, 9413209], [0, 0, 0, 8299469]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 18088719117492482⟩), (false, ⟨false, 16453558498361568⟩), (false, ⟨false, 15635978188796111⟩), (false, ⟨false, 15533780650100428⟩), (false, ⟨false, 15482681880752587⟩), (false, ⟨false, 15457132496078666⟩), (false, ⟨false, 15450745149910186⟩), (false, ⟨false, 15447551476825946⟩), (true, ⟨false, 30316748363566004⟩), (true, ⟨false, 28681587744435090⟩), (true, ⟨false, 27864007434869633⟩), (true, ⟨false, 27455217280086904⟩), (true, ⟨false, 27429667895412983⟩), (true, ⟨false, 27423280549244503⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 9555981487871223⟩), (false, ⟨false, 7963317906559352⟩), (false, ⟨false, 7166986115903417⟩), (false, ⟨false, 6768820220575449⟩), (false, ⟨false, 6719049483659453⟩), (false, ⟨false, 6694164115201455⟩), (false, ⟨false, 6681721430972456⟩), (false, ⟨false, 6678610759915206⟩), (true, ⟨false, 45220140318434745⟩), (true, ⟨false, 43627476737122874⟩), (true, ⟨false, 43621255395008374⟩)], [(true, ⟨false, 43496925761188923⟩), (true, ⟨false, 43434760944279197⟩), (true, ⟨false, 43403678535824334⟩), (true, ⟨false, 43399793234767476⟩), (true, ⟨false, 43397850584239047⟩)], (.coupledZero 13)⟩, [], [6], 2, true⟩)) .leafJointInward))) (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 3793136758101821⟩), (false, ⟨false, 3556065710720457⟩), (false, ⟨false, 3496797948875116⟩), (false, ⟨false, 3467164067952445⟩), (false, ⟨false, 3452347127491110⟩), (false, ⟨false, 3444938657260442⟩), (false, ⟨false, 3443086539702775⟩), (true, ⟨false, 41745777801019149⟩), (true, ⟨false, 40797493611493693⟩), (true, ⟨false, 40323351516730965⟩), (true, ⟨false, 40264083754885624⟩), (true, ⟨false, 40234449873962953⟩), (true, ⟨false, 40219632933501618⟩), (true, ⟨false, 40212224463270950⟩), (true, ⟨false, 40210372345713283⟩)], [(true, ⟨false, 40080550480655568⟩), (true, ⟨false, 40064322747523353⟩), (true, ⟨false, 40056208880957246⟩), (true, ⟨false, 40052151947674192⟩), (true, ⟨false, 40050123481032665⟩), (true, ⟨false, 40049109247711902⟩), (true, ⟨false, 40047159522817446⟩), (true, ⟨false, 40046184660370218⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17151659433548440⟩), (false, ⟨false, 14349868037258633⟩), (false, ⟨false, 13649420188186181⟩), (false, ⟨false, 13474308225918068⟩), (false, ⟨false, 13386752244784011⟩), (false, ⟨false, 13364863249500497⟩), (false, ⟨false, 13353918751858740⟩), (false, ⟨false, 13351182627448300⟩), (true, ⟨false, 29379688679621962⟩), (true, ⟨false, 26577897283332155⟩), (true, ⟨false, 25877449434259703⟩), (true, ⟨false, 25527225509723477⟩), (true, ⟨false, 25439669528589420⟩), (true, ⟨false, 25417780533305906⟩), (true, ⟨false, 25415044408895466⟩)], [(false, ⟨false, 13238488503293332⟩), (false, ⟨false, 13182141441215848⟩), (false, ⟨false, 13168054675696477⟩), (false, ⟨false, 13161011292936791⟩), (false, ⟨false, 13157489601556948⟩), (false, ⟨false, 13155728755867027⟩), (false, ⟨false, 13154848333022066⟩), (false, ⟨false, 13154408121599586⟩), (true, ⟨false, 25402240201693488⟩), (true, ⟨false, 25395838098092499⟩), (true, ⟨false, 25394237572192252⟩), (true, ⟨false, 25393437309242128⟩), (true, ⟨false, 25393037177767066⟩), (false, ⟨false, 13148133389253372⟩), (false, ⟨false, 13146564706166818⟩), (false, ⟨false, 13145780364623541⟩), (false, ⟨false, 13145388193851903⟩), (true, ⟨false, 25391458143303467⟩), (true, ⟨false, 25390668626071668⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))))) .leafJointInward)

private theorem ok_b0_p45_50 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_50 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_51 : SlimCountTreeJ := .split 3 t_b0_p45_49 t_b0_p45_50

private theorem ok_b0_p45_51 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_49 ok_b0_p45_50

private def t_b0_p45_52 : SlimCountTreeJ := .split 2 t_b0_p45_46 t_b0_p45_51

private theorem ok_b0_p45_52 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_46 ok_b0_p45_51

private def t_b0_p45_53 : SlimCountTreeJ := .split 1 t_b0_p45_43 t_b0_p45_52

private theorem ok_b0_p45_53 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_43 ok_b0_p45_52

private def t_b0_p45_54 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4957228], [0, 0, 0, 3467422], [0, 0, 0, 1977616], [0, 0, 0, 487809], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1159138], [0, 0, 0, 2648945], [0, 0, 0, 4138751]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_b0_p45_54 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))))

private theorem ok_b0_p45_55 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_56 : SlimCountTreeJ := .split 3 t_b0_p45_54 t_b0_p45_55

private theorem ok_b0_p45_56 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_54 ok_b0_p45_55

private def t_b0_p45_57 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p45_57 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_58 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 3793136758101821⟩), (false, ⟨false, 3556065710720457⟩), (false, ⟨false, 3496797948875116⟩), (false, ⟨false, 3467164067952445⟩), (false, ⟨false, 3452347127491110⟩), (false, ⟨false, 3444938657260442⟩), (false, ⟨false, 3443086539702775⟩), (true, ⟨false, 41745777801019149⟩), (true, ⟨false, 40797493611493693⟩), (true, ⟨false, 40323351516730965⟩), (true, ⟨false, 40264083754885624⟩), (true, ⟨false, 40234449873962953⟩), (true, ⟨false, 40219632933501618⟩), (true, ⟨false, 40212224463270950⟩), (true, ⟨false, 40210372345713283⟩)], [(true, ⟨false, 40080550480655568⟩), (true, ⟨false, 40064322747523353⟩), (true, ⟨false, 40056208880957246⟩), (true, ⟨false, 40052151947674192⟩), (true, ⟨false, 40050123481032665⟩), (true, ⟨false, 40049109247711902⟩), (true, ⟨false, 40047159522817446⟩), (true, ⟨false, 40046184660370218⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 3989093674753269⟩), (false, ⟨false, 3490456965409110⟩), (false, ⟨false, 3459292171075100⟩), (false, ⟨false, 3451500972491597⟩), (false, ⟨false, 3449553172845721⟩), (true, ⟨false, 41647799342693425⟩), (true, ⟨false, 40650525924005108⟩), (true, ⟨false, 40151889214660949⟩), (true, ⟨false, 39902570859988870⟩), (true, ⟨false, 39840241271320850⟩), (true, ⟨false, 39832450072737347⟩), (true, ⟨false, 39828554473445596⟩)], [(true, ⟨false, 39698417109605531⟩), (true, ⟨false, 39665882768645514⟩), (true, ⟨false, 39657749183405510⟩), (true, ⟨false, 39653682390785508⟩), (true, ⟨false, 39651648994475507⟩), (true, ⟨false, 39650632296320506⟩), (true, ⟨false, 39648685776073554⟩), (true, ⟨false, 39647712515950078⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p45_58 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_59 : SlimCountTreeJ := .split 2 t_b0_p45_57 t_b0_p45_58

private theorem ok_b0_p45_59 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_57 ok_b0_p45_58

private def t_b0_p45_60 : SlimCountTreeJ := .split 1 t_b0_p45_56 t_b0_p45_59

private theorem ok_b0_p45_60 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ } t_b0_p45_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨235097, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨235097, 2000000⟩, lamU := ⟨470194, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_56 ok_b0_p45_59

private def t_b0_p45_61 : SlimCountTreeJ := .split 3 t_b0_p45_53 t_b0_p45_60

private theorem ok_b0_p45_61 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 6
      spec_b0_p45.rootBoxShift t_b0_p45_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ }) (rBox := { pL := ⟨45, 100⟩, pU := ⟨46, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨235097, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨83971, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p45_53 ok_b0_p45_60

private def t_b0_p45_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(true, ⟨false, 16436441444442791⟩), (true, ⟨false, 15888560062961364⟩), (true, ⟨false, 15854317476618774⟩), (true, ⟨false, 15850037153325950⟩)], [], (.ownSingle 10)⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p45_62 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 7
      spec_b0_p45.rootBoxShift t_b0_p45_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_63 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 8
      spec_b0_p45.rootBoxShift t_b0_p45_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_64 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_64 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 9
      spec_b0_p45.rootBoxShift t_b0_p45_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_65 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_65 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 10
      spec_b0_p45.rootBoxShift t_b0_p45_65 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_66 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_66 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 11
      spec_b0_p45.rootBoxShift t_b0_p45_66 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_67 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_67 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 12
      spec_b0_p45.rootBoxShift t_b0_p45_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p45_68 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p45_68 :
    checkJointSubtreeFast sqN_b0_p45 rc0_b0_p45 spec_b0_p45 13
      spec_b0_p45.rootBoxShift t_b0_p45_68 = true := by
  prawitz_kernel_rfl

private def roots_b0_p45 : List SlimCountTreeJ :=
  [t_b0_p45_1, t_b0_p45_2, t_b0_p45_3, t_b0_p45_4, t_b0_p45_5, t_b0_p45_10, t_b0_p45_61, t_b0_p45_62, t_b0_p45_63, t_b0_p45_64, t_b0_p45_65, t_b0_p45_66, t_b0_p45_67, t_b0_p45_68]

private theorem roots_b0_p45_ok :
    checkJointCountForestFast spec_b0_p45 roots_b0_p45 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p45_eq rc0_b0_p45_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p45_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p45_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p45_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p45_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p45_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p45_10
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p45_61
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p45_62
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p45_63
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p45_64
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p45_65
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p45_66
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p45_67
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p45_68
    (by decide)))))))))))))))

theorem b0_p45_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p45 P H) :
    Real.sqrt (spec_b0_p45.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p45.n H - gaussianCDF (H / Real.sqrt (spec_b0_p45.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p45_ok

end BerryEsseen.Data.Finite12To14.N13

end
