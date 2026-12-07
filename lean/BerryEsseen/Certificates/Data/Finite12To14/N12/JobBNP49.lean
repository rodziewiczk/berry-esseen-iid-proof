module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p49 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    lamMax := ⟨73353, 200000⟩, d0 := ⟨16117, 125000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨19, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨490519, 1000000⟩, outer1 := ⟨4257, 8000⟩,
    hMinus := ⟨1692847, 1000000⟩, hPlus := ⟨1692847, 1000000⟩,
    dCap := ⟨285943, 250000⟩,
    bCharge := ⟨113453, 1000000⟩, gCharge := ⟨399549, 50000⟩, hCharge := ⟨351151, 125000⟩,
    gapA := ⟨699793, 1000000⟩, gapB := ⟨35949, 50000⟩,
    quads := [
    { a := ⟨false, 915139, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 30641, 500000⟩, ⟨false, 10007, 125000⟩)),
    useAlloc := false }

private def sqN_bn_p49 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_bn_p49_eq :
    sqN_bn_p49 = sqrtCheckedF (DInterval.ofNat spec_bn_p49.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p49 : ProbSlabCache :=
  { n := 12, pL := ⟨49, 100⟩, pU := ⟨50, 100⟩,
    massTbl := [(⟨false, 281474976710656⟩, ⟨false, 356978329587974⟩), (⟨false, 3377699720527872⟩, ⟨false, 4115750152896636⟩), (⟨false, 18577348462903296⟩, ⟨false, 21748915023640068⟩), (⟨false, 61924494876344320⟩, ⟨false, 69653387984206840⟩), (⟨false, 139330113471774720⟩, ⟨false, 150574235789388015⟩), (⟨false, 222928181554839552⟩, ⟨false, 231470982076235616⟩), (⟨false, 259459303438394136⟩, ⟨false, 260082878480646144⟩), (⟨false, 213672367537500960⟩, ⟨false, 222928181554839552⟩), (⟨false, 128308161879136800⟩, ⟨false, 139330113471774720⟩), (⟨false, 54789541891744660⟩, ⟨false, 61924494876344320⟩), (⟨false, 15792279721738146⟩, ⟨false, 18577348462903296⟩), (⟨false, 2758722660838392⟩, ⟨false, 3377699720527872⟩), (⟨false, 220878121537715⟩, ⟨false, 281474976710656⟩)],
    cumHiTbl := [⟨false, 356978329587974⟩, ⟨false, 4472728482484610⟩, ⟨false, 26221643506124678⟩, ⟨false, 95875031490331518⟩, ⟨false, 246449267279719533⟩, ⟨false, 477920249355955149⟩, ⟨false, 737379552794350209⟩, ⟨false, 951051920331851961⟩, ⟨false, 1079360082210989256⟩, ⟨false, 1134149624102734136⟩, ⟨false, 1149941903824472348⟩, ⟨false, 1152700626485310764⟩, ⟨false, 1152921504606848480⟩],
    cdfMidTbl := [⟨⟨false, 317173049113380⟩, ⟨false, 317173049113381⟩⟩, ⟨⟨false, 4047881785219272⟩, ⟨false, 4047881785219297⟩⟩, ⟨⟨false, 24160465020958464⟩, ⟨false, 24160465020958555⟩⟩, ⟨⟨false, 89874845890205244⟩, ⟨false, 89874845890205775⟩⟩, ⟨⟨false, 234804334391440539⟩, ⟨false, 234804334391441565⟩⟩, ⟨⟨false, 462099690615160059⟩, ⟨false, 462099690615161877⟩⟩, ⟨⟨false, 722026558375948287⟩, ⟨false, 722026558375951029⟩⟩, ⟨⟨false, 940409245009481247⟩, ⟨false, 940409245009484781⟩⟩, ⟨⟨false, 1074195668132747127⟩, ⟨false, 1074195668132751156⟩⟩, ⟨⟨false, 1132478862364664947⟩, ⟨false, 1132478862364669196⟩⟩, ⟨⟨false, 1149617583836822947⟩, ⟨false, 1149617583836827328⟩⟩, ⟨⟨false, 1152672009445722391⟩, ⟨false, 1152672009445726796⟩⟩, ⟨⟨false, 1152921504606845366⟩, ⟨false, 1152921504606849772⟩⟩] }

private theorem rc0_bn_p49_eq :
    rc0_bn_p49 = buildProbSlabCache spec_bn_p49.n
      spec_bn_p49.rootBoxShift.pL spec_bn_p49.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p49_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_1 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 0
      spec_bn_p49.rootBoxShift t_bn_p49_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_2 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 1
      spec_bn_p49.rootBoxShift t_bn_p49_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_3 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 2
      spec_bn_p49.rootBoxShift t_bn_p49_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_4 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 3
      spec_bn_p49.rootBoxShift t_bn_p49_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_5 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 4
      spec_bn_p49.rootBoxShift t_bn_p49_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_6 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_7 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p49_7 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨73353, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_8 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p49_8 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_9 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p49_9 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_10 : SlimCountTreeJ := .split 3 t_bn_p49_8 t_bn_p49_9

private theorem ok_bn_p49_10 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_8 ok_bn_p49_9

private def t_bn_p49_11 : SlimCountTreeJ := .split 1 t_bn_p49_7 t_bn_p49_10

private theorem ok_bn_p49_11 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨73353, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_7 ok_bn_p49_10

private def t_bn_p49_12 : SlimCountTreeJ := .split 3 t_bn_p49_6 t_bn_p49_11

private theorem ok_bn_p49_12 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_12 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_6 ok_bn_p49_11

private def t_bn_p49_13 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p49_13 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_14 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 59659214113350047⟩), (false, ⟨false, 58436973747372946⟩), (false, ⟨false, 58284193701625808⟩), (false, ⟨false, 58207803678752239⟩), (true, ⟨false, 19555845855633618⟩), (true, ⟨false, 18333605489656516⟩), (true, ⟨false, 17722485306667965⟩), (true, ⟨false, 17416925215173690⟩), (true, ⟨false, 17340535192300121⟩), (true, ⟨false, 17302340180863336⟩), (true, ⟨false, 17283242675144944⟩), (true, ⟨false, 17273693922285748⟩)], [(false, ⟨false, 57489260026097732⟩), (false, ⟨false, 57309624112934105⟩), (false, ⟨false, 57219806156352291⟩), (false, ⟨false, 57174897178061384⟩), (false, ⟨false, 57152442688915931⟩), (false, ⟨false, 57141215444343204⟩), (false, ⟨false, 57135601822056841⟩), (false, ⟨false, 57092786988017292⟩), (false, ⟨false, 57082083279507405⟩)], (.coupledZero 19)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_bn_p49_14 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_15 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4, 6], 5, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4], 4, true⟩)))) .leafJointInward))

private theorem ok_bn_p49_15 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_16 : SlimCountTreeJ := .split 3 t_bn_p49_14 t_bn_p49_15

private theorem ok_bn_p49_16 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_14 ok_bn_p49_15

private def t_bn_p49_17 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p49_17 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_18 : SlimCountTreeJ := .split 1 t_bn_p49_16 t_bn_p49_17

private theorem ok_bn_p49_18 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_16 ok_bn_p49_17

private def t_bn_p49_19 : SlimCountTreeJ := .split 3 t_bn_p49_13 t_bn_p49_18

private theorem ok_bn_p49_19 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_13 ok_bn_p49_18

private def t_bn_p49_20 : SlimCountTreeJ := .split 1 t_bn_p49_12 t_bn_p49_19

private theorem ok_bn_p49_20 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 5
      spec_bn_p49.rootBoxShift t_bn_p49_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_12 ok_bn_p49_19

private def t_bn_p49_21 : SlimCountTreeJ :=
  .leafRhoVarEmpty

private theorem ok_bn_p49_21 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨73353, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_22 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 2 (.leafRhoFloor ⟨125589522, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩) (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 2 (.leafRhoFloor ⟨126228218, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 1, true⟩) (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p49_22 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 1600000⟩, lamU := ⟨220059, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70446706132418993⟩), (false, ⟨false, 63861627237454562⟩), (false, ⟨false, 63810181308587652⟩), (false, ⟨false, 63784458344154197⟩), (false, ⟨false, 63771596861937469⟩), (true, ⟨false, 26340315579857723⟩), (true, ⟨false, 26134531864390084⟩), (true, ⟨false, 26108808899956629⟩), (true, ⟨false, 26095947417739901⟩)], [(false, ⟨false, 63515070579911648⟩), (false, ⟨false, 63386807438898737⟩), (false, ⟨false, 63322675868392282⟩), (false, ⟨false, 63314659422078975⟩)], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70603290484917446⟩), (false, ⟨false, 64096503766202241⟩), (false, ⟨false, 62469807086523440⟩), (false, ⟨false, 61656458746684039⟩), (false, ⟨false, 61249784576764339⟩), (false, ⟨false, 61046447491804489⟩), (true, ⟨false, 26027146874860817⟩), (true, ⟨false, 24400450195182015⟩), (true, ⟨false, 23587101855342614⟩), (true, ⟨false, 23383764770382764⟩), (true, ⟨false, 23282096227902839⟩)], [(false, ⟨false, 60585761908692328⟩), (false, ⟨false, 60470590512914288⟩), (false, ⟨false, 60413004815025268⟩), (false, ⟨false, 60384211966080758⟩), (false, ⟨false, 60369815541608503⟩), (false, ⟨false, 60362617329372375⟩), (false, ⟨false, 60348554806346620⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p49_23 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_24 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34713596622512918⟩), (false, ⟨false, 25090856501914559⟩), (false, ⟨false, 20279486441615380⟩), (false, ⟨false, 17873801411465790⟩), (false, ⟨false, 17272380153928392⟩), (false, ⟨false, 16971669525159693⟩), (true, ⟨false, 48903267299834937⟩), (true, ⟨false, 39280527179236578⟩), (true, ⟨false, 34469157118937399⟩), (true, ⟨false, 32063472088787809⟩), (true, ⟨false, 31462050831250411⟩), (true, ⟨false, 31161340202481712⟩), (true, ⟨false, 31010984888097363⟩), (true, ⟨false, 30973396059501275⟩), (true, ⟨false, 30954601645203231⟩), (true, ⟨false, 30945204438054209⟩)], [(false, ⟨false, 16219892953237947⟩), (false, ⟨false, 15844004667277074⟩), (false, ⟨false, 15656060524296637⟩), (false, ⟨false, 15562088452806419⟩), (false, ⟨false, 15515102417061310⟩), (false, ⟨false, 15503355908125032⟩), (false, ⟨false, 15497482653656893⟩), (false, ⟨false, 15494546026422824⟩), (false, ⟨false, 15493077712805789⟩), (false, ⟨false, 15492343555997272⟩), (false, ⟨false, 15491976477593013⟩), (true, ⟨false, 30301495748346214⟩), (true, ⟨false, 29979641403492217⟩), (true, ⟨false, 29818714231065218⟩), (true, ⟨false, 29738250644851719⟩), (true, ⟨false, 29698018851744969⟩), (true, ⟨false, 29677902955191594⟩), (true, ⟨false, 29667845006914907⟩), (true, ⟨false, 29662816032776563⟩), (true, ⟨false, 29660301545707391⟩), (true, ⟨false, 29659044302172805⟩), (true, ⟨false, 29658415680405512⟩), (true, ⟨false, 29658101369521866⟩), (false, ⟨false, 15480046429454607⟩), (false, ⟨false, 15474081405385404⟩), (false, ⟨false, 15471098893350802⟩), (false, ⟨false, 15469607637333501⟩), (false, ⟨false, 15468862009324851⟩), (false, ⟨false, 15468489195320526⟩), (false, ⟨false, 15468302788318363⟩), (false, ⟨false, 15468209584817282⟩), (false, ⟨false, 15468162983066741⟩), (false, ⟨false, 15468139682191471⟩), (false, ⟨false, 15468128031753836⟩), (false, ⟨false, 15468122206535018⟩), (true, ⟨false, 29657944214080043⟩), (true, ⟨false, 29657865636359131⟩), (true, ⟨false, 29657826347498675⟩), (true, ⟨false, 29657806703068447⟩), (true, ⟨false, 29657796880853333⟩), (true, ⟨false, 29657791969745776⟩), (true, ⟨false, 29657789514191998⟩), (true, ⟨false, 29657788286415109⟩), (true, ⟨false, 29657787672526664⟩), (true, ⟨false, 29657787365582442⟩), (true, ⟨false, 29657787212110331⟩), (true, ⟨false, 29657787135374275⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p49_24 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_24 = true := by
  prawitz_kernel_rfl

private def pc_bn_p49_25 : ProbSlabCache :=
  { n := 12, pL := ⟨98, 200⟩, pU := ⟨99, 200⟩,
    massTbl := [(⟨false, 317173049113380⟩, ⟨false, 356978329587974⟩), (⟨false, 3730708736105892⟩, ⟨false, 4115750152896636⟩), (⟨false, 20112583235739192⟩, ⟨false, 21748915023640068⟩), (⟨false, 65714380869246780⟩, ⟨false, 69653387984206840⟩), (⟨false, 144929488501235295⟩, ⟨false, 150574235789388015⟩), (⟨false, 227295356223719520⟩, ⟨false, 231470982076235616⟩), (⟨false, 259459303438394136⟩, ⟨false, 259926867760789152⟩), (⟨false, 213672367537500960⟩, ⟨false, 218382686633533752⟩), (⟨false, 128308161879136800⟩, ⟨false, 133786423123266375⟩), (⟨false, 54789541891744660⟩, ⟨false, 58283194231918040⟩), (⟨false, 15792279721738146⟩, ⟨false, 17138721472158132⟩), (⟨false, 2758722660838392⟩, ⟨false, 3054425608899468⟩), (⟨false, 220878121537715⟩, ⟨false, 249495161122976⟩)],
    cumHiTbl := [⟨false, 356978329587974⟩, ⟨false, 4472728482484610⟩, ⟨false, 26221643506124678⟩, ⟨false, 95875031490331518⟩, ⟨false, 246449267279719533⟩, ⟨false, 477920249355955149⟩, ⟨false, 737379552794350209⟩, ⟨false, 951051920331851961⟩, ⟨false, 1079360082210989256⟩, ⟨false, 1134149624102734136⟩, ⟨false, 1149941903824472348⟩, ⟨false, 1152700626485310764⟩, ⟨false, 1152921504606848480⟩],
    cdfMidTbl := [⟨⟨false, 336536596966972⟩, ⟨false, 336536596966973⟩⟩, ⟨⟨false, 4255613026671016⟩, ⟨false, 4255613026671041⟩⟩, ⟨⟨false, 25173442147776130⟩, ⟨false, 25173442147776221⟩⟩, ⟨⟨false, 92838669353978250⟩, ⟨false, 92838669353978561⟩⟩, ⟨⟨false, 240585526295599440⟩, ⟨false, 240585526295600246⟩⟩, ⟨⟨false, 469993453921210152⟩, ⟨false, 469993453921211750⟩⟩, ⟨⟨false, 729725417957102808⟩, ⟨false, 729725417957105330⟩⟩, ⟨⟨false, 945772695571758240⟩, ⟨false, 945772695571761554⟩⟩, ⟨⟨false, 1076811222942715710⟩, ⟨false, 1076811222942719519⟩⟩, ⟨⟨false, 1133329208475454990⟩, ⟨false, 1133329208475459019⟩⟩, ⟨⟨false, 1149783459435971722⟩, ⟨false, 1149783459435975817⟩⟩, ⟨⟨false, 1152686717330482954⟩, ⟨false, 1152686717330487061⟩⟩, ⟨⟨false, 1152921504606845315⟩, ⟨false, 1152921504606849424⟩⟩] }

private theorem pc_bn_p49_25_eq :
    pc_bn_p49_25 = buildProbSlabCache spec_bn_p49.n ⟨98, 200⟩ ⟨99, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p49_26 : ProbSlabCache :=
  { n := 12, pL := ⟨99, 200⟩, pU := ⟨100, 200⟩,
    massTbl := [(⟨false, 281474976710656⟩, ⟨false, 317173049113381⟩), (⟨false, 3377699720527872⟩, ⟨false, 3730708736105916⟩), (⟨false, 18577348462903296⟩, ⟨false, 20112583235739258⟩), (⟨false, 61924494876344320⟩, ⟨false, 65714380869247220⟩), (⟨false, 139330113471774720⟩, ⟨false, 144929488501235790⟩), (⟨false, 222928181554839552⟩, ⟨false, 227295356223720312⟩), (⟨false, 259926867760788228⟩, ⟨false, 260082878480646144⟩), (⟨false, 218382686633532960⟩, ⟨false, 222928181554839552⟩), (⟨false, 133786423123265880⟩, ⟨false, 139330113471774720⟩), (⟨false, 58283194231917820⟩, ⟨false, 61924494876344320⟩), (⟨false, 17138721472158000⟩, ⟨false, 18577348462903296⟩), (⟨false, 3054425608899444⟩, ⟨false, 3377699720527872⟩), (⟨false, 249495161122975⟩, ⟨false, 281474976710656⟩)],
    cumHiTbl := [⟨false, 317173049113381⟩, ⟨false, 4047881785219297⟩, ⟨false, 24160465020958555⟩, ⟨false, 89874845890205775⟩, ⟨false, 234804334391441565⟩, ⟨false, 462099690615161877⟩, ⟨false, 722026558375951029⟩, ⟨false, 940409245009484781⟩, ⟨false, 1074195668132751156⟩, ⟨false, 1132478862364669196⟩, ⟨false, 1149617583836827328⟩, ⟨false, 1152672009445726796⟩, ⟨false, 1152921504606849772⟩],
    cdfMidTbl := [⟨⟨false, 298835737368780⟩, ⟨false, 298835737368781⟩⟩, ⟨⟨false, 3849182706705324⟩, ⟨false, 3849182706705349⟩⟩, ⟨⟨false, 23181793442719482⟩, ⟨false, 23181793442719573⟩⟩, ⟨⟨false, 86982614942998422⟩, ⟨false, 86982614942998733⟩⟩, ⟨⟨false, 229106086717873782⟩, ⟨false, 229106086717874588⟩⟩, ⟨⟨false, 454240979320462014⟩, ⟨false, 454240979320463612⟩⟩, ⟨⟨false, 714284847807531450⟩, ⟨false, 714284847807533972⟩⟩, ⟨⟨false, 934961734071611322⟩, ⟨false, 934961734071614636⟩⟩, ⟨⟨false, 1071512419290989037⟩, ⟨false, 1071512419290992846⟩⟩, ⟨⟨false, 1131597740150372637⟩, ⟨false, 1131597740150376666⟩⟩, ⟨⟨false, 1149443977241443245⟩, ⟨false, 1149443977241447406⟩⟩, ⟨⟨false, 1152656461349198157⟩, ⟨false, 1152656461349202342⟩⟩, ⟨⟨false, 1152921504606844603⟩, ⟨false, 1152921504606848789⟩⟩] }

private theorem pc_bn_p49_26_eq :
    pc_bn_p49_26 = buildProbSlabCache spec_bn_p49.n ⟨99, 200⟩ ⟨100, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p49_27 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34713596622512918⟩), (false, ⟨false, 25090856501914559⟩), (false, ⟨false, 20279486441615380⟩), (false, ⟨false, 17873801411465790⟩), (false, ⟨false, 17272380153928392⟩), (false, ⟨false, 16971669525159693⟩), (true, ⟨false, 48903267299834937⟩), (true, ⟨false, 39280527179236578⟩), (true, ⟨false, 34469157118937399⟩), (true, ⟨false, 32063472088787809⟩), (true, ⟨false, 31462050831250411⟩), (true, ⟨false, 31161340202481712⟩), (true, ⟨false, 31010984888097363⟩), (true, ⟨false, 30973396059501275⟩), (true, ⟨false, 30954601645203231⟩), (true, ⟨false, 30945204438054209⟩)], [(false, ⟨false, 16219892953237947⟩), (false, ⟨false, 15844004667277074⟩), (false, ⟨false, 15656060524296637⟩), (false, ⟨false, 15562088452806419⟩), (false, ⟨false, 15515102417061310⟩), (false, ⟨false, 15503355908125032⟩), (false, ⟨false, 15497482653656893⟩), (false, ⟨false, 15494546026422824⟩), (false, ⟨false, 15493077712805789⟩), (false, ⟨false, 15492343555997272⟩), (false, ⟨false, 15491976477593013⟩), (true, ⟨false, 30301495748346214⟩), (true, ⟨false, 29979641403492217⟩), (true, ⟨false, 29818714231065218⟩), (true, ⟨false, 29738250644851719⟩), (true, ⟨false, 29698018851744969⟩), (true, ⟨false, 29677902955191594⟩), (true, ⟨false, 29667845006914907⟩), (true, ⟨false, 29662816032776563⟩), (true, ⟨false, 29660301545707391⟩), (true, ⟨false, 29659044302172805⟩), (true, ⟨false, 29658415680405512⟩), (true, ⟨false, 29658101369521866⟩), (false, ⟨false, 15480046429454607⟩), (false, ⟨false, 15474081405385404⟩), (false, ⟨false, 15471098893350802⟩), (false, ⟨false, 15469607637333501⟩), (false, ⟨false, 15468862009324851⟩), (false, ⟨false, 15468489195320526⟩), (false, ⟨false, 15468302788318363⟩), (false, ⟨false, 15468209584817282⟩), (false, ⟨false, 15468162983066741⟩), (false, ⟨false, 15468139682191471⟩), (false, ⟨false, 15468128031753836⟩), (false, ⟨false, 15468122206535018⟩), (true, ⟨false, 29657944214080043⟩), (true, ⟨false, 29657865636359131⟩), (true, ⟨false, 29657826347498675⟩), (true, ⟨false, 29657806703068447⟩), (true, ⟨false, 29657796880853333⟩), (true, ⟨false, 29657791969745776⟩), (true, ⟨false, 29657789514191998⟩), (true, ⟨false, 29657788286415109⟩), (true, ⟨false, 29657787672526664⟩), (true, ⟨false, 29657787365582442⟩), (true, ⟨false, 29657787212110331⟩), (true, ⟨false, 29657787135374275⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15415225256704207⟩), (false, ⟨false, 7707612628352103⟩), (false, ⟨false, 5780709471264077⟩), (false, ⟨false, 5298983681992070⟩), (false, ⟨false, 5058120787356067⟩), (false, ⟨false, 4937689340038065⟩), (false, ⟨false, 4877473616379064⟩), (false, ⟨false, 4862419685464314⟩), (true, ⟨false, 63556255957007350⟩), (true, ⟨false, 55848643328655246⟩), (true, ⟨false, 54885191750111233⟩), (true, ⟨false, 54644328855475229⟩), (true, ⟨false, 54523897408157227⟩), (true, ⟨false, 54463681684498226⟩), (true, ⟨false, 54433573822668726⟩), (true, ⟨false, 54418519891753976⟩), (true, ⟨false, 54410992926296601⟩)], [(true, ⟨false, 53627247648047418⟩), (true, ⟨false, 53431311328485122⟩), (true, ⟨false, 53333343168703974⟩), (true, ⟨false, 53284359088813400⟩), (true, ⟨false, 53259867048868113⟩), (true, ⟨false, 53247621028895470⟩), (true, ⟨false, 53241498018909148⟩), (true, ⟨false, 53238436513915987⟩), (true, ⟨false, 53236905761419407⟩), (false, ⟨false, 4843425858567969⟩), (true, ⟨false, 53216999999461921⟩), (true, ⟨false, 53207047118483178⟩), (true, ⟨false, 53202070677993807⟩), (true, ⟨false, 53199582457749121⟩), (true, ⟨false, 53198338347626778⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15653590291878636⟩), (false, ⟨false, 7826795145939318⟩), (false, ⟨false, 5870096359454488⟩), (false, ⟨false, 4891746966212073⟩), (false, ⟨false, 4647159617901469⟩), (false, ⟨false, 4616586199362643⟩), (false, ⟨false, 4608942844727936⟩), (true, ⟨false, 63317890921832922⟩), (true, ⟨false, 55491095775893604⟩), (true, ⟨false, 54512746382651189⟩), (true, ⟨false, 54023571686029981⟩), (true, ⟨false, 53778984337719377⟩), (true, ⟨false, 53656690663564075⟩), (true, ⟨false, 53626117245025249⟩)], [(true, ⟨false, 52880890168141378⟩), (true, ⟨false, 52694583398920410⟩), (true, ⟨false, 52601430014309926⟩), (true, ⟨false, 52554853322004684⟩), (true, ⟨false, 52531564975852063⟩), (true, ⟨false, 52519920802775753⟩), (true, ⟨false, 52514098716237598⟩), (true, ⟨false, 52511187672968520⟩), (true, ⟨false, 52509732151333981⟩), (false, ⟨false, 4572935478753499⟩), (false, ⟨false, 4563933637259889⟩), (false, ⟨false, 4559432716513084⟩), (false, ⟨false, 4557182256139682⟩), (true, ⟨false, 52434022283812423⟩), (true, ⟨false, 52415094816932033⟩), (true, ⟨false, 52405631083491838⟩), (true, ⟨false, 52403265150131789⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p49_27 :
    checkJointSubtreeFast sqN_bn_p49 pc_bn_p49_25 spec_bn_p49 6
      { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_28 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 15887346086845552⟩), (false, ⟨false, 7943673043422776⟩), (false, ⟨false, 5957754782567082⟩), (false, ⟨false, 4964795652139235⟩), (false, ⟨false, 4468316086925311⟩), (false, ⟨false, 4344196195621830⟩), (false, ⟨false, 4313166222795959⟩), (true, ⟨false, 63084135126866005⟩), (true, ⟨false, 55140462083443229⟩), (true, ⟨false, 53154543822587535⟩), (true, ⟨false, 52906304039980573⟩), (true, ⟨false, 52844244094328832⟩), (true, ⟨false, 52813214121502962⟩), (true, ⟨false, 52797699135090027⟩)], [(true, ⟨false, 52097585373206330⟩), (true, ⟨false, 51747528492264481⟩), (true, ⟨false, 51660014272029019⟩), (true, ⟨false, 51616257161911288⟩), (true, ⟨false, 51594378606852422⟩), (true, ⟨false, 51583439329322989⟩), (true, ⟨false, 51577969690558273⟩), (true, ⟨false, 51575234871175915⟩), (true, ⟨false, 51573867461484736⟩), (false, ⟨false, 4178379778333585⟩), (false, ⟨false, 4174167701944135⟩), (true, ⟨false, 51565318480192813⟩), (true, ⟨false, 51561043989546852⟩), (true, ⟨false, 51558906744223871⟩), (true, ⟨false, 51557838121562381⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16116609089770086⟩), (false, ⟨false, 8058304544885043⟩), (false, ⟨false, 4029152272442521⟩), (false, ⟨false, 3997674520314063⟩), (false, ⟨false, 3981935644249834⟩), (false, ⟨false, 3974066206217720⟩), (true, ⟨false, 62854872123941471⟩), (true, ⟨false, 54796567579056428⟩), (true, ⟨false, 52781991442835167⟩), (true, ⟨false, 52278347408779851⟩), (true, ⟨false, 52026525391752193⟩), (true, ⟨false, 51963569887495278⟩), (true, ⟨false, 51932092135366821⟩), (true, ⟨false, 51916353259302592⟩)], [(true, ⟨false, 51269091981161191⟩), (true, ⟨false, 50945461342090490⟩), (true, ⟨false, 50783646022555140⟩), (true, ⟨false, 50702738362787465⟩), (true, ⟨false, 50682511447845546⟩), (true, ⟨false, 50672397990374586⟩), (true, ⟨false, 50667341261639106⟩), (true, ⟨false, 50664812897271366⟩), (true, ⟨false, 50663548715087496⟩), (false, ⟨false, 3849876637273416⟩), (false, ⟨false, 3787781852801264⟩), (false, ⟨false, 3756734460565188⟩), (false, ⟨false, 3748972612506169⟩), (false, ⟨false, 3748002381498791⟩), (true, ⟨false, 50655882141491956⟩), (true, ⟨false, 50652048854694186⟩), (true, ⟨false, 50650132211295301⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p49_28 :
    checkJointSubtreeFast sqN_bn_p49 pc_bn_p49_26 spec_bn_p49 6
      { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_29 : SlimCountTreeJ := .split 0 t_bn_p49_27 t_bn_p49_28

private theorem ok_bn_p49_29 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_29 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨98, 200⟩, pU := ⟨99, 200⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨99, 200⟩, pU := ⟨100, 200⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p49_25_eq pc_bn_p49_26_eq ok_bn_p49_27 ok_bn_p49_28

private def t_bn_p49_30 : SlimCountTreeJ := .split 3 t_bn_p49_24 t_bn_p49_29

private theorem ok_bn_p49_30 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_24 ok_bn_p49_29

private def t_bn_p49_31 : SlimCountTreeJ := .split 2 t_bn_p49_23 t_bn_p49_30

private theorem ok_bn_p49_31 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_23 ok_bn_p49_30

private def t_bn_p49_32 : SlimCountTreeJ := .split 1 t_bn_p49_22 t_bn_p49_31

private theorem ok_bn_p49_32 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 1600000⟩, lamU := ⟨220059, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_22 ok_bn_p49_31

private def t_bn_p49_33 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leafRhoFloor ⟨120432829, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leafRhoFloor ⟨122530400, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p49_33 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 1600000⟩, lamU := ⟨220059, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_34 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [3], 2, true⟩))))

private theorem ok_bn_p49_34 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34713596622512918⟩), (false, ⟨false, 25090856501914559⟩), (false, ⟨false, 20279486441615380⟩), (false, ⟨false, 17873801411465790⟩), (false, ⟨false, 17272380153928392⟩), (false, ⟨false, 16971669525159693⟩), (true, ⟨false, 48903267299834937⟩), (true, ⟨false, 39280527179236578⟩), (true, ⟨false, 34469157118937399⟩), (true, ⟨false, 32063472088787809⟩), (true, ⟨false, 31462050831250411⟩), (true, ⟨false, 31161340202481712⟩), (true, ⟨false, 31010984888097363⟩), (true, ⟨false, 30973396059501275⟩), (true, ⟨false, 30954601645203231⟩), (true, ⟨false, 30945204438054209⟩)], [(false, ⟨false, 16219892953237947⟩), (false, ⟨false, 15844004667277074⟩), (false, ⟨false, 15656060524296637⟩), (false, ⟨false, 15562088452806419⟩), (false, ⟨false, 15515102417061310⟩), (false, ⟨false, 15503355908125032⟩), (false, ⟨false, 15497482653656893⟩), (false, ⟨false, 15494546026422824⟩), (false, ⟨false, 15493077712805789⟩), (false, ⟨false, 15492343555997272⟩), (false, ⟨false, 15491976477593013⟩), (true, ⟨false, 30301495748346214⟩), (true, ⟨false, 29979641403492217⟩), (true, ⟨false, 29818714231065218⟩), (true, ⟨false, 29738250644851719⟩), (true, ⟨false, 29698018851744969⟩), (true, ⟨false, 29677902955191594⟩), (true, ⟨false, 29667845006914907⟩), (true, ⟨false, 29662816032776563⟩), (true, ⟨false, 29660301545707391⟩), (true, ⟨false, 29659044302172805⟩), (true, ⟨false, 29658415680405512⟩), (true, ⟨false, 29658101369521866⟩), (false, ⟨false, 15480046429454607⟩), (false, ⟨false, 15474081405385404⟩), (false, ⟨false, 15471098893350802⟩), (false, ⟨false, 15469607637333501⟩), (false, ⟨false, 15468862009324851⟩), (false, ⟨false, 15468489195320526⟩), (false, ⟨false, 15468302788318363⟩), (false, ⟨false, 15468209584817282⟩), (false, ⟨false, 15468162983066741⟩), (false, ⟨false, 15468139682191471⟩), (false, ⟨false, 15468128031753836⟩), (false, ⟨false, 15468122206535018⟩), (true, ⟨false, 29657944214080043⟩), (true, ⟨false, 29657865636359131⟩), (true, ⟨false, 29657826347498675⟩), (true, ⟨false, 29657806703068447⟩), (true, ⟨false, 29657796880853333⟩), (true, ⟨false, 29657791969745776⟩), (true, ⟨false, 29657789514191998⟩), (true, ⟨false, 29657788286415109⟩), (true, ⟨false, 29657787672526664⟩), (true, ⟨false, 29657787365582442⟩), (true, ⟨false, 29657787212110331⟩), (true, ⟨false, 29657787135374275⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19565091667195261⟩), (false, ⟨false, 14673818750396445⟩), (false, ⟨false, 13451000521196741⟩), (false, ⟨false, 13145295963896815⟩), (false, ⟨false, 12992443685246852⟩), (false, ⟨false, 12954230615584361⟩), (false, ⟨false, 12944677348168738⟩), (true, ⟨false, 64051772255152594⟩), (true, ⟨false, 61606135796753186⟩), (true, ⟨false, 60994726682153334⟩), (true, ⟨false, 60689022124853408⟩), (true, ⟨false, 60612595985528426⟩), (true, ⟨false, 60574382915865935⟩), (true, ⟨false, 60555276381034690⟩), (true, ⟨false, 60545723113619067⟩)], [(true, ⟨false, 60294800574155602⟩), (true, ⟨false, 60169339304423869⟩), (true, ⟨false, 60106608669558003⟩), (true, ⟨false, 60075243352125070⟩), (true, ⟨false, 60059560693408603⟩), (true, ⟨false, 60051719364050370⟩), (true, ⟨false, 60047798699371253⟩), (true, ⟨false, 59987013081748542⟩), (true, ⟨false, 59971816677342864⟩), (true, ⟨false, 59964218475140025⟩), (true, ⟨false, 59960419374038605⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27626550868622257⟩), (false, ⟨false, 25899891439333365⟩), (false, ⟨false, 25036561724688919⟩), (false, ⟨false, 24604896867366696⟩), (false, ⟨false, 24496980653036140⟩), (false, ⟨false, 24470001599453501⟩), (false, ⟨false, 24456512072662181⟩), (true, ⟨false, 79094353905309321⟩), (true, ⟨false, 72187716188153756⟩), (true, ⟨false, 68734397329575974⟩), (true, ⟨false, 67871067614931528⟩), (true, ⟨false, 67439402757609305⟩), (true, ⟨false, 67223570328948194⟩), (true, ⟨false, 67115654114617638⟩), (true, ⟨false, 67102164587826318⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19997242545227281⟩), (false, ⟨false, 14997931908920460⟩), (false, ⟨false, 12498276590767050⟩), (false, ⟨false, 12342048133382461⟩), (false, ⟨false, 12263933904690167⟩), (true, ⟨false, 63619621377120574⟩), (true, ⟨false, 61119966058967163⟩), (true, ⟨false, 59870138399890458⟩), (true, ⟨false, 59245224570352105⟩), (true, ⟨false, 58932767655582929⟩), (true, ⟨false, 58913239098409855⟩)], [(true, ⟨false, 58435399715081212⟩), (true, ⟨false, 58375669792165131⟩), (true, ⟨false, 58345804830707091⟩), (true, ⟨false, 58330872349978071⟩), (true, ⟨false, 58323406109613561⟩), (true, ⟨false, 58319672989431306⟩), (true, ⟨false, 58312496576268445⟩), (true, ⟨false, 58308908369687015⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩)))

private theorem ok_bn_p49_35 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_36 : SlimCountTreeJ := .split 2 t_bn_p49_34 t_bn_p49_35

private theorem ok_bn_p49_36 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_34 ok_bn_p49_35

private def t_bn_p49_37 : SlimCountTreeJ := .split 1 t_bn_p49_33 t_bn_p49_36

private theorem ok_bn_p49_37 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 1600000⟩, lamU := ⟨220059, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 1600000⟩, lamU := ⟨293412, 1600000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_33 ok_bn_p49_36

private def t_bn_p49_38 : SlimCountTreeJ := .split 3 t_bn_p49_32 t_bn_p49_37

private theorem ok_bn_p49_38 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_32 ok_bn_p49_37

private def t_bn_p49_39 : SlimCountTreeJ := .split 1 t_bn_p49_21 t_bn_p49_38

private theorem ok_bn_p49_39 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨73353, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 800000⟩, lamU := ⟨146706, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_21 ok_bn_p49_38

private def t_bn_p49_40 : SlimCountTreeJ :=
  (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_bn_p49_40 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_41 : SlimCountTreeJ := .split 3 t_bn_p49_39 t_bn_p49_40

private theorem ok_bn_p49_41 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_39 ok_bn_p49_40

private def t_bn_p49_42 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 54944581395945643⟩), (false, ⟨false, 54641745191115492⟩), (false, ⟨false, 54490327088700417⟩), (false, ⟨false, 54414618037492879⟩), (true, ⟨false, 19381517109129618⟩), (true, ⟨false, 14536137831847213⟩), (true, ⟨false, 13930465422186912⟩), (true, ⟨false, 13854756370979374⟩)], [(false, ⟨false, 53825506982784227⟩), (false, ⟨false, 53530951455429901⟩), (false, ⟨false, 53383673691752738⟩), (false, ⟨false, 53310034809914156⟩), (false, ⟨false, 53273215368994865⟩), (false, ⟨false, 53254805648535220⟩), (false, ⟨false, 53245600788305397⟩), (false, ⟨false, 53240998358190486⟩), (false, ⟨false, 53102889498257873⟩), (false, ⟨false, 53033835068291566⟩), (false, ⟨false, 52999307853308413⟩), (false, ⟨false, 52982044245816836⟩), (false, ⟨false, 52973412442071048⟩), (false, ⟨false, 52969096540198154⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 59659214113350047⟩), (false, ⟨false, 58436973747372946⟩), (false, ⟨false, 58284193701625808⟩), (false, ⟨false, 58207803678752239⟩), (true, ⟨false, 19555845855633618⟩), (true, ⟨false, 18333605489656516⟩), (true, ⟨false, 17722485306667965⟩), (true, ⟨false, 17416925215173690⟩), (true, ⟨false, 17340535192300121⟩), (true, ⟨false, 17302340180863336⟩), (true, ⟨false, 17283242675144944⟩), (true, ⟨false, 17273693922285748⟩)], [(false, ⟨false, 57489260026097732⟩), (false, ⟨false, 57309624112934105⟩), (false, ⟨false, 57219806156352291⟩), (false, ⟨false, 57174897178061384⟩), (false, ⟨false, 57152442688915931⟩), (false, ⟨false, 57141215444343204⟩), (false, ⟨false, 57135601822056841⟩), (false, ⟨false, 57092786988017292⟩), (false, ⟨false, 57082083279507405⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩))) .leafJointInward)

private theorem ok_bn_p49_42 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p49_43 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_44 : SlimCountTreeJ := .split 2 t_bn_p49_42 t_bn_p49_43

private theorem ok_bn_p49_44 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_42 ok_bn_p49_43

private def t_bn_p49_45 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 59659214113350047⟩), (false, ⟨false, 58436973747372946⟩), (false, ⟨false, 58284193701625808⟩), (false, ⟨false, 58207803678752239⟩), (true, ⟨false, 19555845855633618⟩), (true, ⟨false, 18333605489656516⟩), (true, ⟨false, 17722485306667965⟩), (true, ⟨false, 17416925215173690⟩), (true, ⟨false, 17340535192300121⟩), (true, ⟨false, 17302340180863336⟩), (true, ⟨false, 17283242675144944⟩), (true, ⟨false, 17273693922285748⟩)], [(false, ⟨false, 57489260026097732⟩), (false, ⟨false, 57309624112934105⟩), (false, ⟨false, 57219806156352291⟩), (false, ⟨false, 57174897178061384⟩), (false, ⟨false, 57152442688915931⟩), (false, ⟨false, 57141215444343204⟩), (false, ⟨false, 57135601822056841⟩), (false, ⟨false, 57092786988017292⟩), (false, ⟨false, 57082083279507405⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 59659214113350047⟩), (false, ⟨false, 58436973747372946⟩), (false, ⟨false, 58284193701625808⟩), (false, ⟨false, 58207803678752239⟩), (true, ⟨false, 19555845855633618⟩), (true, ⟨false, 18333605489656516⟩), (true, ⟨false, 17722485306667965⟩), (true, ⟨false, 17416925215173690⟩), (true, ⟨false, 17340535192300121⟩), (true, ⟨false, 17302340180863336⟩), (true, ⟨false, 17283242675144944⟩), (true, ⟨false, 17273693922285748⟩)], [(false, ⟨false, 57489260026097732⟩), (false, ⟨false, 57309624112934105⟩), (false, ⟨false, 57219806156352291⟩), (false, ⟨false, 57174897178061384⟩), (false, ⟨false, 57152442688915931⟩), (false, ⟨false, 57141215444343204⟩), (false, ⟨false, 57135601822056841⟩), (false, ⟨false, 57092786988017292⟩), (false, ⟨false, 57082083279507405⟩)], (.coupledZero 12)⟩, [], [], 0, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))) .leafJointInward))

private theorem ok_bn_p49_45 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_46 : SlimCountTreeJ := .split 3 t_bn_p49_44 t_bn_p49_45

private theorem ok_bn_p49_46 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_44 ok_bn_p49_45

private def t_bn_p49_47 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p49_47 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_48 : SlimCountTreeJ := .split 1 t_bn_p49_46 t_bn_p49_47

private theorem ok_bn_p49_48 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_46 ok_bn_p49_47

private def t_bn_p49_49 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 62103694845304249⟩), (false, ⟨false, 61798134753809973⟩), (false, ⟨false, 61645354708062835⟩), (false, ⟨false, 61568964685189266⟩), (true, ⟨false, 29333768783450427⟩), (true, ⟨false, 24444807319542022⟩), (true, ⟨false, 22000326587587820⟩), (true, ⟨false, 20778086221610719⟩), (true, ⟨false, 20166966038622168⟩), (true, ⟨false, 20090576015748599⟩), (true, ⟨false, 20071478510030206⟩)], [(false, ⟨false, 61157174718136434⟩), (false, ⟨false, 60951279734610018⟩), (false, ⟨false, 60848332242846810⟩), (false, ⟨false, 60796858496965206⟩), (false, ⟨false, 60771121624024404⟩), (false, ⟨false, 60758253187554003⟩), (false, ⟨false, 60751818969318802⟩), (false, ⟨false, 60701941211163507⟩), (false, ⟨false, 60689471771624683⟩)], (.coupledZero 16)⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩))) .leafJointInward)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 62103694845304249⟩), (false, ⟨false, 61798134753809973⟩), (false, ⟨false, 61645354708062835⟩), (false, ⟨false, 61568964685189266⟩), (true, ⟨false, 29333768783450427⟩), (true, ⟨false, 24444807319542022⟩), (true, ⟨false, 22000326587587820⟩), (true, ⟨false, 20778086221610719⟩), (true, ⟨false, 20166966038622168⟩), (true, ⟨false, 20090576015748599⟩), (true, ⟨false, 20071478510030206⟩)], [(false, ⟨false, 61157174718136434⟩), (false, ⟨false, 60951279734610018⟩), (false, ⟨false, 60848332242846810⟩), (false, ⟨false, 60796858496965206⟩), (false, ⟨false, 60771121624024404⟩), (false, ⟨false, 60758253187554003⟩), (false, ⟨false, 60751818969318802⟩), (false, ⟨false, 60701941211163507⟩), (false, ⟨false, 60689471771624683⟩)], (.coupledZero 19)⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p49_49 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_50 : SlimCountTreeJ := .split 3 t_bn_p49_48 t_bn_p49_49

private theorem ok_bn_p49_50 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_48 ok_bn_p49_49

private def t_bn_p49_51 : SlimCountTreeJ := .split 1 t_bn_p49_41 t_bn_p49_50

private theorem ok_bn_p49_51 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 6
      spec_bn_p49.rootBoxShift t_bn_p49_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_41 ok_bn_p49_50

private def t_bn_p49_52 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p49_52 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_53 : SlimCountTreeJ :=
  (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 64548175577258452⟩), (false, ⟨false, 62103694845304249⟩), (false, ⟨false, 61798134753809973⟩), (false, ⟨false, 61645354708062835⟩), (false, ⟨false, 61568964685189266⟩), (true, ⟨false, 29333768783450427⟩), (true, ⟨false, 24444807319542022⟩), (true, ⟨false, 22000326587587820⟩), (true, ⟨false, 20778086221610719⟩), (true, ⟨false, 20166966038622168⟩), (true, ⟨false, 20090576015748599⟩), (true, ⟨false, 20071478510030206⟩)], [(false, ⟨false, 61157174718136434⟩), (false, ⟨false, 60951279734610018⟩), (false, ⟨false, 60848332242846810⟩), (false, ⟨false, 60796858496965206⟩), (false, ⟨false, 60771121624024404⟩), (false, ⟨false, 60758253187554003⟩), (false, ⟨false, 60751818969318802⟩), (false, ⟨false, 60701941211163507⟩), (false, ⟨false, 60689471771624683⟩)], (.coupledZero 15)⟩, [], [4], 1, true⟩)) (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12079511523999596⟩), (false, ⟨false, 6039755761999798⟩), (false, ⟨false, 3019877880999899⟩), (false, ⟨false, 2642393145874911⟩), (false, ⟨false, 2453650778312417⟩), (false, ⟨false, 2441854380339761⟩), (true, ⟨false, 62246586981075664⟩), (true, ⟨false, 56206831219075866⟩), (true, ⟨false, 54696892278575916⟩), (true, ⟨false, 53941922808325941⟩), (true, ⟨false, 53564438073200954⟩), (true, ⟨false, 53470066889419707⟩), (true, ⟨false, 53422881297529083⟩), (true, ⟨false, 53399288501583771⟩), (true, ⟨false, 53393390302597443⟩)], [(false, ⟨false, 1831390785254820⟩), (false, ⟨false, 1755082835869202⟩), (false, ⟨false, 1736005848522797⟩), (false, ⟨false, 1726467354849595⟩), (false, ⟨false, 1721698108012994⟩), (false, ⟨false, 1719313484594693⟩), (false, ⟨false, 1718121172885543⟩), (true, ⟨false, 52586811591217099⟩), (true, ⟨false, 52183522235526927⟩), (true, ⟨false, 51981877557681841⟩), (true, ⟨false, 51881055218759298⟩), (true, ⟨false, 51830644049298026⟩), (true, ⟨false, 51805438464567390⟩), (true, ⟨false, 51792835672202072⟩), (true, ⟨false, 51786534276019413⟩), (true, ⟨false, 51783383577928084⟩), (true, ⟨false, 51781808228882419⟩), (true, ⟨false, 51781020554359587⟩), (false, ⟨false, 1503356026274850⟩), (false, ⟨false, 1395973452969503⟩), (false, ⟨false, 1342282166316830⟩), (false, ⟨false, 1315436522990493⟩), (false, ⟨false, 1308725112158909⟩), (false, ⟨false, 1305369406743117⟩), (true, ⟨false, 51579277417199147⟩), (true, ⟨false, 51528841632909037⟩), (true, ⟨false, 51503623740763982⟩), (true, ⟨false, 51491014794691454⟩), (true, ⟨false, 51484710321655190⟩), (true, ⟨false, 51481558085137058⟩), (true, ⟨false, 51479981966877992⟩), (true, ⟨false, 51479193907748459⟩), (true, ⟨false, 51478799878183693⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 12330346901284976⟩), (false, ⟨false, 6165173450642488⟩), (false, ⟨false, 3082586725321244⟩), (false, ⟨false, 2311940043990933⟩), (false, ⟨false, 1926616703325777⟩), (false, ⟨false, 1733955032993199⟩), (false, ⟨false, 1685789615410054⟩), (false, ⟨false, 1661706906618482⟩), (false, ⟨false, 1655686229420589⟩), (true, ⟨false, 61995751603790285⟩), (true, ⟨false, 55830578153147797⟩), (true, ⟨false, 52747991427826553⟩), (true, ⟨false, 51977344746496242⟩), (true, ⟨false, 51881013911329953⟩), (true, ⟨false, 51868972556934166⟩), (true, ⟨false, 51862951879736273⟩)], [(false, ⟨false, 827843114710294⟩), (false, ⟨false, 724362725371507⟩), (false, ⟨false, 672622530702113⟩), (false, ⟨false, 646752433367416⟩), (false, ⟨false, 645135552283997⟩), (false, ⟨false, 644327111742288⟩), (true, ⟨false, 50764178291120791⟩), (true, ⟨false, 50214791496813050⟩), (true, ⟨false, 49940098099659179⟩), (true, ⟨false, 49871424750370711⟩), (true, ⟨false, 49837088075726477⟩), (true, ⟨false, 49819919738404360⟩), (true, ⟨false, 49811335569743302⟩), (true, ⟨false, 49807043485412773⟩), (true, ⟨false, 49804897443247508⟩), (true, ⟨false, 49803824422164876⟩), (true, ⟨false, 49803287911623560⟩), (false, ⟨false, 322163555871144⟩), (false, ⟨false, 161081777935572⟩), (false, ⟨false, 120811333451679⟩), (false, ⟨false, 100676111209732⟩), (false, ⟨false, 95642305649245⟩), (false, ⟨false, 95484999225479⟩), (true, ⟨false, 49768817109343997⟩), (true, ⟨false, 49760199408774106⟩), (true, ⟨false, 49755890558489160⟩), (true, ⟨false, 49753736133346687⟩), (true, ⟨false, 49752658920775451⟩), (true, ⟨false, 49752120314489833⟩), (true, ⟨false, 49751851011347024⟩), (true, ⟨false, 49751716359775619⟩), (true, ⟨false, 49751649033989917⟩), (true, ⟨false, 49751615371097066⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))) .leafJointInward)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p49_53 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_54 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p49_54 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_55 : SlimCountTreeJ := .split 1 t_bn_p49_53 t_bn_p49_54

private theorem ok_bn_p49_55 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨146706, 800000⟩, lamU := ⟨220059, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨220059, 800000⟩, lamU := ⟨293412, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_53 ok_bn_p49_54

private def t_bn_p49_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_56 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_57 : SlimCountTreeJ := .split 3 t_bn_p49_55 t_bn_p49_56

private theorem ok_bn_p49_57 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ } t_bn_p49_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_55 ok_bn_p49_56

private def t_bn_p49_58 : SlimCountTreeJ := .split 1 t_bn_p49_52 t_bn_p49_57

private theorem ok_bn_p49_58 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 7
      spec_bn_p49.rootBoxShift t_bn_p49_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨73353, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ }) (rBox := { pL := ⟨49, 100⟩, pU := ⟨50, 100⟩, lamL := ⟨73353, 400000⟩, lamU := ⟨146706, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨16117, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p49_52 ok_bn_p49_57

private def t_bn_p49_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_59 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 8
      spec_bn_p49.rootBoxShift t_bn_p49_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_60 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 9
      spec_bn_p49.rootBoxShift t_bn_p49_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_61 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_61 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 10
      spec_bn_p49.rootBoxShift t_bn_p49_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_62 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 11
      spec_bn_p49.rootBoxShift t_bn_p49_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p49_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p49_63 :
    checkJointSubtreeFast sqN_bn_p49 rc0_bn_p49 spec_bn_p49 12
      spec_bn_p49.rootBoxShift t_bn_p49_63 = true := by
  prawitz_kernel_rfl

private def roots_bn_p49 : List SlimCountTreeJ :=
  [t_bn_p49_1, t_bn_p49_2, t_bn_p49_3, t_bn_p49_4, t_bn_p49_5, t_bn_p49_20, t_bn_p49_51, t_bn_p49_58, t_bn_p49_59, t_bn_p49_60, t_bn_p49_61, t_bn_p49_62, t_bn_p49_63]

private theorem roots_bn_p49_ok :
    checkJointCountForestFast spec_bn_p49 roots_bn_p49 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p49_eq rc0_bn_p49_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p49_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p49_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p49_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p49_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p49_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p49_20
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p49_51
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p49_58
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p49_59
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p49_60
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p49_61
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p49_62
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p49_63
    (by decide))))))))))))))

theorem bn_p49_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p49 P H) :
    Real.sqrt (spec_bn_p49.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p49.n H - gaussianCDF (H / Real.sqrt (spec_bn_p49.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p49_ok

end BerryEsseen.Data.Finite12To14.N12

end
