module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p37 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨507741, 1000000⟩, d0 := ⟨225013, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨504909, 1000000⟩, outer1 := ⟨563701, 1000000⟩,
    hMinus := ⟨344371, 200000⟩, hPlus := ⟨344371, 200000⟩,
    dCap := ⟨710997, 500000⟩,
    bCharge := ⟨4021, 125000⟩, gCharge := ⟨6176663, 1000000⟩, hCharge := ⟨1368637, 500000⟩,
    gapA := ⟨196089, 500000⟩, gapB := ⟨382573, 500000⟩,
    quads := [
    { a := ⟨false, 211859, 250000⟩, fPlus := ⟨false, 140649, 250000⟩, fMinus := ⟨false, 5903, 6250⟩, qBudget := ⟨318333, 1000000⟩ },
    { a := ⟨false, 453227, 500000⟩, fPlus := ⟨false, 140649, 250000⟩, fMinus := ⟨false, 5903, 6250⟩, qBudget := ⟨49323, 125000⟩ },
    { a := ⟨false, 847757, 1000000⟩, fPlus := ⟨false, 281277, 500000⟩, fMinus := ⟨false, 944837, 1000000⟩, qBudget := ⟨159291, 500000⟩ },
    { a := ⟨false, 90681, 100000⟩, fPlus := ⟨false, 281277, 500000⟩, fMinus := ⟨false, 944837, 1000000⟩, qBudget := ⟨12339, 31250⟩ },
    { a := ⟨false, 191503, 250000⟩, fPlus := ⟨false, 560961, 1000000⟩, fMinus := ⟨false, 958299, 1000000⟩, qBudget := ⟨32797, 100000⟩ },
    { a := ⟨false, 820589, 1000000⟩, fPlus := ⟨false, 560961, 1000000⟩, fMinus := ⟨false, 958299, 1000000⟩, qBudget := ⟨202407, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 102983, 1000000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p37 : FiniteCountSpec :=
  { spec_b0_p37 with rhoLo := ⟨1089441220, 1000000000⟩, thetaHiOpt := (some ⟨30665081, 1000000000⟩) }

private theorem tight_b0_p37_ok :
    checkScalarTightSpec spec_b0_p37 ⟨1089441220, 1000000000⟩ ⟨1089441220, 1000000000⟩
      (some ⟨30665081, 1000000000⟩) [⟨8602902, 1000000000⟩, ⟨7409761, 1000000000⟩, ⟨7375163, 1000000000⟩, ⟨7374159, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p37 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p37_eq :
    sqN_b0_p37 = sqrtCheckedF (DInterval.ofNat specTight_b0_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p37 : ProbSlabCache :=
  { n := 10, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 9676462877124993⟩, ⟨false, 11355473140492154⟩), (⟨false, 59307353117862860⟩, ⟨false, 66690873999715830⟩), (⟨false, 163573506179912070⟩, ⟨false, 176254452713534670⟩), (⟨false, 267345945584372400⟩, ⟨false, 276038719593684000⟩), (⟨false, 283706461804619490⟩, ⟨false, 286750086796141500⟩), (⟨false, 199945506414684240⟩, ⟨false, 210900063837162168⟩), (⟨false, 97856927742636300⟩, ⟨false, 107717774540486040⟩), (⟨false, 32840873709546840⟩, ⟨false, 37726040852889240⟩), (⟨false, 7232811471745425⟩, ⟨false, 8670904550865675⟩), (⟨false, 943964812890930⟩, ⟨false, 1180983415530090⟩), (⟨false, 55439203296769⟩, ⟨false, 72382854500232⟩)],
    cumHiTbl := [⟨false, 11355473140492154⟩, ⟨false, 78046347140207984⟩, ⟨false, 254300799853742654⟩, ⟨false, 530339519447426654⟩, ⟨false, 814045981252046354⟩, ⟨false, 1013991487666730846⟩, ⟨false, 1111848415409367356⟩, ⟨false, 1144689289118914436⟩, ⟨false, 1151922100590659906⟩, ⟨false, 1152866065403550856⟩, ⟨false, 1152921504606847626⟩],
    cdfMidTbl := [⟨⟨false, 10485759999999999⟩, ⟨false, 10485760000000001⟩⟩, ⟨⟨false, 73400319999999989⟩, ⟨false, 73400320000000011⟩⟩, ⟨⟨false, 243269631999999944⟩, ⟨false, 243269632000000056⟩⟩, ⟨⟨false, 515060531199999824⟩, ⟨false, 515060531200000176⟩⟩, ⟨⟨false, 800440975359999614⟩, ⟨false, 800440975360000386⟩⟩, ⟨⟨false, 1005914895155199362⟩, ⟨false, 1005914895155200638⟩⟩, ⟨⟨false, 1108651855052799152⟩, ⟨false, 1108651855052800848⟩⟩, ⟨⟨false, 1143875955589119032⟩, ⟨false, 1143875955589120968⟩⟩, ⟨⟨false, 1151801378209790987⟩, ⟨false, 1151801378209793013⟩⟩, ⟨⟨false, 1152858101225880577⟩, ⟨false, 1152858101225882623⟩⟩, ⟨⟨false, 1152921504606845952⟩, ⟨false, 1152921504606848000⟩⟩] }

private theorem rc0_b0_p37_eq :
    rc0_b0_p37 = buildProbSlabCache specTight_b0_p37.n
      specTight_b0_p37.rootBoxShift.pL specTight_b0_p37.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_1 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 0
      specTight_b0_p37.rootBoxShift t_b0_p37_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_2 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 1
      specTight_b0_p37.rootBoxShift t_b0_p37_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_3 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 2
      specTight_b0_p37.rootBoxShift t_b0_p37_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_4 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 150392082602050693⟩), (true, ⟨false, 150392081843818772⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 148564405629018216⟩), (true, ⟨false, 148564407577573238⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 5841641], [0, 0, 0, 5246417], [0, 0, 0, 4651192], [0, 0, 0, 4055968], [0, 0, 0, 4302625]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 150880998718958313⟩), (true, ⟨false, 150880998605364542⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1028324], [0, 0, 0, 1855552], [0, 0, 0, 2682779], [0, 0, 0, 3510007], [0, 0, 0, 3488991]⟩) (.active ⟨[0, 0, 0, 2510606], [0, 0, 0, 1683379], [0, 0, 0, 856151], [0, 0, 0, 28923], [0, 0, 0, 49940]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 151298675726922955⟩), (true, ⟨false, 151298676484324409⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152161866937650536⟩), (true, ⟨false, 152161867947141428⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 150798775260285542⟩), (true, ⟨false, 150798773073311909⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152635868105851629⟩), (true, ⟨false, 152635868845293430⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 153141732393452318⟩), (true, ⟨false, 153141732588824329⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154006156601109854⟩), (true, ⟨false, 154006158770249911⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139773146949752871⟩), (true, ⟨false, 121820698556321057⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140547818802367715⟩), (true, ⟨false, 122515404079996764⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154487116003474819⟩), (true, ⟨false, 154487117534768853⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156352682791596797⟩), (true, ⟨false, 156352681613023249⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 3 (.split 1 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136519654010676567⟩), (true, ⟨false, 113182978115738316⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136519654010676567⟩), (true, ⟨false, 113182978115738316⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward))) .leafJointInward)))) .leafJointInward)

private theorem ok_b0_p37_4 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ } t_b0_p37_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_5 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 149046192454839960⟩), (true, ⟨false, 149046191671170827⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150880998718958313⟩), (true, ⟨false, 150880998605364542⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 152635870721524474⟩), (true, ⟨false, 152635869930181945⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 .leafJointInward (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154487116003474819⟩), (true, ⟨false, 154487117534768853⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156352682791596797⟩), (true, ⟨false, 156352681613023249⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 156352682968179706⟩), (true, ⟨false, 156352681027540051⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136519654010676567⟩), (true, ⟨false, 113182978115738316⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 157662205917478944⟩), (true, ⟨false, 157662207037485776⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p37_5 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ } t_b0_p37_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_6 : SlimCountTree1011 := .split 3 t_b0_p37_4 t_b0_p37_5

private theorem ok_b0_p37_6 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ } t_b0_p37_6 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_4 ok_b0_p37_5

private def t_b0_p37_7 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p37_7 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨507741, 2000000⟩, lamU := ⟨1015482, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ } t_b0_p37_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_8 : SlimCountTree1011 := .split 1 t_b0_p37_6 t_b0_p37_7

private theorem ok_b0_p37_8 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      specTight_b0_p37.rootBoxShift t_b0_p37_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨507741, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨507741, 2000000⟩, lamU := ⟨1015482, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨225013, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_6 ok_b0_p37_7

private def t_b0_p37_9 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward))) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 .leafJointInward (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156352682968179706⟩), (true, ⟨false, 156352681027540051⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 150880998431910944⟩), (true, ⟨false, 150881000042965642⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 150880998431910944⟩), (true, ⟨false, 150881000042965642⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152635868105851629⟩), (true, ⟨false, 152635868845293430⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 150798775260285542⟩), (true, ⟨false, 150798773073311909⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 152635868105851629⟩), (true, ⟨false, 152635868845293430⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 .leafJointInward (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 154487116003474819⟩), (true, ⟨false, 154487117534768853⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156352682791596797⟩), (true, ⟨false, 156352681613023249⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 156352682968179706⟩), (true, ⟨false, 156352681027540051⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 3 (.split 1 (.split 0 .leafJointInward (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136519654010676567⟩), (true, ⟨false, 113182978115738316⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136519654010676567⟩), (true, ⟨false, 113182978115738316⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 157662205917478944⟩), (true, ⟨false, 157662207037485776⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)))) .leafJointInward) (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157368264378585241⟩), (true, ⟨false, 157368263917547528⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 158688162287014915⟩), (true, ⟨false, 158688162028036821⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p37_9 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      specTight_b0_p37.rootBoxShift t_b0_p37_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_10 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p37_10 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 5
      specTight_b0_p37.rootBoxShift t_b0_p37_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_11 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 6
      specTight_b0_p37.rootBoxShift t_b0_p37_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_12 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 7
      specTight_b0_p37.rootBoxShift t_b0_p37_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_13 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_13 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 8
      specTight_b0_p37.rootBoxShift t_b0_p37_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_14 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_14 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 9
      specTight_b0_p37.rootBoxShift t_b0_p37_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_15 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_15 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 10
      specTight_b0_p37.rootBoxShift t_b0_p37_15 = true := by
  prawitz_kernel_rfl

private def roots_b0_p37 : List SlimCountTree1011 :=
  [t_b0_p37_1, t_b0_p37_2, t_b0_p37_3, t_b0_p37_8, t_b0_p37_9, t_b0_p37_10, t_b0_p37_11, t_b0_p37_12, t_b0_p37_13, t_b0_p37_14, t_b0_p37_15]

private theorem roots_b0_p37_ok :
    checkSlimCountForest1011Fast specTight_b0_p37 roots_b0_p37 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p37_eq rc0_b0_p37_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p37_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p37_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p37_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p37_8
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p37_9
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p37_10
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p37_11
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p37_12
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p37_13
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p37_14
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p37_15
    (by decide))))))))))))

theorem b0_p37_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p37 P H) :
    Real.sqrt (spec_b0_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p37.n H - gaussianCDF (H / Real.sqrt (spec_b0_p37.n : ℝ))) ≤
      spec_b0_p37.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p37) (checkScalarTightSpec_sound tight_b0_p37_ok hyp) roots_b0_p37_ok

theorem b0_p37_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p37 P H) :
    Real.sqrt (spec_b0_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p37.n H - gaussianCDF (H / Real.sqrt (spec_b0_p37.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p37) (checkScalarTightSpec_sound tight_b0_p37_ok hyp) (by prawitz_kernel_rfl) roots_b0_p37_ok

end BerryEsseen.Data.Compact10To11.N10

end
