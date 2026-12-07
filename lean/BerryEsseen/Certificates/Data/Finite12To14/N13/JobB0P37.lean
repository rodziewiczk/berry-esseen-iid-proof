module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p37 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨333761, 1000000⟩, d0 := ⟨28393, 250000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨3, 2⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨190347, 500000⟩, outer1 := ⟨481017, 1000000⟩,
    hMinus := ⟨410649, 250000⟩, hPlus := ⟨392789, 250000⟩,
    dCap := ⟨1013993, 1000000⟩,
    bCharge := ⟨34983, 1000000⟩, gCharge := ⟨862021, 100000⟩, hCharge := ⟨293327, 100000⟩,
    gapA := ⟨32289, 62500⟩, gapB := ⟨252677, 250000⟩,
    quads := [
    { a := ⟨false, 826853, 1000000⟩, fPlus := ⟨false, 36979, 125000⟩, fMinus := ⟨false, 165679, 250000⟩, qBudget := ⟨479623, 1000000⟩ },
    { a := ⟨false, 841987, 1000000⟩, fPlus := ⟨false, 36979, 125000⟩, fMinus := ⟨false, 165679, 250000⟩, qBudget := ⟨50019, 100000⟩ },
    { a := ⟨false, 827173, 1000000⟩, fPlus := ⟨false, 59143, 200000⟩, fMinus := ⟨false, 331489, 500000⟩, qBudget := ⟨479883, 1000000⟩ },
    { a := ⟨false, 842317, 1000000⟩, fPlus := ⟨false, 59143, 200000⟩, fMinus := ⟨false, 331489, 500000⟩, qBudget := ⟨250227, 500000⟩ },
    { a := ⟨false, 71171, 100000⟩, fPlus := ⟨false, 72829, 250000⟩, fMinus := ⟨false, 672889, 1000000⟩, qBudget := ⟨97939, 200000⟩ },
    { a := ⟨false, 362593, 500000⟩, fPlus := ⟨false, 72829, 250000⟩, fMinus := ⟨false, 672889, 1000000⟩, qBudget := ⟨25521, 50000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 83209, 500000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p37 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p37_eq :
    sqN_b0_p37 = sqrtCheckedF (DInterval.ofNat spec_b0_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p37 : ProbSlabCache :=
  { n := 13, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 2306172044579445⟩, ⟨false, 2839401992360642⟩), (⟨false, 18374983710036213⟩, ⟨false, 21678608862309035⟩), (⟨false, 67572520740133188⟩, ⟨false, 76391288371946106⟩), (⟨false, 151856525104170172⟩, ⟨false, 164503991361810100⟩), (⟨false, 232683385240260955⟩, ⟨false, 241533638110594115⟩), (⟨false, 255335560288341390⟩, ⟨false, 256702315329578547⟩), (⟨false, 199945306469177412⟩, ⟨false, 209778236183312940⟩), (⟨false, 117428195862849300⟩, ⟨false, 128573757660740964⟩), (⟨false, 51724324368159300⟩, ⟨false, 59102453118243249⟩), (⟨false, 16876543224179210⟩, ⟨false, 20124491205136890⟩), (⟨false, 3964648249489642⟩, ⟨false, 4933746230936952⟩), (⟨false, 635030239095720⟩, ⟨false, 824702449159602⟩), (⟨false, 62159044567568⟩, ⟨false, 84243798570074⟩), (⟨false, 2808161964590⟩, ⟨false, 3971791992137⟩)],
    cumHiTbl := [⟨false, 2839401992360642⟩, ⟨false, 24518010854669677⟩, ⟨false, 100909299226615783⟩, ⟨false, 265413290588425883⟩, ⟨false, 506946928699019998⟩, ⟨false, 762282488987362675⟩, ⟨false, 962227795456541803⟩, ⟨false, 1079655991319392819⟩, ⟨false, 1131380315687553406⟩, ⟨false, 1148256858911733331⟩, ⟨false, 1152221507161223259⟩, ⟨false, 1152856537400319057⟩, ⟨false, 1152918696444886638⟩, ⟨false, 1152921504606851230⟩],
    cdfMidTbl := [⟨⟨false, 2559999999999999⟩, ⟨false, 2560000000000001⟩⟩, ⟨⟨false, 22527999999999986⟩, ⟨false, 22528000000000014⟩⟩, ⟨⟨false, 94412799999999908⟩, ⟨false, 94412800000000092⟩⟩, ⟨⟨false, 252559359999999622⟩, ⟨false, 252559360000000378⟩⟩, ⟨⟨false, 489779199999998907⟩, ⟨false, 489779200000001093⟩⟩, ⟨⟨false, 745976627199997620⟩, ⟨false, 745976627200002380⟩⟩, ⟨⟨false, 950934568959995904⟩, ⟨false, 950934568960004096⟩⟩, ⟨⟨false, 1073909334015994188⟩, ⟨false, 1073909334016005812⟩⟩, ⟨⟨false, 1129247978291192901⟩, ⟨false, 1129247978291207099⟩⟩, ⟨⟨false, 1147694193049592186⟩, ⟨false, 1147694193049607814⟩⟩, ⟨⟨false, 1152121284591607900⟩, ⟨false, 1152121284591624100⟩⟩, ⟨⟨false, 1152845717753028622⟩, ⟨false, 1152845717753044978⟩⟩, ⟨⟨false, 1152918161069170689⟩, ⟨false, 1152918161069187071⟩⟩, ⟨⟨false, 1152921504606838784⟩, ⟨false, 1152921504606855168⟩⟩] }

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
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward))))

private theorem ok_b0_p37_5 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_6 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p37_6 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_7 : SlimCountTreeJ := .split 3 t_b0_p37_5 t_b0_p37_6

private theorem ok_b0_p37_7 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_7 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_5 ok_b0_p37_6

private def t_b0_p37_8 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_8 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 2000000⟩, lamU := ⟨667522, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_9 : SlimCountTreeJ := .split 1 t_b0_p37_7 t_b0_p37_8

private theorem ok_b0_p37_9 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 4
      spec_b0_p37.rootBoxShift t_b0_p37_9 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 2000000⟩, lamU := ⟨667522, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_7 ok_b0_p37_8

private def t_b0_p37_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p37_10 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_11 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_b0_p37_11 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_11 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_12 : ProbSlabCache :=
  { n := 13, pL := ⟨74, 200⟩, pU := ⟨75, 200⟩,
    massTbl := [(⟨false, 2560000000000000⟩, ⟨false, 2839401992360642⟩), (⟨false, 19968000000000000⟩, ⟨false, 21678608862309035⟩), (⟨false, 71884800000000000⟩, ⟨false, 76391288371946106⟩), (⟨false, 158146560000000000⟩, ⟨false, 164503991361810100⟩), (⟨false, 237219840000000000⟩, ⟨false, 241533638110594115⟩), (⟨false, 255335560288341390⟩, ⟨false, 256197427200000000⟩), (⟨false, 199945306469177412⟩, ⟨false, 204957941760000000⟩), (⟨false, 117428195862849300⟩, ⟨false, 122974765056000000⟩), (⟨false, 51724324368159300⟩, ⟨false, 55338644275200000⟩), (⟨false, 16876543224179210⟩, ⟨false, 18446214758400000⟩), (⟨false, 3964648249489642⟩, ⟨false, 4427091542016000⟩), (⟨false, 635030239095720⟩, ⟨false, 724433161420800⟩), (⟨false, 62159044567568⟩, ⟨false, 72443316142080⟩), (⟨false, 2808161964590⟩, ⟨false, 3343537668096⟩)],
    cumHiTbl := [⟨false, 2839401992360642⟩, ⟨false, 24518010854669677⟩, ⟨false, 100909299226615783⟩, ⟨false, 265413290588425883⟩, ⟨false, 506946928699019998⟩, ⟨false, 762282488987362675⟩, ⟨false, 962227795456541803⟩, ⟨false, 1079655991319392819⟩, ⟨false, 1131380315687553406⟩, ⟨false, 1148256858911733331⟩, ⟨false, 1152221507161223259⟩, ⟨false, 1152856537400319057⟩, ⟨false, 1152918696444886638⟩, ⟨false, 1152921504606851230⟩],
    cdfMidTbl := [⟨⟨false, 2696362210214258⟩, ⟨false, 2696362210214260⟩⟩, ⟨⟨false, 23504543888242223⟩, ⟨false, 23504543888242238⟩⟩, ⟨⟨false, 97618147155799973⟩, ⟨false, 97618147155800066⟩⟩, ⟨⟨false, 258935804201652709⟩, ⟨false, 258935804201653088⟩⟩, ⟨⟨false, 498341490454959854⟩, ⟨false, 498341490454960948⟩⟩, ⟨⟨false, 754152665965465469⟩, ⟨false, 754152665965467850⟩⟩, ⟨⟨false, 956627381243367965⟩, ⟨false, 956627381243372062⟩⟩, ⟨⟨false, 1076821534934233505⟩, ⟨false, 1076821534934241034⟩⟩, ⟨⟨false, 1130334270691023386⟩, ⟨false, 1130334270691032202⟩⟩, ⟨⟨false, 1147982339809574686⟩, ⟨false, 1147982339809584932⟩⟩, ⟨⟨false, 1152172877337326404⟩, ⟨false, 1152172877337336936⟩⟩, ⟨⟨false, 1152851316408280750⟩, ⟨false, 1152851316408291360⟩⟩, ⟨⟨false, 1152918439530174630⟩, ⟨false, 1152918439530185266⟩⟩, ⟨⟨false, 1152921504606840946⟩, ⟨false, 1152921504606851583⟩⟩] }

private theorem pc_b0_p37_12_eq :
    pc_b0_p37_12 = buildProbSlabCache spec_b0_p37.n ⟨74, 200⟩ ⟨75, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_13 : ProbSlabCache :=
  { n := 13, pL := ⟨75, 200⟩, pU := ⟨76, 200⟩,
    massTbl := [(⟨false, 2306172044579445⟩, ⟨false, 2560000000000000⟩), (⟨false, 18374983710036213⟩, ⟨false, 19968000000000000⟩), (⟨false, 67572520740133188⟩, ⟨false, 71884800000000000⟩), (⟨false, 151856525104170172⟩, ⟨false, 158146560000000000⟩), (⟨false, 232683385240260955⟩, ⟨false, 237219840000000000⟩), (⟨false, 256197427200000000⟩, ⟨false, 256702315329578547⟩), (⟨false, 204957941760000000⟩, ⟨false, 209778236183312940⟩), (⟨false, 122974765056000000⟩, ⟨false, 128573757660740964⟩), (⟨false, 55338644275200000⟩, ⟨false, 59102453118243249⟩), (⟨false, 18446214758400000⟩, ⟨false, 20124491205136890⟩), (⟨false, 4427091542016000⟩, ⟨false, 4933746230936952⟩), (⟨false, 724433161420800⟩, ⟨false, 824702449159602⟩), (⟨false, 72443316142080⟩, ⟨false, 84243798570074⟩), (⟨false, 3343537668096⟩, ⟨false, 3971791992137⟩)],
    cumHiTbl := [⟨false, 2560000000000000⟩, ⟨false, 22528000000000000⟩, ⟨false, 94412800000000000⟩, ⟨false, 252559360000000000⟩, ⟨false, 489779200000000000⟩, ⟨false, 745976627200000000⟩, ⟨false, 950934568960000000⟩, ⟨false, 1073909334016000000⟩, ⟨false, 1129247978291200000⟩, ⟨false, 1147694193049600000⟩, ⟨false, 1152121284591616000⟩, ⟨false, 1152845717753036800⟩, ⟨false, 1152918161069178880⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 2430028486986528⟩, ⟨false, 2430028486986529⟩⟩, ⟨⟨false, 21587241016924491⟩, ⟨false, 21587241016924518⟩⟩, ⟨⟨false, 91291797451156587⟩, ⟨false, 91291797451156692⟩⟩, ⟨⟨false, 246284124408666057⟩, ⟨false, 246284124408666448⟩⟩, ⟨⟨false, 481262451422560807⟩, ⟨false, 481262451422561913⟩⟩, ⟨⟨false, 737756866211221570⟩, ⟨false, 737756866211223963⟩⟩, ⟨⟨false, 945149940551717614⟩, ⟨false, 945149940551721723⟩⟩, ⟨⟨false, 1070918431416837574⟩, ⟨false, 1070918431416843399⟩⟩, ⟨⟨false, 1128120365515129414⟩, ⟨false, 1128120365515136526⟩⟩, ⟨⟨false, 1147391878341639644⟩, ⟨false, 1147391878341648186⟩⟩, ⟨⟨false, 1152066574625660550⟩, ⟨false, 1152066574625669378⟩⟩, ⟨⟨false, 1152839717165515014⟩, ⟨false, 1152839717165523998⟩⟩, ⟨⟨false, 1152917859416865762⟩, ⟨false, 1152917859416874772⟩⟩, ⟨⟨false, 1152921504606842272⟩, ⟨false, 1152921504606851283⟩⟩] }

private theorem pc_b0_p37_13_eq :
    pc_b0_p37_13 = buildProbSlabCache spec_b0_p37.n ⟨75, 200⟩ ⟨76, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_14 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩))))) (.slim (.leaf ⟨⟨[(false, ⟨false, 107410890662737771⟩), (false, ⟨false, 103574787424782850⟩), (false, ⟨false, 101656735805805390⟩), (false, ⟨false, 101177222901061025⟩), (false, ⟨false, 101117283787967979⟩), (false, ⟨false, 101087314231421456⟩), (true, ⟨false, 107410890662737771⟩), (true, ⟨false, 103574787424782850⟩), (true, ⟨false, 101656735805805390⟩), (true, ⟨false, 101177222901061025⟩), (true, ⟨false, 101117283787967979⟩), (true, ⟨false, 101087314231421456⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 20769814], [0, 0, 0, 17749746], [0, 0, 0, 14729677], [0, 0, 0, 11709609], [0, 0, 0, 8689540]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p37_14 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_12 spec_b0_p37 5
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [12], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 107410890662737771⟩), (false, ⟨false, 103574787424782850⟩), (false, ⟨false, 101656735805805390⟩), (false, ⟨false, 101536857579619298⟩), (true, ⟨false, 107410890662737771⟩), (true, ⟨false, 103574787424782850⟩), (true, ⟨false, 101656735805805390⟩), (true, ⟨false, 101536857579619298⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 20716349], [0, 0, 0, 19216319], [0, 0, 0, 17716288], [0, 0, 0, 16216258], [0, 0, 0, 14716228]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20965504], [0, 0, 0, 18776582], [0, 0, 0, 16587660], [0, 0, 0, 14398738], [0, 0, 0, 12209816]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p37_15 :
    checkJointSubtreeFast sqN_b0_p37 pc_b0_p37_13 spec_b0_p37 5
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_16 : SlimCountTreeJ := .split 0 t_b0_p37_14 t_b0_p37_15

private theorem ok_b0_p37_16 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_16 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_12_eq pc_b0_p37_13_eq ok_b0_p37_14 ok_b0_p37_15

private def t_b0_p37_17 : SlimCountTreeJ := .split 3 t_b0_p37_11 t_b0_p37_16

private theorem ok_b0_p37_17 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_11 ok_b0_p37_16

private def t_b0_p37_18 : SlimCountTreeJ :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) .leafJointInward)))

private theorem ok_b0_p37_18 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 8000000⟩, lamU := ⟨667522, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_19 : SlimCountTreeJ := .split 1 t_b0_p37_17 t_b0_p37_18

private theorem ok_b0_p37_19 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨333761, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 8000000⟩, lamU := ⟨667522, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_17 ok_b0_p37_18

private def t_b0_p37_20 : SlimCountTreeJ := .split 3 t_b0_p37_10 t_b0_p37_19

private theorem ok_b0_p37_20 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_10 ok_b0_p37_19

private def t_b0_p37_21 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_21 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 4000000⟩, lamU := ⟨667522, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_22 : SlimCountTreeJ := .split 1 t_b0_p37_20 t_b0_p37_21

private theorem ok_b0_p37_22 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨333761, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 4000000⟩, lamU := ⟨667522, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_20 ok_b0_p37_21

private def t_b0_p37_23 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 114571625511096088⟩), (false, ⟨false, 106387937974589224⟩), (false, ⟨false, 104342016090462508⟩), (false, ⟨false, 103319055148399150⟩), (false, ⟨false, 103191185030641230⟩), (true, ⟨false, 114571625511096088⟩), (true, ⟨false, 106387937974589224⟩), (true, ⟨false, 104342016090462508⟩), (true, ⟨false, 103319055148399150⟩), (true, ⟨false, 103191185030641230⟩)], [(false, ⟨false, 103165991870233358⟩), (true, ⟨false, 103165991870233358⟩)], .fast⟩, [], [8], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6149818], [0, 0, 0, 6402136], [0, 0, 0, 8435564], [0, 0, 0, 10468992], [0, 0, 0, 12502419]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) .leafJointInward)

private theorem ok_b0_p37_23 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_23 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_24 : SlimCountTreeJ := .split 3 t_b0_p37_22 t_b0_p37_23

private theorem ok_b0_p37_24 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_22 ok_b0_p37_23

private def t_b0_p37_25 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p37_25 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 2000000⟩, lamU := ⟨667522, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ } t_b0_p37_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_26 : SlimCountTreeJ := .split 1 t_b0_p37_24 t_b0_p37_25

private theorem ok_b0_p37_26 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 5
      spec_b0_p37.rootBoxShift t_b0_p37_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨333761, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨333761, 2000000⟩, lamU := ⟨667522, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 250000⟩, a0U := ⟨28393, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_24 ok_b0_p37_25

private def t_b0_p37_27 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p37_27 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 6
      spec_b0_p37.rootBoxShift t_b0_p37_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_28 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_28 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 7
      spec_b0_p37.rootBoxShift t_b0_p37_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_29 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 8
      spec_b0_p37.rootBoxShift t_b0_p37_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_30 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_30 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 9
      spec_b0_p37.rootBoxShift t_b0_p37_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_31 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_31 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 10
      spec_b0_p37.rootBoxShift t_b0_p37_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_32 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_32 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 11
      spec_b0_p37.rootBoxShift t_b0_p37_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_33 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_33 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 12
      spec_b0_p37.rootBoxShift t_b0_p37_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_34 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p37_34 :
    checkJointSubtreeFast sqN_b0_p37 rc0_b0_p37 spec_b0_p37 13
      spec_b0_p37.rootBoxShift t_b0_p37_34 = true := by
  prawitz_kernel_rfl

private def roots_b0_p37 : List SlimCountTreeJ :=
  [t_b0_p37_1, t_b0_p37_2, t_b0_p37_3, t_b0_p37_4, t_b0_p37_9, t_b0_p37_26, t_b0_p37_27, t_b0_p37_28, t_b0_p37_29, t_b0_p37_30, t_b0_p37_31, t_b0_p37_32, t_b0_p37_33, t_b0_p37_34]

private theorem roots_b0_p37_ok :
    checkJointCountForestFast spec_b0_p37 roots_b0_p37 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p37_eq rc0_b0_p37_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p37_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p37_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p37_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p37_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p37_9
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p37_26
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p37_27
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p37_28
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p37_29
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p37_30
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p37_31
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p37_32
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p37_33
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p37_34
    (by decide)))))))))))))))

theorem b0_p37_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p37 P H) :
    Real.sqrt (spec_b0_p37.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p37.n H - gaussianCDF (H / Real.sqrt (spec_b0_p37.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p37_ok

end BerryEsseen.Data.Finite12To14.N13

end
