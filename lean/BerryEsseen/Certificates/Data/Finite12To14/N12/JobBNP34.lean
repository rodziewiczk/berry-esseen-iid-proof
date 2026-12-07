module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p34 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    lamMax := ⟨561577, 1000000⟩, d0 := ⟨189817, 1000000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨234811, 500000⟩, outer1 := ⟨564433, 1000000⟩,
    hMinus := ⟨452653, 250000⟩, hPlus := ⟨452653, 250000⟩,
    dCap := ⟨176573, 125000⟩,
    bCharge := ⟨20523, 200000⟩, gCharge := ⟨6901211, 1000000⟩, hCharge := ⟨2332661, 1000000⟩,
    gapA := ⟨387699, 1000000⟩, gapB := ⟨181369, 200000⟩,
    quads := [
    { a := ⟨false, 520117, 500000⟩, fPlus := ⟨false, 554199, 1000000⟩, fMinus := ⟨false, 209591, 200000⟩, qBudget := ⟨6207, 15625⟩ },
    { a := ⟨false, 1093343, 1000000⟩, fPlus := ⟨false, 554199, 1000000⟩, fMinus := ⟨false, 209591, 200000⟩, qBudget := ⟨457031, 1000000⟩ },
    { a := ⟨false, 65041, 62500⟩, fPlus := ⟨false, 13853, 25000⟩, fMinus := ⟨false, 524193, 500000⟩, qBudget := ⟨49689, 125000⟩ },
    { a := ⟨false, 1093797, 1000000⟩, fPlus := ⟨false, 13853, 25000⟩, fMinus := ⟨false, 524193, 500000⟩, qBudget := ⟨457307, 1000000⟩ },
    { a := ⟨false, 978201, 1000000⟩, fPlus := ⟨false, 552321, 1000000⟩, fMinus := ⟨false, 1058181, 1000000⟩, qBudget := ⟨201759, 500000⟩ },
    { a := ⟨false, 1028773, 1000000⟩, fPlus := ⟨false, 552321, 1000000⟩, fMinus := ⟨false, 1058181, 1000000⟩, qBudget := ⟨231793, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 19381, 125000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p34 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_bn_p34_eq :
    sqN_bn_p34 = sqrtCheckedF (DInterval.ofNat spec_bn_p34.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p34 : ProbSlabCache :=
  { n := 12, pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    massTbl := [(⟨false, 6557827967253220⟩, ⟨false, 7876385542543687⟩), (⟨false, 42373657634559264⟩, ⟨false, 48690383353906440⟩), (⟨false, 125491216840810128⟩, ⟨false, 137956086169401588⟩), (⟨false, 225240645611710300⟩, ⟨false, 236894289381800820⟩), (⟨false, 272887705260341325⟩, ⟨false, 274582017237996270⟩), (⟨false, 226322147541620592⟩, ⟨false, 235103253762756456⟩), (⟨false, 136021896754811760⟩, ⟨false, 147693069671475636⟩), (⟨false, 60061616748878184⟩, ⟨false, 68166032156065800⟩), (⟨false, 19338020544146040⟩, ⟨false, 22940491590983835⟩), (⟨false, 4427560259265660⟩, ⟨false, 5490032175620080⟩), (⟨false, 684259312795542⟩, ⟨false, 886851351446346⟩), (⟨false, 64090403953296⟩, ⟨false, 86824607833908⟩), (⟨false, 2751355725268⟩, ⟨false, 3895975992547⟩)],
    cumHiTbl := [⟨false, 7876385542543687⟩, ⟨false, 56566768896450127⟩, ⟨false, 194522855065851715⟩, ⟨false, 431417144447652535⟩, ⟨false, 705999161685648805⟩, ⟨false, 932321309227270189⟩, ⟨false, 1068343205982083797⟩, ⟨false, 1128404822730962773⟩, ⟨false, 1147742843275109308⟩, ⟨false, 1152170403534375188⟩, ⟨false, 1152854662847170862⟩, ⟨false, 1152918753251124182⟩, ⟨false, 1152921504606849451⟩],
    cdfMidTbl := [⟨⟨false, 7189444570877998⟩, ⟨false, 7189444570878000⟩⟩, ⟨⟨false, 52631124759328234⟩, ⟨false, 52631124759328260⟩⟩, ⟨⟨false, 184273244083884448⟩, ⟨false, 184273244083884540⟩⟩, ⟨⟨false, 415400629157532808⟩, ⟨false, 415400629157533120⟩⟩, ⟨⟨false, 689313045437562643⟩, ⟨false, 689313045437563450⟩⟩, ⟨⟨false, 920152211523938611⟩, ⟨false, 920152211523940210⟩⟩, ⟨⟨false, 1062003760149536191⟩, ⟨false, 1062003760149538714⟩⟩, ⟨⟨false, 1126045789736228623⟩, ⟨false, 1126045789736231938⟩⟩, ⟨⟨false, 1147128328102076758⟩, ⟨false, 1147128328102080568⟩⟩, ⟨⟨false, 1152063680594845258⟩, ⟨false, 1152063680594849288⟩⟩, ⟨⟨false, 1152843541637595652⟩, ⟨false, 1152843541637599814⟩⟩, ⟨⟨false, 1152918226456401724⟩, ⟨false, 1152918226456405910⟩⟩, ⟨⟨false, 1152921504606845502⟩, ⟨false, 1152921504606849689⟩⟩] }

private theorem rc0_bn_p34_eq :
    rc0_bn_p34 = buildProbSlabCache spec_bn_p34.n
      spec_bn_p34.rootBoxShift.pL spec_bn_p34.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p34_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_1 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 0
      spec_bn_p34.rootBoxShift t_bn_p34_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_2 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 1
      spec_bn_p34.rootBoxShift t_bn_p34_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_3 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 2
      spec_bn_p34.rootBoxShift t_bn_p34_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_4 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))) .leafJointInward)) .leafJointInward)

private theorem ok_bn_p34_4 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 3
      spec_bn_p34.rootBoxShift t_bn_p34_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_5 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 0 .leafJointInward .leafJointInward))))

private theorem ok_bn_p34_5 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_6 : SlimCountTreeJ :=
  (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 33992054], [0, 0, 0, 32052280], [0, 0, 0, 30112506], [0, 0, 0, 28172731], [0, 0, 0, 26232957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward))))))

private theorem ok_bn_p34_6 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_6 = true := by
  prawitz_kernel_rfl

private def pc_bn_p34_7 : ProbSlabCache :=
  { n := 12, pL := ⟨68, 200⟩, pU := ⟨69, 200⟩,
    massTbl := [(⟨false, 7189444570877998⟩, ⟨false, 7876385542543687⟩), (⟨false, 45441680188450236⟩, ⟨false, 48690383353906440⟩), (⟨false, 131642119324556214⟩, ⟨false, 137956086169401588⟩), (⟨false, 231127385073648360⟩, ⟨false, 236894289381800820⟩), (⟨false, 273912416280029835⟩, ⟨false, 274582017237996270⟩), (⟨false, 226322147541620592⟩, ⟨false, 230839166086376760⟩), (⟨false, 136021896754811760⟩, ⟨false, 141851548625598504⟩), (⟨false, 60061616748878184⟩, ⟨false, 64042029586693224⟩), (⟨false, 19338020544146040⟩, ⟨false, 21082538365848630⟩), (⟨false, 4427560259265660⟩, ⟨false, 4935352492768720⟩), (⟨false, 684259312795542⟩, ⟨false, 779861042750526⟩), (⟨false, 64090403953296⟩, ⟨false, 74684818806096⟩), (⟨false, 2751355725268⟩, ⟨false, 3278150443779⟩)],
    cumHiTbl := [⟨false, 7876385542543687⟩, ⟨false, 56566768896450127⟩, ⟨false, 194522855065851715⟩, ⟨false, 431417144447652535⟩, ⟨false, 705999161685648805⟩, ⟨false, 932321309227270189⟩, ⟨false, 1068343205982083797⟩, ⟨false, 1128404822730962773⟩, ⟨false, 1147742843275109308⟩, ⟨false, 1152170403534375188⟩, ⟨false, 1152854662847170862⟩, ⟨false, 1152918753251124182⟩, ⟨false, 1152921504606849451⟩],
    cdfMidTbl := [⟨⟨false, 7525733338616782⟩, ⟨false, 7525733338616784⟩⟩, ⟨⟨false, 54568720443886702⟩, ⟨false, 54568720443886728⟩⟩, ⟨⟨false, 189347772853852006⟩, ⟨false, 189347772853852164⟩⟩, ⟨⟨false, 423374771335033846⟩, ⟨false, 423374771335034224⟩⟩, ⟨⟨false, 697666871265924646⟩, ⟨false, 697666871265925519⟩⟩, ⟨⟨false, 926278385733039502⟩, ⟨false, 926278385733041167⟩⟩, ⟨⟨false, 1065212759861025862⟩, ⟨false, 1065212759861028451⟩⟩, ⟨⟨false, 1127246467374988222⟩, ⟨false, 1127246467374991603⟩⟩, ⟨⟨false, 1147442802758573737⟩, ⟨false, 1147442802758577613⟩⟩, ⟨⟨false, 1152118591432086397⟩, ⟨false, 1152118591432090713⟩⟩, ⟨⟨false, 1152849294528973699⟩, ⟨false, 1152849294528978147⟩⟩, ⟨⟨false, 1152918500422007611⟩, ⟨false, 1152918500422012083⟩⟩, ⟨⟨false, 1152921504606844634⟩, ⟨false, 1152921504606849107⟩⟩] }

private theorem pc_bn_p34_7_eq :
    pc_bn_p34_7 = buildProbSlabCache spec_bn_p34.n ⟨68, 200⟩ ⟨69, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p34_8 : ProbSlabCache :=
  { n := 12, pL := ⟨69, 200⟩, pU := ⟨70, 200⟩,
    massTbl := [(⟨false, 6557827967253220⟩, ⟨false, 7189444570878000⟩), (⟨false, 42373657634559264⟩, ⟨false, 45441680188450260⟩), (⟨false, 125491216840810128⟩, ⟨false, 131642119324556280⟩), (⟨false, 225240645611710300⟩, ⟨false, 231127385073648580⟩), (⟨false, 272887705260341325⟩, ⟨false, 273912416280030330⟩), (⟨false, 230839166086375968⟩, ⟨false, 235103253762756456⟩), (⟨false, 141851548625597580⟩, ⟨false, 147693069671475636⟩), (⟨false, 64042029586692432⟩, ⟨false, 68166032156065800⟩), (⟨false, 21082538365848135⟩, ⟨false, 22940491590983835⟩), (⟨false, 4935352492768500⟩, ⟨false, 5490032175620080⟩), (⟨false, 779861042750394⟩, ⟨false, 886851351446346⟩), (⟨false, 74684818806072⟩, ⟨false, 86824607833908⟩), (⟨false, 3278150443778⟩, ⟨false, 3895975992547⟩)],
    cumHiTbl := [⟨false, 7189444570878000⟩, ⟨false, 52631124759328260⟩, ⟨false, 184273244083884540⟩, ⟨false, 415400629157533120⟩, ⟨false, 689313045437563450⟩, ⟨false, 920152211523940210⟩, ⟨false, 1062003760149538714⟩, ⟨false, 1126045789736231938⟩, ⟨false, 1147128328102080568⟩, ⟨false, 1152063680594849288⟩, ⟨false, 1152843541637599814⟩, ⟨false, 1152918226456405910⟩, ⟨false, 1152921504606849689⟩],
    cdfMidTbl := [⟨⟨false, 6866982362984870⟩, ⟨false, 6866982362984871⟩⟩, ⟨⟨false, 50752524820681274⟩, ⟨false, 50752524820681299⟩⟩, ⟨⟨false, 179298491138339900⟩, ⟨false, 179298491138339991⟩⟩, ⟨⟨false, 407496311293570320⟩, ⟨false, 407496311293570631⟩⟩, ⟨⟨false, 680940250962337605⟩, ⟨false, 680940250962338411⟩⟩, ⟨⟨false, 913943822542160781⟩, ⟨false, 913943822542162379⟩⟩, ⟨⟨false, 1058715518038436013⟩, ⟨false, 1058715518038438535⟩⟩, ⟨⟨false, 1124801776409477757⟩, ⟨false, 1124801776409481071⟩⟩, ⟨⟨false, 1146798878692942032⟩, ⟨false, 1146798878692946336⟩⟩, ⟨⟨false, 1152005515078470412⟩, ⟨false, 1152005515078474936⟩⟩, ⟨⟨false, 1152837379972250200⟩, ⟨false, 1152837379972254790⟩⟩, ⟨⟨false, 1152917929759944640⟩, ⟨false, 1152917929759949266⟩⟩, ⟨⟨false, 1152921504606844234⟩, ⟨false, 1152921504606848861⟩⟩] }

private theorem pc_bn_p34_8_eq :
    pc_bn_p34_8 = buildProbSlabCache spec_bn_p34.n ⟨69, 200⟩ ⟨70, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p34_9 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_9 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_7 spec_bn_p34 4
      { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_10 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 142494678584230147⟩), (false, ⟨false, 139526039447058685⟩), (false, ⟨false, 138041719878472954⟩), (false, ⟨false, 137670639986326521⟩), (false, ⟨false, 137577870013289913⟩), (true, ⟨false, 159003917307156892⟩), (true, ⟨false, 145753590864893817⟩), (true, ⟨false, 139128427643762280⟩), (true, ⟨false, 138300282241120837⟩), (true, ⟨false, 137886209539800116⟩), (true, ⟨false, 137679173189139755⟩), (true, ⟨false, 137575655013809575⟩)], [], .fast⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p34_10 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_11 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17452316], [0, 0, 0, 16473435], [0, 0, 0, 15494553], [0, 0, 0, 14515672], [0, 0, 0, 13536791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13386304], [0, 0, 0, 12407423], [0, 0, 0, 11428542], [0, 0, 0, 10449661], [0, 0, 0, 9470779]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17428465], [0, 0, 0, 16458577], [0, 0, 0, 15488690], [0, 0, 0, 14518803], [0, 0, 0, 13548916]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13369822], [0, 0, 0, 12397165], [0, 0, 0, 11424507], [0, 0, 0, 10451850], [0, 0, 0, 9479192]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 13548916], [0, 0, 0, 12579029], [0, 0, 0, 11609142], [0, 0, 0, 10639255], [0, 0, 0, 9669368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_bn_p34_11 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨561577, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_12 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9387737], [0, 0, 0, 8719148], [0, 0, 0, 8050559], [0, 0, 0, 7381970], [0, 0, 0, 6713381]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17577384], [0, 0, 0, 16607496], [0, 0, 0, 15637609], [0, 0, 0, 14667722], [0, 0, 0, 13697835]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17726212], [0, 0, 0, 16756325], [0, 0, 0, 15786438], [0, 0, 0, 14816551], [0, 0, 0, 13846664]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9394586], [0, 0, 0, 8732140], [0, 0, 0, 8069694], [0, 0, 0, 7407248], [0, 0, 0, 6744802]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 6, true⟩))))

private theorem ok_bn_p34_12 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 32000000⟩, lamU := ⟨1123154, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_13 : SlimCountTreeJ := .split 1 t_bn_p34_11 t_bn_p34_12

private theorem ok_bn_p34_13 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 32000000⟩, lamU := ⟨561577, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 32000000⟩, lamU := ⟨1123154, 32000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_11 ok_bn_p34_12

private def t_bn_p34_14 : SlimCountTreeJ := .split 3 t_bn_p34_10 t_bn_p34_13

private theorem ok_bn_p34_14 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_10 ok_bn_p34_13

private def t_bn_p34_15 : SlimCountTreeJ := .split 0 t_bn_p34_9 t_bn_p34_14

private theorem ok_bn_p34_15 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p34_7_eq pc_bn_p34_8_eq ok_bn_p34_9 ok_bn_p34_14

private def t_bn_p34_16 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_16 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_7 spec_bn_p34 4
      { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_17 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21837538], [0, 0, 0, 20858657], [0, 0, 0, 19879776], [0, 0, 0, 18900895], [0, 0, 0, 17922014]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 22016159], [0, 0, 0, 21037278], [0, 0, 0, 20058397], [0, 0, 0, 19079516], [0, 0, 0, 18100634]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14858616], [0, 0, 0, 14196170], [0, 0, 0, 13533724], [0, 0, 0, 12871278], [0, 0, 0, 12208832]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 141726802060353159⟩), (false, ⟨false, 140250481205557813⟩), (false, ⟨false, 139512320778160140⟩), (false, ⟨false, 139327780671310722⟩), (false, ⟨false, 139235510617886013⟩), (true, ⟨false, 151310179372939623⟩), (true, ⟨false, 145005588565733805⟩), (true, ⟨false, 141853293162130896⟩), (true, ⟨false, 140277145460329441⟩), (true, ⟨false, 139489071609428714⟩), (true, ⟨false, 139292053146703532⟩), (true, ⟨false, 139242798531022236⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 16109381], [0, 0, 0, 15446935], [0, 0, 0, 14784489], [0, 0, 0, 14122043], [0, 0, 0, 13459597]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p34_17 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_18 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 140089731585293523⟩), (false, ⟨false, 138630463547946715⟩), (false, ⟨false, 137900829529273311⟩), (false, ⟨false, 137855227403106223⟩), (true, ⟨false, 153874758684345380⟩), (true, ⟨false, 141051862127316598⟩), (true, ⟨false, 139449000057688000⟩), (true, ⟨false, 138647569022873701⟩), (true, ⟨false, 138246853505466551⟩), (true, ⟨false, 138046495746762976⟩), (true, ⟨false, 137946316867411189⟩), (true, ⟨false, 137896227427735295⟩)], [(true, ⟨false, 137862561356585945⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 13516185], [0, 0, 0, 12179007], [0, 0, 0, 10841829], [0, 0, 0, 9504651], [0, 0, 0, 8167473]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17874951], [0, 0, 0, 16905064], [0, 0, 0, 15935177], [0, 0, 0, 14965289], [0, 0, 0, 13995402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18023600], [0, 0, 0, 17053713], [0, 0, 0, 16083826], [0, 0, 0, 15113938], [0, 0, 0, 14144051]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9597706], [0, 0, 0, 8935260], [0, 0, 0, 8272814], [0, 0, 0, 7610368], [0, 0, 0, 6947922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) .leafJointInward)))

private theorem ok_bn_p34_18 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_19 : SlimCountTreeJ := .split 3 t_bn_p34_17 t_bn_p34_18

private theorem ok_bn_p34_19 :
    checkJointSubtreeFast sqN_bn_p34 pc_bn_p34_8 spec_bn_p34 4
      { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_19 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_17 ok_bn_p34_18

private def t_bn_p34_20 : SlimCountTreeJ := .split 0 t_bn_p34_16 t_bn_p34_19

private theorem ok_bn_p34_20 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_20 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨68, 200⟩, pU := ⟨69, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨69, 200⟩, pU := ⟨70, 200⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p34_7_eq pc_bn_p34_8_eq ok_bn_p34_16 ok_bn_p34_19

private def t_bn_p34_21 : SlimCountTreeJ := .split 1 t_bn_p34_15 t_bn_p34_20

private theorem ok_bn_p34_21 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨561577, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 16000000⟩, lamU := ⟨1123154, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_15 ok_bn_p34_20

private def t_bn_p34_22 : SlimCountTreeJ := .split 3 t_bn_p34_6 t_bn_p34_21

private theorem ok_bn_p34_22 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_6 ok_bn_p34_21

private def t_bn_p34_23 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 143982576003682647⟩), (false, ⟨false, 132990695860379867⟩), (false, ⟨false, 127494755788728477⟩), (false, ⟨false, 126120770770815629⟩), (false, ⟨false, 125433778261859205⟩), (false, ⟨false, 125090282007380993⟩), (false, ⟨false, 124918533880141887⟩), (true, ⟨false, 134556430725685385⟩), (true, ⟨false, 112130358938071154⟩), (true, ⟨false, 106523840991167596⟩), (true, ⟨false, 105122211504441706⟩), (true, ⟨false, 104421396761078761⟩), (true, ⟨false, 104070989389397289⟩), (true, ⟨false, 103895785703556553⟩), (true, ⟨false, 103851984782096369⟩)], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)))) (.split 0 .leafJointInward .leafJointInward))

private theorem ok_bn_p34_23 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_24 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 3 (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 26609546], [0, 0, 0, 24669772], [0, 0, 0, 22729998], [0, 0, 0, 20790223], [0, 0, 0, 18850449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 18850449], [0, 0, 0, 16910675], [0, 0, 0, 14970901], [0, 0, 0, 13031126], [0, 0, 0, 11091352]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [1045992, 0, 0, 0], [3123524, 0, 0, 0], [5201056, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) .leafJointInward)) (.split 0 .leafJointInward .leafJointInward))))

private theorem ok_bn_p34_24 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨1123154, 16000000⟩, lamU := ⟨1684731, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_25 : SlimCountTreeJ :=
  (.split 0 .leafJointInward .leafJointInward)

private theorem ok_bn_p34_25 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨1684731, 16000000⟩, lamU := ⟨2246308, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_26 : SlimCountTreeJ := .split 1 t_bn_p34_24 t_bn_p34_25

private theorem ok_bn_p34_26 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨1123154, 16000000⟩, lamU := ⟨1684731, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨1684731, 16000000⟩, lamU := ⟨2246308, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_24 ok_bn_p34_25

private def t_bn_p34_27 : SlimCountTreeJ := .split 3 t_bn_p34_23 t_bn_p34_26

private theorem ok_bn_p34_27 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_23 ok_bn_p34_26

private def t_bn_p34_28 : SlimCountTreeJ := .split 1 t_bn_p34_22 t_bn_p34_27

private theorem ok_bn_p34_28 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_22 ok_bn_p34_27

private def t_bn_p34_29 : SlimCountTreeJ := .split 3 t_bn_p34_5 t_bn_p34_28

private theorem ok_bn_p34_29 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_5 ok_bn_p34_28

private def t_bn_p34_30 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_30 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_30 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_31 : SlimCountTreeJ := .split 1 t_bn_p34_29 t_bn_p34_30

private theorem ok_bn_p34_31 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_29 ok_bn_p34_30

private def t_bn_p34_32 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6769064], [0, 0, 0, 7261166], [0, 0, 0, 8677430], [0, 0, 0, 10093694], [0, 0, 0, 11509957]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 0 .leafJointInward (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 6972914], [0, 0, 0, 7329757], [0, 0, 0, 8746020], [0, 0, 0, 10162284], [0, 0, 0, 11578548]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 7176520], [0, 0, 0, 7398130], [0, 0, 0, 8814394], [0, 0, 0, 10230658], [0, 0, 0, 11646921]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p34_32 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_33 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5211772], [0, 0, 0, 5271698], [0, 0, 0, 6271675], [0, 0, 0, 7271652], [0, 0, 0, 8271629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3907489], [0, 0, 0, 3892232], [0, 0, 0, 4618240], [0, 0, 0, 5344248], [0, 0, 0, 6070256]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4513031], [0, 0, 0, 5052793], [0, 0, 0, 5592556], [0, 0, 0, 6132318], [0, 0, 0, 6672081]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward)))

private theorem ok_bn_p34_33 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_34 : SlimCountTreeJ := .split 1 t_bn_p34_32 t_bn_p34_33

private theorem ok_bn_p34_34 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨561577, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 8000000⟩, lamU := ⟨1123154, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_32 ok_bn_p34_33

private def t_bn_p34_35 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p34_35 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_36 : SlimCountTreeJ := .split 3 t_bn_p34_34 t_bn_p34_35

private theorem ok_bn_p34_36 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_34 ok_bn_p34_35

private def t_bn_p34_37 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_37 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_38 : SlimCountTreeJ := .split 1 t_bn_p34_36 t_bn_p34_37

private theorem ok_bn_p34_38 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_36 ok_bn_p34_37

private def t_bn_p34_39 : SlimCountTreeJ := .split 3 t_bn_p34_31 t_bn_p34_38

private theorem ok_bn_p34_39 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_31 ok_bn_p34_38

private def t_bn_p34_40 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_40 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 2000000⟩, lamU := ⟨1123154, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_41 : SlimCountTreeJ := .split 1 t_bn_p34_39 t_bn_p34_40

private theorem ok_bn_p34_41 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 4
      spec_bn_p34.rootBoxShift t_bn_p34_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 2000000⟩, lamU := ⟨1123154, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_39 ok_bn_p34_40

private def t_bn_p34_42 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 .leafJointInward .leafJointInward)) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 .leafJointInward .leafJointInward))))

private theorem ok_bn_p34_42 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8676615], [0, 0, 0, 7873524], [0, 0, 0, 7070434], [0, 0, 0, 6267344], [0, 0, 0, 5464253]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 0 .leafJointInward .leafJointInward)) (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p34_43 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_44 : SlimCountTreeJ := .split 3 t_bn_p34_42 t_bn_p34_43

private theorem ok_bn_p34_44 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_42 ok_bn_p34_43

private def t_bn_p34_45 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_45 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_46 : SlimCountTreeJ := .split 1 t_bn_p34_44 t_bn_p34_45

private theorem ok_bn_p34_46 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨561577, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 4000000⟩, lamU := ⟨1123154, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_44 ok_bn_p34_45

private def t_bn_p34_47 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_bn_p34_47 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_47 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_48 : SlimCountTreeJ := .split 3 t_bn_p34_46 t_bn_p34_47

private theorem ok_bn_p34_48 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_46 ok_bn_p34_47

private def t_bn_p34_49 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p34_49 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 2000000⟩, lamU := ⟨1123154, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ } t_bn_p34_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_50 : SlimCountTreeJ := .split 1 t_bn_p34_48 t_bn_p34_49

private theorem ok_bn_p34_50 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 5
      spec_bn_p34.rootBoxShift t_bn_p34_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨561577, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨561577, 2000000⟩, lamU := ⟨1123154, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨189817, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_48 ok_bn_p34_49

private def t_bn_p34_51 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_51 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 6
      spec_bn_p34.rootBoxShift t_bn_p34_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_52 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_52 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 7
      spec_bn_p34.rootBoxShift t_bn_p34_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_53 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_53 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 8
      spec_bn_p34.rootBoxShift t_bn_p34_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_54 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_54 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 9
      spec_bn_p34.rootBoxShift t_bn_p34_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_55 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_55 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 10
      spec_bn_p34.rootBoxShift t_bn_p34_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_56 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_56 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 11
      spec_bn_p34.rootBoxShift t_bn_p34_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_57 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_57 :
    checkJointSubtreeFast sqN_bn_p34 rc0_bn_p34 spec_bn_p34 12
      spec_bn_p34.rootBoxShift t_bn_p34_57 = true := by
  prawitz_kernel_rfl

private def roots_bn_p34 : List SlimCountTreeJ :=
  [t_bn_p34_1, t_bn_p34_2, t_bn_p34_3, t_bn_p34_4, t_bn_p34_41, t_bn_p34_50, t_bn_p34_51, t_bn_p34_52, t_bn_p34_53, t_bn_p34_54, t_bn_p34_55, t_bn_p34_56, t_bn_p34_57]

private theorem roots_bn_p34_ok :
    checkJointCountForestFast spec_bn_p34 roots_bn_p34 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p34_eq rc0_bn_p34_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p34_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p34_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p34_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p34_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p34_41
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p34_50
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p34_51
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p34_52
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p34_53
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p34_54
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p34_55
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p34_56
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p34_57
    (by decide))))))))))))))

theorem bn_p34_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p34 P H) :
    Real.sqrt (spec_bn_p34.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p34.n H - gaussianCDF (H / Real.sqrt (spec_bn_p34.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p34_ok

end BerryEsseen.Data.Finite12To14.N12

end
