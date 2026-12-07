module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p44 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    lamMax := ⟨105451, 250000⟩, d0 := ⟨31701, 200000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨245569, 500000⟩, outer1 := ⟨294029, 500000⟩,
    hMinus := ⟨1708017, 1000000⟩, hPlus := ⟨1708017, 1000000⟩,
    dCap := ⟨577323, 500000⟩,
    bCharge := ⟨4923, 500000⟩, gCharge := ⟨3611259, 500000⟩, hCharge := ⟨135703, 50000⟩,
    gapA := ⟨272689, 500000⟩, gapB := ⟨189031, 250000⟩,
    quads := [
    { a := ⟨false, 402883, 500000⟩, fPlus := ⟨false, 458939, 1000000⟩, fMinus := ⟨false, 287363, 500000⟩, qBudget := ⟨463651, 1000000⟩ },
    { a := ⟨false, 170291, 200000⟩, fPlus := ⟨false, 458939, 1000000⟩, fMinus := ⟨false, 287363, 500000⟩, qBudget := ⟨52389, 100000⟩ },
    { a := ⟨false, 161211, 200000⟩, fPlus := ⟨false, 458937, 1000000⟩, fMinus := ⟨false, 574887, 1000000⟩, qBudget := ⟨92783, 200000⟩ },
    { a := ⟨false, 212943, 250000⟩, fPlus := ⟨false, 458937, 1000000⟩, fMinus := ⟨false, 574887, 1000000⟩, qBudget := ⟨262083, 500000⟩ },
    { a := ⟨false, 91821, 125000⟩, fPlus := ⟨false, 458887, 1000000⟩, fMinus := ⟨false, 578569, 1000000⟩, qBudget := ⟨469921, 1000000⟩ },
    { a := ⟨false, 12146, 15625⟩, fPlus := ⟨false, 458887, 1000000⟩, fMinus := ⟨false, 578569, 1000000⟩, qBudget := ⟨106089, 200000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 2173, 125000⟩, ⟨false, 186093, 1000000⟩)),
    useAlloc := false }

private def sqN_bn_p44 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_bn_p44_eq :
    sqN_bn_p44 = sqrtCheckedF (DInterval.ofNat spec_bn_p44.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p44 : ProbSlabCache :=
  { n := 13, pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    massTbl := [(⟨false, 485863979835082⟩, ⟨false, 614107060989765⟩), (⟨false, 5167825967336786⟩, ⟨false, 6272664980109736⟩), (⟨false, 25369327476016914⟩, ⟨false, 29571134906231646⟩), (⟨false, 76107982428050716⟩, ⟨false, 85193031515571980⟩), (⟨false, 155675418602831270⟩, ⟨false, 167343454762730675⟩), (⟨false, 229267434669624351⟩, ⟨false, 236671457450147577⟩), (⟨false, 247941526852534944⟩, ⟨false, 250109928730500696⟩), (⟨false, 194811199669847904⟩, ⟨false, 204635396234046492⟩), (⟨false, 114799456948303413⟩, ⟨false, 125571720416347062⟩), (⟨false, 50110874064735770⟩, ⟨false, 57078054734703145⟩), (⟨false, 15749131848916752⟩, ⟨false, 18680090640448380⟩), (⟨false, 3374813967624996⟩, ⟨false, 4168284688364472⟩), (⟨false, 441939924331841⟩, ⟨false, 568402457504258⟩), (⟨false, 26710654767309⟩, ⟨false, 35773581241526⟩)],
    cumHiTbl := [⟨false, 614107060989765⟩, ⟨false, 6886772041099501⟩, ⟨false, 36457906947331147⟩, ⟨false, 121650938462903127⟩, ⟨false, 288994393225633802⟩, ⟨false, 525665850675781379⟩, ⟨false, 773607377528318039⟩, ⟨false, 968418577198167659⟩, ⟨false, 1083218034146472359⟩, ⟨false, 1133328908211208844⟩, ⟨false, 1149078040060125882⟩, ⟨false, 1152452854027751034⟩, ⟨false, 1152894793952082901⟩, ⟨false, 1152921504606850211⟩],
    cdfMidTbl := [⟨⟨false, 546523096664190⟩, ⟨false, 546523096664191⟩⟩, ⟨⟨false, 6243164743875601⟩, ⟨false, 6243164743875628⟩⟩, ⟨⟨false, 33648629965595407⟩, ⟨false, 33648629965595512⟩⟩, ⟨⟨false, 114219051743564387⟩, ⟨false, 114219051743564778⟩⟩, ⟨⟨false, 275722825127330772⟩, ⟨false, 275722825127331878⟩⟩, ⟨⟨false, 508812054821739288⟩, ⟨false, 508812054821741681⟩⟩, ⟨⟨false, 758000540621167320⟩, ⟨false, 758000540621171429⟩⟩, ⟨⟨false, 957800317523411124⟩, ⟨false, 957800317523416949⟩⟩, ⟨⟨false, 1077950183363273268⟩, ⟨false, 1077950183363280380⟩⟩, ⟨⟨false, 1131470393872521608⟩, ⟨false, 1131470393872529435⟩⟩, ⟨⟨false, 1148635434360172378⟩, ⟨false, 1148635434360180491⟩⟩, ⟨⟨false, 1152388969012263082⟩, ⟨false, 1152388969012271273⟩⟩, ⟨⟨false, 1152890567486791714⟩, ⟨false, 1152890567486799918⟩⟩, ⟨⟨false, 1152921504606842336⟩, ⟨false, 1152921504606850542⟩⟩] }

private theorem rc0_bn_p44_eq :
    rc0_bn_p44 = buildProbSlabCache spec_bn_p44.n
      spec_bn_p44.rootBoxShift.pL spec_bn_p44.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_1 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 0
      spec_bn_p44.rootBoxShift t_bn_p44_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_2 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 1
      spec_bn_p44.rootBoxShift t_bn_p44_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_3 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 2
      spec_bn_p44.rootBoxShift t_bn_p44_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_4 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 3
      spec_bn_p44.rootBoxShift t_bn_p44_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_5 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 4
      spec_bn_p44.rootBoxShift t_bn_p44_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_6 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.split 1 .leafRhoVarEmpty (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leafRhoFloor ⟨85827890, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 0 (.leafRhoFloor ⟨85827890, 1000000000⟩ ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.leafRhoFloor ⟨90989020, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p44_6 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_7 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 29682406712194870⟩), (false, ⟨false, 29302667626352309⟩), (false, ⟨false, 29112798083431029⟩), (false, ⟨false, 29017863311970389⟩), (false, ⟨false, 28994129619105229⟩), (false, ⟨false, 28988196195888939⟩), (true, ⟨false, 12151650746961925⟩), (true, ⟨false, 9113738060221443⟩), (true, ⟨false, 8923868517300162⟩), (true, ⟨false, 8828933745839522⟩), (true, ⟨false, 8781466360109202⟩), (true, ⟨false, 8757732667244042⟩), (true, ⟨false, 8745865820811462⟩), (true, ⟨false, 8739932397595172⟩)], [(false, ⟨false, 28630151188680939⟩), (false, ⟨false, 28585395562779939⟩), (false, ⟨false, 28563017749829439⟩), (false, ⟨false, 28551828843354189⟩), (false, ⟨false, 28546234390116564⟩), (false, ⟨false, 28543437163497751⟩), (false, ⟨false, 28540748520627080⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 16440199132349836⟩), (false, ⟨false, 13700165943624863⟩), (false, ⟨false, 12330149349262377⟩), (false, ⟨false, 12287336330688549⟩), (false, ⟨false, 12276633076045092⟩), (false, ⟨false, 12271281448723363⟩), (true, ⟨false, 35186207813223705⟩), (true, ⟨false, 33816191218861218⟩), (true, ⟨false, 33131182921679975⟩), (true, ⟨false, 32959930847384664⟩)], [(true, ⟨false, 32848884580458798⟩), (true, ⟨false, 32793361446995865⟩), (true, ⟨false, 32765599880264398⟩), (true, ⟨false, 32758659488581531⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_8 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_8 = true := by
  prawitz_kernel_rfl

private def pc_bn_p44_9 : ProbSlabCache :=
  { n := 13, pL := ⟨88, 200⟩, pU := ⟨89, 200⟩,
    massTbl := [(⟨false, 546523096664190⟩, ⟨false, 614107060989765⟩), (⟨false, 5696641647211411⟩, ⟨false, 6272664980109736⟩), (⟨false, 27405465221719806⟩, ⟨false, 29571134906231646⟩), (⟨false, 80570421777968980⟩, ⟨false, 85193031515571980⟩), (⟨false, 161503773383766385⟩, ⟨false, 167343454762730675⟩), (⟨false, 233089229694408516⟩, ⟨false, 236671457450147577⟩), (⟨false, 247941526852534944⟩, ⟨false, 249188485799429748⟩), (⟨false, 194811199669847904⟩, ⟨false, 199799776902245520⟩), (⟨false, 114799456948303413⟩, ⟨false, 120149865839863431⟩), (⟨false, 50110874064735770⟩, ⟨false, 53520210509249055⟩), (⟨false, 15749131848916752⟩, ⟨false, 17165040487651056⟩), (⟨false, 3374813967624996⟩, ⟨false, 3753534652090782⟩), (⟨false, 441939924331841⟩, ⟨false, 501598474528645⟩), (⟨false, 26710654767309⟩, ⟨false, 30937120050624⟩)],
    cumHiTbl := [⟨false, 614107060989765⟩, ⟨false, 6886772041099501⟩, ⟨false, 36457906947331147⟩, ⟨false, 121650938462903127⟩, ⟨false, 288994393225633802⟩, ⟨false, 525665850675781379⟩, ⟨false, 773607377528318039⟩, ⟨false, 968418577198167659⟩, ⟨false, 1083218034146472359⟩, ⟨false, 1133328908211208844⟩, ⟨false, 1149078040060125882⟩, ⟨false, 1152452854027751034⟩, ⟨false, 1152894793952082901⟩, ⟨false, 1152921504606850211⟩],
    cdfMidTbl := [⟨⟨false, 579406112071095⟩, ⟨false, 579406112071097⟩⟩, ⟨⟨false, 6557941824517691⟩, ⟨false, 6557941824517719⟩⟩, ⟨⟨false, 35029712795900105⟩, ⟨false, 35029712795900289⟩⟩, ⟨⟨false, 117891503649833625⟩, ⟨false, 117891503649834095⟩⟩, ⟨⟨false, 282314563976585280⟩, ⟨false, 282314563976586465⟩⟩, ⟨⟨false, 517225716533101287⟩, ⟨false, 517225716533103759⟩⟩, ⟨⟨false, 765831241211744991⟩, ⟨false, 765831241211749179⟩⟩, ⟨⟨false, 963154908781790007⟩, ⟨false, 963154908781795911⟩⟩, ⟨⟨false, 1080620006853196092⟩, ⟨false, 1080620006853203283⟩⟩, ⟨⟨false, 1132417023192605147⟩, ⟨false, 1132417023192613053⟩⟩, ⟨⟨false, 1148861995196327695⟩, ⟨false, 1148861995196335887⟩⟩, ⟨⟨false, 1152421832185311217⟩, ⟨false, 1152421832185319565⟩⟩, ⟨⟨false, 1152892752325109481⟩, ⟨false, 1152892752325117855⟩⟩, ⟨⟨false, 1152921504606842594⟩, ⟨false, 1152921504606850969⟩⟩] }

private theorem pc_bn_p44_9_eq :
    pc_bn_p44_9 = buildProbSlabCache spec_bn_p44.n ⟨88, 200⟩ ⟨89, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p44_10 : ProbSlabCache :=
  { n := 13, pL := ⟨89, 200⟩, pU := ⟨90, 200⟩,
    massTbl := [(⟨false, 485863979835082⟩, ⟨false, 546523096664191⟩), (⟨false, 5167825967336786⟩, ⟨false, 5696641647211437⟩), (⟨false, 25369327476016914⟩, ⟨false, 27405465221719884⟩), (⟨false, 76107982428050716⟩, ⟨false, 80570421777969266⟩), (⟨false, 155675418602831270⟩, ⟨false, 161503773383767100⟩), (⟨false, 229267434669624351⟩, ⟨false, 233089229694409803⟩), (⟨false, 249188485799428032⟩, ⟨false, 250109928730500696⟩), (⟨false, 199799776902243804⟩, ⟨false, 204635396234046492⟩), (⟨false, 120149865839862144⟩, ⟨false, 125571720416347062⟩), (⟨false, 53520210509248340⟩, ⟨false, 57078054734703145⟩), (⟨false, 17165040487650770⟩, ⟨false, 18680090640448380⟩), (⟨false, 3753534652090704⟩, ⟨false, 4168284688364472⟩), (⟨false, 501598474528632⟩, ⟨false, 568402457504258⟩), (⟨false, 30937120050622⟩, ⟨false, 35773581241526⟩)],
    cumHiTbl := [⟨false, 546523096664191⟩, ⟨false, 6243164743875628⟩, ⟨false, 33648629965595512⟩, ⟨false, 114219051743564778⟩, ⟨false, 275722825127331878⟩, ⟨false, 508812054821741681⟩, ⟨false, 758000540621171429⟩, ⟨false, 957800317523416949⟩, ⟨false, 1077950183363280380⟩, ⟨false, 1131470393872529435⟩, ⟨false, 1148635434360180491⟩, ⟨false, 1152388969012271273⟩, ⟨false, 1152890567486799918⟩, ⟨false, 1152921504606850542⟩],
    cdfMidTbl := [⟨⟨false, 515370327615003⟩, ⟨false, 515370327615004⟩⟩, ⟨⟨false, 5941916718384728⟩, ⟨false, 5941916718384755⟩⟩, ⟨⟨false, 32313458907012260⟩, ⟨false, 32313458907012443⟩⟩, ⟨⟨false, 110632563838245426⟩, ⟨false, 110632563838246181⟩⟩, ⟨⟨false, 269219891696737816⟩, ⟨false, 269219891696740001⟩⟩, ⟨⟨false, 500427299099481445⟩, ⟨false, 500427299099484917⟩⟩, ⟨⟨false, 750117349929592765⟩, ⟨false, 750117349929597953⟩⟩, ⟨⟨false, 952354992909638581⟩, ⟨false, 952354992909645485⟩⟩, ⟨⟨false, 1075207497751588750⟩, ⟨false, 1075207497751596941⟩⟩, ⟨⟨false, 1130488036632205085⟩, ⟨false, 1130488036632213991⟩⟩, ⟨⟨false, 1148397930676784765⟩, ⟨false, 1148397930676793957⟩⟩, ⟨⟨false, 1152354168069602189⟩, ⟨false, 1152354168069611537⟩⟩, ⟨⟨false, 1152888230281754775⟩, ⟨false, 1152888230281764136⟩⟩, ⟨⟨false, 1152921504606841900⟩, ⟨false, 1152921504606851263⟩⟩] }

private theorem pc_bn_p44_10_eq :
    pc_bn_p44_10 = buildProbSlabCache spec_bn_p44.n ⟨89, 200⟩ ⟨90, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_11 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 36455927603929447⟩), (false, ⟨false, 36001475021198563⟩), (false, ⟨false, 35944668448357202⟩), (false, ⟨false, 35916265161936522⟩), (false, ⟨false, 35902063518726182⟩), (false, ⟨false, 35894962697121012⟩), (true, ⟨false, 14542482647388265⟩), (true, ⟨false, 10906861985541198⟩), (true, ⟨false, 10679635694175756⟩), (true, ⟨false, 10566022548493035⟩), (true, ⟨false, 10551820905282694⟩)], [(false, ⟨false, 35458040267727892⟩), (false, ⟨false, 35348809660379612⟩), (false, ⟨false, 35294194356705472⟩), (false, ⟨false, 35266886704868402⟩), (false, ⟨false, 35253232878949867⟩), (false, ⟨false, 35246405965990599⟩), (false, ⟨false, 35242992509510965⟩), (false, ⟨false, 35216958236946570⟩), (false, ⟨false, 35213703952876020⟩)], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 50503735843960938⟩), (false, ⟨false, 45774422194759101⟩), (false, ⟨false, 43409765370158183⟩), (false, ⟨false, 42227436957857724⟩), (true, ⟨false, 18917254596807346⟩), (true, ⟨false, 16552597772206427⟩), (true, ⟨false, 15961433566056197⟩), (true, ⟨false, 15813642514518639⟩), (true, ⟨false, 15804405573797541⟩)], [(false, ⟨false, 41913380973340414⟩), (false, ⟨false, 41834866977211086⟩), (false, ⟨false, 41795609979146422⟩), (false, ⟨false, 41775981480114090⟩), (false, ⟨false, 41766167230597924⟩), (false, ⟨false, 41761260105839841⟩), (false, ⟨false, 41742086857639557⟩), (false, ⟨false, 41737293545589486⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p44_11 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 5
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_12 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 29032343738974381⟩), (false, ⟨false, 26268719352694241⟩), (false, ⟨false, 25923266304409223⟩), (false, ⟨false, 25750539780266714⟩), (true, ⟨false, 11054497545120560⟩), (true, ⟨false, 8290873158840420⟩), (true, ⟨false, 6909060965700350⟩), (true, ⟨false, 6218154869130315⟩), (true, ⟨false, 5872701820845297⟩), (true, ⟨false, 5786338558774042⟩), (true, ⟨false, 5764747743256228⟩), (true, ⟨false, 5759350039376774⟩)], [(false, ⟨false, 25507643105691311⟩), (false, ⟨false, 25386194768403609⟩), (false, ⟨false, 25325470599759758⟩), (false, ⟨false, 25295108515437833⟩), (false, ⟨false, 25279927473276870⟩), (false, ⟨false, 25272336952196389⟩), (false, ⟨false, 25268541691656148⟩), (false, ⟨false, 25266644061386028⟩), (false, ⟨false, 25238172194715980⟩), (false, ⟨false, 25234613211382224⟩), (false, ⟨false, 25232833719715346⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 36386152466156412⟩), (false, ⟨false, 34625575219467517⟩), (false, ⟨false, 34405503063631405⟩), (true, ⟨false, 14084617973511160⟩), (true, ⟨false, 10563463480133370⟩), (true, ⟨false, 9683174856788922⟩), (true, ⟨false, 9243030545116698⟩), (true, ⟨false, 9132994467198642⟩), (true, ⟨false, 9077976428239614⟩), (true, ⟨false, 9050467408760100⟩)], [(false, ⟨false, 34027254045788087⟩), (false, ⟨false, 33838129536866428⟩), (false, ⟨false, 33743567282405599⟩), (false, ⟨false, 33696286155175184⟩), (false, ⟨false, 33684465873367580⟩), (false, ⟨false, 33678555732463778⟩), (false, ⟨false, 33675600662011877⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20794253587197872⟩), (false, ⟨false, 17328544655998226⟩), (false, ⟨false, 16895331039598270⟩), (false, ⟨false, 16868255188573272⟩), (false, ⟨false, 16854717263060773⟩), (false, ⟨false, 16847948300304524⟩), (true, ⟨false, 43539352577268281⟩), (true, ⟨false, 42672925344468369⟩), (true, ⟨false, 42456318536268391⟩), (true, ⟨false, 42402166834218396⟩), (true, ⟨false, 42375090983193399⟩), (true, ⟨false, 42361553057680900⟩), (true, ⟨false, 42354784094924651⟩)], [(true, ⟨false, 42201583430042977⟩), (true, ⟨false, 42124983097602140⟩), (true, ⟨false, 42086682931381721⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p44_12 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 5
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_12 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_13 : SlimCountTreeJ := .split 0 t_bn_p44_11 t_bn_p44_12

private theorem ok_bn_p44_13 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_13 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_9_eq pc_bn_p44_10_eq ok_bn_p44_11 ok_bn_p44_12

private def t_bn_p44_14 : SlimCountTreeJ := .split 3 t_bn_p44_8 t_bn_p44_13

private theorem ok_bn_p44_14 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_8 ok_bn_p44_13

private def t_bn_p44_15 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 50771425479580566⟩), (false, ⟨false, 46627458824913114⟩), (false, ⟨false, 45591467161246251⟩), (false, ⟨false, 45073471329412819⟩), (false, ⟨false, 44814473413496103⟩), (false, ⟨false, 44684974455537745⟩), (false, ⟨false, 44620224976558566⟩), (false, ⟨false, 44587850237068977⟩), (false, ⟨false, 44571662867324182⟩), (true, ⟨false, 16575866618669805⟩), (true, ⟨false, 14503883291336079⟩), (true, ⟨false, 14244885375419363⟩), (true, ⟨false, 14115386417461005⟩), (true, ⟨false, 14050636938481826⟩)], [(false, ⟨false, 43988411701207046⟩), (false, ⟨false, 43842598909677762⟩), (false, ⟨false, 43806145711795441⟩), (false, ⟨false, 43787919112854280⟩), (false, ⟨false, 43778805813383700⟩), (false, ⟨false, 43774249163648410⟩)], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 9620576917822060⟩), (false, ⟨false, 8017147431518383⟩), (false, ⟨false, 7616290059942464⟩), (false, ⟨false, 7415861374154504⟩), (false, ⟨false, 7365754202707514⟩), (false, ⟨false, 7340700616984019⟩), (false, ⟨false, 7334437220553145⟩), (false, ⟨false, 7331305522337708⟩), (true, ⟨false, 37306719147304772⟩), (true, ⟨false, 36905861775728852⟩), (true, ⟨false, 36805647432834872⟩), (true, ⟨false, 36755540261387882⟩), (true, ⟨false, 36730486675664387⟩), (true, ⟨false, 36724223279233513⟩), (true, ⟨false, 36721091581018076⟩)], [(true, ⟨false, 36650506039209205⟩), (true, ⟨false, 36615213268304770⟩), (true, ⟨false, 36597566882852552⟩), (true, ⟨false, 36588743690126443⟩), (true, ⟨false, 36584332093763389⟩), (true, ⟨false, 36582126295581862⟩), (true, ⟨false, 36564751326702762⟩), (true, ⟨false, 36560407584482987⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 11687028627558561⟩), (false, ⟨false, 10713109575262014⟩), (false, ⟨false, 10591369693724945⟩), (false, ⟨false, 10530499752956411⟩), (false, ⟨false, 10500064782572144⟩), (false, ⟨false, 10496260411274110⟩), (true, ⟨false, 45690070165476733⟩), (true, ⟨false, 45203110639328459⟩), (true, ⟨false, 45081370757791390⟩), (true, ⟨false, 45020500817022856⟩), (true, ⟨false, 44990065846638589⟩), (true, ⟨false, 44982457104042522⟩), (true, ⟨false, 44978652732744488⟩)], [(true, ⟨false, 44877688285092773⟩), (true, ⟨false, 44852447173179844⟩), (true, ⟨false, 44846136895201612⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 10521964886987106⟩), (false, ⟨false, 9645134479738180⟩), (false, ⟨false, 9206719276113717⟩), (false, ⟨false, 9097115475207601⟩), (false, ⟨false, 9042313574754543⟩), (false, ⟨false, 9028613099641278⟩), (true, ⟨false, 39159185720530698⟩), (true, ⟨false, 38282355313281772⟩), (true, ⟨false, 38063147711469540⟩), (true, ⟨false, 38008345811016482⟩), (true, ⟨false, 37980944860789953⟩), (true, ⟨false, 37967244385676688⟩)], [(true, ⟨false, 37880653101562383⟩), (true, ⟨false, 37859005280533807⟩), (true, ⟨false, 37848181370019519⟩), (true, ⟨false, 37845475392390947⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_15 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_16 : SlimCountTreeJ := .split 1 t_bn_p44_14 t_bn_p44_15

private theorem ok_bn_p44_16 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_14 ok_bn_p44_15

private def t_bn_p44_17 : SlimCountTreeJ := .split 3 t_bn_p44_7 t_bn_p44_16

private theorem ok_bn_p44_17 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_7 ok_bn_p44_16

private def t_bn_p44_18 : SlimCountTreeJ := .split 1 t_bn_p44_6 t_bn_p44_17

private theorem ok_bn_p44_18 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_6 ok_bn_p44_17

private def t_bn_p44_19 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.split 3 (.leafRhoFloor ⟨85827890, 1000000000⟩ ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p44_19 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_20 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 55284494791084055⟩), (false, ⟨false, 50677453558493717⟩), (false, ⟨false, 49525693250346132⟩), (false, ⟨false, 48949813096272340⟩), (false, ⟨false, 48805843057753892⟩), (false, ⟨false, 48733858038494668⟩), (false, ⟨false, 48715861783679862⟩), (true, ⟨false, 78795592286873381⟩), (true, ⟨false, 78219712132799588⟩), (true, ⟨false, 77931772055762692⟩), (true, ⟨false, 77895779546133080⟩), (true, ⟨false, 77877783291318274⟩)], [], (.coupledZero 16)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 3, true⟩))))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩))))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p44_20 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_20 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_21 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 71241274322149463⟩), (false, ⟨false, 67479506213788104⟩), (false, ⟨false, 65598622159607424⟩), (false, ⟨false, 65363511652834839⟩), (false, ⟨false, 65334122839488265⟩), (true, ⟨false, 45141217300336308⟩), (true, ⟨false, 37617681083613590⟩), (true, ⟨false, 33855912975252231⟩), (true, ⟨false, 31975028921071551⟩), (true, ⟨false, 31945640107724977⟩), (true, ⟨false, 31930945701051690⟩)], [], (.coupledZero 17)⟩, [], [6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61522544683460003⟩), (false, ⟨false, 55695584787246450⟩), (false, ⟨false, 54238844813193061⟩), (false, ⟨false, 53874659819679714⟩), (false, ⟨false, 53829136695490545⟩), (false, ⟨false, 53806375133395961⟩), (false, ⟨false, 53794994352348669⟩), (true, ⟨false, 23307839584854212⟩), (true, ⟨false, 21851099610800823⟩), (true, ⟨false, 21669007114044149⟩), (true, ⟨false, 21577960865665812⟩), (true, ⟨false, 21532437741476644⟩)], [(false, ⟨false, 53582227094175466⟩), (false, ⟨false, 53475843465088864⟩), (false, ⟨false, 53422651650545563⟩), (false, ⟨false, 53396055743273913⟩), (false, ⟨false, 53382757789638088⟩), (false, ⟨false, 53376108812820175⟩), (false, ⟨false, 53349921973458220⟩), (false, ⟨false, 53336828553777242⟩), (false, ⟨false, 53330281843936753⟩)], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46540773492649721⟩), (false, ⟨false, 46047543150637810⟩), (false, ⟨false, 45924235565134832⟩), (false, ⟨false, 45862581772383343⟩), (false, ⟨false, 45831754876007599⟩), (false, ⟨false, 45816341427819727⟩), (true, ⟨false, 15783370944381124⟩), (true, ⟨false, 11837528208285843⟩), (true, ⟨false, 11344297866273932⟩), (true, ⟨false, 11097682695267977⟩), (true, ⟨false, 10974375109764999⟩), (true, ⟨false, 10912721317013510⟩), (true, ⟨false, 10881894420637766⟩), (true, ⟨false, 10866480972449894⟩), (true, ⟨false, 10858774248355958⟩)], [(false, ⟨false, 45345749587833754⟩), (false, ⟨false, 45110453667840767⟩), (false, ⟨false, 44992805707844274⟩), (false, ⟨false, 44933981727846027⟩), (false, ⟨false, 44904569737846904⟩), (false, ⟨false, 44889863742847342⟩), (false, ⟨false, 44882510745347561⟩), (false, ⟨false, 44878834246597671⟩), (false, ⟨false, 44768510561454475⟩), (false, ⟨false, 44713348718882877⟩), (false, ⟨false, 44699558258239977⟩), (false, ⟨false, 44692663027918527⟩), (false, ⟨false, 44689215412757802⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p44_21 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_22 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35826116518509382⟩), (false, ⟨false, 24438072514707979⟩), (false, ⟨false, 18744050512807278⟩), (false, ⟨false, 15897039511856927⟩), (false, ⟨false, 15541163136738133⟩), (false, ⟨false, 15363224949178736⟩), (false, ⟨false, 15340982675733811⟩), (false, ⟨false, 15329861539011348⟩), (true, ⟨false, 50462230237085517⟩), (true, ⟨false, 39074186233284114⟩), (true, ⟨false, 33380164231383413⟩), (true, ⟨false, 30533153230433062⟩), (true, ⟨false, 29821400480195474⟩), (true, ⟨false, 29732431386415775⟩), (true, ⟨false, 29687946839525926⟩), (true, ⟨false, 29665704566081001⟩)], [(false, ⟨false, 14759903281985155⟩), (false, ⟨false, 14617413717728606⟩), (false, ⟨false, 14546168935600332⟩), (false, ⟨false, 14510546544536195⟩), (false, ⟨false, 14492735349004126⟩), (false, ⟨false, 14483829751238092⟩), (false, ⟨false, 14479376952355075⟩), (false, ⟨false, 14477150552913566⟩), (false, ⟨false, 14476037353192812⟩), (false, ⟨false, 14475480753332435⟩), (true, ⟨false, 29170813981931428⟩), (true, ⟨false, 29047091335894035⟩), (true, ⟨false, 28985230012875338⟩), (true, ⟨false, 28954299351365990⟩), (true, ⟨false, 28946566685988653⟩), (true, ⟨false, 28942700353299984⟩), (true, ⟨false, 28940767186955650⟩), (true, ⟨false, 28939800603783483⟩), (true, ⟨false, 28939317312197399⟩), (false, ⟨false, 14297299223029202⟩), (false, ⟨false, 14252753840453394⟩), (false, ⟨false, 14230481149165490⟩), (false, ⟨false, 14219344803521538⟩), (false, ⟨false, 14213776630699562⟩), (false, ⟨false, 14210992544288574⟩), (false, ⟨false, 14209600501083080⟩), (false, ⟨false, 14208904479480333⟩), (false, ⟨false, 14208556468678959⟩), (true, ⟨false, 28860993869527731⟩), (true, ⟨false, 28841413008860314⟩), (true, ⟨false, 28831622578526605⟩), (true, ⟨false, 28826727363359751⟩), (true, ⟨false, 28824279755776324⟩), (true, ⟨false, 28823055951984610⟩), (true, ⟨false, 28822444050088753⟩), (true, ⟨false, 28822138099140825⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 23077029341215522⟩), (false, ⟨false, 21153943562780895⟩), (false, ⟨false, 20673172118172238⟩), (false, ⟨false, 20432786395867909⟩), (false, ⟨false, 20312593534715745⟩), (false, ⟨false, 20252497104139663⟩), (false, ⟨false, 20222448888851622⟩), (false, ⟨false, 20207424781207601⟩), (false, ⟨false, 20199912727385591⟩), (true, ⟨false, 54010087034728098⟩), (true, ⟨false, 52087001256293471⟩), (true, ⟨false, 51125458367076157⟩), (true, ⟨false, 50885072644771828⟩), (true, ⟨false, 50824976214195746⟩), (true, ⟨false, 50794927998907705⟩), (true, ⟨false, 50779903891263684⟩)], [(true, ⟨false, 50594802190055712⟩), (true, ⟨false, 50502251339451726⟩), (true, ⟨false, 50490682483126227⟩)], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_22 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_22 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_23 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 22336923958813887⟩), (false, ⟨false, 11168461979406943⟩), (false, ⟨false, 5584230989703471⟩), (false, ⟨false, 5409723771275237⟩), (false, ⟨false, 5322470162061120⟩), (false, ⟨false, 5311563460909355⟩), (true, ⟨false, 70419729108801504⟩), (true, ⟨false, 59251267129394560⟩), (true, ⟨false, 56459151634542824⟩), (true, ⟨false, 55063093887116956⟩)], [(true, ⟨false, 54190557794975788⟩), (true, ⟨false, 53754289748905204⟩), (true, ⟨false, 53536155725869912⟩), (true, ⟨false, 53481622220111089⟩), (true, ⟨false, 53454355467231677⟩), (true, ⟨false, 53440722090791971⟩), (true, ⟨false, 53437313746682044⟩), (true, ⟨false, 53435609574627081⟩), (false, ⟨false, 5145577102755937⟩), (false, ⟨false, 5124828807986759⟩), (false, ⟨false, 5119641734294464⟩), (false, ⟨false, 5117048197448317⟩), (false, ⟨false, 5115751429025243⟩), (true, ⟨false, 53434302737609346⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18985103876183977⟩), (false, ⟨false, 9492551938091988⟩), (false, ⟨false, 4746275969045994⟩), (false, ⟨false, 2373137984522997⟩), (false, ⟨false, 1186568992261498⟩), (false, ⟨false, 1038247868228810⟩), (false, ⟨false, 964087306212466⟩), (false, ⟨false, 927007025204294⟩), (false, ⟨false, 908466884700208⟩), (true, ⟨false, 66031333909514026⟩), (true, ⟨false, 56538781971422037⟩), (true, ⟨false, 51792506002376043⟩), (true, ⟨false, 49419368017853046⟩), (true, ⟨false, 48826083521722296⟩), (true, ⟨false, 48529441273656921⟩), (true, ⟨false, 48381120149624234⟩), (true, ⟨false, 48306959587607890⟩), (true, ⟨false, 48288419447103804⟩), (true, ⟨false, 48279149376851761⟩)], [(false, ⟨false, 454233442350104⟩), (false, ⟨false, 227116721175052⟩), (false, ⟨false, 113558360587526⟩), (false, ⟨false, 56779180293763⟩), (false, ⟨false, 28389590146881⟩), (false, ⟨false, 14194795073440⟩), (false, ⟨false, 7097397536720⟩), (false, ⟨false, 3548698768360⟩), (false, ⟨false, 1774349384180⟩), (false, ⟨false, 887174692090⟩), (false, ⟨false, 443587346045⟩), (false, ⟨false, 221793673022⟩), (true, ⟨false, 47662689705090905⟩), (true, ⟨false, 47354459869210477⟩), (true, ⟨false, 47200344951270263⟩), (true, ⟨false, 47123287492300156⟩), (true, ⟨false, 47084758762815102⟩), (true, ⟨false, 47065494398072575⟩), (true, ⟨false, 47055862215701312⟩), (true, ⟨false, 47051046124515680⟩), (true, ⟨false, 47048638078922864⟩), (true, ⟨false, 47047434056126456⟩), (true, ⟨false, 47046832044728252⟩), (true, ⟨false, 47046531039029150⟩), (false, ⟨false, 110896836511⟩), (false, ⟨false, 55448418255⟩), (false, ⟨false, 27724209127⟩), (false, ⟨false, 13862104563⟩), (false, ⟨false, 6931052281⟩), (false, ⟨false, 3465526140⟩), (false, ⟨false, 1732763070⟩), (false, ⟨false, 866381535⟩), (false, ⟨false, 433190767⟩), (false, ⟨false, 216595383⟩), (false, ⟨false, 108297691⟩), (false, ⟨false, 54148845⟩), (true, ⟨false, 47046380536179599⟩), (true, ⟨false, 47046305284754824⟩), (true, ⟨false, 47046267659042436⟩), (true, ⟨false, 47046248846186242⟩), (true, ⟨false, 47046239439758145⟩), (true, ⟨false, 47046234736544097⟩), (true, ⟨false, 47046232384937073⟩), (true, ⟨false, 47046231209133561⟩), (true, ⟨false, 47046230621231805⟩), (true, ⟨false, 47046230327280927⟩), (true, ⟨false, 47046230180305488⟩), (true, ⟨false, 47046230106817768⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_23 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_24 : SlimCountTreeJ := .split 3 t_bn_p44_22 t_bn_p44_23

private theorem ok_bn_p44_24 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_24 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_22 ok_bn_p44_23

private def t_bn_p44_25 : SlimCountTreeJ := .split 2 t_bn_p44_21 t_bn_p44_24

private theorem ok_bn_p44_25 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_21 ok_bn_p44_24

private def t_bn_p44_26 : SlimCountTreeJ := .split 1 t_bn_p44_20 t_bn_p44_25

private theorem ok_bn_p44_26 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_20 ok_bn_p44_25

private def t_bn_p44_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p44_27 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_28 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 24)⟩, [], [4], 4, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 23)⟩, [], [4, 6], 6, true⟩))))))

private theorem ok_bn_p44_28 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_28 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_29 : SlimCountTreeJ := .split 1 t_bn_p44_27 t_bn_p44_28

private theorem ok_bn_p44_29 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_27 ok_bn_p44_28

private def t_bn_p44_30 : SlimCountTreeJ := .split 3 t_bn_p44_26 t_bn_p44_29

private theorem ok_bn_p44_30 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_26 ok_bn_p44_29

private def t_bn_p44_31 : SlimCountTreeJ := .split 1 t_bn_p44_19 t_bn_p44_30

private theorem ok_bn_p44_31 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_19 ok_bn_p44_30

private def t_bn_p44_32 : SlimCountTreeJ := .split 3 t_bn_p44_18 t_bn_p44_31

private theorem ok_bn_p44_32 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_18 ok_bn_p44_31

private def t_bn_p44_33 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))) .leafJointInward)

private theorem ok_bn_p44_33 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_34 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 57083637895026634⟩), (false, ⟨false, 53236842601718132⟩), (false, ⟨false, 53116630248802241⟩), (false, ⟨false, 53056524072344295⟩), (false, ⟨false, 53026470984115322⟩), (false, ⟨false, 53018957712058079⟩), (true, ⟨false, 15387181173234008⟩), (true, ⟨false, 14425482349906882⟩), (true, ⟨false, 13944632938243319⟩), (true, ⟨false, 13704208232411538⟩), (true, ⟨false, 13583995879495647⟩)], [(false, ⟨false, 52424704850280502⟩), (false, ⟨false, 52276141634836107⟩), (false, ⟨false, 52201860027113910⟩), (false, ⟨false, 52164719223252811⟩), (false, ⟨false, 52146148821322262⟩), (false, ⟨false, 52136863620356987⟩), (false, ⟨false, 52132221019874350⟩), (false, ⟨false, 52114516571744761⟩), (false, ⟨false, 52105664347679966⟩), (false, ⟨false, 52101238235647569⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 62273171024175646⟩), (false, ⟨false, 58277630015964859⟩), (false, ⟨false, 57278744763912162⟩), (false, ⟨false, 57029023450898987⟩), (false, ⟨false, 56966593122645693⟩), (false, ⟨false, 56935377958519046⟩), (true, ⟨false, 15982164032843148⟩), (true, ⟨false, 13984393528737754⟩), (true, ⟨false, 12985508276685057⟩), (true, ⟨false, 12969900694621733⟩), (true, ⟨false, 12962096903590071⟩)], [(false, ⟨false, 56353020052781292⟩), (false, ⟨false, 56061841099912415⟩), (false, ⟨false, 55916251623477976⟩), (false, ⟨false, 55843456885260757⟩), (false, ⟨false, 55807059516152147⟩), (false, ⟨false, 55788860831597842⟩), (false, ⟨false, 55779761489320690⟩), (false, ⟨false, 55775211818182114⟩), (false, ⟨false, 55741080398566349⟩), (false, ⟨false, 55724014688758467⟩), (false, ⟨false, 55715481833854526⟩), (false, ⟨false, 55711215406402555⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64134647938910232⟩), (false, ⟨false, 59261060050496607⟩), (false, ⟨false, 58042663078393200⟩), (false, ⟨false, 57738063835367348⟩), (false, ⟨false, 57699988929989116⟩), (false, ⟨false, 57680951477300000⟩), (true, ⟨false, 19494351553654501⟩), (true, ⟨false, 17057557609447688⟩), (true, ⟨false, 16752958366421836⟩), (true, ⟨false, 16743439640077278⟩)], [(false, ⟨false, 56968831762647765⟩), (false, ⟨false, 56612771905321647⟩), (false, ⟨false, 56523756940990117⟩), (false, ⟨false, 56479249458824352⟩), (false, ⟨false, 56456995717741470⟩), (false, ⟨false, 56445868847200029⟩), (false, ⟨false, 56440305411929308⟩), (false, ⟨false, 56429784325599473⟩), (false, ⟨false, 56424523782434556⟩)], (.coupledZero 18)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50855440252107046⟩), (false, ⟨false, 47883982118173787⟩), (false, ⟨false, 47698265984802958⟩), (false, ⟨false, 47605407918117543⟩), (false, ⟨false, 47558978884774836⟩), (false, ⟨false, 47535764368103482⟩), (false, ⟨false, 47529960738935643⟩), (true, ⟨false, 11885832535733036⟩), (true, ⟨false, 5942916267866518⟩), (true, ⟨false, 5571484001124860⟩)], [(false, ⟨false, 46994938675025540⟩), (false, ⟨false, 46727427643070489⟩), (false, ⟨false, 46593672127092963⟩), (false, ⟨false, 46526794369104200⟩), (false, ⟨false, 46493355490109819⟩), (false, ⟨false, 46476636050612628⟩), (false, ⟨false, 46468276330864033⟩), (false, ⟨false, 46464096470989735⟩), (false, ⟨false, 46462006541052586⟩), (false, ⟨false, 46227869077781380⟩), (false, ⟨false, 46110800346145777⟩), (false, ⟨false, 46052265980327976⟩), (false, ⟨false, 46022998797419075⟩), (false, ⟨false, 46008365205964625⟩), (false, ⟨false, 46001048410237400⟩), (false, ⟨false, 45997390012373787⟩), (false, ⟨false, 45995560813441981⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_bn_p44_34 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_35 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p44_35 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_36 : SlimCountTreeJ := .split 2 t_bn_p44_34 t_bn_p44_35

private theorem ok_bn_p44_36 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_34 ok_bn_p44_35

private def t_bn_p44_37 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67005992004803743⟩), (false, ⟨false, 62333261290065454⟩), (false, ⟨false, 61749169950723167⟩), (false, ⟨false, 61603147115887595⟩), (false, ⟨false, 61566641407178702⟩), (false, ⟨false, 61557514980001478⟩), (true, ⟨false, 18690922858953155⟩), (true, ⟨false, 16354557501584010⟩), (true, ⟨false, 16208534666748438⟩), (true, ⟨false, 16172028958039545⟩), (true, ⟨false, 16162902530862321⟩)], [(false, ⟨false, 60851642878013119⟩), (false, ⟨false, 60498706827018940⟩), (false, ⟨false, 60322238801521850⟩), (false, ⟨false, 60278121795147577⟩), (false, ⟨false, 60256063291960441⟩), (false, ⟨false, 60245034040366873⟩), (false, ⟨false, 60239519414570089⟩), (false, ⟨false, 60218748016427319⟩), (false, ⟨false, 60213555166891626⟩)], .fast⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p44_37 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_38 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p44_38 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_39 : SlimCountTreeJ := .split 3 t_bn_p44_37 t_bn_p44_38

private theorem ok_bn_p44_39 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_37 ok_bn_p44_38

private def t_bn_p44_40 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_40 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_41 : SlimCountTreeJ := .split 1 t_bn_p44_39 t_bn_p44_40

private theorem ok_bn_p44_41 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_39 ok_bn_p44_40

private def t_bn_p44_42 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p44_42 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_43 : SlimCountTreeJ := .split 2 t_bn_p44_41 t_bn_p44_42

private theorem ok_bn_p44_43 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_43 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_41 ok_bn_p44_42

private def t_bn_p44_44 : SlimCountTreeJ := .split 3 t_bn_p44_36 t_bn_p44_43

private theorem ok_bn_p44_44 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_36 ok_bn_p44_43

private def t_bn_p44_45 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_45 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_45 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_46 : SlimCountTreeJ := .split 1 t_bn_p44_44 t_bn_p44_45

private theorem ok_bn_p44_46 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_44 ok_bn_p44_45

private def t_bn_p44_47 : SlimCountTreeJ := .split 3 t_bn_p44_33 t_bn_p44_46

private theorem ok_bn_p44_47 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_33 ok_bn_p44_46

private def t_bn_p44_48 : SlimCountTreeJ := .split 1 t_bn_p44_32 t_bn_p44_47

private theorem ok_bn_p44_48 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 5
      spec_bn_p44.rootBoxShift t_bn_p44_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_32 ok_bn_p44_47

private def t_bn_p44_49 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 .leafRhoVarEmpty (.split 3 (.split 0 (.split 1 .leafRhoVarEmpty (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))) (.split 1 .leafRhoVarEmpty (.split 2 .leafRhoVarEmpty (.leafRhoFloor ⟨90989020, 1000000000⟩ ⟨⟨[(false, ⟨false, 88260637119239660⟩), (false, ⟨false, 80905584025969688⟩), (false, ⟨false, 79066820752652195⟩), (false, ⟨false, 78147439115993448⟩), (false, ⟨false, 78032516411411104⟩), (false, ⟨false, 77975055059119932⟩), (false, ⟨false, 77946324382974346⟩), (true, ⟨false, 104206664813190503⟩), (true, ⟨false, 100529138266555517⟩), (true, ⟨false, 100069447448226143⟩), (true, ⟨false, 99954524743643799⟩), (true, ⟨false, 99925794067498213⟩)], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)))) (.leafRhoFloor ⟨85827890, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p44_49 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_49 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_50 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_bn_p44_50 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_51 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))))

private theorem ok_bn_p44_51 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_52 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75012465427703547⟩), (false, ⟨false, 68761426642061584⟩), (false, ⟨false, 67980046793856338⟩), (false, ⟨false, 67784701831805026⟩), (false, ⟨false, 67760283711548612⟩), (true, ⟨false, 110259641989057881⟩), (true, ⟨false, 104008603203415918⟩), (true, ⟨false, 100883083810594937⟩), (true, ⟨false, 99320324114184446⟩), (true, ⟨false, 98538944265979201⟩), (true, ⟨false, 98148254341876578⟩), (true, ⟨false, 97952909379825267⟩)], [], .fast⟩, [], [4], 5, true⟩))))))

private theorem ok_bn_p44_52 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_53 : SlimCountTreeJ := .split 0 t_bn_p44_51 t_bn_p44_52

private theorem ok_bn_p44_53 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_53 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_9_eq pc_bn_p44_10_eq ok_bn_p44_51 ok_bn_p44_52

private def t_bn_p44_54 : SlimCountTreeJ := .split 3 t_bn_p44_50 t_bn_p44_53

private theorem ok_bn_p44_54 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_50 ok_bn_p44_53

private def t_bn_p44_55 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58495399162265227⟩), (false, ⟨false, 44360481152885197⟩), (false, ⟨false, 37293022148195182⟩), (false, ⟨false, 33759292645850174⟩), (false, ⟨false, 31992427894677670⟩), (false, ⟨false, 31881998847729388⟩), (false, ⟨false, 31826784324255247⟩), (true, ⟨false, 44297437735422599⟩), (true, ⟨false, 30162519726042569⟩), (true, ⟨false, 23095060721352554⟩), (true, ⟨false, 19561331219007546⟩), (true, ⟨false, 17794466467835042⟩), (true, ⟨false, 17352750280041916⟩), (true, ⟨false, 17297535756567775⟩), (true, ⟨false, 17283732125699239⟩)], [(false, ⟨false, 31026173733880207⟩), (false, ⟨false, 30625868438692687⟩), (false, ⟨false, 30425715791098927⟩), (false, ⟨false, 30325639467302047⟩), (false, ⟨false, 30275601305403607⟩), (false, ⟨false, 30250582224454387⟩), (false, ⟨false, 30238072683979777⟩), (false, ⟨false, 30231817913742472⟩), (false, ⟨false, 30228690528623819⟩), (false, ⟨false, 30227126836064493⟩), (false, ⟨false, 30226344989784830⟩), (false, ⟨false, 30225954066644998⟩), (true, ⟨false, 16655666921180889⟩), (true, ⟨false, 16341634318921714⟩), (true, ⟨false, 16184618017792126⟩), (true, ⟨false, 16106109867227332⟩), (true, ⟨false, 16066855791944935⟩), (true, ⟨false, 16047228754303737⟩), (true, ⟨false, 16037415235483138⟩), (true, ⟨false, 16032508476072838⟩), (true, ⟨false, 16030055096367688⟩), (true, ⟨false, 16028828406515113⟩), (true, ⟨false, 16028215061588826⟩), (true, ⟨false, 16027908389125682⟩), (false, ⟨false, 30225758605075082⟩), (false, ⟨false, 30225660874290124⟩), (false, ⟨false, 30225612008897645⟩), (false, ⟨false, 30225587576201406⟩), (false, ⟨false, 30225575359853286⟩), (false, ⟨false, 30225569251679226⟩), (false, ⟨false, 30225566197592196⟩), (false, ⟨false, 30225564670548681⟩), (false, ⟨false, 30225563907026924⟩), (false, ⟨false, 30225563525266045⟩), (false, ⟨false, 30225563334385606⟩), (false, ⟨false, 30225563238945386⟩), (true, ⟨false, 16027755052894110⟩), (true, ⟨false, 16027678384778324⟩), (true, ⟨false, 16027640050720431⟩), (true, ⟨false, 16027620883691485⟩), (true, ⟨false, 16027611300177012⟩), (true, ⟨false, 16027606508419775⟩), (true, ⟨false, 16027604112541157⟩), (true, ⟨false, 16027602914601848⟩), (true, ⟨false, 16027602315632193⟩), (true, ⟨false, 16027602016147366⟩), (true, ⟨false, 16027601866404952⟩), (true, ⟨false, 16027601791533745⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58934081384089871⟩), (false, ⟨false, 44845741966179234⟩), (false, ⟨false, 37801572257223915⟩), (false, ⟨false, 34279487402746256⟩), (false, ⟨false, 32518444975507426⟩), (false, ⟨false, 31637923761888011⟩), (false, ⟨false, 31197663155078304⟩), (false, ⟨false, 31142630579227090⟩), (false, ⟨false, 31128872435264286⟩), (true, ⟨false, 43858755513597956⟩), (true, ⟨false, 29770416095687319⟩), (true, ⟨false, 22726246386732000⟩), (true, ⟨false, 19204161532254341⟩), (true, ⟨false, 17443119105015511⟩), (true, ⟨false, 16562597891396096⟩), (true, ⟨false, 16122337284586389⟩), (true, ⟨false, 16012272132883962⟩), (true, ⟨false, 15984755844958355⟩)], [(false, ⟨false, 30943137491766441⟩), (false, ⟨false, 30850270020017519⟩), (false, ⟨false, 30803836284143058⟩), (false, ⟨false, 30780619416205827⟩), (false, ⟨false, 30769010982237212⟩), (false, ⟨false, 30763206765252904⟩), (false, ⟨false, 30760304656760750⟩), (false, ⟨false, 30758853602514673⟩), (false, ⟨false, 30758128075391635⟩), (false, ⟨false, 30757765311830116⟩), (false, ⟨false, 30757583930049356⟩), (false, ⟨false, 30757493239158976⟩), (true, ⟨false, 15833416261367518⟩), (true, ⟨false, 15757746469572100⟩), (true, ⟨false, 15719911573674391⟩), (true, ⟨false, 15700994125725536⟩), (true, ⟨false, 15691535401751109⟩), (true, ⟨false, 15686806039763895⟩), (true, ⟨false, 15684441358770288⟩), (true, ⟨false, 15683259018273485⟩), (true, ⟨false, 15682667848025083⟩), (true, ⟨false, 15682372262900882⟩), (true, ⟨false, 15682224470338782⟩), (true, ⟨false, 15682150574057732⟩), (false, ⟨false, 30757447893713786⟩), (false, ⟨false, 30757425220991191⟩), (false, ⟨false, 30757413884629894⟩), (false, ⟨false, 30757408216449245⟩), (false, ⟨false, 30757405382358921⟩), (false, ⟨false, 30757403965313759⟩), (false, ⟨false, 30757403256791178⟩), (false, ⟨false, 30757402902529887⟩), (false, ⟨false, 30757402725399242⟩), (false, ⟨false, 30757402636833919⟩), (false, ⟨false, 30757402592551258⟩), (false, ⟨false, 30757402570409927⟩), (true, ⟨false, 15682113625917207⟩), (true, ⟨false, 15682095151846944⟩), (true, ⟨false, 15682085914811813⟩), (true, ⟨false, 15682081296294247⟩), (true, ⟨false, 15682078987035464⟩), (true, ⟨false, 15682077832406073⟩), (true, ⟨false, 15682077255091377⟩), (true, ⟨false, 15682076966434029⟩), (true, ⟨false, 15682076822105355⟩), (true, ⟨false, 15682076749941018⟩), (true, ⟨false, 15682076713858850⟩), (true, ⟨false, 15682076695817766⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_55 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_56 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58158945377541076⟩), (false, ⟨false, 42129501199677115⟩), (false, ⟨false, 40125820677444120⟩), (false, ⟨false, 39624900546885871⟩), (false, ⟨false, 39562285530566089⟩), (false, ⟨false, 39530978022406198⟩), (true, ⟨false, 45901959470469277⟩), (true, ⟨false, 29872515292605316⟩), (true, ⟨false, 25865154248139326⟩), (true, ⟨false, 25364234117581077⟩), (true, ⟨false, 25113774052301952⟩), (true, ⟨false, 25082466544142061⟩)], [], (.ownSingle 9)⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 60479048909236070⟩), (false, ⟨false, 43532515148056498⟩), (false, ⟨false, 42473356787982774⟩), (false, ⟨false, 41943777607945912⟩), (false, ⟨false, 41678988017927481⟩), (false, ⟨false, 41546593222918266⟩), (false, ⟨false, 41530043873542114⟩), (true, ⟨false, 47584770069546362⟩), (true, ⟨false, 30638236308366790⟩), (true, ⟨false, 26401602868071897⟩), (true, ⟨false, 26368504169319593⟩), (true, ⟨false, 26351954819943441⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62306585369283792⟩), (false, ⟨false, 44615026497805603⟩), (false, ⟨false, 43509304068338216⟩), (false, ⟨false, 42956442853604522⟩), (false, ⟨false, 42818227549921098⟩), (false, ⟨false, 42783673724000242⟩), (false, ⟨false, 42766396811039814⟩), (true, ⟨false, 48978121168193224⟩), (true, ⟨false, 31286562296715035⟩), (true, ⟨false, 29075117437780261⟩), (true, ⟨false, 27969395008312874⟩), (true, ⟨false, 27416533793579181⟩), (true, ⟨false, 27140103186212334⟩), (true, ⟨false, 27105549360291478⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59965661330587973⟩), (false, ⟨false, 44511358275273036⟩), (false, ⟨false, 36784206747615567⟩), (false, ⟨false, 34852418865701200⟩), (false, ⟨false, 34731682123081552⟩), (false, ⟨false, 34716590030254096⟩), (true, ⟨false, 45580669434645006⟩), (true, ⟨false, 30126366379330069⟩), (true, ⟨false, 22399214851672600⟩), (true, ⟨false, 20467426969758233⟩), (true, ⟨false, 19501533028801049⟩), (true, ⟨false, 19380796286181401⟩), (true, ⟨false, 19320427914871577⟩)], [(false, ⟨false, 34694482472401377⟩), (false, ⟨false, 34683428693475017⟩), (false, ⟨false, 34677901804011837⟩), (false, ⟨false, 34675138359280247⟩), (false, ⟨false, 34673756636914452⟩), (false, ⟨false, 34671014106925703⟩), (false, ⟨false, 34669642841931329⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 58934081384089871⟩), (false, ⟨false, 44845741966179234⟩), (false, ⟨false, 37801572257223915⟩), (false, ⟨false, 34279487402746256⟩), (false, ⟨false, 32518444975507426⟩), (false, ⟨false, 31637923761888011⟩), (false, ⟨false, 31197663155078304⟩), (false, ⟨false, 31142630579227090⟩), (false, ⟨false, 31128872435264286⟩), (true, ⟨false, 43858755513597956⟩), (true, ⟨false, 29770416095687319⟩), (true, ⟨false, 22726246386732000⟩), (true, ⟨false, 19204161532254341⟩), (true, ⟨false, 17443119105015511⟩), (true, ⟨false, 16562597891396096⟩), (true, ⟨false, 16122337284586389⟩), (true, ⟨false, 16012272132883962⟩), (true, ⟨false, 15984755844958355⟩)], [(false, ⟨false, 30943137491766441⟩), (false, ⟨false, 30850270020017519⟩), (false, ⟨false, 30803836284143058⟩), (false, ⟨false, 30780619416205827⟩), (false, ⟨false, 30769010982237212⟩), (false, ⟨false, 30763206765252904⟩), (false, ⟨false, 30760304656760750⟩), (false, ⟨false, 30758853602514673⟩), (false, ⟨false, 30758128075391635⟩), (false, ⟨false, 30757765311830116⟩), (false, ⟨false, 30757583930049356⟩), (false, ⟨false, 30757493239158976⟩), (true, ⟨false, 15833416261367518⟩), (true, ⟨false, 15757746469572100⟩), (true, ⟨false, 15719911573674391⟩), (true, ⟨false, 15700994125725536⟩), (true, ⟨false, 15691535401751109⟩), (true, ⟨false, 15686806039763895⟩), (true, ⟨false, 15684441358770288⟩), (true, ⟨false, 15683259018273485⟩), (true, ⟨false, 15682667848025083⟩), (true, ⟨false, 15682372262900882⟩), (true, ⟨false, 15682224470338782⟩), (true, ⟨false, 15682150574057732⟩), (false, ⟨false, 30757447893713786⟩), (false, ⟨false, 30757425220991191⟩), (false, ⟨false, 30757413884629894⟩), (false, ⟨false, 30757408216449245⟩), (false, ⟨false, 30757405382358921⟩), (false, ⟨false, 30757403965313759⟩), (false, ⟨false, 30757403256791178⟩), (false, ⟨false, 30757402902529887⟩), (false, ⟨false, 30757402725399242⟩), (false, ⟨false, 30757402636833919⟩), (false, ⟨false, 30757402592551258⟩), (false, ⟨false, 30757402570409927⟩), (true, ⟨false, 15682113625917207⟩), (true, ⟨false, 15682095151846944⟩), (true, ⟨false, 15682085914811813⟩), (true, ⟨false, 15682081296294247⟩), (true, ⟨false, 15682078987035464⟩), (true, ⟨false, 15682077832406073⟩), (true, ⟨false, 15682077255091377⟩), (true, ⟨false, 15682076966434029⟩), (true, ⟨false, 15682076822105355⟩), (true, ⟨false, 15682076749941018⟩), (true, ⟨false, 15682076713858850⟩), (true, ⟨false, 15682076695817766⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_56 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_57 : SlimCountTreeJ := .split 3 t_bn_p44_55 t_bn_p44_56

private theorem ok_bn_p44_57 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_55 ok_bn_p44_56

private def t_bn_p44_58 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42925207518057665⟩), (false, ⟨false, 29018994544905123⟩), (false, ⟨false, 25542441301616987⟩), (false, ⟨false, 23804164679972919⟩), (false, ⟨false, 22935026369150885⟩), (false, ⟨false, 22826384080298130⟩), (false, ⟨false, 22772062935871753⟩), (false, ⟨false, 22758482649765158⟩), (true, ⟨false, 59867629379630161⟩), (true, ⟨false, 45961416406477619⟩), (true, ⟨false, 42484863163189483⟩), (true, ⟨false, 40746586541545415⟩), (true, ⟨false, 39877448230723381⟩), (true, ⟨false, 39442879075312364⟩), (true, ⟨false, 39225594497606856⟩), (true, ⟨false, 39171273353180479⟩), (true, ⟨false, 39144112780967290⟩), (true, ⟨false, 39130532494860696⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 26666357616392493⟩), (false, ⟨false, 13333178808196246⟩), (false, ⟨false, 11666531457171715⟩), (false, ⟨false, 10833207781659449⟩), (false, ⟨false, 10624876862781382⟩), (false, ⟨false, 10520711403342349⟩), (false, ⟨false, 10468628673622832⟩), (false, ⟨false, 10455607991192953⟩), (true, ⟨false, 75283810570158104⟩), (true, ⟨false, 68617221166059980⟩), (true, ⟨false, 65283926464010918⟩), (true, ⟨false, 63617279112986387⟩), (true, ⟨false, 62783955437474122⟩), (true, ⟨false, 62367293599717989⟩), (true, ⟨false, 62158962680839923⟩), (true, ⟨false, 62054797221400890⟩), (true, ⟨false, 62028755856541131⟩), (true, ⟨false, 62015735174111252⟩)], [(true, ⟨false, 61597038854725450⟩), (true, ⟨false, 61387690695032549⟩), (true, ⟨false, 61283016615186099⟩), (true, ⟨false, 61230679575262874⟩), (true, ⟨false, 61204511055301261⟩), (true, ⟨false, 61191426795320455⟩), (true, ⟨false, 61184884665330052⟩), (true, ⟨false, 61181613600334850⟩), (true, ⟨false, 61083456095283527⟩), (true, ⟨false, 61034377342757866⟩), (true, ⟨false, 61009837966495035⟩), (true, ⟨false, 60997568278363620⟩), (true, ⟨false, 60991433434297912⟩), (true, ⟨false, 60988366012265058⟩)], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27355015873850105⟩), (false, ⟨false, 13677507936925052⟩), (false, ⟨false, 11967819444809420⟩), (false, ⟨false, 11754108383294966⟩), (false, ⟨false, 11647252852537739⟩), (false, ⟨false, 11593825087159125⟩), (false, ⟨false, 11567111204469818⟩), (true, ⟨false, 75437821023837722⟩), (true, ⟨false, 68599067055375195⟩), (true, ⟨false, 65179690071143932⟩), (true, ⟨false, 63470001579028300⟩), (true, ⟨false, 63042579455999392⟩), (true, ⟨false, 62935723925242165⟩), (true, ⟨false, 62882296159863551⟩)], [(true, ⟨false, 62419812065804928⟩), (true, ⟨false, 62188570018775616⟩), (true, ⟨false, 62072948995260960⟩), (true, ⟨false, 62015138483503632⟩), (true, ⟨false, 62000685855564300⟩), (true, ⟨false, 61993459541594634⟩), (true, ⟨false, 61989846384609801⟩)], (.ownSingle 7)⟩, [], [4], 2, true⟩))))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43403692408134379⟩), (false, ⟨false, 29391196841134338⟩), (false, ⟨false, 25888072949384328⟩), (false, ⟨false, 24136511003509323⟩), (false, ⟨false, 23260730030571820⟩), (false, ⟨false, 23151257408954632⟩), (false, ⟨false, 23096521098146038⟩), (true, ⟨false, 59389144489553447⟩), (true, ⟨false, 45376648922553406⟩), (true, ⟨false, 41873525030803396⟩), (true, ⟨false, 40121963084928391⟩), (true, ⟨false, 39246182111990888⟩), (true, ⟨false, 38808291625522137⟩), (true, ⟨false, 38698819003904949⟩), (true, ⟨false, 38644082693096355⟩), (true, ⟨false, 38616714537692058⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 27616836014906955⟩), (false, ⟨false, 13808418007453477⟩), (false, ⟨false, 12082365756521792⟩), (false, ⟨false, 12055396190100984⟩), (true, ⟨false, 75176000882780872⟩), (true, ⟨false, 68271791879054133⟩), (true, ⟨false, 64819687377190763⟩), (true, ⟨false, 63093635126259078⟩), (true, ⟨false, 62985756860575847⟩)], [(true, ⟨false, 62503675860803911⟩), (true, ⟨false, 62262635360917943⟩), (true, ⟨false, 62202375235946451⟩), (true, ⟨false, 62172245173460705⟩), (true, ⟨false, 62164712657839268⟩), (true, ⟨false, 62161146850273358⟩)], (.ownSingle 7)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27873303432178889⟩), (false, ⟨false, 13936651716089444⟩), (false, ⟨false, 13065610983833853⟩), (false, ⟨false, 12630090617706058⟩), (false, ⟨false, 12521210526174109⟩), (false, ⟨false, 12493990503291121⟩), (true, ⟨false, 74919533465508938⟩), (true, ⟨false, 67951207607464215⟩), (true, ⟨false, 64467044678441854⟩), (true, ⟨false, 63596003946186263⟩), (true, ⟨false, 63160483580058468⟩), (true, ⟨false, 63051603488526519⟩), (true, ⟨false, 63037993477085025⟩)], [(true, ⟨false, 62538250869467682⟩), (true, ⟨false, 62413315217563346⟩), (true, ⟨false, 62350847391611178⟩), (true, ⟨false, 62319613478635094⟩), (true, ⟨false, 62303996522147052⟩), (true, ⟨false, 62296188043903031⟩), (true, ⟨false, 62292283804781020⟩), (true, ⟨false, 62284839442587928⟩)], (.ownSingle 7)⟩, [], [4], 4, true⟩)))))))

private theorem ok_bn_p44_58 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_58 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_59 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48225729407893795⟩), (false, ⟨false, 39431804183646990⟩), (false, ⟨false, 37233322877585289⟩), (false, ⟨false, 36134082224554438⟩), (false, ⟨false, 35584461898039013⟩), (false, ⟨false, 35309651734781300⟩), (false, ⟨false, 35240949193966872⟩), (false, ⟨false, 35206597923559658⟩), (true, ⟨false, 62861843126469930⟩), (true, ⟨false, 54067917902223125⟩), (true, ⟨false, 49670955290099723⟩), (true, ⟨false, 49636604019692508⟩), (true, ⟨false, 49619428384488901⟩)], [], .fast⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 32902968955210625⟩), (false, ⟨false, 24677226716407968⟩), (false, ⟨false, 22620791156707304⟩), (false, ⟨false, 21592573376856972⟩), (false, ⟨false, 21078464486931806⟩), (false, ⟨false, 20821410041969223⟩), (false, ⟨false, 20805344139159061⟩), (true, ⟨false, 74895879829163154⟩), (true, ⟨false, 70783008709761825⟩), (true, ⟨false, 68726573150061161⟩), (true, ⟨false, 67698355370210829⟩), (true, ⟨false, 67441300925248246⟩), (true, ⟨false, 67425235022438084⟩)], [(true, ⟨false, 67419025958925270⟩)], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p44_59 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_60 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39444089832615373⟩), (false, ⟨false, 26278260412778452⟩), (false, ⟨false, 19695345702859991⟩), (false, ⟨false, 19669631192274372⟩), (true, ⟨false, 54435425040934698⟩), (true, ⟨false, 41269595621097777⟩), (true, ⟨false, 34686680911179316⟩), (true, ⟨false, 34275248741809412⟩), (true, ⟨false, 34172390699466936⟩), (true, ⟨false, 34159533444174126⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 38671796506139244⟩), (false, ⟨false, 26411969086277869⟩), (false, ⟨false, 20282055376347182⟩), (false, ⟨false, 17217098521381838⟩), (false, ⟨false, 15684620093899166⟩), (false, ⟨false, 15493060290463832⟩), (false, ⟨false, 15397280388746165⟩), (true, ⟨false, 54847868248688464⟩), (true, ⟨false, 42588040828827089⟩), (true, ⟨false, 36458127118896402⟩), (true, ⟨false, 33393170263931058⟩), (true, ⟨false, 31860691836448386⟩), (true, ⟨false, 31477572229577718⟩), (true, ⟨false, 31381792327860051⟩), (true, ⟨false, 31369819840145342⟩)], [(false, ⟨false, 14774711027581330⟩), (false, ⟨false, 14463426346998912⟩), (false, ⟨false, 14307784006707703⟩), (false, ⟨false, 14229962836562099⟩), (false, ⟨false, 14191052251489297⟩), (false, ⟨false, 14171596958952896⟩), (false, ⟨false, 14161869312684695⟩), (false, ⟨false, 14157005489550595⟩), (false, ⟨false, 14154573577983545⟩), (false, ⟨false, 14153357622200020⟩), (false, ⟨false, 14152749644308257⟩), (false, ⟨false, 14152445655362376⟩), (true, ⟨false, 30849016624555528⟩), (true, ⟨false, 30588615016760621⟩), (true, ⟨false, 30458414212863168⟩), (true, ⟨false, 30393313810914441⟩), (true, ⟨false, 30360763609940078⟩), (true, ⟨false, 30344488509452896⟩), (true, ⟨false, 30336350959209305⟩), (true, ⟨false, 30332282184087510⟩), (true, ⟨false, 30330247796526612⟩), (true, ⟨false, 30329230602746163⟩), (true, ⟨false, 30328722005855939⟩), (true, ⟨false, 30328467707410827⟩), (false, ⟨false, 14152293660889435⟩), (false, ⟨false, 14152217663652965⟩), (false, ⟨false, 14152179665034730⟩), (false, ⟨false, 14152160665725612⟩), (false, ⟨false, 14152151166071053⟩), (false, ⟨false, 14152146416243774⟩), (false, ⟨false, 14152144041330134⟩), (false, ⟨false, 14152142853873314⟩), (false, ⟨false, 14152142260144904⟩), (false, ⟨false, 14152141963280699⟩), (false, ⟨false, 14152141814848597⟩), (false, ⟨false, 14152141740632546⟩), (true, ⟨false, 30328340558188271⟩), (true, ⟨false, 30328276983576993⟩), (true, ⟨false, 30328245196271354⟩), (true, ⟨false, 30328229302618534⟩), (true, ⟨false, 30328221355792124⟩), (true, ⟨false, 30328217382378919⟩), (true, ⟨false, 30328215395672317⟩), (true, ⟨false, 30328214402319016⟩), (true, ⟨false, 30328213905642365⟩), (true, ⟨false, 30328213657304040⟩), (true, ⟨false, 30328213533134877⟩), (true, ⟨false, 30328213471050296⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 41299384300929473⟩), (false, ⟨false, 27787340106962097⟩), (false, ⟨false, 21031318009978409⟩), (false, ⟨false, 20186815247855448⟩), (false, ⟨false, 20081252402590077⟩), (false, ⟨false, 20028470979957392⟩), (false, ⟨false, 20015275624299220⟩), (true, ⟨false, 57017409136541023⟩), (true, ⟨false, 43505364942573647⟩), (true, ⟨false, 36749342845589959⟩), (true, ⟨false, 35904840083466998⟩), (true, ⟨false, 35482588702405517⟩), (true, ⟨false, 35271463011874777⟩), (true, ⟨false, 35258267656216605⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p44_60 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_61 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 21332177536823422⟩), (false, ⟨false, 10666088768411711⟩), (false, ⟨false, 5333044384205855⟩), (false, ⟨false, 3999783288154391⟩), (false, ⟨false, 3333152740128659⟩), (false, ⟨false, 2999837466115793⟩), (false, ⟨false, 2958173056864184⟩), (false, ⟨false, 2937340852238380⟩), (false, ⟨false, 2926924749925478⟩), (true, ⟨false, 66824497650271995⟩), (true, ⟨false, 56158408881860284⟩), (true, ⟨false, 50825364497654428⟩), (true, ⟨false, 49492103401602964⟩), (true, ⟨false, 49408774583099747⟩), (true, ⟨false, 49367110173848139⟩), (true, ⟨false, 49346277969222335⟩)], [(false, ⟨false, 2835458351490306⟩), (false, ⟨false, 2789725152272720⟩), (false, ⟨false, 2766858552663927⟩), (false, ⟨false, 2764000227712828⟩), (false, ⟨false, 2763285646475053⟩), (true, ⟨false, 48382788505278894⟩), (true, ⟨false, 48141916139293034⟩), (true, ⟨false, 48081698047796569⟩), (true, ⟨false, 48051589002048336⟩), (true, ⟨false, 48044061740611278⟩), (true, ⟨false, 48042179925252013⟩), (true, ⟨false, 48041239017572381⟩), (false, ⟨false, 2590580293570362⟩), (false, ⟨false, 2504227617118016⟩), (false, ⟨false, 2461051278891843⟩), (false, ⟨false, 2450257194335300⟩), (false, ⟨false, 2444860152057028⟩), (false, ⟨false, 2443510891487460⟩), (false, ⟨false, 2442836261202676⟩), (true, ⟨false, 48040616722918053⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 24361545878863165⟩), (false, ⟨false, 12180772939431582⟩), (false, ⟨false, 9135579704573686⟩), (false, ⟨false, 7612983087144738⟩), (false, ⟨false, 7232333932787501⟩), (false, ⟨false, 7208543360640173⟩), (true, ⟨false, 69351527001772572⟩), (true, ⟨false, 57170754062340989⟩), (true, ⟨false, 55648157444912041⟩), (true, ⟨false, 54886859136197567⟩), (true, ⟨false, 54506209981840330⟩), (true, ⟨false, 54315885404661711⟩), (true, ⟨false, 54292094832514383⟩)], [(true, ⟨false, 53710712725664072⟩), (true, ⟨false, 53565367198951494⟩), (true, ⟨false, 53492694435595205⟩), (true, ⟨false, 53474526244756132⟩), (true, ⟨false, 53469984197046364⟩), (true, ⟨false, 53467713173191480⟩), (true, ⟨false, 53465643414390141⟩)], .fast⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p44_61 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_61 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_62 : SlimCountTreeJ := .split 2 t_bn_p44_60 t_bn_p44_61

private theorem ok_bn_p44_62 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_62 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_60 ok_bn_p44_61

private def t_bn_p44_63 : SlimCountTreeJ := .split 3 t_bn_p44_59 t_bn_p44_62

private theorem ok_bn_p44_63 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_59 ok_bn_p44_62

private def t_bn_p44_64 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41334013610383038⟩), (false, ⟨false, 28223397591067810⟩), (false, ⟨false, 21668089581410196⟩), (false, ⟨false, 20029262578995792⟩), (false, ⟨false, 19978049235170341⟩), (false, ⟨false, 19952442563257616⟩), (true, ⟨false, 58276435471955534⟩), (true, ⟨false, 45165819452640306⟩), (true, ⟨false, 38610511442982692⟩), (true, ⟨false, 36971684440568288⟩), (true, ⟨false, 36561977689964687⟩), (true, ⟨false, 36459551002313786⟩), (true, ⟨false, 36408337658488336⟩)], [(false, ⟨false, 19649963751288551⟩), (false, ⟨false, 19574344048296284⟩), (false, ⟨false, 19555439122548217⟩), (false, ⟨false, 19545986659674184⟩), (false, ⟨false, 19541260428237167⟩), (false, ⟨false, 19538897312518659⟩), (false, ⟨false, 19537715754659405⟩), (false, ⟨false, 19536635448462406⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 23851752331534815⟩), (false, ⟨false, 11925876165767407⟩), (false, ⟨false, 8944407124325555⟩), (false, ⟨false, 7453672603604629⟩), (false, ⟨false, 6708305343244166⟩), (false, ⟨false, 6521963528154050⟩), (true, ⟨false, 72469205285300426⟩), (true, ⟨false, 60543329119533018⟩), (true, ⟨false, 57561860078091166⟩), (true, ⟨false, 57189176447910934⟩), (true, ⟨false, 57142590994138405⟩), (true, ⟨false, 57119298267252140⟩)], [(true, ⟨false, 56056567603066323⟩), (true, ⟨false, 55790884937019869⟩), (true, ⟨false, 55724464270508255⟩), (true, ⟨false, 55691253937252448⟩), (true, ⟨false, 55674648770624545⟩), (true, ⟨false, 55666346187310593⟩), (true, ⟨false, 55662194895653617⟩), (true, ⟨false, 55660119249825129⟩), (true, ⟨false, 55646364042215637⟩), (true, ⟨false, 55639486438410891⟩), (true, ⟨false, 55636047636508518⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 21173361304662218⟩), (false, ⟨false, 10586680652331109⟩), (false, ⟨false, 5293340326165554⟩), (false, ⟨false, 2646670163082777⟩), (false, ⟨false, 1323335081541388⟩), (false, ⟨false, 1281980860243219⟩), (false, ⟨false, 1261303749594135⟩), (true, ⟨false, 72690652536791808⟩), (true, ⟨false, 62103971884460699⟩), (true, ⟨false, 56810631558295144⟩), (true, ⟨false, 54163961395212367⟩), (true, ⟨false, 53502293854441672⟩), (true, ⟨false, 53336876969248998⟩), (true, ⟨false, 53254168526652661⟩), (true, ⟨false, 53233491416003577⟩)], [(false, ⟨false, 630651874797067⟩), (false, ⟨false, 315325937398533⟩), (false, ⟨false, 295618066311124⟩), (false, ⟨false, 290691098539272⟩), (false, ⟨false, 289459356596309⟩), (false, ⟨false, 289151421110568⟩), (true, ⟨false, 52375391324066583⟩), (true, ⟨false, 51946341278098086⟩), (true, ⟨false, 51731816255113838⟩), (true, ⟨false, 51624553743621714⟩), (true, ⟨false, 51570922487875652⟩), (true, ⟨false, 51544106860002621⟩), (true, ⟨false, 51530699046066105⟩), (true, ⟨false, 51523995139097847⟩), (true, ⟨false, 51520643185613718⟩), (true, ⟨false, 51518967208871654⟩), (true, ⟨false, 51518129220500622⟩), (true, ⟨false, 51517710226315106⟩), (false, ⟨false, 144575710555284⟩), (false, ⟨false, 72287855277642⟩), (false, ⟨false, 36143927638821⟩), (false, ⟨false, 18071963819410⟩), (false, ⟨false, 9035981909705⟩), (false, ⟨false, 4517990954852⟩), (false, ⟨false, 2258995477426⟩), (false, ⟨false, 1129497738713⟩), (false, ⟨false, 564748869356⟩), (false, ⟨false, 282374434678⟩), (false, ⟨false, 141187217339⟩), (false, ⟨false, 70593608669⟩), (true, ⟨false, 51517500729222348⟩), (true, ⟨false, 51517395980675969⟩), (true, ⟨false, 51517343606402779⟩), (true, ⟨false, 51517317419266184⟩), (true, ⟨false, 51517304325697887⟩), (true, ⟨false, 51517297778913738⟩), (true, ⟨false, 51517294505521664⟩), (true, ⟨false, 51517292868825627⟩), (true, ⟨false, 51517292050477608⟩), (true, ⟨false, 51517291641303599⟩), (true, ⟨false, 51517291436716594⟩), (true, ⟨false, 51517291334423092⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 22252482125065215⟩), (false, ⟨false, 11126241062532607⟩), (false, ⟨false, 5563120531266303⟩), (false, ⟨false, 5215425498062159⟩), (false, ⟨false, 5193694558486900⟩), (true, ⟨false, 70335287275052832⟩), (true, ⟨false, 59209046212520224⟩), (true, ⟨false, 56427485946887072⟩), (true, ⟨false, 55036705814070496⟩), (true, ⟨false, 54949782055769460⟩), (true, ⟨false, 54928051116194201⟩), (true, ⟨false, 54917185646406571⟩)], [(true, ⟨false, 54062888084354201⟩), (true, ⟨false, 53635739303328016⟩), (true, ⟨false, 53422164912814924⟩), (true, ⟨false, 53315377717558378⟩), (true, ⟨false, 53288680918744241⟩), (true, ⟨false, 53275332519337173⟩), (true, ⟨false, 53271995419485406⟩), (true, ⟨false, 53270326869559522⟩), (false, ⟨false, 5031391603534184⟩), (false, ⟨false, 4990815864796005⟩), (false, ⟨false, 4970527995426915⟩), (false, ⟨false, 4960384060742370⟩), (false, ⟨false, 4959116068906802⟩), (true, ⟨false, 53269060384764704⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p44_64 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_65 : SlimCountTreeJ := .split 1 t_bn_p44_63 t_bn_p44_64

private theorem ok_bn_p44_65 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_63 ok_bn_p44_64

private def t_bn_p44_66 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩)))

private theorem ok_bn_p44_66 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_67 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41606996768306001⟩), (false, ⟨false, 28003868343098834⟩), (false, ⟨false, 21202304130495250⟩), (false, ⟨false, 20352108603919802⟩), (false, ⟨false, 20298971383508836⟩), (false, ⟨false, 20285687078406094⟩), (true, ⟨false, 56871612369319977⟩), (true, ⟨false, 43268483944112810⟩), (true, ⟨false, 36466919731509226⟩), (true, ⟨false, 35616724204933778⟩), (true, ⟨false, 35191626441646054⟩), (true, ⟨false, 35138489221235088⟩), (true, ⟨false, 35111920611029605⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43820220412483209⟩), (false, ⟨false, 29174374011231128⟩), (false, ⟨false, 25512912410918108⟩), (false, ⟨false, 23682181610761598⟩), (true, ⟨false, 58635819450534426⟩), (true, ⟨false, 43989973049282345⟩), (true, ⟨false, 40328511448969325⟩), (true, ⟨false, 38497780648812815⟩), (true, ⟨false, 38268939298793251⟩), (true, ⟨false, 38154518623783469⟩), (true, ⟨false, 38097308286278578⟩)], [], (.ownSingle 7)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_67 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_68 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p44_68 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_68 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_69 : SlimCountTreeJ := .split 2 t_bn_p44_67 t_bn_p44_68

private theorem ok_bn_p44_69 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_69 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_67 ok_bn_p44_68

private def t_bn_p44_70 : SlimCountTreeJ := .split 3 t_bn_p44_66 t_bn_p44_69

private theorem ok_bn_p44_70 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_66 ok_bn_p44_69

private def t_bn_p44_71 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43403692408134379⟩), (false, ⟨false, 29391196841134338⟩), (false, ⟨false, 25888072949384328⟩), (false, ⟨false, 24136511003509323⟩), (false, ⟨false, 23260730030571820⟩), (false, ⟨false, 23151257408954632⟩), (false, ⟨false, 23096521098146038⟩), (true, ⟨false, 59389144489553447⟩), (true, ⟨false, 45376648922553406⟩), (true, ⟨false, 41873525030803396⟩), (true, ⟨false, 40121963084928391⟩), (true, ⟨false, 39246182111990888⟩), (true, ⟨false, 38808291625522137⟩), (true, ⟨false, 38698819003904949⟩), (true, ⟨false, 38644082693096355⟩), (true, ⟨false, 38616714537692058⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 22704944177799802⟩), (false, ⟨false, 11352472088899901⟩), (false, ⟨false, 5676236044449950⟩), (false, ⟨false, 4257177033337462⟩), (false, ⟨false, 3547647527781218⟩), (false, ⟨false, 3525474730732585⟩), (true, ⟨false, 73661192250521856⟩), (true, ⟨false, 62308720161621955⟩), (true, ⟨false, 56632484117172004⟩), (true, ⟨false, 55922954611615760⟩), (true, ⟨false, 55745572235226699⟩), (true, ⟨false, 55701226641129433⟩), (true, ⟨false, 55690140242605116⟩)], [(false, ⟨false, 3415303645397191⟩), (false, ⟨false, 3387760874063342⟩), (false, ⟨false, 3380875181229880⟩), (false, ⟨false, 3377432334813149⟩), (false, ⟨false, 3376571623208966⟩), (true, ⟨false, 54506667200134350⟩), (true, ⟨false, 54210798939516658⟩), (true, ⟨false, 54136831874362235⟩), (true, ⟨false, 54099848341785023⟩), (true, ⟨false, 54081356575496417⟩), (true, ⟨false, 54072110692352114⟩), (true, ⟨false, 54067487750779963⟩), (true, ⟨false, 54065176279993887⟩), (true, ⟨false, 54064020544600849⟩), (false, ⟨false, 2954500170307845⟩), (false, ⟨false, 2951202737082054⟩), (true, ⟨false, 54051880808382572⟩), (true, ⟨false, 54048845874328002⟩), (true, ⟨false, 54047328407300717⟩), (true, ⟨false, 54046569673787075⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 23337718301277119⟩), (false, ⟨false, 11668859150638559⟩), (false, ⟨false, 5834429575319279⟩), (false, ⟨false, 5105125878404369⟩), (false, ⟨false, 4740474029946914⟩), (false, ⟨false, 4558148105718186⟩), (false, ⟨false, 4512566624661004⟩), (true, ⟨false, 73744393336987885⟩), (true, ⟨false, 62075534186349325⟩), (true, ⟨false, 59158319398689685⟩), (true, ⟨false, 57699712004859865⟩), (true, ⟨false, 56970408307944955⟩), (true, ⟨false, 56605756459487500⟩), (true, ⟨false, 56514593497373136⟩), (true, ⟨false, 56469012016315954⟩), (true, ⟨false, 56446221275787363⟩), (true, ⟨false, 56434825905523067⟩)], [(true, ⟨false, 55681307046796529⟩), (true, ⟨false, 55304547617433260⟩), (true, ⟨false, 55116167902751625⟩), (true, ⟨false, 55021978045410808⟩), (true, ⟨false, 54974883116740399⟩), (true, ⟨false, 54963109384572797⟩), (true, ⟨false, 54960165951530896⟩), (true, ⟨false, 54958694235009946⟩), (false, ⟨false, 4371548917640347⟩), (false, ⟨false, 4353921704262765⟩), (false, ⟨false, 4345108097573974⟩), (false, ⟨false, 4342904695901776⟩), (false, ⟨false, 4341802995065677⟩), (true, ⟨false, 54957582902197617⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 24423349918662727⟩), (false, ⟨false, 12211674959331363⟩), (false, ⟨false, 9158756219498522⟩), (false, ⟨false, 7632296849582101⟩), (false, ⟨false, 6869067164623891⟩), (false, ⟨false, 6678259743384338⟩), (false, ⟨false, 6630557888074450⟩), (false, ⟨false, 6606706960419506⟩), (false, ⟨false, 6594781496592034⟩), (true, ⟨false, 72162551638569524⟩), (true, ⟨false, 59950876679238160⟩), (true, ⟨false, 56897957939405319⟩), (true, ⟨false, 56516343096926213⟩), (true, ⟨false, 56420939386306436⟩), (true, ⟨false, 56373237530996548⟩)], [(true, ⟨false, 55833610292803438⟩), (true, ⟨false, 55563796673706883⟩), (true, ⟨false, 55428889864158606⟩), (true, ⟨false, 55361436459384467⟩), (true, ⟨false, 55344573108190932⟩), (true, ⟨false, 55336141432594165⟩), (true, ⟨false, 55331925594795781⟩), (true, ⟨false, 55329817675896589⟩), (true, ⟨false, 55327964498172958⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 21831582172183911⟩), (false, ⟨false, 10915791086091955⟩), (false, ⟨false, 5457895543045977⟩), (false, ⟨false, 2728947771522988⟩), (false, ⟨false, 2558388535802801⟩), (false, ⟨false, 2473108917942707⟩), (false, ⟨false, 2430469109012660⟩), (false, ⟨false, 2419809156780148⟩), (true, ⟨false, 72238257207894677⟩), (true, ⟨false, 61322466121802721⟩), (true, ⟨false, 55864570578756743⟩), (true, ⟨false, 54500096692995248⟩), (true, ⟨false, 53817859750114501⟩), (true, ⟨false, 53732580132254407⟩), (true, ⟨false, 53689940323324360⟩), (true, ⟨false, 53679280371091848⟩)], [(false, ⟨false, 2117333012182629⟩), (false, ⟨false, 1966094939883870⟩), (false, ⟨false, 1928285421809180⟩), (false, ⟨false, 1918833042290507⟩), (false, ⟨false, 1914106852531171⟩), (true, ⟨false, 52861129037246577⟩), (true, ⟨false, 52452053370323942⟩), (true, ⟨false, 52247515536862624⟩), (true, ⟨false, 52145246620131965⟩), (true, ⟨false, 52094112161766636⟩), (true, ⟨false, 52068544932583971⟩), (true, ⟨false, 52055761317992639⟩), (true, ⟨false, 52049369510696973⟩), (true, ⟨false, 52046173607049140⟩), (true, ⟨false, 52044575655225223⟩), (true, ⟨false, 52043776679313265⟩), (false, ⟨false, 1674843495964774⟩), (false, ⟨false, 1555211817681576⟩), (false, ⟨false, 1495395978539977⟩), (false, ⟨false, 1465488058969177⟩), (false, ⟨false, 1465020747725883⟩), (true, ⟨false, 51992617252950686⟩), (true, ⟨false, 51967037539769397⟩), (true, ⟨false, 51954247683178752⟩), (true, ⟨false, 51947852754883430⟩), (true, ⟨false, 51944655290735769⟩), (true, ⟨false, 51943056558661938⟩), (true, ⟨false, 51942257192625023⟩), (true, ⟨false, 51941857509606565⟩)], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p44_71 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_72 : SlimCountTreeJ := .split 1 t_bn_p44_70 t_bn_p44_71

private theorem ok_bn_p44_72 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_70 ok_bn_p44_71

private def t_bn_p44_73 : SlimCountTreeJ := .split 0 t_bn_p44_65 t_bn_p44_72

private theorem ok_bn_p44_73 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_73 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_9_eq pc_bn_p44_10_eq ok_bn_p44_65 ok_bn_p44_72

private def t_bn_p44_74 : SlimCountTreeJ := .split 3 t_bn_p44_58 t_bn_p44_73

private theorem ok_bn_p44_74 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_58 ok_bn_p44_73

private def t_bn_p44_75 : SlimCountTreeJ := .split 2 t_bn_p44_57 t_bn_p44_74

private theorem ok_bn_p44_75 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_57 ok_bn_p44_74

private def t_bn_p44_76 : SlimCountTreeJ := .split 1 t_bn_p44_54 t_bn_p44_75

private theorem ok_bn_p44_76 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_54 ok_bn_p44_75

private def t_bn_p44_77 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p44_77 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_77 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_78 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40725177393804754⟩), (false, ⟨false, 35634530219579159⟩), (false, ⟨false, 34361868426022760⟩), (false, ⟨false, 34202785701828210⟩), (false, ⟨false, 34123244339730935⟩), (false, ⟨false, 34103358999206616⟩), (true, ⟨false, 72359067042779409⟩), (true, ⟨false, 72040901594390309⟩), (true, ⟨false, 71961360232293034⟩), (true, ⟨false, 71941474891768715⟩)], [], .fast⟩, [], [6], 3, true⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81038354029650962⟩), (false, ⟨false, 74285157860513381⟩), (false, ⟨false, 72596858818228986⟩), (false, ⟨false, 72385821437943436⟩), (false, ⟨false, 72280302747800661⟩), (false, ⟨false, 72227543402729274⟩), (false, ⟨false, 72201163730193580⟩), (true, ⟨false, 99995460203606789⟩), (true, ⟨false, 98307161161322393⟩), (true, ⟨false, 97885086400751294⟩), (true, ⟨false, 97674049020465744⟩), (true, ⟨false, 97568530330322969⟩)], [(true, ⟨false, 97549338088097293⟩)], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_78 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨421804, 4000000⟩, lamU := ⟨527255, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_78 = true := by
  prawitz_kernel_rfl

private def pc_bn_p44_79 : ProbSlabCache :=
  { n := 13, pL := ⟨176, 400⟩, pU := ⟨177, 400⟩,
    massTbl := [(⟨false, 579406112071095⟩, ⟨false, 614107060989765⟩), (⟨false, 5978535712446596⟩, ⟨false, 6272664980109736⟩), (⟨false, 28471770971382414⟩, ⟨false, 29571134906231646⟩), (⟨false, 82861790853933520⟩, ⟨false, 85193031515571980⟩), (⟨false, 164423060326751655⟩, ⟨false, 167343454762730675⟩), (⟨false, 234911152556516007⟩, ⟨false, 236671457450147577⟩), (⟨false, 247941526852534944⟩, ⟨false, 248605524678645420⟩), (⟨false, 194811199669847904⟩, ⟨false, 197323667570046732⟩), (⟨false, 114799456948303413⟩, ⟨false, 117465098071407372⟩), (⟨false, 50110874064735770⟩, ⟨false, 51797016339409770⟩), (⟨false, 15749131848916752⟩, ⟨false, 16444972003722834⟩), (⟨false, 3374813967624996⟩, ⟨false, 3559836988983678⟩), (⟨false, 441939924331841⟩, ⟨false, 470920139798290⟩), (⟨false, 26710654767309⟩, ⟨false, 28752281733114⟩)],
    cumHiTbl := [⟨false, 614107060989765⟩, ⟨false, 6886772041099501⟩, ⟨false, 36457906947331147⟩, ⟨false, 121650938462903127⟩, ⟨false, 288994393225633802⟩, ⟨false, 525665850675781379⟩, ⟨false, 773607377528318039⟩, ⟨false, 968418577198167659⟩, ⟨false, 1083218034146472359⟩, ⟨false, 1133328908211208844⟩, ⟨false, 1149078040060125882⟩, ⟨false, 1152452854027751034⟩, ⟨false, 1152894793952082901⟩, ⟨false, 1152921504606850211⟩],
    cdfMidTbl := [⟨⟨false, 596523709212815⟩, ⟨false, 596523709212817⟩⟩, ⟨⟨false, 6720566889475927⟩, ⟨false, 6720566889475955⟩⟩, ⟨⟨false, 35737845314078317⟩, ⟨false, 35737845314078423⟩⟩, ⟨⟨false, 119760285375771879⟩, ⟨false, 119760285375772271⟩⟩, ⟨⟨false, 285643514356631984⟩, ⟨false, 285643514356633091⟩⟩, ⟨⟨false, 521442627767008643⟩, ⟨false, 521442627767011037⟩⟩, ⟨⟨false, 769726257994788647⟩, ⟨false, 769726257994792757⟩⟩, ⟨⟨false, 965798118107554427⟩, ⟨false, 965798118107560253⟩⟩, ⟨⟨false, 1081927927872329948⟩, ⟨false, 1081927927872337061⟩⟩, ⟨⟨false, 1132877247841215858⟩, ⟨false, 1132877247841223686⟩⟩, ⟨⟨false, 1148971305961141358⟩, ⟨false, 1148971305961149472⟩⟩, ⟨⟨false, 1152437567411009354⟩, ⟨false, 1152437567411017546⟩⟩, ⟨⟨false, 1152893790487744403⟩, ⟨false, 1152893790487752608⟩⟩, ⟨⟨false, 1152921504606843950⟩, ⟨false, 1152921504606852157⟩⟩] }

private theorem pc_bn_p44_79_eq :
    pc_bn_p44_79 = buildProbSlabCache spec_bn_p44.n ⟨176, 400⟩ ⟨177, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p44_80 : ProbSlabCache :=
  { n := 13, pL := ⟨177, 400⟩, pU := ⟨178, 400⟩,
    massTbl := [(⟨false, 546523096664190⟩, ⟨false, 579406112071097⟩), (⟨false, 5696641647211411⟩, ⟨false, 5978535712446622⟩), (⟨false, 27405465221719806⟩, ⟨false, 28471770971382570⟩), (⟨false, 80570421777968980⟩, ⟨false, 82861790853933806⟩), (⟨false, 161503773383766385⟩, ⟨false, 164423060326752370⟩), (⟨false, 233089229694408516⟩, ⟨false, 234911152556517294⟩), (⟨false, 248605524678643704⟩, ⟨false, 249188485799429748⟩), (⟨false, 197323667570045016⟩, ⟨false, 199799776902245520⟩), (⟨false, 117465098071406085⟩, ⟨false, 120149865839863431⟩), (⟨false, 51797016339409055⟩, ⟨false, 53520210509249055⟩), (⟨false, 16444972003722548⟩, ⟨false, 17165040487651056⟩), (⟨false, 3559836988983522⟩, ⟨false, 3753534652090782⟩), (⟨false, 470920139798264⟩, ⟨false, 501598474528645⟩), (⟨false, 28752281733113⟩, ⟨false, 30937120050624⟩)],
    cumHiTbl := [⟨false, 579406112071097⟩, ⟨false, 6557941824517719⟩, ⟨false, 35029712795900289⟩, ⟨false, 117891503649834095⟩, ⟨false, 282314563976586465⟩, ⟨false, 517225716533103759⟩, ⟨false, 765831241211749179⟩, ⟨false, 963154908781795911⟩, ⟨false, 1080620006853203283⟩, ⟨false, 1132417023192613053⟩, ⟨false, 1148861995196335887⟩, ⟨false, 1152421832185319565⟩, ⟨false, 1152892752325117855⟩, ⟨false, 1152921504606850969⟩],
    cdfMidTbl := [⟨⟨false, 562742935483092⟩, ⟨false, 562742935483094⟩⟩, ⟨⟨false, 6398829783245952⟩, ⟨false, 6398829783245967⟩⟩, ⟨⟨false, 34333357841077152⟩, ⟨false, 34333357841077245⟩⟩, ⟨⟨false, 116044468002748142⟩, ⟨false, 116044468002748521⟩⟩, ⟨⟨false, 279007637145406312⟩, ⟨false, 279007637145407406⟩⟩, ⟨⟨false, 513015423846886246⟩, ⟨false, 513015423846888627⟩⟩, ⟨⟨false, 761922582735351466⟩, ⟨false, 761922582735355563⟩⟩, ⟨⟨false, 960488967916036702⟩, ⟨false, 960488967916042515⟩⟩, ⟨⟨false, 1079294136577513714⟩, ⟨false, 1079294136577522101⟩⟩, ⟨⟨false, 1131948112700890199⟩, ⟨false, 1131948112700899301⟩⟩, ⟨⟨false, 1148750055643630583⟩, ⟨false, 1148750055643639971⟩⟩, ⟨⟨false, 1152405636692459669⟩, ⟨false, 1152405636692469135⟩⟩, ⟨⟨false, 1152891678367491244⟩, ⟨false, 1152891678367500736⟩⟩, ⟨⟨false, 1152921504606840632⟩, ⟨false, 1152921504606850125⟩⟩] }

private theorem pc_bn_p44_80_eq :
    pc_bn_p44_80 = buildProbSlabCache spec_bn_p44.n ⟨177, 400⟩ ⟨178, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_81 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45703484446538931⟩), (false, ⟨false, 37293861666736145⟩), (false, ⟨false, 33089050276834752⟩), (false, ⟨false, 32037847429359404⟩), (false, ⟨false, 31775046717490567⟩), (false, ⟨false, 31709346539523357⟩), (false, ⟨false, 31676496450539752⟩), (true, ⟨false, 59500698364579400⟩), (true, ⟨false, 51091075584776614⟩), (true, ⟨false, 46886264194875221⟩), (true, ⟨false, 45835061347399873⟩), (true, ⟨false, 45309459923662199⟩), (true, ⟨false, 45276609834678594⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33205435971532972⟩), (false, ⟨false, 24904076978649729⟩), (false, ⟨false, 22828737230428918⟩), (false, ⟨false, 21791067356318512⟩), (false, ⟨false, 21272232419263309⟩), (false, ⟨false, 21256018827480333⟩), (true, ⟨false, 71998746839585360⟩), (true, ⟨false, 67848067343143738⟩), (true, ⟨false, 65772727594922927⟩), (true, ⟨false, 65253892657867724⟩), (true, ⟨false, 64994475189340123⟩), (true, ⟨false, 64864766455076322⟩), (true, ⟨false, 64832339271510372⟩), (true, ⟨false, 64816125679727397⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 7330406], [0, 0, 0, 7164482], [0, 0, 0, 6998559], [0, 0, 0, 6832635], [0, 0, 0, 6666711]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p44_81 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_79 spec_bn_p44 6
      { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_81 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_82 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44114383093358983⟩), (false, ⟨false, 36128367237972350⟩), (false, ⟨false, 32135359310279034⟩), (false, ⟨false, 30138855346432376⟩), (false, ⟨false, 29140603364509047⟩), (false, ⟨false, 29078212615638838⟩), (true, ⟨false, 57519499182368978⟩), (true, ⟨false, 49533483326982345⟩), (true, ⟨false, 45540475399289029⟩), (true, ⟨false, 43543971435442371⟩), (true, ⟨false, 42545719453519042⟩), (true, ⟨false, 42296156458038209⟩), (true, ⟨false, 42233765709168001⟩), (true, ⟨false, 42218168021950449⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 31528391728239157⟩), (false, ⟨false, 23646293796179367⟩), (false, ⟨false, 19705244830149472⟩), (false, ⟨false, 18719982588641998⟩), (false, ⟨false, 18658403698547780⟩), (true, ⟨false, 70105490547488804⟩), (true, ⟨false, 62223392615429014⟩), (true, ⟨false, 61730761494675277⟩), (true, ⟨false, 61484445934298408⟩), (true, ⟨false, 61469051211774853⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 7342583], [0, 0, 0, 7176919], [0, 0, 0, 7011255], [0, 0, 0, 6845591], [0, 0, 0, 6679927]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 27397582349938219⟩), (false, ⟨false, 13698791174969109⟩), (false, ⟨false, 6849395587484554⟩), (false, ⟨false, 3424697793742277⟩), (false, ⟨false, 2568523345306707⟩), (false, ⟨false, 2354479733197814⟩), (false, ⟨false, 2327724281684202⟩), (true, ⟨false, 72154594931377507⟩), (true, ⟨false, 58455803756408397⟩), (true, ⟨false, 51606408168923842⟩), (true, ⟨false, 48181710375181565⟩), (true, ⟨false, 47967666763072672⟩), (true, ⟨false, 47860644957018226⟩), (true, ⟨false, 47833889505504614⟩)], [(true, ⟨false, 47449279889996448⟩), (true, ⟨false, 47256975082242365⟩), (true, ⟨false, 47208898880303844⟩), (true, ⟨false, 47196879829819213⟩), (true, ⟨false, 47190870304576898⟩), (true, ⟨false, 47187865541955740⟩), (true, ⟨false, 47186363160645161⟩), (true, ⟨false, 47185611969989872⟩), (true, ⟨false, 47184426130444681⟩), (true, ⟨false, 47183833210672085⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))))

private theorem ok_bn_p44_82 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_80 spec_bn_p44 6
      { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_83 : SlimCountTreeJ := .split 0 t_bn_p44_81 t_bn_p44_82

private theorem ok_bn_p44_83 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_83 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨176, 400⟩, pU := ⟨177, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨177, 400⟩, pU := ⟨178, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_79_eq pc_bn_p44_80_eq ok_bn_p44_81 ok_bn_p44_82

private def t_bn_p44_84 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40144621818397792⟩), (false, ⟨false, 35126544091098068⟩), (false, ⟨false, 33872024659273137⟩), (false, ⟨false, 33244764943360671⟩), (false, ⟨false, 33087950014382554⟩), (false, ⟨false, 33009542549893496⟩), (false, ⟨false, 32970338817648967⟩), (true, ⟨false, 75411268062081781⟩), (true, ⟨false, 74784008346169315⟩), (true, ⟨false, 74627193417191198⟩), (true, ⟨false, 74548785952702140⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39319508274957442⟩), (false, ⟨false, 34404569740587761⟩), (false, ⟨false, 31947100473402921⟩), (false, ⟨false, 31870304558803394⟩), (true, ⟨false, 74195102494260782⟩), (true, ⟨false, 72966367860668361⟩), (true, ⟨false, 72927969903368597⟩), (true, ⟨false, 72908770924718715⟩)], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p44_84 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_84 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_85 : SlimCountTreeJ := .split 3 t_bn_p44_83 t_bn_p44_84

private theorem ok_bn_p44_85 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_85 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_83 ok_bn_p44_84

private def t_bn_p44_86 : SlimCountTreeJ := .split 1 t_bn_p44_78 t_bn_p44_85

private theorem ok_bn_p44_86 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_86 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨421804, 4000000⟩, lamU := ⟨527255, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_78 ok_bn_p44_85

private def t_bn_p44_87 : SlimCountTreeJ := .split 2 t_bn_p44_77 t_bn_p44_86

private theorem ok_bn_p44_87 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_77 ok_bn_p44_86

private def t_bn_p44_88 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p44_88 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_89 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42773611800721012⟩), (false, ⟨false, 37426910325630885⟩), (false, ⟨false, 37092741483437752⟩), (false, ⟨false, 37009199272889468⟩), (false, ⟨false, 36967428167615326⟩), (true, ⟨false, 95445520429584552⟩), (true, ⟨false, 84752117479404299⟩), (true, ⟨false, 79405416004314172⟩), (true, ⟨false, 76732065266769109⟩), (true, ⟨false, 75395389897996577⟩), (true, ⟨false, 75061221055803444⟩), (true, ⟨false, 74977678845255160⟩), (true, ⟨false, 74935907739981018⟩), (true, ⟨false, 74915022187343947⟩)], [(true, ⟨false, 74904370351538565⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45322006225711495⟩), (false, ⟨false, 42489380836604526⟩), (false, ⟨false, 41073068142051042⟩), (false, ⟨false, 40718989968412671⟩), (false, ⟨false, 40541950881593485⟩), (false, ⟨false, 40519820995741086⟩), (true, ⟨false, 98926557891550262⟩), (true, ⟨false, 87596056335122388⟩), (true, ⟨false, 81930805556908451⟩), (true, ⟨false, 79098180167801482⟩), (true, ⟨false, 78744101994163111⟩), (true, ⟨false, 78655582450753518⟩), (true, ⟨false, 78633452564901119⟩)], [], .fast⟩, [], [6], 3, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_89 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨421804, 4000000⟩, lamU := ⟨527255, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_89 = true := by
  prawitz_kernel_rfl

private def pc_bn_p44_90 : ProbSlabCache :=
  { n := 13, pL := ⟨178, 400⟩, pU := ⟨179, 400⟩,
    massTbl := [(⟨false, 515370327615003⟩, ⟨false, 546523096664191⟩), (⟨false, 5426546390769725⟩, ⟨false, 5696641647211437⟩), (⟨false, 26371542188627532⟩, ⟨false, 27405465221719884⟩), (⟨false, 78319104931233166⟩, ⟨false, 80570421777969266⟩), (⟨false, 158587327858492390⟩, ⟨false, 161503773383767100⟩), (⟨false, 231207407402743629⟩, ⟨false, 233089229694409803⟩), (⟨false, 249188485799428032⟩, ⟨false, 249690050830113036⟩), (⟨false, 199799776902243804⟩, ⟨false, 202237642980047532⟩), (⟨false, 120149865839862144⟩, ⟨false, 122852504841951456⟩), (⟨false, 53520210509248340⟩, ⟨false, 55280538880617050⟩), (⟨false, 17165040487650770⟩, ⟨false, 17909894044579966⟩), (⟨false, 3753534652090704⟩, ⟨false, 3956237392817580⟩), (⟨false, 501598474528632⟩, ⟨false, 534062212152599⟩), (⟨false, 30937120050622⟩, ⟨false, 33274325087127⟩)],
    cumHiTbl := [⟨false, 546523096664191⟩, ⟨false, 6243164743875628⟩, ⟨false, 33648629965595512⟩, ⟨false, 114219051743564778⟩, ⟨false, 275722825127331878⟩, ⟨false, 508812054821741681⟩, ⟨false, 758000540621171429⟩, ⟨false, 957800317523416949⟩, ⟨false, 1077950183363280380⟩, ⟨false, 1131470393872529435⟩, ⟨false, 1148635434360180491⟩, ⟨false, 1152388969012271273⟩, ⟨false, 1152890567486799918⟩, ⟨false, 1152921504606850542⟩],
    cdfMidTbl := [⟨⟨false, 530735759100959⟩, ⟨false, 530735759100961⟩⟩, ⟨⟨false, 6090881713926135⟩, ⟨false, 6090881713926163⟩⟩, ⟨⟨false, 32975379761861871⟩, ⟨false, 32975379761861977⟩⟩, ⟨⟨false, 112415126815468811⟩, ⟨false, 112415126815469203⟩⟩, ⟨⟨false, 272460215405410366⟩, ⟨false, 272460215405411473⟩⟩, ⟨⟨false, 504615912759578668⟩, ⟨false, 504615912759581062⟩⟩, ⟨⟨false, 754065375379407568⟩, ⟨false, 754065375379411678⟩⟩, ⟨⟨false, 955088982953399056⟩, ⟨false, 955088982953406598⟩⟩, ⟨⟨false, 1076588014393436593⟩, ⟨false, 1076588014393445422⟩⟩, ⟨⟨false, 1130983743292474548⟩, ⟨false, 1130983743292484807⟩⟩, ⟨⟨false, 1148518077574151046⟩, ⟨false, 1148518077574161591⟩⟩, ⟨⟨false, 1152371816957626404⟩, ⟨false, 1152371816957637027⟩⟩, ⟨⟨false, 1152889418522675570⟩, ⟨false, 1152889418522686219⟩⟩, ⟨⟨false, 1152921504606843404⟩, ⟨false, 1152921504606854054⟩⟩] }

private theorem pc_bn_p44_90_eq :
    pc_bn_p44_90 = buildProbSlabCache spec_bn_p44.n ⟨178, 400⟩ ⟨179, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p44_91 : ProbSlabCache :=
  { n := 13, pL := ⟨179, 400⟩, pU := ⟨180, 400⟩,
    massTbl := [(⟨false, 485863979835082⟩, ⟨false, 515370327615004⟩), (⟨false, 5167825967336786⟩, ⟨false, 5426546390769751⟩), (⟨false, 25369327476016914⟩, ⟨false, 26371542188627688⟩), (⟨false, 76107982428050716⟩, ⟨false, 78319104931233738⟩), (⟨false, 155675418602831270⟩, ⟨false, 158587327858493820⟩), (⟨false, 229267434669624351⟩, ⟨false, 231207407402744916⟩), (⟨false, 249690050830111320⟩, ⟨false, 250109928730500696⟩), (⟨false, 202237642980045816⟩, ⟨false, 204635396234046492⟩), (⟨false, 122852504841950169⟩, ⟨false, 125571720416347062⟩), (⟨false, 55280538880616335⟩, ⟨false, 57078054734703145⟩), (⟨false, 17909894044579680⟩, ⟨false, 18680090640448380⟩), (⟨false, 3956237392817424⟩, ⟨false, 4168284688364472⟩), (⟨false, 534062212152586⟩, ⟨false, 568402457504258⟩), (⟨false, 33274325087125⟩, ⟨false, 35773581241526⟩)],
    cumHiTbl := [⟨false, 515370327615004⟩, ⟨false, 5941916718384755⟩, ⟨false, 32313458907012443⟩, ⟨false, 110632563838246181⟩, ⟨false, 269219891696740001⟩, ⟨false, 500427299099484917⟩, ⟨false, 750117349929597953⟩, ⟨false, 952354992909645485⟩, ⟨false, 1075207497751596941⟩, ⟨false, 1130488036632213991⟩, ⟨false, 1148397930676793957⟩, ⟨false, 1152354168069611537⟩, ⟨false, 1152888230281764136⟩, ⟨false, 1152921504606851263⟩],
    cdfMidTbl := [⟨⟨false, 500416443514925⟩, ⟨false, 500416443514927⟩⟩, ⟨⟨false, 5796206787923450⟩, ⟨false, 5796206787923465⟩⟩, ⟨⟨false, 31662720170816750⟩, ⟨false, 31662720170816843⟩⟩, ⟨⟨false, 108871232150443206⟩, ⟨false, 108871232150443585⟩⟩, ⟨⟨false, 266001933968390206⟩, ⟨false, 266001933968391300⟩⟩, ⟨⟨false, 496246513366933201⟩, ⟨false, 496246513366935582⟩⟩, ⟨⟨false, 746156729554617253⟩, ⟨false, 746156729554621350⟩⟩, ⟨⟨false, 949598379467041033⟩, ⟨false, 949598379467046846⟩⟩, ⟨⟨false, 1073808502457788684⟩, ⟨false, 1073808502457797071⟩⟩, ⟨⟨false, 1129983148657938304⟩, ⟨false, 1129983148657947406⟩⟩, ⟨⟨false, 1148274938214268022⟩, ⟨false, 1148274938214277410⟩⟩, ⟨⟨false, 1152336009612364748⟩, ⟨false, 1152336009612374214⟩⟩, ⟨⟨false, 1152887001536747479⟩, ⟨false, 1152887001536756971⟩⟩, ⟨⟨false, 1152921504606842264⟩, ⟨false, 1152921504606851757⟩⟩] }

private theorem pc_bn_p44_91_eq :
    pc_bn_p44_91 = buildProbSlabCache spec_bn_p44.n ⟨179, 400⟩ ⟨180, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p44_92 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46175822160714111⟩), (false, ⟨false, 37701269997764034⟩), (false, ⟨false, 33463993916288995⟩), (false, ⟨false, 32404674895920235⟩), (false, ⟨false, 32139845140828045⟩), (false, ⟨false, 32007430263281950⟩), (false, ⟨false, 31974326543895426⟩), (true, ⟨false, 59192833376989954⟩), (true, ⟨false, 50718281214039877⟩), (true, ⟨false, 46481005132564838⟩), (true, ⟨false, 45421686112196078⟩), (true, ⟨false, 45156856357103888⟩), (true, ⟨false, 45024441479557793⟩), (true, ⟨false, 44958234040784745⟩), (true, ⟨false, 44925130321398221⟩), (true, ⟨false, 44908578461704959⟩)], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 26381578956801886⟩), (false, ⟨false, 13190789478400943⟩), (false, ⟨false, 6595394739200471⟩), (false, ⟨false, 3297697369600235⟩), (false, ⟨false, 1648848684800117⟩), (false, ⟨false, 1236636513600087⟩), (false, ⟨false, 1030530428000072⟩), (false, ⟨false, 1017648797650071⟩), (true, ⟨false, 70891596357128622⟩), (true, ⟨false, 57700806878727679⟩), (true, ⟨false, 51105412139527207⟩), (true, ⟨false, 47807714769926971⟩), (true, ⟨false, 46158866085126853⟩), (true, ⟨false, 45952759999526838⟩), (true, ⟨false, 45901233478126834⟩), (true, ⟨false, 45875470217426832⟩), (true, ⟨false, 45862588587076831⟩)], [(false, ⟨false, 763236598237553⟩), (false, ⟨false, 755286217005911⟩), (false, ⟨false, 751311026390090⟩), (false, ⟨false, 749323431082180⟩), (false, ⟨false, 748826532255202⟩), (false, ⟨false, 748578082841713⟩), (true, ⟨false, 45524445790389307⟩), (true, ⟨false, 45355374392045545⟩), (true, ⟨false, 45270838692873664⟩), (true, ⟨false, 45228570843287723⟩), (true, ⟨false, 45207436918494753⟩), (true, ⟨false, 45196869956098268⟩), (true, ⟨false, 45191586474900025⟩), (true, ⟨false, 45188944734300904⟩), (true, ⟨false, 45187623864001343⟩), (true, ⟨false, 45186963428851563⟩), (true, ⟨false, 45186633211276673⟩), (false, ⟨false, 655005822486498⟩), (false, ⟨false, 608219692308891⟩), (false, ⟨false, 584826627220087⟩), (false, ⟨false, 573130094675685⟩), (false, ⟨false, 571668028107634⟩), (false, ⟨false, 570936994823609⟩), (false, ⟨false, 570571478181596⟩), (false, ⟨false, 570388719860590⟩), (true, ⟨false, 45144344723092301⟩), (true, ⟨false, 45123200479000115⟩), (true, ⟨false, 45112628356954022⟩), (true, ⟨false, 45107342295930976⟩), (true, ⟨false, 45104699265419453⟩), (true, ⟨false, 45103377750163691⟩), (true, ⟨false, 45102716992535810⟩), (true, ⟨false, 45102386613721870⟩), (true, ⟨false, 45102221424314900⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34138895686378730⟩), (false, ⟨false, 20153952351752113⟩), (false, ⟨false, 13161480684438804⟩), (false, ⟨false, 9665244850782150⟩), (false, ⟨false, 7917126933953823⟩), (false, ⟨false, 7043067975539659⟩), (false, ⟨false, 6606038496332577⟩), (false, ⟨false, 6387523756729036⟩), (false, ⟨false, 6278266386927266⟩), (false, ⟨false, 6223637702026381⟩), (true, ⟨false, 65911823757037703⟩), (true, ⟨false, 51926880422411086⟩), (true, ⟨false, 44934408755097777⟩), (true, ⟨false, 41438172921441123⟩), (true, ⟨false, 39690055004612796⟩), (true, ⟨false, 38815996046198632⟩), (true, ⟨false, 38378966566991550⟩), (true, ⟨false, 38160451827388009⟩), (true, ⟨false, 38051194457586239⟩), (true, ⟨false, 37996565772685354⟩), (true, ⟨false, 37982908601460132⟩)], [(false, ⟨false, 6196323359575938⟩), (false, ⟨false, 6182666188350717⟩), (false, ⟨false, 6175837602738106⟩), (false, ⟨false, 6172423309931801⟩), (false, ⟨false, 6170716163528648⟩), (false, ⟨false, 6169862590327072⟩), (false, ⟨false, 6169435803726284⟩), (false, ⟨false, 6169222410425890⟩), (false, ⟨false, 6169115713775693⟩), (false, ⟨false, 6169062365450594⟩), (false, ⟨false, 6169035691288045⟩), (false, ⟨false, 6169022354206770⟩), (true, ⟨false, 37962422844622300⟩), (true, ⟨false, 37952179966203384⟩), (true, ⟨false, 37947058526993926⟩), (true, ⟨false, 37944497807389197⟩), (true, ⟨false, 37943217447586833⟩), (true, ⟨false, 37942577267685651⟩), (true, ⟨false, 37942257177735060⟩), (true, ⟨false, 37942097132759764⟩), (true, ⟨false, 37942017110272116⟩), (true, ⟨false, 37941977099028292⟩), (true, ⟨false, 37941957093406380⟩), (true, ⟨false, 37941947090595424⟩), (false, ⟨false, 6169015685666133⟩), (false, ⟨false, 6169012351395814⟩), (false, ⟨false, 6169010684260655⟩), (false, ⟨false, 6169009850693075⟩), (false, ⟨false, 6169009433909285⟩), (false, ⟨false, 6169009225517390⟩), (false, ⟨false, 6169009121321443⟩), (false, ⟨false, 6169009069223469⟩), (false, ⟨false, 6169009043174482⟩), (false, ⟨false, 6169009030149989⟩), (false, ⟨false, 6169009023637742⟩), (false, ⟨false, 6169009020381619⟩), (true, ⟨false, 37941942089189946⟩), (true, ⟨false, 37941939588487207⟩), (true, ⟨false, 37941938338135838⟩), (true, ⟨false, 37941937712960153⟩), (true, ⟨false, 37941937400372311⟩), (true, ⟨false, 37941937244078390⟩), (true, ⟨false, 37941937165931429⟩), (true, ⟨false, 37941937126857949⟩), (true, ⟨false, 37941937107321209⟩), (true, ⟨false, 37941937097552839⟩), (true, ⟨false, 37941937092668654⟩), (true, ⟨false, 37941937090226561⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 2, true⟩)))))))

private theorem ok_bn_p44_92 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_90 spec_bn_p44 6
      { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_92 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_93 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52160818141005271⟩), (false, ⟨false, 47053712736969764⟩), (false, ⟨false, 44500160034952011⟩), (false, ⟨false, 43223383683943134⟩), (false, ⟨false, 42904189596190915⟩), (false, ⟨false, 42744592552314805⟩), (false, ⟨false, 42724642921830291⟩), (true, ⟨false, 63689540658918654⟩), (true, ⟨false, 58582435254883147⟩), (true, ⟨false, 56028882552865394⟩), (true, ⟨false, 55390494377360955⟩), (true, ⟨false, 55071300289608736⟩), (true, ⟨false, 54911703245732626⟩), (true, ⟨false, 54831904723794571⟩), (true, ⟨false, 54792005462825544⟩), (true, ⟨false, 54772055832341030⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35682746444337175⟩), (false, ⟨false, 20939578079752450⟩), (false, ⟨false, 13567993897460088⟩), (false, ⟨false, 9882201806313907⟩), (false, ⟨false, 8960753783527361⟩), (false, ⟨false, 8946356158171321⟩), (true, ⟨false, 67220940479372184⟩), (true, ⟨false, 52477772114787459⟩), (true, ⟨false, 45106187932495097⟩), (true, ⟨false, 41420395841348916⟩), (true, ⟨false, 40498947818562370⟩), (true, ⟨false, 40441357317138210⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p44_93 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_91 spec_bn_p44 6
      { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_94 : SlimCountTreeJ := .split 0 t_bn_p44_92 t_bn_p44_93

private theorem ok_bn_p44_94 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_94 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨178, 400⟩, pU := ⟨179, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨179, 400⟩, pU := ⟨180, 400⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_90_eq pc_bn_p44_91_eq ok_bn_p44_92 ok_bn_p44_93

private def t_bn_p44_95 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_95 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_95 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_96 : SlimCountTreeJ := .split 3 t_bn_p44_94 t_bn_p44_95

private theorem ok_bn_p44_96 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_96 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_94 ok_bn_p44_95

private def t_bn_p44_97 : SlimCountTreeJ := .split 1 t_bn_p44_89 t_bn_p44_96

private theorem ok_bn_p44_97 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨421804, 4000000⟩, lamU := ⟨527255, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨527255, 4000000⟩, lamU := ⟨632706, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_89 ok_bn_p44_96

private def t_bn_p44_98 : SlimCountTreeJ := .split 2 t_bn_p44_88 t_bn_p44_97

private theorem ok_bn_p44_98 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_98 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_88 ok_bn_p44_97

private def t_bn_p44_99 : SlimCountTreeJ := .split 0 t_bn_p44_87 t_bn_p44_98

private theorem ok_bn_p44_99 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_99 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_9_eq pc_bn_p44_10_eq ok_bn_p44_87 ok_bn_p44_98

private def t_bn_p44_100 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p44_100 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_100 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_101 : SlimCountTreeJ := .split 3 t_bn_p44_99 t_bn_p44_100

private theorem ok_bn_p44_101 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_101 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_99 ok_bn_p44_100

private def t_bn_p44_102 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 69312914377703146⟩), (false, ⟨false, 54231499955211439⟩), (false, ⟨false, 46690792743965585⟩), (false, ⟨false, 45748204342559853⟩), (false, ⟨false, 45718748455015923⟩), (true, ⟨false, 30162828844983414⟩), (true, ⟨false, 15081414422491707⟩), (true, ⟨false, 7540707211245853⟩), (true, ⟨false, 5655530408434389⟩), (true, ⟨false, 4712942007028657⟩), (true, ⟨false, 4241647806325791⟩), (true, ⟨false, 4226919862553826⟩)], [(false, ⟨false, 44897665589728899⟩), (false, ⟨false, 44487124157085387⟩), (false, ⟨false, 44281853440763631⟩), (false, ⟨false, 44179218082602753⟩), (false, ⟨false, 44127900403522314⟩), (false, ⟨false, 44102241563982094⟩), (false, ⟨false, 44089412144211984⟩), (false, ⟨false, 44082997434326929⟩), (false, ⟨false, 44079790079384402⟩), (false, ⟨false, 44078186401913138⟩), (false, ⟨false, 44058936007892851⟩), (false, ⟨false, 44049310810882707⟩), (false, ⟨false, 44044498212377635⟩), (false, ⟨false, 44043295062751367⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 55866364564879180⟩), (false, ⟨false, 40983210793346167⟩), (false, ⟨false, 37262422350462914⟩), (false, ⟨false, 36332225239742100⟩), (false, ⟨false, 35867126684381693⟩), (false, ⟨false, 35634577406701490⟩), (false, ⟨false, 35576440087281439⟩), (false, ⟨false, 35547371427571413⟩), (false, ⟨false, 35532837097716400⟩), (true, ⟨false, 43609378657807381⟩), (true, ⟨false, 28726224886274368⟩), (true, ⟨false, 25005436443391115⟩), (true, ⟨false, 23145042221949488⟩), (true, ⟨false, 22214845111228675⟩), (true, ⟨false, 21749746555868268⟩), (true, ⟨false, 21633471917028166⟩), (true, ⟨false, 21618937587173153⟩)], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58700307424294853⟩), (false, ⟨false, 42630546365236769⟩), (false, ⟨false, 40621826232854508⟩), (false, ⟨false, 39617466166663378⟩), (false, ⟨false, 39366376150115595⟩), (false, ⟨false, 39303603645978649⟩), (false, ⟨false, 39272217393910176⟩), (false, ⟨false, 39256524267875940⟩), (true, ⟨false, 45682965186437829⟩), (true, ⟨false, 29613204127379745⟩), (true, ⟨false, 25595763862615224⟩), (true, ⟨false, 24591403796424093⟩), (true, ⟨false, 24340313779876310⟩), (true, ⟨false, 24277541275739364⟩), (true, ⟨false, 24246155023670891⟩)], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_102 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_102 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_103 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [3], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_103 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_103 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_104 : SlimCountTreeJ := .split 3 t_bn_p44_102 t_bn_p44_103

private theorem ok_bn_p44_104 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_104 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_102 ok_bn_p44_103

private def t_bn_p44_105 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42242204007183618⟩), (false, ⟨false, 27677317500062574⟩), (false, ⟨false, 25856706686672443⟩), (false, ⟨false, 24946401279977378⟩), (false, ⟨false, 24491248576629845⟩), (false, ⟨false, 24263672224956079⟩), (false, ⟨false, 24149884049119196⟩), (true, ⟨false, 57233539215502943⟩), (true, ⟨false, 42668652708381899⟩), (true, ⟨false, 39027431081601638⟩), (true, ⟨false, 38799854729927871⟩), (true, ⟨false, 38686066554090988⟩), (true, ⟨false, 38671843032111377⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 38785655609338943⟩), (false, ⟨false, 26468898637877719⟩), (false, ⟨false, 20310520152147107⟩), (false, ⟨false, 17231330909281801⟩), (false, ⟨false, 15691736287849148⟩), (false, ⟨false, 15643623955929377⟩), (false, ⟨false, 15619567789969492⟩), (true, ⟨false, 54961727351888163⟩), (true, ⟨false, 42644970380426939⟩), (true, ⟨false, 36486591894696327⟩), (true, ⟨false, 33407402651831021⟩), (true, ⟨false, 31867808030398368⟩), (true, ⟨false, 31675358702719286⟩), (true, ⟨false, 31579134038879745⟩), (true, ⟨false, 31567105955899802⟩)], [(false, ⟨false, 14885854728192993⟩), (false, ⟨false, 14702426462748868⟩), (false, ⟨false, 14610712330026806⟩), (false, ⟨false, 14564855263665775⟩), (false, ⟨false, 14541926730485259⟩), (false, ⟨false, 14530462463895001⟩), (false, ⟨false, 14524730330599872⟩), (false, ⟨false, 14521864263952308⟩), (false, ⟨false, 14520431230628526⟩), (false, ⟨false, 14519714713966635⟩), (false, ⟨false, 14519356455635689⟩), (true, ⟨false, 30947659682432758⟩), (true, ⟨false, 30637936545699236⟩), (true, ⟨false, 30483074977332475⟩), (true, ⟨false, 30405644193149095⟩), (true, ⟨false, 30366928801057405⟩), (true, ⟨false, 30347571105011560⟩), (true, ⟨false, 30337892256988637⟩), (true, ⟨false, 30333052832977176⟩), (true, ⟨false, 30330633120971445⟩), (true, ⟨false, 30329423264968580⟩), (true, ⟨false, 30328818336967147⟩), (true, ⟨false, 30328515872966431⟩), (false, ⟨false, 14335749061026092⟩), (false, ⟨false, 14243945363721293⟩), (false, ⟨false, 14198043515068894⟩), (false, ⟨false, 14175092590742694⟩), (false, ⟨false, 14163617128579594⟩), (false, ⟨false, 14157879397498044⟩), (false, ⟨false, 14155010531957269⟩), (false, ⟨false, 14153576099186882⟩), (false, ⟨false, 14152858882801688⟩), (false, ⟨false, 14152500274609091⟩), (false, ⟨false, 14152320970512793⟩), (false, ⟨false, 14152231318464644⟩), (true, ⟨false, 30328364640966073⟩), (true, ⟨false, 30328289024965894⟩), (true, ⟨false, 30328251216965804⟩), (true, ⟨false, 30328232312965759⟩), (true, ⟨false, 30328222860965737⟩), (true, ⟨false, 30328218134965726⟩), (true, ⟨false, 30328215771965720⟩), (true, ⟨false, 30328214590465717⟩), (true, ⟨false, 30328213999715716⟩), (true, ⟨false, 30328213704340715⟩), (true, ⟨false, 30328213556653215⟩), (true, ⟨false, 30328213482809465⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 40699933540847409⟩), (false, ⟨false, 26938564884113576⟩), (false, ⟨false, 23498222719930117⟩), (false, ⟨false, 22638137178884252⟩), (false, ⟨false, 22530626486253519⟩), (true, ⟨false, 55208879542950378⟩), (true, ⟨false, 41447510886216545⟩), (true, ⟨false, 38007168722033086⟩), (true, ⟨false, 37147083180987221⟩), (true, ⟨false, 36717040410464289⟩), (true, ⟨false, 36609529717833556⟩), (true, ⟨false, 36596090881254714⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 28660046960397638⟩), (false, ⟨false, 14330023480198819⟩), (false, ⟨false, 14106116863320712⟩), (false, ⟨false, 13994163554881658⟩), (false, ⟨false, 13938186900662131⟩), (true, ⟨false, 70815696262288923⟩), (true, ⟨false, 63650684522189513⟩), (true, ⟨false, 60068178652139808⟩), (true, ⟨false, 59620365418383595⟩), (true, ⟨false, 59508412109944541⟩), (true, ⟨false, 59452435455725014⟩)], [(true, ⟨false, 59384869884811600⟩), (true, ⟨false, 59351087099354893⟩), (true, ⟨false, 59334195706626540⟩), (true, ⟨false, 59325750010262363⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 7367319], [0, 0, 0, 7201395], [0, 0, 0, 7035472], [0, 0, 0, 6869548], [0, 0, 0, 6703624]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 24127531423889267⟩), (false, ⟨false, 12063765711944633⟩), (false, ⟨false, 9047824283958474⟩), (false, ⟨false, 7539853569965395⟩), (false, ⟨false, 6785868212968855⟩), (false, ⟨false, 6762306170562713⟩), (false, ⟨false, 6750525149359642⟩), (true, ⟨false, 69619851537337840⟩), (true, ⟨false, 57556085825393206⟩), (true, ⟨false, 54540144397407047⟩), (true, ⟨false, 54351648058157912⟩), (true, ⟨false, 54257399888533344⟩), (true, ⟨false, 54210275803721060⟩), (true, ⟨false, 54198494782517989⟩)], [(true, ⟨false, 53654358865701150⟩), (true, ⟨false, 53518324886496940⟩), (true, ⟨false, 53450307896894835⟩), (true, ⟨false, 53416299402093783⟩), (true, ⟨false, 53399295154693257⟩), (true, ⟨false, 53390793030992994⟩), (true, ⟨false, 53386541969142862⟩), (true, ⟨false, 53384416438217796⟩), (true, ⟨false, 53353587936949166⟩), (true, ⟨false, 53338173686314851⟩), (true, ⟨false, 53330466560997693⟩), (true, ⟨false, 53326612998339114⟩), (true, ⟨false, 53324686217009825⟩)], (.ownSingle 9)⟩, [], [4, 6], 5, true⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 27109813166485776⟩), (false, ⟨false, 13554906583242888⟩), (false, ⟨false, 12707724921790207⟩), (false, ⟨false, 12284134091063867⟩), (false, ⟨false, 12072338675700697⟩), (false, ⟨false, 11966440968019112⟩), (false, ⟨false, 11939966541098715⟩), (false, ⟨false, 11926729327638517⟩), (true, ⟨false, 68798999917312011⟩), (true, ⟨false, 62021546625690567⟩), (true, ⟨false, 58632819979879845⟩), (true, ⟨false, 56938456656974484⟩), (true, ⟨false, 56726661241611313⟩), (true, ⟨false, 56620763533929728⟩)], [(true, ⟨false, 56504110590311731⟩), (true, ⟨false, 56445784118502733⟩), (true, ⟨false, 56416620882598234⟩), (true, ⟨false, 56402039264645984⟩), (true, ⟨false, 56394748455669859⟩), (true, ⟨false, 56391103051181797⟩), (true, ⟨false, 56362388370907665⟩), (true, ⟨false, 56348031030770599⟩), (true, ⟨false, 56344441695736332⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 7375567], [0, 0, 0, 7210136], [0, 0, 0, 7044706], [0, 0, 0, 6879275], [0, 0, 0, 6713844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 22596918249315309⟩), (false, ⟨false, 11298459124657654⟩), (false, ⟨false, 5649229562328827⟩), (false, ⟨false, 4943075867037723⟩), (false, ⟨false, 4854806655126335⟩), (false, ⟨false, 4810672049170641⟩), (false, ⟨false, 4788604746192794⟩), (true, ⟨false, 67586899372224716⟩), (true, ⟨false, 56288440247567061⟩), (true, ⟨false, 53463825466402647⟩), (true, ⟨false, 52051518075820440⟩), (true, ⟨false, 51345364380529337⟩), (true, ⟨false, 51257095168617949⟩), (true, ⟨false, 51246061517129025⟩)], [(true, ⟨false, 50464051467851572⟩), (true, ⟨false, 50268548955532209⟩), (true, ⟨false, 50219673327452368⟩), (true, ⟨false, 50195235513412447⟩), (true, ⟨false, 50183016606392487⟩), (true, ⟨false, 50176907152882507⟩), (true, ⟨false, 50173852426127517⟩), (true, ⟨false, 50172325062750022⟩), (true, ⟨false, 50171059842061584⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_105 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_106 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44733751885797923⟩), (false, ⟨false, 36812821042075086⟩), (false, ⟨false, 32852355620213668⟩), (false, ⟨false, 30872122909282959⟩), (false, ⟨false, 29882006553817604⟩), (false, ⟨false, 29820124281601019⟩), (false, ⟨false, 29804653713546872⟩), (true, ⟨false, 59369865604374058⟩), (true, ⟨false, 51448934760651221⟩), (true, ⟨false, 47488469338789803⟩), (true, ⟨false, 45508236627859094⟩), (true, ⟨false, 44518120272393739⟩), (true, ⟨false, 44270591183527400⟩), (true, ⟨false, 44146826639094231⟩), (true, ⟨false, 44131356071040084⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8460306], [0, 0, 0, 8030716], [0, 0, 0, 7601127], [0, 0, 0, 7171538], [0, 0, 0, 6741949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8468634], [0, 0, 0, 8040321], [0, 0, 0, 7612008], [0, 0, 0, 7183695], [0, 0, 0, 6755382]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p44_106 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_106 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_107 : SlimCountTreeJ := .split 3 t_bn_p44_105 t_bn_p44_106

private theorem ok_bn_p44_107 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_107 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_105 ok_bn_p44_106

private def t_bn_p44_108 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 22284312657883524⟩), (false, ⟨false, 11142156328941762⟩), (false, ⟨false, 5571078164470881⟩), (false, ⟨false, 5396981971831165⟩), (false, ⟨false, 5309933875511307⟩), (false, ⟨false, 5266409827351378⟩), (false, ⟨false, 5244647803271414⟩), (false, ⟨false, 5233766791231432⟩), (true, ⟨false, 70367117807871141⟩), (true, ⟨false, 59224961478929379⟩), (true, ⟨false, 56439422396693938⟩), (true, ⟨false, 55046652855576218⟩), (true, ⟨false, 55003128807416289⟩), (true, ⟨false, 54981366783336324⟩), (true, ⟨false, 54970485771296342⟩)], [(true, ⟨false, 54109525693632751⟩), (true, ⟨false, 53679045654800955⟩), (true, ⟨false, 53463805635385057⟩), (true, ⟨false, 53409995630531082⟩), (true, ⟨false, 53383090628104095⟩), (true, ⟨false, 53369638126890601⟩), (true, ⟨false, 53362911876283854⟩), (true, ⟨false, 53359548750980481⟩), (true, ⟨false, 53357867188328794⟩), (false, ⟨false, 5070211579005449⟩), (false, ⟨false, 5029322775948953⟩), (false, ⟨false, 5024211675566891⟩), (true, ⟨false, 53347564332785158⟩), (true, ⟨false, 53342412905013340⟩), (true, ⟨false, 53339837191127431⟩), (true, ⟨false, 53338549334184477⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_108 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_109 : SlimCountTreeJ := .split 1 t_bn_p44_107 t_bn_p44_108

private theorem ok_bn_p44_109 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_9 spec_bn_p44 6
      { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_107 ok_bn_p44_108

private def t_bn_p44_110 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 42745929222526020⟩), (false, ⟨false, 28044532684857712⟩), (false, ⟨false, 26206858117649173⟩), (false, ⟨false, 25288020834044904⟩), (false, ⟨false, 24828602192242769⟩), (false, ⟨false, 24598892871341702⟩), (false, ⟨false, 24541465541116435⟩), (false, ⟨false, 24527108708560118⟩), (true, ⟨false, 56891057227420160⟩), (true, ⟨false, 42189660689751852⟩), (true, ⟨false, 38514311555334775⟩), (true, ⟨false, 38399456894884241⟩), (true, ⟨false, 38342029564658974⟩), (true, ⟨false, 38313315899546340⟩), (true, ⟨false, 38298959066990023⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39320405664089423⟩), (false, ⟨false, 26860572790990545⟩), (false, ⟨false, 20630656354441106⟩), (false, ⟨false, 17515698136166386⟩), (false, ⟨false, 16736958581597706⟩), (false, ⟨false, 16347588804313366⟩), (false, ⟨false, 16152903915671196⟩), (true, ⟨false, 54585021265103399⟩), (true, ⟨false, 42125188392004521⟩), (true, ⟨false, 35895271955455082⟩), (true, ⟨false, 32780313737180362⟩), (true, ⟨false, 31222834628043002⟩), (true, ⟨false, 31198499016962730⟩), (true, ⟨false, 31186331211422594⟩)], [(false, ⟨false, 15714862916226313⟩), (false, ⟨false, 15495842416503872⟩), (false, ⟨false, 15386332166642651⟩), (false, ⟨false, 15331577041712041⟩), (false, ⟨false, 15304199479246736⟩), (false, ⟨false, 15290510698014083⟩), (false, ⟨false, 15283666307397757⟩), (false, ⟨false, 15280244112089594⟩), (false, ⟨false, 15278533014435512⟩), (false, ⟨false, 15277677465608471⟩), (false, ⟨false, 15277249691194951⟩), (true, ⟨false, 30806087288293356⟩), (true, ⟨false, 30615965326728737⟩), (true, ⟨false, 30520904345946427⟩), (true, ⟨false, 30473373855555272⟩), (true, ⟨false, 30449608610359695⟩), (true, ⟨false, 30437725987761906⟩), (true, ⟨false, 30431784676463012⟩), (true, ⟨false, 30428814020813565⟩), (true, ⟨false, 30427328692988841⟩), (true, ⟨false, 30426586029076479⟩), (true, ⟨false, 30426214697120298⟩), (false, ⟨false, 15058122247869130⟩), (false, ⟨false, 14948558526206219⟩), (false, ⟨false, 14893776665374764⟩), (false, ⟨false, 14866385734959036⟩), (false, ⟨false, 14852690269751172⟩), (false, ⟨false, 14845842537147240⟩), (false, ⟨false, 14842418670845274⟩), (false, ⟨false, 14840706737694291⟩), (false, ⟨false, 14839850771118800⟩), (false, ⟨false, 14839422787831054⟩), (false, ⟨false, 14839208796187181⟩), (true, ⟨false, 30235999902566634⟩), (true, ⟨false, 30140892505289802⟩), (true, ⟨false, 30093338806651386⟩), (true, ⟨false, 30069561957332178⟩), (true, ⟨false, 30057673532672574⟩), (true, ⟨false, 30051729320342772⟩), (true, ⟨false, 30048757214177871⟩), (true, ⟨false, 30047271161095420⟩), (true, ⟨false, 30046528134554195⟩), (true, ⟨false, 30046156621283582⟩), (true, ⟨false, 30045970864648276⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 43050128789774245⟩), (false, ⟨false, 28255931301468976⟩), (false, ⟨false, 26406656615430817⟩), (false, ⟨false, 25482019272411737⟩), (false, ⟨false, 25019700600902197⟩), (false, ⟨false, 24788541265147427⟩), (false, ⟨false, 24730751431208734⟩), (true, ⟨false, 56778401827084232⟩), (true, ⟨false, 41984204338778963⟩), (true, ⟨false, 38285654966702645⟩), (true, ⟨false, 38170075298825260⟩), (true, ⟨false, 38141180381855913⟩), (true, ⟨false, 38126732923371240⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 41911955216574354⟩), (false, ⟨false, 28220241413276701⟩), (false, ⟨false, 21374384511627874⟩), (false, ⟨false, 20518652398921770⟩), (true, ⟨false, 56727554254625571⟩), (true, ⟨false, 43035840451327918⟩), (true, ⟨false, 36189983549679091⟩), (true, ⟨false, 35334251436972987⟩), (true, ⟨false, 35120318408796461⟩), (true, ⟨false, 35013351894708198⟩), (true, ⟨false, 34959868637664066⟩), (true, ⟨false, 34933127009142000⟩), (true, ⟨false, 34919756194880967⟩)], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p44_110 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_110 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_111 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 24703696825417178⟩), (false, ⟨false, 12351848412708589⟩), (false, ⟨false, 9263886309531441⟩), (false, ⟨false, 8491895783737154⟩), (false, ⟨false, 8105900520840010⟩), (false, ⟨false, 7912902889391438⟩), (false, ⟨false, 7816404073667152⟩), (false, ⟨false, 7792279369736080⟩), (false, ⟨false, 7780217017770544⟩), (true, ⟨false, 69201730103775645⟩), (true, ⟨false, 56849881691067056⟩), (true, ⟨false, 55305900639478482⟩), (true, ⟨false, 54533910113684195⟩)], [(true, ⟨false, 54220288962580266⟩), (true, ⟨false, 54063478387028301⟩), (true, ⟨false, 53985073099252319⟩), (true, ⟨false, 53945870455364328⟩), (true, ⟨false, 53926269133420332⟩), (true, ⟨false, 53916468472448334⟩), (true, ⟨false, 53911568141962335⟩), (true, ⟨false, 53909117976719336⟩), (true, ⟨false, 53835593877513391⟩), (true, ⟨false, 53798831827910419⟩), (true, ⟨false, 53789641315509676⟩), (true, ⟨false, 53785046059309304⟩), (true, ⟨false, 53782748431209118⟩)], (.ownSingle 11)⟩, [], [4], 6, true⟩)) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 28396911026709923⟩), (false, ⟨false, 14198455513354961⟩), (false, ⟨false, 7099227756677480⟩), (false, ⟨false, 3549613878338740⟩), (false, ⟨false, 2662210408754055⟩), (false, ⟨false, 2440359541357883⟩), (false, ⟨false, 2384896824508840⟩), (false, ⟨false, 2357165466084318⟩), (true, ⟨false, 75979423015038890⟩), (true, ⟨false, 61780967501683928⟩), (true, ⟨false, 54681739745006447⟩), (true, ⟨false, 51132125866667707⟩), (true, ⟨false, 50910274999271535⟩), (true, ⟨false, 50799349565573449⟩), (true, ⟨false, 50743886848724406⟩), (true, ⟨false, 50730021169512145⟩)], [(true, ⟨false, 50336582521864247⟩), (true, ⟨false, 50139863198040298⟩), (true, ⟨false, 50041503536128324⟩), (true, ⟨false, 50016913620650330⟩), (true, ⟨false, 50004618662911333⟩), (true, ⟨false, 49998471184041835⟩), (true, ⟨false, 49995397444607086⟩), (true, ⟨false, 49993860574889711⟩), (true, ⟨false, 49993092140031024⟩), (false, ⟨false, 2320334755676750⟩), (false, ⟨false, 2301919400472966⟩), (false, ⟨false, 2297315561672020⟩), (false, ⟨false, 2295013642271547⟩), (true, ⟨false, 49983675811313437⟩), (true, ⟨false, 49978967646954644⟩), (true, ⟨false, 49977790605864945⟩), (true, ⟨false, 49977202085320096⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 25040274808867225⟩), (false, ⟨false, 12520137404433612⟩), (false, ⟨false, 9390103053325209⟩), (false, ⟨false, 8607594465548108⟩), (false, ⟨false, 8411967318603832⟩), (false, ⟨false, 8314153745131694⟩), (false, ⟨false, 8301927048447676⟩), (true, ⟨false, 69056464780912625⟩), (true, ⟨false, 56536327376479012⟩), (true, ⟨false, 54971310200924810⟩), (true, ⟨false, 54775683053980534⟩), (true, ⟨false, 54726776267244465⟩), (true, ⟨false, 54714549570560447⟩)], [(true, ⟨false, 54380225833106851⟩), (true, ⟨false, 54213063964380053⟩), (true, ⟨false, 54129483030016654⟩), (true, ⟨false, 54087692562834955⟩), (true, ⟨false, 54066797329244105⟩), (true, ⟨false, 54056349712448680⟩), (true, ⟨false, 54051125904050968⟩), (true, ⟨false, 54048513999852112⟩), (true, ⟨false, 54043615404135409⟩)], (.ownSingle 10)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p44_111 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_112 : SlimCountTreeJ := .split 2 t_bn_p44_110 t_bn_p44_111

private theorem ok_bn_p44_112 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_112 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_110 ok_bn_p44_111

private def t_bn_p44_113 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42706675403939987⟩), (false, ⟨false, 27993534028514664⟩), (false, ⟨false, 27073962692550581⟩), (false, ⟨false, 26614177024568539⟩), (false, ⟨false, 26384284190577518⟩), (false, ⟨false, 26269337773582008⟩), (false, ⟨false, 26254969471457569⟩), (true, ⟨false, 56513168887493967⟩), (true, ⟨false, 41800027512068644⟩), (true, ⟨false, 39960884840140478⟩), (true, ⟨false, 39845938423144967⟩), (true, ⟨false, 39788465214647212⟩), (true, ⟨false, 39759728610398334⟩), (true, ⟨false, 39745360308273895⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 6549648], [0, 0, 0, 6219869], [0, 0, 0, 5890089], [0, 0, 0, 5560310], [0, 0, 0, 5230530]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22926896422888491⟩), (false, ⟨false, 11463448211444245⟩), (false, ⟨false, 5731724105722122⟩), (false, ⟨false, 5552607727418305⟩), (false, ⟨false, 5463049538266397⟩), (false, ⟨false, 5418270443690443⟩), (false, ⟨false, 5407075670046454⟩), (true, ⟨false, 66943086394933891⟩), (true, ⟨false, 55479638183489645⟩), (true, ⟨false, 52613776130628583⟩), (true, ⟨false, 51180845104198052⟩), (true, ⟨false, 51091286915046143⟩)], [(true, ⟨false, 50649093356108596⟩), (true, ⟨false, 50427996576639823⟩), (true, ⟨false, 50317448186905436⟩), (true, ⟨false, 50262173992038243⟩), (true, ⟨false, 50234536894604646⟩), (true, ⟨false, 50220718345887848⟩), (true, ⟨false, 50213809071529449⟩), (true, ⟨false, 50210354434350249⟩), (true, ⟨false, 50208627115760649⟩), (true, ⟨false, 50160248700575373⟩), (true, ⟨false, 50136059492982735⟩), (true, ⟨false, 50123964889186416⟩), (true, ⟨false, 50117917587288257⟩), (true, ⟨false, 50114893936339177⟩), (true, ⟨false, 50113382110864637⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_113 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_113 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_114 : SlimCountTreeJ := .split 3 t_bn_p44_112 t_bn_p44_113

private theorem ok_bn_p44_114 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_112 ok_bn_p44_113

private def t_bn_p44_115 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 22931725788495652⟩), (false, ⟨false, 11465862894247826⟩), (false, ⟨false, 8599397170685869⟩), (false, ⟨false, 7166164308904891⟩), (false, ⟨false, 6449547878014402⟩), (false, ⟨false, 6404759351083746⟩), (false, ⟨false, 6382365087618418⟩), (true, ⟨false, 69977955821825701⟩), (true, ⟨false, 58512092927577875⟩), (true, ⟨false, 55645627204015918⟩), (true, ⟨false, 55466473096293295⟩), (true, ⟨false, 55421684569362639⟩)], [(true, ⟨false, 54374752752358565⟩), (true, ⟨false, 54113019798107546⟩), (true, ⟨false, 54047586559544791⟩), (true, ⟨false, 54014869940263414⟩), (true, ⟨false, 53998511630622725⟩), (true, ⟨false, 53990332475802381⟩), (true, ⟨false, 53986242898392209⟩), (true, ⟨false, 53984198109687123⟩), (true, ⟨false, 53977422750237555⟩), (true, ⟨false, 53975728910375163⟩)], .emptyVarId⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_115 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_116 : SlimCountTreeJ := .split 1 t_bn_p44_114 t_bn_p44_115

private theorem ok_bn_p44_116 :
    checkJointSubtreeFast sqN_bn_p44 pc_bn_p44_10 spec_bn_p44 6
      { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_116 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨632706, 4000000⟩, lamU := ⟨738157, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨738157, 4000000⟩, lamU := ⟨843608, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_114 ok_bn_p44_115

private def t_bn_p44_117 : SlimCountTreeJ := .split 0 t_bn_p44_109 t_bn_p44_116

private theorem ok_bn_p44_117 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_117 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨88, 200⟩, pU := ⟨89, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨89, 200⟩, pU := ⟨90, 200⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p44_9_eq pc_bn_p44_10_eq ok_bn_p44_109 ok_bn_p44_116

private def t_bn_p44_118 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 23155589695703375⟩), (false, ⟨false, 11577794847851687⟩), (false, ⟨false, 8683346135888765⟩), (false, ⟨false, 7236121779907304⟩), (false, ⟨false, 6512509601916573⟩), (false, ⟨false, 6467283840792152⟩), (false, ⟨false, 6455977400511046⟩), (true, ⟨false, 71238394845690992⟩), (true, ⟨false, 59660599997839304⟩), (true, ⟨false, 56766151285876382⟩), (true, ⟨false, 56585248241378699⟩), (true, ⟨false, 56540022480254278⟩), (true, ⟨false, 56517409599692067⟩), (true, ⟨false, 56506103159410962⟩)], [(true, ⟨false, 55453190908233043⟩), (true, ⟨false, 55189962845438563⟩), (true, ⟨false, 55124155829739943⟩), (true, ⟨false, 55091252321890633⟩), (true, ⟨false, 55074800567965978⟩), (true, ⟨false, 55066574691003650⟩), (true, ⟨false, 55062461752522486⟩), (true, ⟨false, 55060405283281904⟩), (true, ⟨false, 55033149032761223⟩), (true, ⟨false, 55026334970131052⟩), (true, ⟨false, 55022927938815967⟩), (true, ⟨false, 55021224423158424⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 23659761850526308⟩), (false, ⟨false, 11829880925263154⟩), (false, ⟨false, 8872410693947365⟩), (false, ⟨false, 7393675578289471⟩), (true, ⟨false, 70705991883856357⟩), (true, ⟨false, 58876110958593203⟩), (true, ⟨false, 57397375842935308⟩), (true, ⟨false, 57027692064020834⟩), (true, ⟨false, 56842850174563597⟩), (true, ⟨false, 56750429229834979⟩), (true, ⟨false, 56704218757470670⟩)], [(true, ⟨false, 56100594462211881⟩), (true, ⟨false, 55798782314582486⟩), (true, ⟨false, 55647876240767789⟩), (true, ⟨false, 55572423203860440⟩), (true, ⟨false, 55534696685406766⟩), (true, ⟨false, 55515833426179929⟩), (true, ⟨false, 55506401796566510⟩), (true, ⟨false, 55501685981759801⟩), (true, ⟨false, 55499328074356446⟩), (true, ⟨false, 55433288245910927⟩), (true, ⟨false, 55400268331688167⟩), (true, ⟨false, 55383758374576787⟩), (true, ⟨false, 55379630885298942⟩), (true, ⟨false, 55377567140660019⟩)], (.ownSingle 7)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p44_118 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_118 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_119 : SlimCountTreeJ := .split 3 t_bn_p44_117 t_bn_p44_118

private theorem ok_bn_p44_119 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_117 ok_bn_p44_118

private def t_bn_p44_120 : SlimCountTreeJ := .split 2 t_bn_p44_104 t_bn_p44_119

private theorem ok_bn_p44_120 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_120 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_104 ok_bn_p44_119

private def t_bn_p44_121 : SlimCountTreeJ := .split 1 t_bn_p44_101 t_bn_p44_120

private theorem ok_bn_p44_121 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_121 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_101 ok_bn_p44_120

private def t_bn_p44_122 : SlimCountTreeJ := .split 3 t_bn_p44_76 t_bn_p44_121

private theorem ok_bn_p44_122 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_76 ok_bn_p44_121

private def t_bn_p44_123 : SlimCountTreeJ := .split 1 t_bn_p44_49 t_bn_p44_122

private theorem ok_bn_p44_123 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_49 ok_bn_p44_122

private def t_bn_p44_124 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_124 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_124 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_125 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_bn_p44_125 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_125 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_126 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [3], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p44_126 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_126 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_127 : SlimCountTreeJ := .split 1 t_bn_p44_125 t_bn_p44_126

private theorem ok_bn_p44_127 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_127 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 2000000⟩, lamU := ⟨316353, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 2000000⟩, lamU := ⟨421804, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_125 ok_bn_p44_126

private def t_bn_p44_128 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p44_128 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_129 : SlimCountTreeJ := .split 3 t_bn_p44_127 t_bn_p44_128

private theorem ok_bn_p44_129 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_129 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_127 ok_bn_p44_128

private def t_bn_p44_130 : SlimCountTreeJ := .split 1 t_bn_p44_124 t_bn_p44_129

private theorem ok_bn_p44_130 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨105451, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 1000000⟩, lamU := ⟨210902, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_124 ok_bn_p44_129

private def t_bn_p44_131 : SlimCountTreeJ := .split 3 t_bn_p44_123 t_bn_p44_130

private theorem ok_bn_p44_131 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_131 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_123 ok_bn_p44_130

private def t_bn_p44_132 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p44_132 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_132 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_133 : SlimCountTreeJ :=
  (.split 0 (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 1 (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p44_133 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_134 : SlimCountTreeJ := .split 3 t_bn_p44_132 t_bn_p44_133

private theorem ok_bn_p44_134 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_132 ok_bn_p44_133

private def t_bn_p44_135 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_135 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_135 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_136 : SlimCountTreeJ := .split 1 t_bn_p44_134 t_bn_p44_135

private theorem ok_bn_p44_136 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_136 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_134 ok_bn_p44_135

private def t_bn_p44_137 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p44_137 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_138 : SlimCountTreeJ := .split 2 t_bn_p44_136 t_bn_p44_137

private theorem ok_bn_p44_138 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_138 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_136 ok_bn_p44_137

private def t_bn_p44_139 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 61885473248299871⟩), (false, ⟨false, 57954548536068380⟩), (false, ⟨false, 56971817358010507⟩), (false, ⟨false, 56480451768981570⟩), (false, ⟨false, 56419031070352953⟩), (false, ⟨false, 56411353483024375⟩), (true, ⟨false, 15723698848925965⟩), (true, ⟨false, 13758236492810219⟩), (true, ⟨false, 12775505314752346⟩), (true, ⟨false, 12652663917495111⟩), (true, ⟨false, 12591243218866494⟩), (true, ⟨false, 12560532869552185⟩)], [(false, ⟨false, 55845371342145829⟩), (false, ⟨false, 55562380271706556⟩), (false, ⟨false, 55420884736486920⟩), (false, ⟨false, 55350136968877102⟩), (false, ⟨false, 55314763085072193⟩), (false, ⟨false, 55297076143169738⟩), (false, ⟨false, 55288232672218511⟩), (false, ⟨false, 55283810936742897⟩), (false, ⟨false, 55217467632204490⟩), (false, ⟨false, 55184295979935287⟩), (false, ⟨false, 55167710153800685⟩), (false, ⟨false, 55163563697267034⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 62215379272539371⟩), (false, ⟨false, 58341084013178477⟩), (false, ⟨false, 56403936383498030⟩), (false, ⟨false, 55435362568657807⟩), (false, ⟨false, 55193219114947751⟩), (false, ⟨false, 55162951183233994⟩), (false, ⟨false, 55155384200305554⟩), (true, ⟨false, 15497181037443574⟩), (true, ⟨false, 11622885778082680⟩), (true, ⟨false, 11380742324372624⟩), (true, ⟨false, 11259670597517596⟩), (true, ⟨false, 11199134734090082⟩), (true, ⟨false, 11168866802376325⟩)], [(false, ⟨false, 54143773170059832⟩), (false, ⟨false, 53890870412498401⟩), (false, ⟨false, 53827644723108043⟩), (false, ⟨false, 53796031878412864⟩), (false, ⟨false, 53780225456065275⟩), (false, ⟨false, 53772322244891480⟩), (false, ⟨false, 53768370639304583⟩), (false, ⟨false, 53753918722387658⟩), (false, ⟨false, 53750305743158427⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63238293871505043⟩), (false, ⟨false, 59081899055406023⟩), (false, ⟨false, 58562349703393645⟩), (false, ⟨false, 58302575027387456⟩), (false, ⟨false, 58237631358385909⟩), (false, ⟨false, 58229513399760715⟩), (true, ⟨false, 16625579264396079⟩), (true, ⟨false, 14547381856346569⟩), (true, ⟨false, 14027832504334191⟩), (true, ⟨false, 13962888835332643⟩)], [(false, ⟨false, 57606713761484159⟩), (false, ⟨false, 57295313942345881⟩), (false, ⟨false, 57139614032776742⟩), (false, ⟨false, 57061764077992172⟩), (false, ⟨false, 57022839100599887⟩), (false, ⟨false, 57003376611903745⟩), (false, ⟨false, 56998510989729709⟩), (false, ⟨false, 56993945905253434⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 63375775766628748⟩), (false, ⟨false, 59308081091586291⟩), (false, ⟨false, 57274233754065063⟩), (false, ⟨false, 56765771919684756⟩), (false, ⟨false, 56733993055035986⟩), (false, ⟨false, 56726048338873793⟩), (true, ⟨false, 16270778700169825⟩), (true, ⟨false, 14236931362648596⟩), (true, ⟨false, 13220007693887982⟩), (true, ⟨false, 12711545859507675⟩), (true, ⟨false, 12457314942317521⟩), (true, ⟨false, 12393757213019982⟩), (true, ⟨false, 12377867780695597⟩)], [(false, ⟨false, 56171159569420674⟩), (false, ⟨false, 55893715184694115⟩), (false, ⟨false, 55754992992330835⟩), (false, ⟨false, 55685631896149195⟩), (false, ⟨false, 55650951348058375⟩), (false, ⟨false, 55633611074012965⟩), (false, ⟨false, 55624940936990260⟩), (false, ⟨false, 55620605868478908⟩), (false, ⟨false, 55490519945415588⟩), (false, ⟨false, 55425476983883928⟩), (false, ⟨false, 55392955503118098⟩), (false, ⟨false, 55376694762735183⟩), (false, ⟨false, 55368564392543725⟩), (false, ⟨false, 55364499207447996⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p44_139 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_139 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_140 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_140 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_140 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_141 : SlimCountTreeJ := .split 1 t_bn_p44_139 t_bn_p44_140

private theorem ok_bn_p44_141 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_141 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨421804, 2000000⟩, lamU := ⟨527255, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨527255, 2000000⟩, lamU := ⟨632706, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_139 ok_bn_p44_140

private def t_bn_p44_142 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p44_142 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_142 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_143 : SlimCountTreeJ := .split 2 t_bn_p44_141 t_bn_p44_142

private theorem ok_bn_p44_143 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_143 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_141 ok_bn_p44_142

private def t_bn_p44_144 : SlimCountTreeJ := .split 3 t_bn_p44_138 t_bn_p44_143

private theorem ok_bn_p44_144 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_144 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_138 ok_bn_p44_143

private def t_bn_p44_145 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_145 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_146 : SlimCountTreeJ := .split 1 t_bn_p44_144 t_bn_p44_145

private theorem ok_bn_p44_146 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_144 ok_bn_p44_145

private def t_bn_p44_147 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70802312053721522⟩), (false, ⟨false, 67759756561514721⟩), (false, ⟨false, 67379437124988870⟩), (false, ⟨false, 67189277406725945⟩), (false, ⟨false, 67094197547594482⟩), (false, ⟨false, 67046657618028751⟩), (false, ⟨false, 67034772635637318⟩), (true, ⟨false, 36510665906481609⟩), (true, ⟨false, 30425554922068007⟩), (true, ⟨false, 27382999429861206⟩), (true, ⟨false, 25861721683757806⟩), (true, ⟨false, 25101082810706106⟩), (true, ⟨false, 25006002951574643⟩), (true, ⟨false, 24958463022008912⟩), (true, ⟨false, 24946578039617479⟩)], [(false, ⟨false, 66523161284256108⟩), (false, ⟨false, 66395258446410805⟩), (false, ⟨false, 66331307027488154⟩), (false, ⟨false, 66299331318026828⟩), (false, ⟨false, 66283343463296165⟩), (false, ⟨false, 66275349535930834⟩), (false, ⟨false, 66244115450590315⟩), (false, ⟨false, 66228498407920056⟩), (false, ⟨false, 66220689886584926⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63238293871505043⟩), (false, ⟨false, 59081899055406023⟩), (false, ⟨false, 58562349703393645⟩), (false, ⟨false, 58302575027387456⟩), (false, ⟨false, 58237631358385909⟩), (false, ⟨false, 58229513399760715⟩), (true, ⟨false, 16625579264396079⟩), (true, ⟨false, 14547381856346569⟩), (true, ⟨false, 14027832504334191⟩), (true, ⟨false, 13962888835332643⟩)], [(false, ⟨false, 57606713761484159⟩), (false, ⟨false, 57295313942345881⟩), (false, ⟨false, 57139614032776742⟩), (false, ⟨false, 57061764077992172⟩), (false, ⟨false, 57022839100599887⟩), (false, ⟨false, 57003376611903745⟩), (false, ⟨false, 56998510989729709⟩), (false, ⟨false, 56993945905253434⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70952680669018664⟩), (false, ⟨false, 67947717330636148⟩), (false, ⟨false, 66445235661444890⟩), (false, ⟨false, 66069615244147075⟩), (false, ⟨false, 65881805035498168⟩), (false, ⟨false, 65870066897457611⟩), (true, ⟨false, 24039706707060122⟩), (true, ⟨false, 23664086289762307⟩), (true, ⟨false, 23570181185437853⟩), (true, ⟨false, 23546704909356739⟩)], [(false, ⟨false, 65386052111691530⟩), (false, ⟨false, 65144044718808490⟩), (false, ⟨false, 65023041022366970⟩), (false, ⟨false, 64962539174146210⟩), (false, ⟨false, 64932288250035830⟩), (false, ⟨false, 64917162787980640⟩), (false, ⟨false, 64909600056953045⟩), (false, ⟨false, 64880287088741595⟩), (false, ⟨false, 64865630604635870⟩), (false, ⟨false, 64858302362583007⟩)], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63405714556870814⟩), (false, ⟨false, 59333030083454680⟩), (false, ⟨false, 57296687846746613⟩), (false, ⟨false, 56787602287569596⟩), (false, ⟨false, 56771693363845314⟩), (false, ⟨false, 56763738901983173⟩), (true, ⟨false, 16290737893664536⟩), (true, ⟨false, 14254395656956469⟩), (true, ⟨false, 13236224538602435⟩), (true, ⟨false, 12727138979425418⟩), (true, ⟨false, 12472596199836910⟩), (true, ⟨false, 12408960504939783⟩)], [(false, ⟨false, 56207672302432886⟩), (false, ⟨false, 55929639002657743⟩), (false, ⟨false, 55790622352770171⟩), (false, ⟨false, 55721114027826385⟩), (false, ⟨false, 55686359865354492⟩), (false, ⟨false, 55668982784118546⟩), (false, ⟨false, 55660294243500573⟩), (false, ⟨false, 55655949973191586⟩), (false, ⟨false, 55525587924310198⟩), (false, ⟨false, 55460406899869504⟩), (false, ⟨false, 55427816387649157⟩), (false, ⟨false, 55411521131538984⟩), (false, ⟨false, 55403373503483897⟩), (false, ⟨false, 55399299689456354⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 19)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 70252361737065082⟩), (false, ⟨false, 67284635867596622⟩), (false, ⟨false, 67099153000754843⟩), (false, ⟨false, 67052782284044398⟩), (true, ⟨false, 35612710433621520⟩), (true, ⟨false, 29677258694684600⟩), (true, ⟨false, 26709532825216140⟩), (true, ⟨false, 25225669890481910⟩), (true, ⟨false, 24854704156798352⟩), (true, ⟨false, 24761962723377462⟩), (true, ⟨false, 24715592006667017⟩)], [(false, ⟨false, 66546327112472509⟩), (false, ⟨false, 66293099526686565⟩), (false, ⟨false, 66166485733793593⟩), (false, ⟨false, 66103178837347107⟩), (false, ⟨false, 66071525389123864⟩), (false, ⟨false, 66055698665012242⟩), (false, ⟨false, 66047785302956431⟩), (false, ⟨false, 65986441291238632⟩), (false, ⟨false, 65955769285379732⟩), (false, ⟨false, 65940433282450282⟩), (false, ⟨false, 65932765280985557⟩)], (.coupledZero 17)⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p44_147 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_148 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p44_148 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_148 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_149 : SlimCountTreeJ := .split 2 t_bn_p44_147 t_bn_p44_148

private theorem ok_bn_p44_149 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_149 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_147 ok_bn_p44_148

private def t_bn_p44_150 : SlimCountTreeJ :=
  (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 1 (.split 3 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))) (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_bn_p44_150 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_150 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_151 : SlimCountTreeJ := .split 3 t_bn_p44_149 t_bn_p44_150

private theorem ok_bn_p44_151 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_151 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_149 ok_bn_p44_150

private def t_bn_p44_152 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p44_152 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_152 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_153 : SlimCountTreeJ := .split 1 t_bn_p44_151 t_bn_p44_152

private theorem ok_bn_p44_153 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_153 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨210902, 1000000⟩, lamU := ⟨316353, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨316353, 1000000⟩, lamU := ⟨421804, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_151 ok_bn_p44_152

private def t_bn_p44_154 : SlimCountTreeJ := .split 3 t_bn_p44_146 t_bn_p44_153

private theorem ok_bn_p44_154 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_154 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_146 ok_bn_p44_153

private def t_bn_p44_155 : SlimCountTreeJ := .split 1 t_bn_p44_131 t_bn_p44_154

private theorem ok_bn_p44_155 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 6
      spec_bn_p44.rootBoxShift t_bn_p44_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_131 ok_bn_p44_154

private def t_bn_p44_156 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 37352770712517532⟩), (false, ⟨false, 36634371819827369⟩), (false, ⟨false, 36275172373482287⟩), (false, ⟨false, 36185372511896016⟩), (false, ⟨false, 36162922546499448⟩), (true, ⟨false, 11494382283042606⟩), (true, ⟨false, 8620786712281954⟩), (true, ⟨false, 7902387819591791⟩), (true, ⟨false, 7543188373246709⟩), (true, ⟨false, 7363588650074168⟩), (true, ⟨false, 7318688719281033⟩), (true, ⟨false, 7296238753884465⟩), (true, ⟨false, 7285013771186181⟩)], [(false, ⟨false, 35840905855342431⟩), (false, ⟨false, 35679897509763923⟩), (false, ⟨false, 35599393336974669⟩), (false, ⟨false, 35559141250580042⟩), (false, ⟨false, 35539015207382728⟩), (false, ⟨false, 35528952185784071⟩), (false, ⟨false, 35523920674984743⟩), (false, ⟨false, 35521404919585079⟩), (false, ⟨false, 35483658761420586⟩), (false, ⟨false, 35464785682338339⟩), (false, ⟨false, 35455349142797216⟩), (false, ⟨false, 35450630873026654⟩), (false, ⟨false, 35448271738141373⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_156 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_157 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_bn_p44_157 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ } t_bn_p44_157 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_158 : SlimCountTreeJ := .split 1 t_bn_p44_156 t_bn_p44_157

private theorem ok_bn_p44_158 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 7
      spec_bn_p44.rootBoxShift t_bn_p44_158 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨105451, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨105451, 500000⟩, lamU := ⟨210902, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 200000⟩, a0U := ⟨31701, 200000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p44_156 ok_bn_p44_157

private def t_bn_p44_159 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_159 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 8
      spec_bn_p44.rootBoxShift t_bn_p44_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_160 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_160 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 9
      spec_bn_p44.rootBoxShift t_bn_p44_160 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_161 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_161 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 10
      spec_bn_p44.rootBoxShift t_bn_p44_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_162 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_162 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 11
      spec_bn_p44.rootBoxShift t_bn_p44_162 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_163 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_163 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 12
      spec_bn_p44.rootBoxShift t_bn_p44_163 = true := by
  prawitz_kernel_rfl

private def t_bn_p44_164 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p44_164 :
    checkJointSubtreeFast sqN_bn_p44 rc0_bn_p44 spec_bn_p44 13
      spec_bn_p44.rootBoxShift t_bn_p44_164 = true := by
  prawitz_kernel_rfl

private def roots_bn_p44 : List SlimCountTreeJ :=
  [t_bn_p44_1, t_bn_p44_2, t_bn_p44_3, t_bn_p44_4, t_bn_p44_5, t_bn_p44_48, t_bn_p44_155, t_bn_p44_158, t_bn_p44_159, t_bn_p44_160, t_bn_p44_161, t_bn_p44_162, t_bn_p44_163, t_bn_p44_164]

private theorem roots_bn_p44_ok :
    checkJointCountForestFast spec_bn_p44 roots_bn_p44 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p44_eq rc0_bn_p44_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p44_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p44_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p44_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p44_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p44_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p44_48
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p44_155
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p44_158
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p44_159
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p44_160
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p44_161
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p44_162
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p44_163
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p44_164
    (by decide)))))))))))))))

theorem bn_p44_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p44 P H) :
    Real.sqrt (spec_bn_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p44.n H - gaussianCDF (H / Real.sqrt (spec_bn_p44.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p44_ok

end BerryEsseen.Data.Finite12To14.N13

end
