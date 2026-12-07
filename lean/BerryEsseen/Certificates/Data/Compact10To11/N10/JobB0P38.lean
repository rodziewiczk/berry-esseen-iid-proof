module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p38 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    lamMax := ⟨52563, 100000⟩, d0 := ⟨24463, 100000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨25273, 50000⟩, outer1 := ⟨23519, 40000⟩,
    hMinus := ⟨344371, 200000⟩, hPlus := ⟨344371, 200000⟩,
    dCap := ⟨710997, 500000⟩,
    bCharge := ⟨17283, 1000000⟩, gCharge := ⟨1435549, 250000⟩, hCharge := ⟨2672433, 1000000⟩,
    gapA := ⟨196089, 500000⟩, gapB := ⟨69919, 100000⟩,
    quads := [
    { a := ⟨false, 26043, 31250⟩, fPlus := ⟨false, 152857, 250000⟩, fMinus := ⟨false, 960219, 1000000⟩, qBudget := ⟨297073, 1000000⟩ },
    { a := ⟨false, 912251, 1000000⟩, fPlus := ⟨false, 152857, 250000⟩, fMinus := ⟨false, 960219, 1000000⟩, qBudget := ⟨49323, 125000⟩ },
    { a := ⟨false, 833689, 1000000⟩, fPlus := ⟨false, 305709, 500000⟩, fMinus := ⟨false, 960579, 1000000⟩, qBudget := ⟨297317, 1000000⟩ },
    { a := ⟨false, 912611, 1000000⟩, fPlus := ⟨false, 305709, 500000⟩, fMinus := ⟨false, 960579, 1000000⟩, qBudget := ⟨12339, 31250⟩ },
    { a := ⟨false, 188311, 250000⟩, fPlus := ⟨false, 611053, 1000000⟩, fMinus := ⟨false, 97417, 100000⟩, qBudget := ⟨19159, 62500⟩ },
    { a := ⟨false, 413259, 500000⟩, fPlus := ⟨false, 611053, 1000000⟩, fMinus := ⟨false, 97417, 100000⟩, qBudget := ⟨202407, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 6983, 100000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p38 : FiniteCountSpec :=
  { spec_b0_p38 with rhoLo := ⟨1074731048, 1000000000⟩, thetaHiOpt := (some ⟨49859941, 1000000000⟩) }

private theorem tight_b0_p38_ok :
    checkScalarTightSpec spec_b0_p38 ⟨1074731048, 1000000000⟩ ⟨1074731048, 1000000000⟩
      (some ⟨49859941, 1000000000⟩) [⟨14032897, 1000000000⟩, ⟨12434778, 1000000000⟩, ⟨12366374, 1000000000⟩, ⟨12363442, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p38 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p38_eq :
    sqN_b0_p38 = sqrtCheckedF (DInterval.ofNat specTight_b0_p38.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p38 : ProbSlabCache :=
  { n := 10, pL := ⟨38, 100⟩, pU := ⟨39, 100⟩,
    massTbl := [(⟨false, 8224283830149996⟩, ⟨false, 9676462877124995⟩), (⟨false, 52581486782926200⟩, ⟨false, 59307353117862870⟩), (⟨false, 151279523449238520⟩, ⟨false, 163573506179912115⟩), (⟨false, 257919187520013120⟩, ⟨false, 267345945584372520⟩), (⟨false, 286750086796141290⟩, ⟨false, 288573517184277150⟩), (⟨false, 210900063837161916⟩, ⟨false, 221397386954494716⟩), (⟨false, 107717774540485830⟩, ⟨false, 117957624197066850⟩), (⟨false, 37726040852889000⟩, ⟨false, 43094588699631000⟩), (⟨false, 8670904550865585⟩, ⟨false, 10332104257903365⟩), (⟨false, 1180983415530080⟩, ⟨false, 1467949238827810⟩), (⟨false, 72382854500231⟩, ⟨false, 93852492318499⟩)],
    cumHiTbl := [⟨false, 9676462877124995⟩, ⟨false, 68983815994987865⟩, ⟨false, 232557322174899980⟩, ⟨false, 499903267759272500⟩, ⟨false, 786653354555414000⟩, ⟨false, 997553418392576168⟩, ⟨false, 1105271192933062208⟩, ⟨false, 1142997233785951448⟩, ⟨false, 1151668138336817123⟩, ⟨false, 1152849121752347213⟩, ⟨false, 1152921504606847445⟩],
    cdfMidTbl := [⟨⟨false, 8923821971184483⟩, ⟨false, 8923821971184485⟩⟩, ⟨⟨false, 64788398538762133⟩, ⟨false, 64788398538762155⟩⟩, ⟨⟨false, 222162998381572348⟩, ⟨false, 222162998381572415⟩⟩, ⟨⟨false, 484880487550057708⟩, ⟨false, 484880487550057895⟩⟩, ⟨⟨false, 772694972635044568⟩, ⟨false, 772694972635044965⟩⟩, ⟨⟨false, 988906829723278708⟩, ⟨false, 988906829723279357⟩⟩, ⟨⟨false, 1101700278204267928⟩, ⟨false, 1101700278204268787⟩⟩, ⟨⟨false, 1142049154083646168⟩, ⟨false, 1142049154083647147⟩⟩, ⟨⟨false, 1151521298726061178⟩, ⟨false, 1151521298726062202⟩⟩, ⟨⟨false, 1152839013518230918⟩, ⟨false, 1152839013518231962⟩⟩, ⟨⟨false, 1152921504606846422⟩, ⟨false, 1152921504606847467⟩⟩] }

private theorem rc0_b0_p38_eq :
    rc0_b0_p38 = buildProbSlabCache specTight_b0_p38.n
      specTight_b0_p38.rootBoxShift.pL specTight_b0_p38.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p38_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_1 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 0
      specTight_b0_p38.rootBoxShift t_b0_p38_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_2 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 1
      specTight_b0_p38.rootBoxShift t_b0_p38_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_3 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 2
      specTight_b0_p38.rootBoxShift t_b0_p38_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_4 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 152440972523883029⟩), (true, ⟨false, 152440969894848718⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154345416267051118⟩), (true, ⟨false, 154345413367933501⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156265060386874797⟩), (true, ⟨false, 156265061975948604⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158200096359746221⟩), (true, ⟨false, 158200096173982866⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 159605138808124908⟩), (true, ⟨false, 159605137284304411⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137345774935576208⟩), (true, ⟨false, 113223667485955463⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137998412275945068⟩), (true, ⟨false, 113774360625610396⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160405273783618674⟩), (true, ⟨false, 160405275225080032⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 131087563099578722⟩), (true, ⟨false, 97164562189866939⟩)], [], (.coupled 16 ⟨[134453, 0, 0], [215755, 0, 0], [297057, 0, 0], [378359, 0, 0], [402077, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127275809571153738⟩), (true, ⟨false, 88683824992097431⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)))))) .leafJointInward)

private theorem ok_b0_p38_4 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_5 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 154345415334671421⟩), (true, ⟨false, 154345416895689748⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155747782775246450⟩), (true, ⟨false, 155747783637095726⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156265060386874797⟩), (true, ⟨false, 156265061975948604⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158200096359746221⟩), (true, ⟨false, 158200096173982866⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 158200097053651951⟩), (true, ⟨false, 158200095999132786⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157668759660598210⟩), (true, ⟨false, 157668758613375455⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159605138808124908⟩), (true, ⟨false, 159605137284304411⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p38_5 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨52563, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137345774935576208⟩), (true, ⟨false, 113223667485955463⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 159670961033644258⟩), (true, ⟨false, 159670960358036632⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 160150714341570516⟩), (true, ⟨false, 160150713228153812⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160405273783618674⟩), (true, ⟨false, 160405275225080032⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161094859056789583⟩), (true, ⟨false, 161094858609825233⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 161557116366564007⟩), (true, ⟨false, 161557118248991036⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 131087563099578722⟩), (true, ⟨false, 97164562189866939⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1453574], [0, 0, 0, 1710673], [0, 0, 0, 1967773], [0, 0, 0, 2224872], [0, 0, 0, 2481971]⟩) (.active ⟨[0, 0, 0, 1858542], [0, 0, 0, 1601442], [0, 0, 0, 1344343], [0, 0, 0, 1087244], [0, 0, 0, 830144]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 131087563099578722⟩), (true, ⟨false, 97164562189866939⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103564232218585615⟩), (true, ⟨false, 52127681023842516⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127275809571153738⟩), (true, ⟨false, 88683824992097431⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 162117109717851675⟩), (true, ⟨false, 162117107778139979⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 132192705209292927⟩), (true, ⟨false, 98346150098779758⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133298001565482002⟩), (true, ⟨false, 99198482024718215⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))

private theorem ok_b0_p38_6 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_7 : SlimCountTree1011 := .split 1 t_b0_p38_5 t_b0_p38_6

private theorem ok_b0_p38_7 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_7 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨52563, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_5 ok_b0_p38_6

private def t_b0_p38_8 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 167708999081667952⟩), (true, ⟨false, 167708998852623622⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))

private theorem ok_b0_p38_8 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_9 : SlimCountTree1011 := .split 3 t_b0_p38_7 t_b0_p38_8

private theorem ok_b0_p38_9 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_7 ok_b0_p38_8

private def t_b0_p38_10 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p38_10 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 400000⟩, lamU := ⟨105126, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_11 : SlimCountTree1011 := .split 1 t_b0_p38_9 t_b0_p38_10

private theorem ok_b0_p38_11 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 400000⟩, lamU := ⟨105126, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_9 ok_b0_p38_10

private def t_b0_p38_12 : SlimCountTree1011 := .split 3 t_b0_p38_4 t_b0_p38_11

private theorem ok_b0_p38_12 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_4 ok_b0_p38_11

private def t_b0_p38_13 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p38_13 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 200000⟩, lamU := ⟨105126, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_14 : SlimCountTree1011 := .split 1 t_b0_p38_12 t_b0_p38_13

private theorem ok_b0_p38_14 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 3
      specTight_b0_p38.rootBoxShift t_b0_p38_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 200000⟩, lamU := ⟨105126, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_12 ok_b0_p38_13

private def t_b0_p38_15 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 132192705209292927⟩), (true, ⟨false, 98346150098779758⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133298001565482002⟩), (true, ⟨false, 99198482024718215⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 131087563099578722⟩), (true, ⟨false, 97164562189866939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103564232218585615⟩), (true, ⟨false, 52127681023842516⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) .leafJointInward)))))

private theorem ok_b0_p38_15 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_16 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140978950230009618⟩), (true, ⟨false, 122293155063588720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141661773640688681⟩), (true, ⟨false, 122895156659976600⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142299888555311056⟩), (true, ⟨false, 123453176482908798⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142893116890008586⟩), (true, ⟨false, 123967033177415628⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154345416267051118⟩), (true, ⟨false, 154345413367933501⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 152440972523883029⟩), (true, ⟨false, 152440969894848718⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154345416267051118⟩), (true, ⟨false, 154345413367933501⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 152719893756270403⟩), (true, ⟨false, 152719894966904244⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 153406499561414505⟩), (true, ⟨false, 153406499156752596⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 155747785797220925⟩), (true, ⟨false, 155747784444737524⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 0 (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 155022695171912637⟩), (true, ⟨false, 155022694019464535⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 155799453402453493⟩), (true, ⟨false, 155799452257252465⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 140978950230009618⟩), (true, ⟨false, 122293155063588720⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141661773640688681⟩), (true, ⟨false, 122895156659976600⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156265060386874797⟩), (true, ⟨false, 156265061975948604⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 158200096359746221⟩), (true, ⟨false, 158200096173982866⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 156531974914188429⟩), (true, ⟨false, 156531975719947720⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157220052289815359⟩), (true, ⟨false, 157220051645649973⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142299888555311056⟩), (true, ⟨false, 123453176482908798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 142893116890008586⟩), (true, ⟨false, 123967033177415628⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 157668759660598210⟩), (true, ⟨false, 157668758613375455⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159605138808124908⟩), (true, ⟨false, 159605137284304411⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))))

private theorem ok_b0_p38_16 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨52563, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_17 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137345774935576208⟩), (true, ⟨false, 113223667485955463⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137998412275945068⟩), (true, ⟨false, 113774360625610396⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 138606046733865616⟩), (true, ⟨false, 114281103810768761⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139168508675308141⟩), (true, ⟨false, 114743712955836972⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 0 (.split 2 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 131087563099578722⟩), (true, ⟨false, 97164562189866939⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) .leafJointInward) (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 130838824453022268⟩), (true, ⟨false, 96713385197637415⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 130838824453022268⟩), (true, ⟨false, 96713385197637415⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 131340343149246517⟩), (true, ⟨false, 97081419097462426⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 131340343149246517⟩), (true, ⟨false, 97081419097462426⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 103564232218585615⟩), (true, ⟨false, 52127681023842516⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127275809571153738⟩), (true, ⟨false, 88683824992097431⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)))

private theorem ok_b0_p38_17 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_18 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137345774935576208⟩), (true, ⟨false, 113223667485955463⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 137998412275945068⟩), (true, ⟨false, 113774360625610396⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133588893096214362⟩), (true, ⟨false, 104412437998407493⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134211611740257518⟩), (true, ⟨false, 104914517261250097⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 160150714341570516⟩), (true, ⟨false, 160150713228153812⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 162117109717851675⟩), (true, ⟨false, 162117107778139979⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 138606046733865616⟩), (true, ⟨false, 114281103810768761⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139168508675308141⟩), (true, ⟨false, 114743712955836972⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 161557116366564007⟩), (true, ⟨false, 161557118248991036⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 134788992884971601⟩), (true, ⟨false, 105372679553768221⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 135320881927837344⟩), (true, ⟨false, 105786755120482799⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 132192705209292927⟩), (true, ⟨false, 98346150098779758⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132123066078382237⟩), (true, ⟨false, 97938742095340990⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127275809571153738⟩), (true, ⟨false, 88683824992097431⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 133298001565482002⟩), (true, ⟨false, 99198482024718215⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward)))

private theorem ok_b0_p38_18 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_19 : SlimCountTree1011 := .split 3 t_b0_p38_17 t_b0_p38_18

private theorem ok_b0_p38_19 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_17 ok_b0_p38_18

private def t_b0_p38_20 : SlimCountTree1011 := .split 1 t_b0_p38_16 t_b0_p38_19

private theorem ok_b0_p38_20 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨52563, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 800000⟩, lamU := ⟨105126, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_16 ok_b0_p38_19

private def t_b0_p38_21 : SlimCountTree1011 := .split 3 t_b0_p38_15 t_b0_p38_20

private theorem ok_b0_p38_21 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_21 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_15 ok_b0_p38_20

private def t_b0_p38_22 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p38_22 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 400000⟩, lamU := ⟨105126, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_23 : SlimCountTree1011 := .split 1 t_b0_p38_21 t_b0_p38_22

private theorem ok_b0_p38_23 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨52563, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 400000⟩, lamU := ⟨105126, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_21 ok_b0_p38_22

private def t_b0_p38_24 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 156669325139477138⟩), (true, ⟨false, 156669327396888146⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 160554597553051389⟩), (true, ⟨false, 160554597988887850⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 162117108631345607⟩), (true, ⟨false, 162117107571941530⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 163524895625761030⟩), (true, ⟨false, 163524895282465052⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 132192705209292927⟩), (true, ⟨false, 98346150098779758⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 133298001565482002⟩), (true, ⟨false, 99198482024718215⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) .leafJointInward))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 165225315145910958⟩), (true, ⟨false, 165225316935848545⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p38_24 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_25 : SlimCountTree1011 := .split 3 t_b0_p38_23 t_b0_p38_24

private theorem ok_b0_p38_25 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_23 ok_b0_p38_24

private def t_b0_p38_26 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p38_26 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 200000⟩, lamU := ⟨105126, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ } t_b0_p38_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_27 : SlimCountTree1011 := .split 1 t_b0_p38_25 t_b0_p38_26

private theorem ok_b0_p38_27 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 4
      specTight_b0_p38.rootBoxShift t_b0_p38_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨52563, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ }) (rBox := { pL := ⟨38, 100⟩, pU := ⟨39, 100⟩, lamL := ⟨52563, 200000⟩, lamU := ⟨105126, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 100000⟩, a0U := ⟨24463, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p38_25 ok_b0_p38_26

private def t_b0_p38_28 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 160554597079584915⟩), (true, ⟨false, 160554597141917377⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 167708999081667952⟩), (true, ⟨false, 167708998852623622⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p38_28 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 5
      specTight_b0_p38.rootBoxShift t_b0_p38_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_29 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_29 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 6
      specTight_b0_p38.rootBoxShift t_b0_p38_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_30 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_30 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 7
      specTight_b0_p38.rootBoxShift t_b0_p38_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_31 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_31 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 8
      specTight_b0_p38.rootBoxShift t_b0_p38_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_32 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_32 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 9
      specTight_b0_p38.rootBoxShift t_b0_p38_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p38_33 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p38_33 :
    checkSlimSubtree1011Fast sqN_b0_p38 rc0_b0_p38 specTight_b0_p38 10
      specTight_b0_p38.rootBoxShift t_b0_p38_33 = true := by
  prawitz_kernel_rfl

private def roots_b0_p38 : List SlimCountTree1011 :=
  [t_b0_p38_1, t_b0_p38_2, t_b0_p38_3, t_b0_p38_14, t_b0_p38_27, t_b0_p38_28, t_b0_p38_29, t_b0_p38_30, t_b0_p38_31, t_b0_p38_32, t_b0_p38_33]

private theorem roots_b0_p38_ok :
    checkSlimCountForest1011Fast specTight_b0_p38 roots_b0_p38 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p38_eq rc0_b0_p38_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p38_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p38_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p38_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p38_14
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p38_27
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p38_28
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p38_29
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p38_30
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p38_31
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p38_32
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p38_33
    (by decide))))))))))))

theorem b0_p38_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p38 P H) :
    Real.sqrt (spec_b0_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p38.n H - gaussianCDF (H / Real.sqrt (spec_b0_p38.n : ℝ))) ≤
      spec_b0_p38.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p38) (checkScalarTightSpec_sound tight_b0_p38_ok hyp) roots_b0_p38_ok

theorem b0_p38_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p38 P H) :
    Real.sqrt (spec_b0_p38.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p38.n H - gaussianCDF (H / Real.sqrt (spec_b0_p38.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p38) (checkScalarTightSpec_sound tight_b0_p38_ok hyp) (by prawitz_kernel_rfl) roots_b0_p38_ok

end BerryEsseen.Data.Compact10To11.N10

end
