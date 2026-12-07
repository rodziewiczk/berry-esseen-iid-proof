module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p48 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    lamMax := ⟨45303, 200000⟩, d0 := ⟨10329, 100000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨72, 40⟩, rPos := ⟨76, 40⟩,
    outer0 := ⟨44097, 100000⟩, outer1 := ⟨92427, 200000⟩,
    hMinus := ⟨6397801, 5000000⟩, hPlus := ⟨10521297, 10000000⟩,
    dCap := ⟨10488973, 10000000⟩,
    bCharge := ⟨85951, 1000000⟩, gCharge := ⟨372913, 40000⟩, hCharge := ⟨850227, 200000⟩,
    gapA := ⟨736457, 1000000⟩, gapB := ⟨891247, 1000000⟩,
    quads := [
    { a := ⟨false, 6175967, 10000000⟩, fPlus := ⟨false, 3324493, 10000000⟩, fMinus := ⟨false, 4661877, 10000000⟩, qBudget := ⟨5727977, 10000000⟩ },
    { a := ⟨false, 3088151, 5000000⟩, fPlus := ⟨false, 16623, 50000⟩, fMinus := ⟨false, 2331087, 5000000⟩, qBudget := ⟨5728377, 10000000⟩ },
    { a := ⟨false, 5266941, 10000000⟩, fPlus := ⟨false, 167433, 500000⟩, fMinus := ⟨false, 4729557, 10000000⟩, qBudget := ⟨5818977, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 2631, 100000⟩, ⟨false, 41793, 500000⟩)),
    useAlloc := true }

private def specTight_b0_p48 : FiniteCountSpec :=
  { spec_b0_p48 with rhoLo := ⟨1000600140, 1000000000⟩, thetaHiOpt := (some ⟨45953138, 1000000000⟩) }

private theorem tight_b0_p48_ok :
    checkScalarTightSpec spec_b0_p48 ⟨1000600140, 1000000000⟩ ⟨1000600140, 1000000000⟩
      (some ⟨45953138, 1000000000⟩) [⟨12388049, 1000000000⟩, ⟨12035199, 1000000000⟩, ⟨12022804, 1000000000⟩, ⟨12022368, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p48 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p48_eq :
    sqN_b0_p48 = sqrtCheckedF (DInterval.ofNat specTight_b0_p48.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p48 : ProbSlabCache :=
  { n := 10, pL := ⟨48, 100⟩, pU := ⟨49, 100⟩,
    massTbl := [(⟨false, 1372465703913775⟩, ⟨false, 1666606902493891⟩), (⟨false, 13186435194465680⟩, ⟨false, 15384063715328220⟩), (⟨false, 57011940399601620⟩, ⟨false, 63903033894440295⟩), (⟨false, 146069808082639440⟩, ⟨false, 157299775740160800⟩), (⟨false, 245597765550712470⟩, ⟨false, 254099637734105940⟩), (⟨false, 281464214105470788⟩, ⟨false, 283159776752586216⟩), (⟨false, 216510933927285270⟩, ⟨false, 226712893151580570⟩), (⟨false, 114203569544062560⟩, ⟨false, 124469823691063800⟩), (⟨false, 39532004842175460⟩, ⟨false, 44845745300456850⟩), (⟨false, 8109129198394970⟩, ⟨false, 9574908582668350⟩), (⟨false, 748535002928766⟩, ⟨false, 919942197158331⟩)],
    cumHiTbl := [⟨false, 1666606902493891⟩, ⟨false, 17050670617822111⟩, ⟨false, 80953704512262406⟩, ⟨false, 238253480252423206⟩, ⟨false, 492353117986529146⟩, ⟨false, 773817332092000186⟩, ⟨false, 990328266019285666⟩, ⟨false, 1104531835563348346⟩, ⟨false, 1144063840405523896⟩, ⟨false, 1152172969603918886⟩, ⟨false, 1152921504606847654⟩],
    cdfMidTbl := [⟨⟨false, 1513115326307823⟩, ⟨false, 1513115326307824⟩⟩, ⟨⟨false, 15762842185711583⟩, ⟨false, 15762842185711604⟩⟩, ⟨⟨false, 76151247759786773⟩, ⟨false, 76151247759786839⟩⟩, ⟨⟨false, 227806272761347733⟩, ⟨false, 227806272761347919⟩⟩, ⟨⟨false, 477742588237221263⟩, ⟨false, 477742588237221659⟩⟩, ⟨⟨false, 760194890386655183⟩, ⟨false, 760194890386655831⟩⟩, ⟨⟨false, 981860532041146133⟩, ⟨false, 981860532041146991⟩⟩, ⟨⟨false, 1101148006329554573⟩, ⟨false, 1101148006329555551⟩⟩, ⟨⟨false, 1143275014846456103⟩, ⟨false, 1143275014846457126⟩⟩, ⟨⟨false, 1152091238851071953⟩, ⟨false, 1152091238851072986⟩⟩, ⟨⟨false, 1152921504606846455⟩, ⟨false, 1152921504606847490⟩⟩] }

private theorem rc0_b0_p48_eq :
    rc0_b0_p48 = buildProbSlabCache specTight_b0_p48.n
      specTight_b0_p48.rootBoxShift.pL specTight_b0_p48.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p48_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_1 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 0
      specTight_b0_p48.rootBoxShift t_b0_p48_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_2 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 1
      specTight_b0_p48.rootBoxShift t_b0_p48_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_3 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 2
      specTight_b0_p48.rootBoxShift t_b0_p48_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_4 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 3
      specTight_b0_p48.rootBoxShift t_b0_p48_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61263815927532280⟩), (true, ⟨false, 61263815927532280⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 43930187252106080⟩), (true, ⟨false, 26455722661731390⟩)], [(false, ⟨false, 43919819709448503⟩), (false, ⟨false, 43919282425790755⟩), (false, ⟨false, 43919254148215899⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 108706476500822351⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[(true, ⟨false, 14091875410366783⟩)], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) (.split 3 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)))))

private theorem ok_b0_p48_5 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 4
      specTight_b0_p48.rootBoxShift t_b0_p48_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_6 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 105041864567125345⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(true, ⟨false, 47709470569319288⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73383163281429269⟩), (true, ⟨false, 45388353836519801⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41998130729441027⟩), (true, ⟨false, 53416845460932158⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34714470545745560⟩), (true, ⟨false, 72530504212878971⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40795240242017915⟩), (true, ⟨false, 51559484444873773⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34022553814412470⟩), (true, ⟨false, 71097388659830894⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))))))

private theorem ok_b0_p48_6 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_7 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 97247893463763757⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 96226212646860730⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 97213769154116423⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95353016423759144⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 96338566248050604⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 88634903840748063⟩), (true, ⟨false, 77999800168568194⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81805487253105199⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 94129979589677781⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 94443144416713710⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95426644132993900⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 93336481002546330⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94310453539802242⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 86724677117546286⟩), (true, ⟨false, 76012867662514672⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80282722326004698⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_b0_p48_7 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨45303, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_8 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83454845454634396⟩), (true, ⟨false, 63456257802332230⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(true, ⟨false, 45999264704937265⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 83187810896693995⟩), (true, ⟨false, 62967411892251419⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73383163281429269⟩), (true, ⟨false, 45388353836519801⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 79504235361463275⟩), (true, ⟨false, 59727734510278858⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(true, ⟨false, 42355106891019993⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 77474220640289106⟩), (true, ⟨false, 57576536816623754⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67509268301948917⟩), (true, ⟨false, 40055280282641932⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 70911003136128166⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64742348173183256⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 52384892263530687⟩), (true, ⟨false, 60394415446915867⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46847673879207879⟩), (true, ⟨false, 73557255435946653⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40241608913276633⟩), (true, ⟨false, 51608048641618179⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33027283266008498⟩), (true, ⟨false, 70630986581058240⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17757069], [0, 0, 0, 16165477], [0, 0, 0, 14573885], [0, 0, 0, 12982294], [0, 0, 0, 11390702]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71337775653508078⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 54713292548991242⟩), (true, ⟨false, 62550231950181719⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49292993590226189⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56522609879962535⟩), (true, ⟨false, 64178027157945819⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51229288111912147⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 40795240242017915⟩), (true, ⟨false, 51559484444873773⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 34022553814412470⟩), (true, ⟨false, 71097388659830894⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31279110525906357⟩), (true, ⟨false, 68007238349743356⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67125242337754114⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 65857911420918077⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)))))

private theorem ok_b0_p48_8 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨45303, 800000⟩, lamU := ⟨90606, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_9 : SlimCountTree1011 := .split 1 t_b0_p48_7 t_b0_p48_8

private theorem ok_b0_p48_9 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 800000⟩, lamU := ⟨45303, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨45303, 800000⟩, lamU := ⟨90606, 800000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_7 ok_b0_p48_8

private def t_b0_p48_10 : SlimCountTree1011 := .split 3 t_b0_p48_6 t_b0_p48_9

private theorem ok_b0_p48_10 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_6 ok_b0_p48_9

private def t_b0_p48_11 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(true, ⟨false, 29236748494019358⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) .leafJointInward) (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[(true, ⟨false, 23241029492090544⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(true, ⟨false, 20709297826949196⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) .leafJointInward)) (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17632696850522100⟩), (true, ⟨false, 31664572112500129⟩)], [(false, ⟨false, 17375213144859751⟩), (false, ⟨false, 17319410907977654⟩), (true, ⟨false, 31658427475246204⟩), (false, ⟨false, 17306115080501400⟩), (true, ⟨false, 31654431156301845⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11414141868246085⟩), (true, ⟨false, 56909563370466035⟩)], [(true, ⟨false, 56789030093740980⟩), (true, ⟨false, 56771343636985928⟩), (true, ⟨false, 56768744685643651⟩)], .fast⟩, [], [], 0, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18791094938511644⟩), (true, ⟨false, 33636960585437460⟩)], [(false, ⟨false, 18757268638715716⟩), (false, ⟨false, 18750837495847045⟩), (false, ⟨false, 18749613201099670⟩)], .emptyVarId⟩, [], [], 0, false⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17632696850522100⟩), (true, ⟨false, 31664572112500129⟩)], [(false, ⟨false, 17375213144859751⟩), (false, ⟨false, 17319410907977654⟩), (true, ⟨false, 31658427475246204⟩), (false, ⟨false, 17306115080501400⟩), (true, ⟨false, 31654431156301845⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11414141868246085⟩), (true, ⟨false, 56909563370466035⟩)], [(true, ⟨false, 56789030093740980⟩), (true, ⟨false, 56771343636985928⟩), (true, ⟨false, 56768744685643651⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩)))) .leafJointInward) (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 17632696850522100⟩), (true, ⟨false, 31664572112500129⟩)], [(false, ⟨false, 17375213144859751⟩), (false, ⟨false, 17319410907977654⟩), (true, ⟨false, 31658427475246204⟩), (false, ⟨false, 17306115080501400⟩), (true, ⟨false, 31654431156301845⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 11414141868246085⟩), (true, ⟨false, 56909563370466035⟩)], [(true, ⟨false, 56789030093740980⟩), (true, ⟨false, 56771343636985928⟩), (true, ⟨false, 56768744685643651⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6034067108258544⟩), (true, ⟨false, 50615195692529314⟩)], [(true, ⟨false, 50459426903882633⟩), (true, ⟨false, 50432925793060430⟩), (true, ⟨false, 50428407353317444⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward)))

private theorem ok_b0_p48_11 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨45303, 400000⟩, lamU := ⟨90606, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_12 : SlimCountTree1011 := .split 1 t_b0_p48_10 t_b0_p48_11

private theorem ok_b0_p48_12 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨45303, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 400000⟩, lamU := ⟨45303, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨45303, 400000⟩, lamU := ⟨90606, 400000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_10 ok_b0_p48_11

private def t_b0_p48_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 99349051601909939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 70115542939862699⟩), (true, ⟨false, 42814123072542260⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64723594670725149⟩), (true, ⟨false, 54710429558655865⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 2 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 50911704076573339⟩), (true, ⟨false, 51688636824266566⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 49714120575240127⟩), (true, ⟨false, 54740947035979590⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48514557020866558⟩), (true, ⟨false, 57835802780821933⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 47310846852443825⟩), (true, ⟨false, 60975027370981932⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 2 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46100644382356750⟩), (true, ⟨false, 64160339313703040⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 44881377219171311⟩), (true, ⟨false, 67393386157759359⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 46301230560830471⟩), (true, ⟨false, 76124016348332612⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.leaf ⟨⟨[(true, ⟨false, 8570561656889708⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 6034067108258544⟩), (true, ⟨false, 50615195692529314⟩)], [(true, ⟨false, 50459426903882633⟩), (true, ⟨false, 50432925793060430⟩), (true, ⟨false, 50428407353317444⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_b0_p48_13 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨45303, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ } t_b0_p48_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_14 : SlimCountTree1011 := .split 3 t_b0_p48_12 t_b0_p48_13

private theorem ok_b0_p48_14 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 5
      specTight_b0_p48.rootBoxShift t_b0_p48_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨45303, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ }) (rBox := { pL := ⟨48, 100⟩, pU := ⟨49, 100⟩, lamL := ⟨0, 200000⟩, lamU := ⟨45303, 200000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 100000⟩, a0U := ⟨10329, 100000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p48_12 ok_b0_p48_13

private def t_b0_p48_15 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_15 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 6
      specTight_b0_p48.rootBoxShift t_b0_p48_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_16 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_16 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 7
      specTight_b0_p48.rootBoxShift t_b0_p48_16 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_17 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_17 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 8
      specTight_b0_p48.rootBoxShift t_b0_p48_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_18 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_18 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 9
      specTight_b0_p48.rootBoxShift t_b0_p48_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p48_19 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p48_19 :
    checkSlimSubtree1011Fast sqN_b0_p48 rc0_b0_p48 specTight_b0_p48 10
      specTight_b0_p48.rootBoxShift t_b0_p48_19 = true := by
  prawitz_kernel_rfl

private def roots_b0_p48 : List SlimCountTree1011 :=
  [t_b0_p48_1, t_b0_p48_2, t_b0_p48_3, t_b0_p48_4, t_b0_p48_5, t_b0_p48_14, t_b0_p48_15, t_b0_p48_16, t_b0_p48_17, t_b0_p48_18, t_b0_p48_19]

private theorem roots_b0_p48_ok :
    checkSlimCountForest1011Fast specTight_b0_p48 roots_b0_p48 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p48_eq rc0_b0_p48_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p48_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p48_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p48_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p48_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p48_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p48_14
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p48_15
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p48_16
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p48_17
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p48_18
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p48_19
    (by decide))))))))))))

theorem b0_p48_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) ≤
      spec_b0_p48.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p48) (checkScalarTightSpec_sound tight_b0_p48_ok hyp) roots_b0_p48_ok

theorem b0_p48_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p48 P H) :
    Real.sqrt (spec_b0_p48.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p48.n H - gaussianCDF (H / Real.sqrt (spec_b0_p48.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p48) (checkScalarTightSpec_sound tight_b0_p48_ok hyp) (by prawitz_kernel_rfl) roots_b0_p48_ok

end BerryEsseen.Data.Compact10To11.N10

end
