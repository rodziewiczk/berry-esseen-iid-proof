module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p37 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    lamMax := ⟨53341, 125000⟩, d0 := ⟨167241, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨442917, 1000000⟩, outer1 := ⟨497761, 1000000⟩,
    hMinus := ⟨1652949, 1000000⟩, hPlus := ⟨1652949, 1000000⟩,
    dCap := ⟨624241, 500000⟩,
    bCharge := ⟨16717, 500000⟩, gCharge := ⟨1453057, 200000⟩, hCharge := ⟨1423679, 500000⟩,
    gapA := ⟨87469, 200000⟩, gapB := ⟨889371, 1000000⟩,
    quads := [
    { a := ⟨false, 168323, 200000⟩, fPlus := ⟨false, 436019, 1000000⟩, fMinus := ⟨false, 12741, 15625⟩, qBudget := ⟨97561, 250000⟩ },
    { a := ⟨false, 878731, 1000000⟩, fPlus := ⟨false, 436019, 1000000⟩, fMinus := ⟨false, 12741, 15625⟩, qBudget := ⟨439261, 1000000⟩ },
    { a := ⟨false, 420969, 500000⟩, fPlus := ⟨false, 217971, 500000⟩, fMinus := ⟨false, 163147, 200000⟩, qBudget := ⟨195249, 500000⟩ },
    { a := ⟨false, 35163, 40000⟩, fPlus := ⟨false, 217971, 500000⟩, fMinus := ⟨false, 163147, 200000⟩, qBudget := ⟨17581, 40000⟩ },
    { a := ⟨false, 748553, 1000000⟩, fPlus := ⟨false, 216507, 500000⟩, fMinus := ⟨false, 103431, 125000⟩, qBudget := ⟨80019, 200000⟩ },
    { a := ⟨false, 156489, 200000⟩, fPlus := ⟨false, 216507, 500000⟩, fMinus := ⟨false, 103431, 125000⟩, qBudget := ⟨449491, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 26347, 200000⟩, ⟨false, 253257, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p37 : FiniteCountSpec :=
  { spec_b0_p37 with rhoLo := ⟨1089441220, 1000000000⟩, thetaHiOpt := (some ⟨23448843, 1000000000⟩) }

private theorem tight_b0_p37_ok :
    checkScalarTightSpec spec_b0_p37 ⟨1089441220, 1000000000⟩ ⟨1089441220, 1000000000⟩
      (some ⟨23448843, 1000000000⟩) [⟨6404371, 1000000000⟩, ⟨5617065, 1000000000⟩, ⟨5597651, 1000000000⟩, ⟨5597172, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p37 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p37_eq :
    sqN_b0_p37 = sqrtCheckedF (DInterval.ofNat specTight_b0_p37.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p37 : ProbSlabCache :=
  { n := 11, pL := ⟨37, 100⟩, pU := ⟨38, 100⟩,
    massTbl := [(⟨false, 5999406983817495⟩, ⟨false, 7153948078510058⟩), (⟨false, 40447614826382467⟩, ⟨false, 46216775681803067⟩), (⟨false, 123952368016333340⟩, ⟨false, 135715928589421730⟩), (⟨false, 227912418610677405⟩, ⟨false, 239118540848028765⟩), (⟨false, 279376513135668960⟩, ⟨false, 280869397186573470⟩), (⟨false, 230937059908960020⟩, ⟨false, 239723072561574294⟩), (⟨false, 135629701851293958⟩, ⟨false, 146927044473223014⟩), (⟨false, 56896813701789930⟩, ⟨false, 64322899654176240⟩), (⟨false, 16707794499731940⟩, ⟨false, 19711856345634585⟩), (⟨false, 3270838076667095⟩, ⟨false, 4027153446957630⟩), (⟨false, 384193678846604⟩, ⟨false, 493651067691584⟩), (⟨false, 20512505219804⟩, ⟨false, 27505484710089⟩)],
    cumHiTbl := [⟨false, 7153948078510058⟩, ⟨false, 53370723760313125⟩, ⟨false, 189086652349734855⟩, ⟨false, 428205193197763620⟩, ⟨false, 709074590384337090⟩, ⟨false, 940011650293297572⟩, ⟨false, 1075641352144591992⟩, ⟨false, 1132538165846382252⟩, ⟨false, 1149245960346114357⟩, ⟨false, 1152516798422781507⟩, ⟨false, 1152900992101628133⟩, ⟨false, 1152921504606847938⟩],
    cdfMidTbl := [⟨⟨false, 6553599999999999⟩, ⟨false, 6553600000000001⟩⟩, ⟨⟨false, 49807359999999988⟩, ⟨false, 49807360000000012⟩⟩, ⟨⟨false, 179568639999999933⟩, ⟨false, 179568640000000067⟩⟩, ⟨⟨false, 413138943999999768⟩, ⟨false, 413138944000000232⟩⟩, ⟨⟨false, 693423308799999438⟩, ⟨false, 693423308800000562⟩⟩, ⟨⟨false, 928862175231998976⟩, ⟨false, 928862175232001024⟩⟩, ⟨⟨false, 1070125495091198514⟩, ⟨false, 1070125495091201486⟩⟩, ⟨⟨false, 1130666917887998184⟩, ⟨false, 1130666917888001816⟩⟩, ⟨⟨false, 1148829344727038019⟩, ⟨false, 1148829344727041981⟩⟩, ⟨⟨false, 1152461830094845964⟩, ⟨false, 1152461830094850036⟩⟩, ⟨⟨false, 1152897728338982913⟩, ⟨false, 1152897728338987007⟩⟩, ⟨⟨false, 1152921504606844928⟩, ⟨false, 1152921504606849024⟩⟩] }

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
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p37_4 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 3
      specTight_b0_p37.rootBoxShift t_b0_p37_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_5 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p37_5 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_6 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 132263489468137494⟩), (true, ⟨false, 132263489468137494⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p37_6 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_6 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_7 : ProbSlabCache :=
  { n := 11, pL := ⟨74, 200⟩, pU := ⟨75, 200⟩,
    massTbl := [(⟨false, 6553600000000000⟩, ⟨false, 7153948078510058⟩), (⟨false, 43253760000000000⟩, ⟨false, 46216775681803067⟩), (⟨false, 129761280000000000⟩, ⟨false, 135715928589421730⟩), (⟨false, 233570304000000000⟩, ⟨false, 239118540848028765⟩), (⟨false, 280284364800000000⟩, ⟨false, 280869397186573470⟩), (⟨false, 230937059908960020⟩, ⟨false, 235438866432000000⟩), (⟨false, 135629701851293958⟩, ⟨false, 141263319859200000⟩), (⟨false, 56896813701789930⟩, ⟨false, 60541422796800000⟩), (⟨false, 16707794499731940⟩, ⟨false, 18162426839040000⟩), (⟨false, 3270838076667095⟩, ⟨false, 3632485367808000⟩), (⟨false, 384193678846604⟩, ⟨false, 435898244136960⟩), (⟨false, 20512505219804⟩, ⟨false, 23776267862016⟩)],
    cumHiTbl := [⟨false, 7153948078510058⟩, ⟨false, 53370723760313125⟩, ⟨false, 189086652349734855⟩, ⟨false, 428205193197763620⟩, ⟨false, 709074590384337090⟩, ⟨false, 940011650293297572⟩, ⟨false, 1075641352144591992⟩, ⟨false, 1132538165846382252⟩, ⟨false, 1149245960346114357⟩, ⟨false, 1152516798422781507⟩, ⟨false, 1152900992101628133⟩, ⟨false, 1152921504606847938⟩],
    cdfMidTbl := [⟨⟨false, 6847795330776994⟩, ⟨false, 6847795330776996⟩⟩, ⟨⟨false, 51563080379157435⟩, ⟨false, 51563080379157459⟩⟩, ⟨⟨false, 184283747156222890⟩, ⟨false, 184283747156222969⟩⟩, ⟨⟨false, 420642862890678010⟩, ⟨false, 420642862890678419⟩⟩, ⟨⟨false, 701260458463855840⟩, ⟨false, 701260458463856579⟩⟩, ⟨⟨false, 934474922354552590⟩, ⟨false, 934474922354553791⟩⟩, ⟨⟨false, 1072916974624328614⟩, ⟨false, 1072916974624330277⟩⟩, ⟨⟨false, 1131618926212821904⟩, ⟨false, 1131618926212824227⟩⟩, ⟨⟨false, 1149042413835701374⟩, ⟨false, 1149042413835703862⟩⟩, ⟨⟨false, 1152490089341423844⟩, ⟨false, 1152490089341426442⟩⟩, ⟨⟨false, 1152899414959234712⟩, ⟨false, 1152899414959237332⟩⟩, ⟨⟨false, 1152921504606845657⟩, ⟨false, 1152921504606848278⟩⟩] }

private theorem pc_b0_p37_7_eq :
    pc_b0_p37_7 = buildProbSlabCache specTight_b0_p37.n ⟨74, 200⟩ ⟨75, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_8 : ProbSlabCache :=
  { n := 11, pL := ⟨75, 200⟩, pU := ⟨76, 200⟩,
    massTbl := [(⟨false, 5999406983817495⟩, ⟨false, 6553600000000000⟩), (⟨false, 40447614826382467⟩, ⟨false, 43253760000000000⟩), (⟨false, 123952368016333340⟩, ⟨false, 129761280000000000⟩), (⟨false, 227912418610677405⟩, ⟨false, 233570304000000000⟩), (⟨false, 279376513135668960⟩, ⟨false, 280284364800000000⟩), (⟨false, 235438866432000000⟩, ⟨false, 239723072561574294⟩), (⟨false, 141263319859200000⟩, ⟨false, 146927044473223014⟩), (⟨false, 60541422796800000⟩, ⟨false, 64322899654176240⟩), (⟨false, 18162426839040000⟩, ⟨false, 19711856345634585⟩), (⟨false, 3632485367808000⟩, ⟨false, 4027153446957630⟩), (⟨false, 435898244136960⟩, ⟨false, 493651067691584⟩), (⟨false, 23776267862016⟩, ⟨false, 27505484710089⟩)],
    cumHiTbl := [⟨false, 6553600000000000⟩, ⟨false, 49807360000000000⟩, ⟨false, 179568640000000000⟩, ⟨false, 413138944000000000⟩, ⟨false, 693423308800000000⟩, ⟨false, 928862175232000000⟩, ⟨false, 1070125495091200000⟩, ⟨false, 1130666917888000000⟩, ⟨false, 1148829344727040000⟩, ⟨false, 1152461830094848000⟩, ⟨false, 1152897728338984960⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 6270940112544064⟩, ⟨false, 6270940112544066⟩⟩, ⟨⟨false, 48102392027948435⟩, ⟨false, 48102392027948459⟩⟩, ⟨⟨false, 174940730165017895⟩, ⟨false, 174940730165018029⟩⟩, ⟨⟨false, 405694815209565905⟩, ⟨false, 405694815209566204⟩⟩, ⟨⟨false, 685565231608977545⟩, ⟨false, 685565231608978174⟩⟩, ⟨⟨false, 923174091154502243⟩, ⟨false, 923174091154503334⟩⟩, ⟨⟨false, 1067266210798575305⟩, ⟨false, 1067266210798576858⟩⟩, ⟨⟨false, 1129681328601946055⟩, ⟨false, 1129681328601947938⟩⟩, ⟨⟨false, 1148606394441923825⟩, ⟨false, 1148606394441925873⟩⟩, ⟨⟨false, 1152431943226176350⟩, ⟨false, 1152431943226178453⟩⟩, ⟨⟨false, 1152895925448202156⟩, ⟨false, 1152895925448204270⟩⟩, ⟨⟨false, 1152921504606846148⟩, ⟨false, 1152921504606848264⟩⟩] }

private theorem pc_b0_p37_8_eq :
    pc_b0_p37_8 = buildProbSlabCache specTight_b0_p37.n ⟨75, 200⟩ ⟨76, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_9 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127883310929844939⟩), (true, ⟨false, 127883310929844939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 126719204296511749⟩), (true, ⟨false, 126719202859384374⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 125510129445362496⟩), (true, ⟨false, 125510128876304171⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6271976], [0, 0, 0, 5841796], [0, 0, 0, 5411616], [0, 0, 0, 4981436], [0, 0, 0, 4551255]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 125944560489425244⟩), (true, ⟨false, 125944560108632970⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 12999072], [0, 0, 0, 12110589], [0, 0, 0, 11222105], [0, 0, 0, 10333622], [0, 0, 0, 9445139]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 126523330146485372⟩), (true, ⟨false, 126523330043370259⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 127883310929844939⟩), (true, ⟨false, 127883310929844939⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 1343582], [0, 0, 0, 3202569], [0, 0, 0, 5061556], [0, 0, 0, 6920543], [0, 0, 0, 8779530]⟩) (.active ⟨[0, 0, 0, 2212147], [0, 0, 0, 353160], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) .leafJointInward)

private theorem ok_b0_p37_9 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_7 specTight_b0_p37 4
      { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_10 : SlimCountTree1011 :=
  (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p37_10 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_8 specTight_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p37_11 : ProbSlabCache :=
  { n := 11, pL := ⟨150, 400⟩, pU := ⟨151, 400⟩,
    massTbl := [(⟨false, 6270940112544064⟩, ⟨false, 6553600000000000⟩), (⟨false, 41831451915404371⟩, ⟨false, 43253760000000000⟩), (⟨false, 126838338137069460⟩, ⟨false, 129761280000000000⟩), (⟨false, 230754085044548010⟩, ⟨false, 233570304000000000⟩), (⟨false, 279870416399411640⟩, ⟨false, 280284364800000000⟩), (⟨false, 235438866432000000⟩, ⟨false, 237608859545525160⟩), (⟨false, 141263319859200000⟩, ⟨false, 144092119644073524⟩), (⟨false, 60541422796800000⟩, ⟨false, 62415117803371080⟩), (⟨false, 18162426839040000⟩, ⟨false, 18925065839977935⟩), (⟨false, 3632485367808000⟩, ⟨false, 3825548784252580⟩), (⟨false, 435898244136960⟩, ⟨false, 463982222025817⟩), (⟨false, 23776267862016⟩, ⟨false, 25579158643994⟩)],
    cumHiTbl := [⟨false, 6553600000000000⟩, ⟨false, 49807360000000000⟩, ⟨false, 179568640000000000⟩, ⟨false, 413138944000000000⟩, ⟨false, 693423308800000000⟩, ⟨false, 928862175232000000⟩, ⟨false, 1070125495091200000⟩, ⟨false, 1130666917888000000⟩, ⟨false, 1148829344727040000⟩, ⟨false, 1152461830094848000⟩, ⟨false, 1152897728338984960⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 6410853975754312⟩, ⟨false, 6410853975754314⟩⟩, ⟨⟨false, 48948604504256365⟩, ⟨false, 48948604504256389⟩⟩, ⟨⟨false, 177243824034107255⟩, ⟨false, 177243824034107334⟩⟩, ⟨⟨false, 409409321499949580⟩, ⟨false, 409409321499949824⟩⟩, ⟨⟨false, 689496755316456710⟩, ⟨false, 689496755316457284⟩⟩, ⟨⟨false, 926027506038452594⟩, ⟨false, 926027506038454092⟩⟩, ⟨⟨false, 1068704371704426002⟩, ⟨false, 1068704371704427962⟩⟩, ⟨⟨false, 1130178371941268162⟩, ⟨false, 1130178371941270452⟩⟩, ⟨⟨false, 1148719127523722597⟩, ⟨false, 1148719127523725052⟩⟩, ⟨⟨false, 1152447095079045707⟩, ⟨false, 1152447095079048272⟩⟩, ⟨⟨false, 1152896841866281079⟩, ⟨false, 1152896841866283666⟩⟩, ⟨⟨false, 1152921504606845452⟩, ⟨false, 1152921504606848041⟩⟩] }

private theorem pc_b0_p37_11_eq :
    pc_b0_p37_11 = buildProbSlabCache specTight_b0_p37.n ⟨150, 400⟩ ⟨151, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p37_12 : ProbSlabCache :=
  { n := 11, pL := ⟨151, 400⟩, pU := ⟨152, 400⟩,
    massTbl := [(⟨false, 5999406983817495⟩, ⟨false, 6270940112544066⟩), (⟨false, 40447614826382467⟩, ⟨false, 41831451915404393⟩), (⟨false, 123952368016333340⟩, ⟨false, 126838338137069570⟩), (⟨false, 227912418610677405⟩, ⟨false, 230754085044548175⟩), (⟨false, 279376513135668960⟩, ⟨false, 279870416399411970⟩), (⟨false, 237608859545524698⟩, ⟨false, 239723072561574294⟩), (⟨false, 144092119644073062⟩, ⟨false, 146927044473223014⟩), (⟨false, 62415117803370750⟩, ⟨false, 64322899654176240⟩), (⟨false, 18925065839977770⟩, ⟨false, 19711856345634585⟩), (⟨false, 3825548784252525⟩, ⟨false, 4027153446957630⟩), (⟨false, 463982222025806⟩, ⟨false, 493651067691584⟩), (⟨false, 25579158643992⟩, ⟨false, 27505484710089⟩)],
    cumHiTbl := [⟨false, 6270940112544066⟩, ⟨false, 48102392027948459⟩, ⟨false, 174940730165018029⟩, ⟨false, 405694815209566204⟩, ⟨false, 685565231608978174⟩, ⟨false, 923174091154503334⟩, ⟨false, 1067266210798576858⟩, ⟨false, 1129681328601947938⟩, ⟨false, 1148606394441925873⟩, ⟨false, 1152431943226178453⟩, ⟨false, 1152895925448204270⟩, ⟨false, 1152921504606848264⟩],
    cdfMidTbl := [⟨⟨false, 6133807737136420⟩, ⟨false, 6133807737136422⟩⟩, ⟨⟨false, 47268578738898363⟩, ⟨false, 47268578738898387⟩⟩, ⟨⟨false, 172659279076261208⟩, ⟨false, 172659279076261342⟩⟩, ⟨⟨false, 401995590156065708⟩, ⟨false, 401995590156066007⟩⟩, ⟨⟨false, 681628999641702398⟩, ⟨false, 681628999641703027⟩⟩, ⟨⟨false, 920302022385781244⟩, ⟨false, 920302022385782335⟩⟩, ⟨⟨false, 1065810927599977922⟩, ⟨false, 1065810927599979475⟩⟩, ⟨⟨false, 1129175685116364182⟩, ⟨false, 1129175685116366065⟩⟩, ⟨⟨false, 1148491099127898317⟩, ⟨false, 1148491099127900530⟩⟩, ⟨⟨false, 1152416364349558132⟩, ⟨false, 1152416364349560455⟩⟩, ⟨⟨false, 1152894978177390294⟩, ⟨false, 1152894978177392639⟩⟩, ⟨⟨false, 1152921504606845780⟩, ⟨false, 1152921504606848127⟩⟩] }

private theorem pc_b0_p37_12_eq :
    pc_b0_p37_12 = buildProbSlabCache specTight_b0_p37.n ⟨151, 400⟩ ⟨152, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p37_13 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 127555033966512606⟩), (true, ⟨false, 127555035414272642⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 126368859735843799⟩), (true, ⟨false, 126368857686494439⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1712319], [0, 0, 0, 1644806], [0, 0, 0, 1577293], [0, 0, 0, 1509780], [0, 0, 0, 1442268]⟩) (.active ⟨[0, 0, 0, 1877638], [0, 0, 0, 1945151], [0, 0, 0, 2012664], [0, 0, 0, 2080176], [0, 0, 0, 2147689]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 126947781089419628⟩), (true, ⟨false, 126947780171770903⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 126782999784781622⟩), (true, ⟨false, 126783001497730577⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1712153], [0, 0, 0, 1644916], [0, 0, 0, 1577679], [0, 0, 0, 1510442], [0, 0, 0, 1443206]⟩) (.active ⟨[0, 0, 0, 1870770], [0, 0, 0, 1938007], [0, 0, 0, 2005244], [0, 0, 0, 2072481], [0, 0, 0, 2139718]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 127362065489734884⟩), (true, ⟨false, 127362065489734884⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 128110106221972697⟩), (true, ⟨false, 128110106221972697⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 1281510], [0, 0, 0, 2213139], [0, 0, 0, 3144769], [0, 0, 0, 4076399], [0, 0, 0, 5008029]⟩) (.active ⟨[0, 0, 0, 2267228], [0, 0, 0, 1335598], [0, 0, 0, 403968], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128524682182019739⟩), (true, ⟨false, 128524682182019739⟩)], [], (.normalized 10 (.active ⟨[0, 0, 0, 1250131], [0, 0, 0, 2182906], [0, 0, 0, 3115682], [0, 0, 0, 4048457], [0, 0, 0, 4981232]⟩) (.active ⟨[0, 0, 0, 2291707], [0, 0, 0, 1358932], [0, 0, 0, 426157], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 128719694068722902⟩), (true, ⟨false, 128719694068722902⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p37_13 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_11 specTight_b0_p37 4
      { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_14 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 128350000064101853⟩), (true, ⟨false, 128350000064101853⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127186958529240830⟩), (true, ⟨false, 127186959937521666⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 3268550], [0, 0, 0, 3493728], [0, 0, 0, 3718906], [0, 0, 0, 3944084], [0, 0, 0, 4169262]⟩) (.active ⟨[0, 0, 0, 307434], [0, 0, 0, 82256], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 127766160542812023⟩), (true, ⟨false, 127766160542812023⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127580710020544279⟩), (true, ⟨false, 127580710020544279⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 128160039876552150⟩), (true, ⟨false, 128160039876552150⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128346854877599741⟩), (true, ⟨false, 128346854877599741⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128929048376096612⟩), (true, ⟨false, 128929048376096612⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128740861666433215⟩), (true, ⟨false, 128740861666433215⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129323179477608018⟩), (true, ⟨false, 129323179477608018⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 129515147618602822⟩), (true, ⟨false, 129515147618602822⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_b0_p37_14 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_12 specTight_b0_p37 4
      { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_15 : SlimCountTree1011 := .split 0 t_b0_p37_13 t_b0_p37_14

private theorem ok_b0_p37_15 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_8 specTight_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_15 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨150, 400⟩, pU := ⟨151, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨151, 400⟩, pU := ⟨152, 400⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_11_eq pc_b0_p37_12_eq ok_b0_p37_13 ok_b0_p37_14

private def t_b0_p37_16 : SlimCountTree1011 := .split 3 t_b0_p37_10 t_b0_p37_15

private theorem ok_b0_p37_16 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_8 specTight_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_10 ok_b0_p37_15

private def t_b0_p37_17 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129890383138414056⟩), (true, ⟨false, 129890383138414056⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 119692365291954385⟩), (true, ⟨false, 105980686612099876⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 130097943309590272⟩), (true, ⟨false, 130097943309590272⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 122900932550352676⟩), (true, ⟨false, 113459596206501518⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 120424752003586432⟩), (true, ⟨false, 106641599613275906⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 129890383138414056⟩), (true, ⟨false, 129890383138414056⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 131067136671309050⟩), (true, ⟨false, 131067136671309050⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 130686320920333591⟩), (true, ⟨false, 130686320920333591⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 131863565510010502⟩), (true, ⟨false, 131863565510010502⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p37_17 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_8 specTight_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨53341, 2000000⟩, lamU := ⟨106682, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_18 : SlimCountTree1011 := .split 1 t_b0_p37_16 t_b0_p37_17

private theorem ok_b0_p37_18 :
    checkSlimSubtree1011Fast sqN_b0_p37 pc_b0_p37_8 specTight_b0_p37 4
      { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨53341, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨53341, 2000000⟩, lamU := ⟨106682, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_16 ok_b0_p37_17

private def t_b0_p37_19 : SlimCountTree1011 := .split 0 t_b0_p37_9 t_b0_p37_18

private theorem ok_b0_p37_19 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_19 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨74, 200⟩, pU := ⟨75, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨75, 200⟩, pU := ⟨76, 200⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p37_7_eq pc_b0_p37_8_eq ok_b0_p37_9 ok_b0_p37_18

private def t_b0_p37_20 : SlimCountTree1011 := .split 3 t_b0_p37_6 t_b0_p37_19

private theorem ok_b0_p37_20 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_6 ok_b0_p37_19

private def t_b0_p37_21 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117261303717456758⟩), (true, ⟨false, 99311356696472288⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117261303717456758⟩), (true, ⟨false, 99311356696472288⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117261303717456758⟩), (true, ⟨false, 99311356696472288⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) .leafJointInward)))

private theorem ok_b0_p37_21 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 1000000⟩, lamU := ⟨106682, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_22 : SlimCountTree1011 := .split 1 t_b0_p37_20 t_b0_p37_21

private theorem ok_b0_p37_22 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨53341, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 1000000⟩, lamU := ⟨106682, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_20 ok_b0_p37_21

private def t_b0_p37_23 : SlimCountTree1011 := .split 3 t_b0_p37_5 t_b0_p37_22

private theorem ok_b0_p37_23 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_5 ok_b0_p37_22

private def t_b0_p37_24 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p37_24 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 500000⟩, lamU := ⟨106682, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_25 : SlimCountTree1011 := .split 1 t_b0_p37_23 t_b0_p37_24

private theorem ok_b0_p37_25 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨53341, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 500000⟩, lamU := ⟨106682, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_23 ok_b0_p37_24

private def t_b0_p37_26 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 126719204296511749⟩), (true, ⟨false, 126719202859384374⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127883310929844939⟩), (true, ⟨false, 127883310929844939⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward) (.split 1 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127555033966512606⟩), (true, ⟨false, 127555035414272642⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 128719694068722902⟩), (true, ⟨false, 128719694068722902⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 128350000064101853⟩), (true, ⟨false, 128350000064101853⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 129515147618602822⟩), (true, ⟨false, 129515147618602822⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 132263489468137494⟩), (true, ⟨false, 132263489468137494⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 133054331438059086⟩), (true, ⟨false, 133054331438059086⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p37_26 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_27 : SlimCountTree1011 := .split 3 t_b0_p37_25 t_b0_p37_26

private theorem ok_b0_p37_27 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_25 ok_b0_p37_26

private def t_b0_p37_28 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_b0_p37_28 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 250000⟩, lamU := ⟨106682, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ } t_b0_p37_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_29 : SlimCountTree1011 := .split 1 t_b0_p37_27 t_b0_p37_28

private theorem ok_b0_p37_29 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 4
      specTight_b0_p37.rootBoxShift t_b0_p37_29 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨53341, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ }) (rBox := { pL := ⟨37, 100⟩, pU := ⟨38, 100⟩, lamL := ⟨53341, 250000⟩, lamU := ⟨106682, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨167241, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p37_27 ok_b0_p37_28

private def t_b0_p37_30 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 117525916045549050⟩), (true, ⟨false, 117525916045549050⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 118372254822910031⟩), (true, ⟨false, 118372254822910031⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_b0_p37_30 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 5
      specTight_b0_p37.rootBoxShift t_b0_p37_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_31 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_31 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 6
      specTight_b0_p37.rootBoxShift t_b0_p37_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_32 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_32 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 7
      specTight_b0_p37.rootBoxShift t_b0_p37_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_33 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_33 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 8
      specTight_b0_p37.rootBoxShift t_b0_p37_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_34 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_34 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 9
      specTight_b0_p37.rootBoxShift t_b0_p37_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_35 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_35 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 10
      specTight_b0_p37.rootBoxShift t_b0_p37_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p37_36 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p37_36 :
    checkSlimSubtree1011Fast sqN_b0_p37 rc0_b0_p37 specTight_b0_p37 11
      specTight_b0_p37.rootBoxShift t_b0_p37_36 = true := by
  prawitz_kernel_rfl

private def roots_b0_p37 : List SlimCountTree1011 :=
  [t_b0_p37_1, t_b0_p37_2, t_b0_p37_3, t_b0_p37_4, t_b0_p37_29, t_b0_p37_30, t_b0_p37_31, t_b0_p37_32, t_b0_p37_33, t_b0_p37_34, t_b0_p37_35, t_b0_p37_36]

private theorem roots_b0_p37_ok :
    checkSlimCountForest1011Fast specTight_b0_p37 roots_b0_p37 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p37_eq rc0_b0_p37_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p37_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p37_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p37_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p37_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p37_29
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p37_30
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p37_31
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p37_32
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p37_33
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p37_34
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p37_35
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p37_36
    (by decide)))))))))))))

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

end BerryEsseen.Data.Compact10To11.N11

end
