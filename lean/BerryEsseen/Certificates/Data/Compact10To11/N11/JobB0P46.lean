module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p46 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    lamMax := ⟨71717, 250000⟩, d0 := ⟨59491, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨9, 5⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨92793, 200000⟩, outer1 := ⟨124157, 250000⟩,
    hMinus := ⟨195171, 125000⟩, hPlus := ⟨195171, 125000⟩,
    dCap := ⟨1027581, 1000000⟩,
    bCharge := ⟨19207, 500000⟩, gCharge := ⟨1662717, 200000⟩, hCharge := ⟨3448161, 1000000⟩,
    gapA := ⟨332639, 500000⟩, gapB := ⟨12506, 15625⟩,
    quads := [
    { a := ⟨false, 576191, 1000000⟩, fPlus := ⟨false, 198631, 500000⟩, fMinus := ⟨false, 227293, 500000⟩, qBudget := ⟨95453, 250000⟩ },
    { a := ⟨false, 323483, 500000⟩, fPlus := ⟨false, 198631, 500000⟩, fMinus := ⟨false, 227293, 500000⟩, qBudget := ⟨124037, 250000⟩ },
    { a := ⟨false, 288181, 500000⟩, fPlus := ⟨false, 397267, 1000000⟩, fMinus := ⟨false, 56837, 125000⟩, qBudget := ⟨382053, 1000000⟩ },
    { a := ⟨false, 323589, 500000⟩, fPlus := ⟨false, 397267, 1000000⟩, fMinus := ⟨false, 56837, 125000⟩, qBudget := ⟨124103, 250000⟩ },
    { a := ⟨false, 241307, 500000⟩, fPlus := ⟨false, 79489, 200000⟩, fMinus := ⟨false, 458849, 1000000⟩, qBudget := ⟨195581, 500000⟩ },
    { a := ⟨false, 545569, 1000000⟩, fPlus := ⟨false, 79489, 200000⟩, fMinus := ⟨false, 458849, 1000000⟩, qBudget := ⟨253189, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 419, 200000⟩, ⟨false, 130257, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p46 : FiniteCountSpec :=
  { spec_b0_p46 with rhoLo := ⟨1005411372, 1000000000⟩, thetaHiOpt := (some ⟨50195583, 1000000000⟩) }

private theorem tight_b0_p46_ok :
    checkScalarTightSpec spec_b0_p46 ⟨1005411372, 1000000000⟩ ⟨1005411372, 1000000000⟩
      (some ⟨50195583, 1000000000⟩) [⟨13625267, 1000000000⟩, ⟨13147070, 1000000000⟩, ⟨13128266, 1000000000⟩, ⟨13127526, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p46 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p46_eq :
    sqN_b0_p46 = sqrtCheckedF (DInterval.ofNat specTight_b0_p46.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p46 : ProbSlabCache :=
  { n := 11, pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    massTbl := [(⟨false, 1068647084994670⟩, ⟨false, 1312596064787208⟩), (⟨false, 10424349866834805⟩, ⟨false, 12299511273746807⟩), (⟨false, 46221173937852430⟩, ⟨false, 52386807277069705⟩), (⟨false, 122965764627116895⟩, ⟨false, 133877396374733715⟩), (⟨false, 218090224055641080⟩, ⟨false, 228087416045842650⟩), (⟨false, 270761070620022444⟩, ⟨false, 272015362839856944⟩), (⟨false, 231716790567284946⟩, ⟨false, 240108873946058040⟩), (⟨false, 140991697964220840⟩, ⟨false, 152090526623513940⟩), (⟨false, 60052019503279320⟩, ⟨false, 67436365578350505⟩), (⟨false, 17051808007103980⟩, ⟨false, 19934020013726280⟩), (⟨false, 2905122845654744⟩, ⟨false, 3535467700547684⟩), (⟨false, 224975843266193⟩, ⟨false, 285020552188235⟩)],
    cumHiTbl := [⟨false, 1312596064787208⟩, ⟨false, 13612107338534015⟩, ⟨false, 65998914615603720⟩, ⟨false, 199876310990337435⟩, ⟨false, 427963727036180085⟩, ⟨false, 699979089876037029⟩, ⟨false, 931695880443322437⟩, ⟨false, 1072687578407543937⟩, ⟨false, 1132739597910823422⟩, ⟨false, 1149791405917927512⟩, ⟨false, 1152696528763582289⟩, ⟨false, 1152921504606848484⟩],
    cdfMidTbl := [⟨⟨false, 1184926308505949⟩, ⟨false, 1184926308505951⟩⟩, ⟨⟨false, 12513707744034781⟩, ⟨false, 12513707744034805⟩⟩, ⟨⟨false, 61746262580678806⟩, ⟨false, 61746262580678885⟩⟩, ⟨⟨false, 190118999023890781⟩, ⟨false, 190118999023891025⟩⟩, ⟨⟨false, 413271606299006761⟩, ⟨false, 413271606299007665⟩⟩, ⟨⟨false, 684808704123493717⟩, ⟨false, 684808704123495083⟩⟩, ⟨⟨false, 920817583541038489⟩, ⟨false, 920817583541040317⟩⟩, ⟨⟨false, 1067338449935108239⟩, ⟨false, 1067338449935110397⟩⟩, ⟨⟨false, 1131013405891409599⟩, ⟨false, 1131013405891411922⟩⟩, ⟨⟨false, 1149461290327347369⟩, ⟨false, 1149461290327349747⟩⟩, ⟨⟨false, 1152668118836772063⟩, ⟨false, 1152668118836774463⟩⟩, ⟨⟨false, 1152921504606845552⟩, ⟨false, 1152921504606847953⟩⟩] }

private theorem rc0_b0_p46_eq :
    rc0_b0_p46 = buildProbSlabCache specTight_b0_p46.n
      specTight_b0_p46.rootBoxShift.pL specTight_b0_p46.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_1 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 0
      specTight_b0_p46.rootBoxShift t_b0_p46_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_2 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 1
      specTight_b0_p46.rootBoxShift t_b0_p46_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_3 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 2
      specTight_b0_p46.rootBoxShift t_b0_p46_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_4 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 3
      specTight_b0_p46.rootBoxShift t_b0_p46_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66756787221589376⟩), (true, ⟨false, 46717608902690664⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52958405370823586⟩), (true, ⟨false, 72452956529952723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36798180278878760⟩), (true, ⟨false, 4690414287297842⟩)], [(false, ⟨false, 36506187676937849⟩), (false, ⟨false, 36426040254122662⟩), (false, ⟨false, 36403855515069869⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_b0_p46_5 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 4
      specTight_b0_p46.rootBoxShift t_b0_p46_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_6 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41106281898582353⟩), (true, ⟨false, 4968205807436925⟩)], [(false, ⟨false, 40048521371516483⟩), (false, ⟨false, 39739286261216626⟩), (false, ⟨false, 39646372917287027⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 33042629575803881⟩), (true, ⟨false, 21178560861383864⟩)], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 27050398665282483⟩), (true, ⟨false, 15422812292227020⟩)], [(false, ⟨false, 26574626531334028⟩), (false, ⟨false, 26442877656715837⟩), (false, ⟨false, 26405667289005702⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 84939908827057519⟩), (true, ⟨false, 63161698996424492⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79772909592568401⟩), (true, ⟨false, 58113693801575839⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 46584493118182344⟩), (true, ⟨false, 9156236048997153⟩)], [(false, ⟨false, 45810606179222314⟩), (false, ⟨false, 45624642149249486⟩), (false, ⟨false, 45579235525658006⟩)], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51299058917836644⟩), (true, ⟨false, 12931222497299889⟩)], [(false, ⟨false, 50774337244645230⟩), (false, ⟨false, 50664894428048906⟩), (false, ⟨false, 50641860980622752⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 38071229106883634⟩), (true, ⟨false, 25664684281671532⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 40886003252437325⟩), (true, ⟨false, 28167852267234338⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27953809622298969⟩), (true, ⟨false, 15703146843226172⟩)], [(false, ⟨false, 27124214909067224⟩), (true, ⟨false, 14890134072987710⟩), (false, ⟨false, 26695720414799963⟩), (true, ⟨false, 14599749852555017⟩), (false, ⟨false, 26486701953254963⟩), (true, ⟨false, 14481635404564732⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45390726596257475⟩), (true, ⟨false, 7779955197576504⟩)], [(false, ⟨false, 44492984482932215⟩), (false, ⟨false, 44267044457670663⟩), (false, ⟨false, 44209061230653200⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 32353984490657689⟩), (true, ⟨false, 19993896662768128⟩)], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37601181421602776⟩), (true, ⟨false, 24663414674204164⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 22839205], [0, 0, 0, 22010544], [0, 0, 0, 21181883], [0, 0, 0, 20353222], [0, 0, 0, 19524562]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p46_7 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_8 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45829492671193247⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69173490450161527⟩), (true, ⟨false, 90457363794728592⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65049627692168062⟩), (true, ⟨false, 85759322318564957⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 30089611526024635⟩), (true, ⟨false, 43219808816609867⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 32725409686333518⟩), (true, ⟨false, 45949278119529096⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20694985942950733⟩), (true, ⟨false, 35880062880805288⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 21657440003575410⟩), (true, ⟨false, 62344947245603616⟩)], [(true, ⟨false, 62141087300914369⟩), (true, ⟨false, 62118988887553892⟩), (true, ⟨false, 62116586438504546⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 25532669971430084⟩), (true, ⟨false, 66646084537422857⟩)], [(true, ⟨false, 66633716574810550⟩), (true, ⟨false, 66632469085320509⟩), (true, ⟨false, 66632342940051565⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 25471767321835643⟩), (true, ⟨false, 37822378195417618⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28693256346274869⟩), (true, ⟨false, 41167383543020098⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 16335909314269796⟩), (true, ⟨false, 30871036200325994⟩)], [(false, ⟨false, 15848428043274663⟩), (true, ⟨false, 30624657795614875⟩), (false, ⟨false, 15683354049455907⟩), (true, ⟨false, 30536723446818606⟩), (false, ⟨false, 15624954220442170⟩), (true, ⟨false, 30505133002260563⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 17828561207961961⟩), (true, ⟨false, 57288414141677039⟩)], [(true, ⟨false, 56929085415791421⟩), (true, ⟨false, 56886612482087492⟩), (true, ⟨false, 56881567465963381⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22290531405801147⟩), (true, ⟨false, 62276291541801320⟩)], [(true, ⟨false, 62135274843456178⟩), (true, ⟨false, 62120095714394030⟩), (true, ⟨false, 62118459835970505⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_b0_p46_8 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_9 : SlimCountTree1011 := .split 2 t_b0_p46_7 t_b0_p46_8

private theorem ok_b0_p46_9 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_9 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_7 ok_b0_p46_8

private def t_b0_p46_10 : SlimCountTree1011 := .split 1 t_b0_p46_6 t_b0_p46_9

private theorem ok_b0_p46_10 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_10 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_6 ok_b0_p46_9

private def t_b0_p46_11 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90794877141520795⟩), (true, ⟨false, 73539234307383850⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86866993794477928⟩), (true, ⟨false, 98365082241072364⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78109346165886586⟩), (true, ⟨false, 94825743685929232⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15366126], [0, 0, 0, 14526106], [0, 0, 0, 13686086], [0, 0, 0, 12846066], [0, 0, 0, 12006046]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89378317221825611⟩), (true, ⟨false, 72015597023115209⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85953983674471453⟩), (true, ⟨false, 97238385876738953⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 76949908893855297⟩), (true, ⟨false, 93496192616125845⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15275925], [0, 0, 0, 14443738], [0, 0, 0, 13611552], [0, 0, 0, 12779365], [0, 0, 0, 11947178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 76155034465237424⟩), (true, ⟨false, 92532893160001476⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15218831], [0, 0, 0, 14392380], [0, 0, 0, 13565929], [0, 0, 0, 12739478], [0, 0, 0, 11913027]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))))

private theorem ok_b0_p46_11 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_11 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_12 : ProbSlabCache :=
  { n := 11, pL := ⟨92, 200⟩, pU := ⟨93, 200⟩,
    massTbl := [(⟨false, 1184926308505949⟩, ⟨false, 1312596064787208⟩), (⟨false, 11328781435528832⟩, ⟨false, 12299511273746807⟩), (⟨false, 49232554836644025⟩, ⟨false, 52386807277069705⟩), (⟨false, 128372736443211975⟩, ⟨false, 133877396374733715⟩), (⟨false, 223152607275115980⟩, ⟨false, 228087416045842650⟩), (⟨false, 271537097824486956⟩, ⟨false, 272015362839856944⟩), (⟨false, 231716790567284946⟩, ⟨false, 236008879417545234⟩), (⟨false, 140991697964220840⟩, ⟨false, 146520866394070080⟩), (⟨false, 60052019503279320⟩, ⟨false, 63674955956301525⟩), (⟨false, 17051808007103980⟩, ⟨false, 18447884435937825⟩), (⟨false, 2905122845654744⟩, ⟨false, 3206828509424716⟩), (⟨false, 224975843266193⟩, ⟨false, 253385770073490⟩)],
    cumHiTbl := [⟨false, 1312596064787208⟩, ⟨false, 13612107338534015⟩, ⟨false, 65998914615603720⟩, ⟨false, 199876310990337435⟩, ⟨false, 427963727036180085⟩, ⟨false, 699979089876037029⟩, ⟨false, 931695880443322437⟩, ⟨false, 1072687578407543937⟩, ⟨false, 1132739597910823422⟩, ⟨false, 1149791405917927512⟩, ⟨false, 1152696528763582289⟩, ⟨false, 1152921504606848484⟩],
    cdfMidTbl := [⟨⟨false, 1247276943564513⟩, ⟨false, 1247276943564515⟩⟩, ⟨⟨false, 13052898246605375⟩, ⟨false, 13052898246605399⟩⟩, ⟨⟨false, 63844524782943975⟩, ⟨false, 63844524782944054⟩⟩, ⟨⟨false, 194957793283724970⟩, ⟨false, 194957793283725214⟩⟩, ⟨⟨false, 420594580936231860⟩, ⟨false, 420594580936232434⟩⟩, ⟨⟨false, 692408199550182042⟩, ⟨false, 692408199550183078⟩⟩, ⟨⟨false, 926294336497069236⟩, ⟨false, 926294336497070734⟩⟩, ⟨⟨false, 1070044952228544846⟩, ⟨false, 1070044952228546674⟩⟩, ⟨⟨false, 1131891147368830776⟩, ⟨false, 1131891147368832769⟩⟩, ⟨⟨false, 1149629978533098836⟩, ⟨false, 1149629978533100884⟩⟩, ⟨⟨false, 1152682707617182174⟩, ⟨false, 1152682707617184233⟩⟩, ⟨⟨false, 1152921504606846198⟩, ⟨false, 1152921504606848259⟩⟩] }

private theorem pc_b0_p46_12_eq :
    pc_b0_p46_12 = buildProbSlabCache specTight_b0_p46.n ⟨92, 200⟩ ⟨93, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_13 : ProbSlabCache :=
  { n := 11, pL := ⟨93, 200⟩, pU := ⟨94, 200⟩,
    massTbl := [(⟨false, 1068647084994670⟩, ⟨false, 1184926308505951⟩), (⟨false, 10424349866834805⟩, ⟨false, 11328781435528854⟩), (⟨false, 46221173937852430⟩, ⟨false, 49232554836644080⟩), (⟨false, 122965764627116895⟩, ⟨false, 128372736443212140⟩), (⟨false, 218090224055641080⟩, ⟨false, 223152607275116640⟩), (⟨false, 270761070620022444⟩, ⟨false, 271537097824487418⟩), (⟨false, 236008879417544772⟩, ⟨false, 240108873946058040⟩), (⟨false, 146520866394069750⟩, ⟨false, 152090526623513940⟩), (⟨false, 63674955956301360⟩, ⟨false, 67436365578350505⟩), (⟨false, 18447884435937770⟩, ⟨false, 19934020013726280⟩), (⟨false, 3206828509424694⟩, ⟨false, 3535467700547684⟩), (⟨false, 253385770073489⟩, ⟨false, 285020552188235⟩)],
    cumHiTbl := [⟨false, 1184926308505951⟩, ⟨false, 12513707744034805⟩, ⟨false, 61746262580678885⟩, ⟨false, 190118999023891025⟩, ⟨false, 413271606299007665⟩, ⟨false, 684808704123495083⟩, ⟨false, 920817583541040317⟩, ⟨false, 1067338449935110397⟩, ⟨false, 1131013405891411922⟩, ⟨false, 1149461290327349747⟩, ⟨false, 1152668118836774463⟩, ⟨false, 1152921504606847953⟩],
    cdfMidTbl := [⟨⟨false, 1125422187800306⟩, ⟨false, 1125422187800308⟩⟩, ⟨⟨false, 11993935992050210⟩, ⟨false, 11993935992050234⟩⟩, ⟨⟨false, 59703139780658935⟩, ⟨false, 59703139780659069⟩⟩, ⟨⟨false, 185359775111219995⟩, ⟨false, 185359775111220294⟩⟩, ⟨⟨false, 405996308508543115⟩, ⟨false, 405996308508543744⟩⟩, ⟨⟨false, 677182432656051223⟩, ⟨false, 677182432656052314⟩⟩, ⟨⟨false, 915266025217478143⟩, ⟨false, 915266025217480158⟩⟩, ⟨⟨false, 1064567272061833903⟩, ⟨false, 1064567272061836248⟩⟩, ⟨⟨false, 1130105612812760023⟩, ⟨false, 1130105612812762533⟩⟩, ⟨⟨false, 1149285064644408153⟩, ⟨false, 1149285064644410773⟩⟩, ⟨⟨false, 1152652724261796142⟩, ⟨false, 1152652724261798773⟩⟩, ⟨⟨false, 1152921504606845887⟩, ⟨false, 1152921504606848520⟩⟩] }

private theorem pc_b0_p46_13_eq :
    pc_b0_p46_13 = buildProbSlabCache specTight_b0_p46.n ⟨93, 200⟩ ⟨94, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_14 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 100285876191993704⟩), (true, ⟨false, 94066106443196986⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94927279896428420⟩), (true, ⟨false, 100898849290096612⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99767985590338898⟩), (true, ⟨false, 93524888014571083⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 95032597396041617⟩), (true, ⟨false, 100955381505870687⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_14 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_12 specTight_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_15 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103071794289707778⟩), (true, ⟨false, 103071794289707778⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 99541017060000631⟩), (true, ⟨false, 99541017060000631⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98239665730462954⟩), (true, ⟨false, 98239665730462954⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 100279837407019635⟩), (true, ⟨false, 100279837407019635⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99112844334990958⟩), (true, ⟨false, 99112844334990958⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 101183201409019834⟩), (true, ⟨false, 101183201409019834⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103641827040516108⟩), (true, ⟨false, 103641827040516108⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 100889894750164738⟩), (true, ⟨false, 100889894750164738⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99857937708948588⟩), (true, ⟨false, 99857937708948588⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 101370749626025364⟩), (true, ⟨false, 101370749626025364⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100474407667473122⟩), (true, ⟨false, 100474407667473122⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 102300708908562829⟩), (true, ⟨false, 102300708908562829⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 98357101372029253⟩), (true, ⟨false, 92168168397848761⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93664156440991245⟩), (true, ⟨false, 99618382548444549⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 98908385830307019⟩), (true, ⟨false, 92679050060888448⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94315576774906565⟩), (true, ⟨false, 100228546477640443⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p46_15 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_12 specTight_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_16 : SlimCountTree1011 := .split 3 t_b0_p46_14 t_b0_p46_15

private theorem ok_b0_p46_16 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_12 specTight_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_14 ok_b0_p46_15

private def t_b0_p46_17 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 99123557655818524⟩), (true, ⟨false, 92858332283989422⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94633970591582743⟩), (true, ⟨false, 100502267699970913⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 98440838757942691⟩), (true, ⟨false, 92153255702537702⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94064137249680787⟩), (true, ⟨false, 99876829335790108⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_17 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_13 specTight_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_18 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103689278351881913⟩), (true, ⟨false, 103689278351881913⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 101722057309268015⟩), (true, ⟨false, 101722057309268015⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 100961805560520957⟩), (true, ⟨false, 100961805560520957⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 101943582285599898⟩), (true, ⟨false, 101943582285599898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101319785198124119⟩), (true, ⟨false, 101319785198124119⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 102898039212373145⟩), (true, ⟨false, 102898039212373145⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 103218476075289724⟩), (true, ⟨false, 103218476075289724⟩)], [], (.coupled 10 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 102035182184131870⟩), (true, ⟨false, 102035182184131870⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101548099464706352⟩), (true, ⟨false, 101548099464706352⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 101996819640489076⟩), (true, ⟨false, 101996819640489076⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 101646600442021272⟩), (true, ⟨false, 101646600442021272⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 102973657924359768⟩), (true, ⟨false, 102973657924359768⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 98935098403331741⟩), (true, ⟨false, 92672891575884018⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94447793424626504⟩), (true, ⟨false, 100313554754409081⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 98440838757942691⟩), (true, ⟨false, 92153255702537702⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 94064137249680787⟩), (true, ⟨false, 99876829335790108⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p46_18 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_13 specTight_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_19 : SlimCountTree1011 := .split 3 t_b0_p46_17 t_b0_p46_18

private theorem ok_b0_p46_19 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_13 specTight_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_17 ok_b0_p46_18

private def t_b0_p46_20 : SlimCountTree1011 := .split 0 t_b0_p46_16 t_b0_p46_19

private theorem ok_b0_p46_20 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_20 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_12_eq pc_b0_p46_13_eq ok_b0_p46_16 ok_b0_p46_19

private def t_b0_p46_21 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 95740064554773389⟩), (true, ⟨false, 83776226684671697⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 90794877141520795⟩), (true, ⟨false, 73539234307383850⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 96039231162052403⟩), (true, ⟨false, 84201948438309877⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1612334], [0, 0, 0, 2479703], [0, 0, 0, 3347073], [0, 0, 0, 4214442], [0, 0, 0, 5081812]⟩) (.active ⟨[0, 0, 0, 1564082], [0, 0, 0, 696713], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86866993794477928⟩), (true, ⟨false, 98365082241072364⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11921360], [0, 0, 0, 11081340], [0, 0, 0, 10241320], [0, 0, 0, 9401300], [0, 0, 0, 8561280]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78109346165886586⟩), (true, ⟨false, 94825743685929232⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86003222256111035⟩), (true, ⟨false, 97477644819643478⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77230106396021611⟩), (true, ⟨false, 93910159290251507⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 94410370991460544⟩), (true, ⟨false, 82366312016492265⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89401196778816740⟩), (true, ⟨false, 72037378418397698⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 95601769280966736⟩), (true, ⟨false, 83659085961052941⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1566365], [0, 0, 0, 2439376], [0, 0, 0, 3312388], [0, 0, 0, 4185400], [0, 0, 0, 5058411]⟩) (.active ⟨[0, 0, 0, 1603995], [0, 0, 0, 730984], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85980327252535641⟩), (true, ⟨false, 97265444608787206⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 11847644], [0, 0, 0, 11018983], [0, 0, 0, 10190323], [0, 0, 0, 9361662], [0, 0, 0, 8533001]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77370511120310868⟩), (true, ⟨false, 93781145617985636⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85980327252535641⟩), (true, ⟨false, 97265444608787206⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77370511120310868⟩), (true, ⟨false, 93781145617985636⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_21 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 2000000⟩, lamU := ⟨143434, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_21 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_22 : SlimCountTree1011 := .split 1 t_b0_p46_20 t_b0_p46_21

private theorem ok_b0_p46_22 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨71717, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 2000000⟩, lamU := ⟨143434, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_20 ok_b0_p46_21

private def t_b0_p46_23 : SlimCountTree1011 := .split 3 t_b0_p46_11 t_b0_p46_22

private theorem ok_b0_p46_23 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_23 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_11 ok_b0_p46_22

private def t_b0_p46_24 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85597236115855217⟩), (true, ⟨false, 63520914980417213⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80273650313278096⟩), (true, ⟨false, 53855642853166448⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85673751374583872⟩), (true, ⟨false, 63592466532192798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80343559681999629⟩), (true, ⟨false, 53919713528794203⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 82618380832562315⟩), (true, ⟨false, 60513923740727719⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77233509713663241⟩), (true, ⟨false, 50807519332168581⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84192733792892714⟩), (true, ⟨false, 61985776255598619⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78791359098396745⟩), (true, ⟨false, 52234162981251817⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53283380392406153⟩), (true, ⟨false, 14556168457174730⟩)], [(false, ⟨false, 52864906886668041⟩), (false, ⟨false, 52782155893810569⟩), (false, ⟨false, 52765679963397050⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 44261482753963887⟩), (true, ⟨false, 31310176888662187⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19638981], [0, 0, 0, 18798961], [0, 0, 0, 17958941], [0, 0, 0, 17118921], [0, 0, 0, 16278901]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44317487403249919⟩), (true, ⟨false, 31361727927078201⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51415381099106467⟩), (true, ⟨false, 12574150032785163⟩)], [(false, ⟨false, 50834112758233464⟩), (false, ⟨false, 50712534106264366⟩), (false, ⟨false, 50686847347096612⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 41684091730884613⟩), (true, ⟨false, 28367905510630454⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19481960], [0, 0, 0, 18653299], [0, 0, 0, 17824639], [0, 0, 0, 16995978], [0, 0, 0, 16167317]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43180356004039363⟩), (true, ⟨false, 29737649722370092⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 85673751374583872⟩), (true, ⟨false, 63592466532192798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80343559681999629⟩), (true, ⟨false, 53919713528794203⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 85923543122456164⟩), (true, ⟨false, 64081904610545836⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1814426], [0, 0, 0, 2681795], [0, 0, 0, 3549165], [0, 0, 0, 4416534], [0, 0, 0, 5283904]⟩) (.active ⟨[0, 0, 0, 1302107], [0, 0, 0, 434738], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84211874862875502⟩), (true, ⟨false, 62003670651034376⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78807135318109845⟩), (true, ⟨false, 52248613594388541⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 85412957932474001⟩), (true, ⟨false, 63388459376932095⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 1770606], [0, 0, 0, 2643618], [0, 0, 0, 3516629], [0, 0, 0, 4389641], [0, 0, 0, 5262653]⟩) (.active ⟨[0, 0, 0, 1340060], [0, 0, 0, 467048], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53283380392406153⟩), (true, ⟨false, 14556168457174730⟩)], [(false, ⟨false, 52864906886668041⟩), (false, ⟨false, 52782155893810569⟩), (false, ⟨false, 52765679963397050⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 4149394], [0, 0, 0, 3617819], [0, 0, 0, 3086244], [0, 0, 0, 2554669], [0, 0, 0, 2023093]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 503841], [0, 0, 0, 1035416]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44317487403249919⟩), (true, ⟨false, 31361727927078201⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12918220], [0, 0, 0, 11238180], [0, 0, 0, 9558140], [0, 0, 0, 7878100], [0, 0, 0, 6198060]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 51425846584110446⟩), (true, ⟨false, 12582661522712206⟩)], [(false, ⟨false, 50845133775024931⟩), (false, ⟨false, 50723704628784252⟩), (false, ⟨false, 50698057640917586⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43190119413097369⟩), (true, ⟨false, 29746606707385992⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12836819], [0, 0, 0, 11179497], [0, 0, 0, 9522176], [0, 0, 0, 7864854], [0, 0, 0, 6207532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_24 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_25 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69531030706889849⟩), (true, ⟨false, 91115129212181224⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45360067431757154⟩), (true, ⟨false, 57190479890871701⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36870684440940328⟩), (true, ⟨false, 73861146315927768⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44621685170526403⟩), (true, ⟨false, 56135719677837106⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36389507651286866⟩), (true, ⟨false, 72988026773353879⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 69090695461394705⟩), (true, ⟨false, 90856692946050387⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15474800], [0, 0, 0, 14631646], [0, 0, 0, 13788492], [0, 0, 0, 12945338], [0, 0, 0, 12102184]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68826101224487425⟩), (true, ⟨false, 90392555172800341⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15419421], [0, 0, 0, 14581665], [0, 0, 0, 13743909], [0, 0, 0, 12906153], [0, 0, 0, 12068397]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45425921488202011⟩), (true, ⟨false, 57258353168202961⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36934136016334195⟩), (true, ⟨false, 73932292766835176⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45162136745656667⟩), (true, ⟨false, 56692634223709835⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36910240356906920⟩), (true, ⟨false, 73571825565437326⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_25 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_12 specTight_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_26 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67492649101172816⟩), (true, ⟨false, 88606994598068588⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43383966576997103⟩), (true, ⟨false, 54570033338610636⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35425244602417478⟩), (true, ⟨false, 71581048586958554⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 41649592434041241⟩), (true, ⟨false, 52496117945265921⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 33981410108855102⟩), (true, ⟨false, 69643278312459973⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56348726153939387⟩), (true, ⟨false, 65778235146104798⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49317270681455166⟩), (true, ⟨false, 79857305356608166⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 55588157822183034⟩), (true, ⟨false, 64763866916648046⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 48761324668744700⟩), (true, ⟨false, 78990311971961713⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44840101107701661⟩), (true, ⟨false, 56070287005282219⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36827981168355411⟩), (true, ⟨false, 73153726224120621⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 44143716074373032⟩), (true, ⟨false, 55065556460129211⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 36382799057424250⟩), (true, ⟨false, 72336547526569604⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_26 :
    checkSlimSubtree1011Fast sqN_b0_p46 pc_b0_p46_13 specTight_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_27 : SlimCountTree1011 := .split 0 t_b0_p46_25 t_b0_p46_26

private theorem ok_b0_p46_27 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_27 = true :=
  checkSlimSubtree1011Fast_split_ax0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_12_eq pc_b0_p46_13_eq ok_b0_p46_25 ok_b0_p46_26

private def t_b0_p46_28 : SlimCountTree1011 :=
  (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34468126031768848⟩), (true, ⟨false, 47753971164372184⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19404405], [0, 0, 0, 18564385], [0, 0, 0, 17724365], [0, 0, 0, 16884345], [0, 0, 0, 16044325]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22517716006224174⟩), (true, ⟨false, 37686230192321105⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34527589704581120⟩), (true, ⟨false, 47815562254114060⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22573898674146640⟩), (true, ⟨false, 37742243922225427⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25523883664880353⟩), (true, ⟨false, 67253621632011046⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10351313], [0, 0, 0, 9897892], [0, 0, 0, 9444470], [0, 0, 0, 8991048], [0, 0, 0, 8537626]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25579777830540017⟩), (true, ⟨false, 67318544018253931⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5004360], [0, 0, 0, 4738573], [0, 0, 0, 4472785], [0, 0, 0, 4206998], [0, 0, 0, 3941210]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 32559919042971402⟩), (true, ⟨false, 45102091375721871⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 19247243], [0, 0, 0, 18418582], [0, 0, 0, 17589921], [0, 0, 0, 16761261], [0, 0, 0, 15932600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 20620436017568512⟩), (true, ⟨false, 34988895934620546⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 34006035264884075⟩), (true, ⟨false, 46599470656551600⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 22132648702708142⟩), (true, ⟨false, 36488225714440243⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 24261306413405161⟩), (true, ⟨false, 65028614686897934⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10265491], [0, 0, 0, 9818200], [0, 0, 0, 9370910], [0, 0, 0, 8923619], [0, 0, 0, 8476329]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 12692337000258053⟩), (true, ⟨false, 57749046654444106⟩)], [(true, ⟨false, 57353163376469326⟩), (true, ⟨false, 57293420012073961⟩), (true, ⟨false, 57284357968741939⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 10336381], [0, 0, 0, 9889091], [0, 0, 0, 9441800], [0, 0, 0, 8994510], [0, 0, 0, 8547219]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 25617651776257776⟩), (true, ⟨false, 66605067428958195⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4962932], [0, 0, 0, 4700739], [0, 0, 0, 4438545], [0, 0, 0, 4176352], [0, 0, 0, 3914159]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 14005069347584519⟩), (true, ⟨false, 59269089272990821⟩)], [(true, ⟨false, 58950423683245074⟩), (true, ⟨false, 58903839219208668⟩), (true, ⟨false, 58897003580437868⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_b0_p46_28 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨215151, 2000000⟩, lamU := ⟨286868, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_29 : SlimCountTree1011 := .split 1 t_b0_p46_27 t_b0_p46_28

private theorem ok_b0_p46_29 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_29 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨143434, 2000000⟩, lamU := ⟨215151, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨215151, 2000000⟩, lamU := ⟨286868, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_27 ok_b0_p46_28

private def t_b0_p46_30 : SlimCountTree1011 :=
  (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69603552921584105⟩), (true, ⟨false, 91191698898816742⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61336971680266951⟩), (true, ⟨false, 87451790015137987⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12178448], [0, 0, 0, 11338428], [0, 0, 0, 10498408], [0, 0, 0, 9658388], [0, 0, 0, 8818368]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 70106174722630948⟩), (true, ⟨false, 91441676675744519⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8771855], [0, 0, 0, 7931835], [0, 0, 0, 7091815], [0, 0, 0, 6251795], [0, 0, 0, 5474300]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 69004454235809903⟩), (true, ⟨false, 90202324358375588⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60870101913761350⟩), (true, ⟨false, 86517873286124065⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12099269], [0, 0, 0, 11270608], [0, 0, 0, 10441947], [0, 0, 0, 9613287], [0, 0, 0, 8784626]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 70402203231834063⟩), (true, ⟨false, 91405058844823849⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8728423], [0, 0, 0, 7899762], [0, 0, 0, 7071101], [0, 0, 0, 6242441], [0, 0, 0, 5413780]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35998653599075920⟩), (true, ⟨false, 49157849652809225⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12710760], [0, 0, 0, 11030720], [0, 0, 0, 9350680], [0, 0, 0, 7670640], [0, 0, 0, 5990600]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27201210538712050⟩), (true, ⟨false, 68568092352404138⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3950169], [0, 0, 0, 3418594], [0, 0, 0, 2887018], [0, 0, 0, 2355443], [0, 0, 0, 1920769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 171491], [0, 0, 0, 703066], [0, 0, 0, 1137739]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 35478007059235325⟩), (true, ⟨false, 47959044064137524⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12627376], [0, 0, 0, 10970054], [0, 0, 0, 9312733], [0, 0, 0, 7655411], [0, 0, 0, 5998090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27232618469004288⟩), (true, ⟨false, 67865166620206269⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12398456], [0, 0, 0, 10741135], [0, 0, 0, 9083813], [0, 0, 0, 7426491], [0, 0, 0, 6047827]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_b0_p46_30 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_31 : SlimCountTree1011 := .split 3 t_b0_p46_29 t_b0_p46_30

private theorem ok_b0_p46_31 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_31 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_29 ok_b0_p46_30

private def t_b0_p46_32 : SlimCountTree1011 := .split 2 t_b0_p46_24 t_b0_p46_31

private theorem ok_b0_p46_32 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_32 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_24 ok_b0_p46_31

private def t_b0_p46_33 : SlimCountTree1011 := .split 1 t_b0_p46_23 t_b0_p46_32

private theorem ok_b0_p46_33 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨71717, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 1000000⟩, lamU := ⟨143434, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_23 ok_b0_p46_32

private def t_b0_p46_34 : SlimCountTree1011 := .split 3 t_b0_p46_10 t_b0_p46_33

private theorem ok_b0_p46_34 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_10 ok_b0_p46_33

private def t_b0_p46_35 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p46_35 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 500000⟩, lamU := ⟨143434, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_36 : SlimCountTree1011 := .split 1 t_b0_p46_34 t_b0_p46_35

private theorem ok_b0_p46_36 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨71717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_36 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 500000⟩, lamU := ⟨143434, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_34 ok_b0_p46_35

private def t_b0_p46_37 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 101055407984400720⟩), (true, ⟨false, 101055407984400720⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 102169932546050754⟩), (true, ⟨false, 102169932546050754⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 102883877840955827⟩), (true, ⟨false, 102883877840955827⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 104038067366967872⟩), (true, ⟨false, 104038067366967872⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 96111195728204447⟩), (true, ⟨false, 84313715205852617⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 87653089174092748⟩), (true, ⟨false, 98819466791035660⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 86107092625759408⟩), (true, ⟨false, 64327429253450581⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1676702], [0, 0, 0, 2226573], [0, 0, 0, 2776444], [0, 0, 0, 3326315], [0, 0, 0, 3876186]⟩) (.active ⟨[0, 0, 0, 1433964], [0, 0, 0, 884093], [0, 0, 0, 334222], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 48377748725273189⟩), (true, ⟨false, 10576384336017662⟩)], [(false, ⟨false, 47698098696413879⟩), (false, ⟨false, 47543753905069841⟩), (false, ⟨false, 47508240226986732⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 2037773], [0, 0, 0, 2392309], [0, 0, 0, 2941191], [0, 0, 0, 3490074], [0, 0, 0, 4038956]⟩) (.active ⟨[0, 0, 0, 1020736], [0, 0, 0, 666199], [0, 0, 0, 117317], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39734420104603439⟩), (true, ⟨false, 27170196004989847⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50025502449803840⟩), (true, ⟨false, 11448849554746919⟩)], [(false, ⟨false, 49370565063317745⟩), (false, ⟨false, 49228063928531025⟩), (false, ⟨false, 49196689343268479⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 2030682], [0, 0, 0, 2381826], [0, 0, 0, 2934279], [0, 0, 0, 3486731], [0, 0, 0, 4039184]⟩) (.active ⟨[0, 0, 0, 1022141], [0, 0, 0, 670996], [0, 0, 0, 118543], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41885657447904871⟩), (true, ⟨false, 28552081975205307⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 72212621202832044⟩), (true, ⟨false, 42682664522198397⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 1619758], [0, 0, 0, 1844985], [0, 0, 0, 2070213], [0, 0, 0, 2295440], [0, 0, 0, 2520667]⟩) (.active ⟨[0, 0, 0, 1433064], [0, 0, 0, 1207837], [0, 0, 0, 982610], [0, 0, 0, 757383], [0, 0, 0, 532156]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 70810070523485983⟩), (true, ⟨false, 91790991944764774⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1720752], [0, 0, 0, 1193546], [0, 0, 0, 666339], [0, 0, 0, 139133], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1389915], [0, 0, 0, 1917121], [0, 0, 0, 2444327], [0, 0, 0, 2971533], [0, 0, 0, 3498740]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 50541704706299371⟩), (true, ⟨false, 80185002306209883⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1831873], [0, 0, 0, 2380756], [0, 0, 0, 2929638], [0, 0, 0, 3478520], [0, 0, 0, 4027402]⟩) (.active ⟨[0, 0, 0, 1226635], [0, 0, 0, 677753], [0, 0, 0, 128871], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53227532882068225⟩), (true, ⟨false, 82610723803204068⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1813921], [0, 0, 0, 2366374], [0, 0, 0, 2918827], [0, 0, 0, 3471279], [0, 0, 0, 4023732]⟩) (.active ⟨[0, 0, 0, 1238901], [0, 0, 0, 686449], [0, 0, 0, 133996], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 67972463197202813⟩), (true, ⟨false, 88798663237579302⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 50805601336506871⟩), (true, ⟨false, 80471971558296485⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49078441593513928⟩), (true, ⟨false, 78101624901978648⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_37 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_38 : SlimCountTree1011 :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 1 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward)

private theorem ok_b0_p46_38 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 500000⟩, lamU := ⟨143434, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_39 : SlimCountTree1011 := .split 1 t_b0_p46_37 t_b0_p46_38

private theorem ok_b0_p46_39 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨71717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ } t_b0_p46_39 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨71717, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨71717, 500000⟩, lamU := ⟨143434, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_37 ok_b0_p46_38

private def t_b0_p46_40 : SlimCountTree1011 := .split 3 t_b0_p46_36 t_b0_p46_39

private theorem ok_b0_p46_40 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 5
      specTight_b0_p46.rootBoxShift t_b0_p46_40 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨71717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨71717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨59491, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_36 ok_b0_p46_39

private def t_b0_p46_41 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55301884934388886⟩), (true, ⟨false, 27452311523475839⟩)], [(false, ⟨false, 55079381635642600⟩), (false, ⟨false, 55058306724476271⟩), (false, ⟨false, 55056303471328188⟩)], (.coupled 14 ⟨[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]⟩)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65885482370283454⟩), (true, ⟨false, 86069292973087762⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52122752991145699⟩), (true, ⟨false, 72090468832228150⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 2874055048155847⟩), (true, ⟨false, 40763589083464471⟩)], [(false, ⟨false, 2790795034876819⟩), (true, ⟨false, 40126161553300391⟩), (false, ⟨false, 2675171740998838⟩), (true, ⟨false, 40006504716851896⟩), (false, ⟨false, 2653152604089709⟩), (true, ⟨false, 39983717444699544⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 14964485042525597⟩), (true, ⟨false, 27359704968542279⟩)], [(false, ⟨false, 14554249353785069⟩), (true, ⟨false, 27242559624886769⟩), (false, ⟨false, 14446916978906148⟩), (true, ⟨false, 27199024879415638⟩), (false, ⟨false, 14415930672161924⟩), (true, ⟨false, 27184747976936458⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8404626282514196⟩), (true, ⟨false, 46527269506254221⟩)], [(true, ⟨false, 45847280676111398⟩), (true, ⟨false, 45742458147986224⟩), (true, ⟨false, 45726100884142265⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 73012118514563605⟩), (true, ⟨false, 73012118514563605⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 51294175328197448⟩), (true, ⟨false, 51294175328197448⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 53586332682042983⟩), (true, ⟨false, 34264024354992157⟩)], [(false, ⟨false, 53397230103222620⟩), (false, ⟨false, 53387454595723014⟩), (false, ⟨false, 53386952244552001⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30945003895842661⟩), (true, ⟨false, 13116050137252051⟩)], [(false, ⟨false, 30825889820236709⟩), (false, ⟨false, 30813683740999491⟩), (false, ⟨false, 30812430689471092⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 37812465161870979⟩), (true, ⟨false, 56988495590373773⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 18970238334677897⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39053358179712679⟩), (true, ⟨false, 6408623517336700⟩)], [(false, ⟨false, 38767884394454991⟩), (false, ⟨false, 38696559471678220⟩), (false, ⟨false, 38678606963670644⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) .leafJointInward)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_41 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 6
      specTight_b0_p46.rootBoxShift t_b0_p46_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_42 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_42 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 7
      specTight_b0_p46.rootBoxShift t_b0_p46_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_43 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_43 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 8
      specTight_b0_p46.rootBoxShift t_b0_p46_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_44 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_44 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 9
      specTight_b0_p46.rootBoxShift t_b0_p46_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_45 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_45 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 10
      specTight_b0_p46.rootBoxShift t_b0_p46_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_46 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p46_46 :
    checkSlimSubtree1011Fast sqN_b0_p46 rc0_b0_p46 specTight_b0_p46 11
      specTight_b0_p46.rootBoxShift t_b0_p46_46 = true := by
  prawitz_kernel_rfl

private def roots_b0_p46 : List SlimCountTree1011 :=
  [t_b0_p46_1, t_b0_p46_2, t_b0_p46_3, t_b0_p46_4, t_b0_p46_5, t_b0_p46_40, t_b0_p46_41, t_b0_p46_42, t_b0_p46_43, t_b0_p46_44, t_b0_p46_45, t_b0_p46_46]

private theorem roots_b0_p46_ok :
    checkSlimCountForest1011Fast specTight_b0_p46 roots_b0_p46 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p46_eq rc0_b0_p46_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p46_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p46_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p46_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p46_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p46_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p46_40
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p46_41
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p46_42
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p46_43
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p46_44
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p46_45
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p46_46
    (by decide)))))))))))))

theorem b0_p46_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p46 P H) :
    Real.sqrt (spec_b0_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p46.n H - gaussianCDF (H / Real.sqrt (spec_b0_p46.n : ℝ))) ≤
      spec_b0_p46.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p46) (checkScalarTightSpec_sound tight_b0_p46_ok hyp) roots_b0_p46_ok

theorem b0_p46_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p46 P H) :
    Real.sqrt (spec_b0_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p46.n H - gaussianCDF (H / Real.sqrt (spec_b0_p46.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p46) (checkScalarTightSpec_sound tight_b0_p46_ok hyp) (by prawitz_kernel_rfl) roots_b0_p46_ok

end BerryEsseen.Data.Compact10To11.N11

end
