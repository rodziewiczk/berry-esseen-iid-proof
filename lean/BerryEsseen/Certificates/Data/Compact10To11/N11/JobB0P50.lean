module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p50 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    lamMax := ⟨43717, 250000⟩, d0 := ⟨34023, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨72, 40⟩, rPos := ⟨72, 40⟩,
    outer0 := ⟨413673, 1000000⟩, outer1 := ⟨423673, 1000000⟩,
    hMinus := ⟨2235213, 2000000⟩, hPlus := ⟨1121621, 1250000⟩,
    dCap := ⟨4244647, 5000000⟩,
    bCharge := ⟨155101, 1000000⟩, gCharge := ⟨10196523, 1000000⟩, hCharge := ⟨3967727, 1000000⟩,
    gapA := ⟨425437, 500000⟩, gapB := ⟨900571, 1000000⟩,
    quads := [
    { a := ⟨false, 5595819, 10000000⟩, fPlus := ⟨false, 164011, 500000⟩, fMinus := ⟨false, 1048009, 2500000⟩, qBudget := ⟨5655141, 10000000⟩ },
    { a := ⟨false, 699513, 1250000⟩, fPlus := ⟨false, 3280369, 10000000⟩, fMinus := ⟨false, 524039, 1250000⟩, qBudget := ⟨5655541, 10000000⟩ },
    { a := ⟨false, 2288421, 5000000⟩, fPlus := ⟨false, 413623, 1250000⟩, fMinus := ⟨false, 4254773, 10000000⟩, qBudget := ⟨5724863, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 49111, 1000000⟩, ⟨false, 5941, 200000⟩)),
    useAlloc := true }

private def specTight_b0_p50 : FiniteCountSpec :=
  { spec_b0_p50 with rhoLo := ⟨1, 1⟩, thetaHiOpt := (some ⟨36924068, 1000000000⟩) }

private theorem tight_b0_p50_ok :
    checkScalarTightSpec spec_b0_p50 ⟨1000000000, 1000000000⟩ ⟨1, 1⟩
      (some ⟨36924068, 1000000000⟩) [⟨9731236, 1000000000⟩, ⟨9584721, 1000000000⟩, ⟨9581183, 1000000000⟩, ⟨9581097, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p50 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p50_eq :
    sqN_b0_p50 = sqrtCheckedF (DInterval.ofNat specTight_b0_p50.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p50 : ProbSlabCache :=
  { n := 11, pL := ⟨50, 100⟩, pU := ⟨51, 100⟩,
    massTbl := [(⟨false, 450771676607581⟩, ⟨false, 562949953421312⟩), (⟨false, 5160875726058228⟩, ⟨false, 6192449487634432⟩), (⟨false, 26857618574384620⟩, ⟨false, 30962247438172160⟩), (⟨false, 83861543711854095⟩, ⟨false, 92886742314516480⟩), (⟨false, 174568927726716600⟩, ⟨false, 185773484629032960⟩), (⟨false, 254371866116073090⟩, ⟨false, 260082878480646144⟩), (⟨false, 260082878480646144⟩, ⟨false, 264754391263668306⟩), (⟨false, 185773484629032960⟩, ⟨false, 196829066391356850⟩), (⟨false, 92886742314516480⟩, ⟨false, 102431452917950970⟩), (⟨false, 30962247438172160⟩, ⟨false, 35537442849085045⟩), (⟨false, 6192449487634432⟩, ⟨false, 7397590144095261⟩), (⟨false, 562949953421312⟩, ⟨false, 699957508996026⟩)],
    cumHiTbl := [⟨false, 562949953421312⟩, ⟨false, 6755399441055744⟩, ⟨false, 37717646879227904⟩, ⟨false, 130604389193744384⟩, ⟨false, 316377873822777344⟩, ⟨false, 576460752303423488⟩, ⟨false, 836543630784069632⟩, ⟨false, 1022317115413102592⟩, ⟨false, 1115203857727619072⟩, ⟨false, 1146166105165791232⟩, ⟨false, 1152358554653425664⟩, ⟨false, 1152921504606846976⟩],
    cdfMidTbl := [⟨⟨false, 504030628531262⟩, ⟨false, 504030628531264⟩⟩, ⟨⟨false, 6160374348715430⟩, ⟨false, 6160374348715454⟩⟩, ⟨⟨false, 35013440800159940⟩, ⟨false, 35013440800160019⟩⟩, ⟨⟨false, 123321310848520430⟩, ⟨false, 123321310848520674⟩⟩, ⟨⟨false, 303505045694670080⟩, ⟨false, 303505045694670654⟩⟩, ⟨⟨false, 560858380111291754⟩, ⟨false, 560858380111292790⟩⟩, ⟨⟨false, 823410771788855588⟩, ⟨false, 823410771788857086⟩⟩, ⟨⟨false, 1014736829216228918⟩, ⟨false, 1014736829216230746⟩⟩, ⟨⟨false, 1112332444368575933⟩, ⟨false, 1112332444368577926⟩⟩, ⟨⟨false, 1145521525615670343⟩, ⟨false, 1145521525615672391⟩⟩, ⟨⟨false, 1152293439163057287⟩, ⟨false, 1152293439163059346⟩⟩, ⟨⟨false, 1152921504606846158⟩, ⟨false, 1152921504606848219⟩⟩] }

private theorem rc0_b0_p50_eq :
    rc0_b0_p50 = buildProbSlabCache specTight_b0_p50.n
      specTight_b0_p50.rootBoxShift.pL specTight_b0_p50.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p50_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_1 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 0
      specTight_b0_p50.rootBoxShift t_b0_p50_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_2 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 1
      specTight_b0_p50.rootBoxShift t_b0_p50_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_3 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 2
      specTight_b0_p50.rootBoxShift t_b0_p50_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_4 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 3
      specTight_b0_p50.rootBoxShift t_b0_p50_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_5 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 4
      specTight_b0_p50.rootBoxShift t_b0_p50_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_6 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 40666765050972185⟩), (true, ⟨false, 40666765050972185⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41217309673662935⟩), (true, ⟨false, 41217309673662935⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 26664425582939645⟩), (true, ⟨false, 26664425582939645⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27190468433720133⟩), (true, ⟨false, 27190468433720133⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 34860680195801148⟩), (true, ⟨false, 27860778026404300⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 31047986229314929⟩), (true, ⟨false, 37411272349064591⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 20668618510365626⟩), (true, ⟨false, 13894985890772258⟩)], [(false, ⟨false, 20650726842630819⟩), (false, ⟨false, 20650286479925120⟩), (false, ⟨false, 20650275826303664⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 17343294880771304⟩), (true, ⟨false, 23368830566884413⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 28003082320541900⟩), (true, ⟨false, 15076751264416205⟩)], [(false, ⟨false, 28002536104075584⟩), (false, ⟨false, 28002507990904356⟩)], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_6 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨43717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨34023, 500000⟩ } t_b0_p50_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61841512402696532⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 39553422129892338⟩), (true, ⟨false, 26055686890409877⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 38424599511151863⟩), (true, ⟨false, 24777713837395355⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 21951465991837394⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩))

private theorem ok_b0_p50_7 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨43717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨34023, 500000⟩ } t_b0_p50_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_8 : SlimCountTree1011 := .split 3 t_b0_p50_6 t_b0_p50_7

private theorem ok_b0_p50_8 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 5
      specTight_b0_p50.rootBoxShift t_b0_p50_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨43717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨34023, 500000⟩ }) (rBox := { pL := ⟨50, 100⟩, pU := ⟨51, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨43717, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨34023, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p50_6 ok_b0_p50_7

private def t_b0_p50_9 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64530195673403629⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56230356123950940⟩), (true, ⟨false, 42034709665644199⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 28817972379293485⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 38480925035054132⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p50_9 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 6
      specTight_b0_p50.rootBoxShift t_b0_p50_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_10 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 7
      specTight_b0_p50.rootBoxShift t_b0_p50_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_11 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 8
      specTight_b0_p50.rootBoxShift t_b0_p50_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_12 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 9
      specTight_b0_p50.rootBoxShift t_b0_p50_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_13 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_13 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 10
      specTight_b0_p50.rootBoxShift t_b0_p50_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p50_14 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p50_14 :
    checkSlimSubtree1011Fast sqN_b0_p50 rc0_b0_p50 specTight_b0_p50 11
      specTight_b0_p50.rootBoxShift t_b0_p50_14 = true := by
  prawitz_kernel_rfl

private def roots_b0_p50 : List SlimCountTree1011 :=
  [t_b0_p50_1, t_b0_p50_2, t_b0_p50_3, t_b0_p50_4, t_b0_p50_5, t_b0_p50_8, t_b0_p50_9, t_b0_p50_10, t_b0_p50_11, t_b0_p50_12, t_b0_p50_13, t_b0_p50_14]

private theorem roots_b0_p50_ok :
    checkSlimCountForest1011Fast specTight_b0_p50 roots_b0_p50 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p50_eq rc0_b0_p50_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p50_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p50_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p50_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p50_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p50_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p50_8
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p50_9
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p50_10
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p50_11
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p50_12
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p50_13
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p50_14
    (by decide)))))))))))))

theorem b0_p50_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) ≤
      spec_b0_p50.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p50) (checkScalarTightSpec_sound tight_b0_p50_ok hyp) roots_b0_p50_ok

theorem b0_p50_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p50 P H) :
    Real.sqrt (spec_b0_p50.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p50.n H - gaussianCDF (H / Real.sqrt (spec_b0_p50.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p50) (checkScalarTightSpec_sound tight_b0_p50_ok hyp) (by prawitz_kernel_rfl) roots_b0_p50_ok

end BerryEsseen.Data.Compact10To11.N11

end
