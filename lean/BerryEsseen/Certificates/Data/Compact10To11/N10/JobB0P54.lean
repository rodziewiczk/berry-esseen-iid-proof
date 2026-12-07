module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N10

@[expose] def spec_b0_p54 : FiniteCountSpec :=
  { n := 10, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨54, 100⟩, pU := ⟨55, 100⟩,
    lamMax := ⟨83071, 1000000⟩, d0 := ⟨16229, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨76, 40⟩, rPos := ⟨64, 40⟩,
    outer0 := ⟨414527, 1000000⟩, outer1 := ⟨88453, 250000⟩,
    hMinus := ⟨6997643, 10000000⟩, hPlus := ⟨6402633, 10000000⟩,
    dCap := ⟨7170983, 10000000⟩,
    bCharge := ⟨354313, 1000000⟩, gCharge := ⟨2794267, 250000⟩, hCharge := ⟨4367177, 1000000⟩,
    gapA := ⟨1010043, 1000000⟩, gapB := ⟨882707, 1000000⟩,
    quads := [
    { a := ⟨false, 179491, 400000⟩, fPlus := ⟨false, 2936169, 10000000⟩, fMinus := ⟨false, 1345039, 5000000⟩, qBudget := ⟨714531, 1250000⟩ },
    { a := ⟨false, 2243727, 5000000⟩, fPlus := ⟨false, 1468143, 5000000⟩, fMinus := ⟨false, 1345121, 5000000⟩, qBudget := ⟨5716653, 10000000⟩ },
    { a := ⟨false, 1771447, 5000000⟩, fPlus := ⟨false, 2962779, 10000000⟩, fMinus := ⟨false, 2727357, 10000000⟩, qBudget := ⟨230297, 400000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 79143, 1000000⟩, ⟨true, 12587, 200000⟩)),
    useAlloc := true }

private def specTight_b0_p54 : FiniteCountSpec :=
  { spec_b0_p54 with rhoLo := ⟨1009636021, 1000000000⟩, thetaHiOpt := (some ⟨24180902, 1000000000⟩) }

private theorem tight_b0_p54_ok :
    checkScalarTightSpec spec_b0_p54 ⟨1009636021, 1000000000⟩ ⟨1009636021, 1000000000⟩
      (some ⟨24180902, 1000000000⟩) [⟨6154376, 1000000000⟩, ⟨6133286, 1000000000⟩, ⟨6133078, 1000000000⟩, ⟨6133076, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p54 : Option DInterval := some ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

private theorem sqN_b0_p54_eq :
    sqN_b0_p54 = sqrtCheckedF (DInterval.ofNat specTight_b0_p54.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p54 : ProbSlabCache :=
  { n := 10, pL := ⟨54, 100⟩, pU := ⟨55, 100⟩,
    massTbl := [(⟨false, 392577023226621⟩, ⟨false, 489077920143900⟩), (⟨false, 4798163617214250⟩, ⟨false, 5741349497341430⟩), (⟨false, 26389899894678390⟩, ⟨false, 30329302779434070⟩), (⟨false, 86011525582655640⟩, ⟨false, 94943904353010960⟩), (⟨false, 183969096385124400⟩, ⟨false, 195047803507815930⟩), (⟨false, 269821341364849344⟩, ⟨false, 274762992767531940⟩), (⟨false, 268789884229107150⟩, ⟨false, 274818032871606000⟩), (⟨false, 180306257743748880⟩, ⟨false, 191936403910328040⟩), (⟨false, 79373950419802500⟩, ⟨false, 87970851792233685⟩), (⟨false, 20706247935600650⟩, ⟨false, 23893317770730130⟩), (⟨false, 2430733453309642⟩, ⟨false, 2920294394200349⟩)],
    cumHiTbl := [⟨false, 489077920143900⟩, ⟨false, 6230427417485330⟩, ⟨false, 36559730196919400⟩, ⟨false, 131503634549930360⟩, ⟨false, 326551438057746290⟩, ⟨false, 601314430825278230⟩, ⟨false, 870104315054385590⟩, ⟨false, 1050410572798134590⟩, ⟨false, 1129784523217937180⟩, ⟨false, 1150490771153537850⟩, ⟨false, 1152921504606847494⟩],
    cdfMidTbl := [⟨⟨false, 438443571112193⟩, ⟨false, 438443571112194⟩⟩, ⟨⟨false, 5690130302016473⟩, ⟨false, 5690130302016504⟩⟩, ⟨⟨false, 33997298890022573⟩, ⟨false, 33997298890022649⟩⟩, ⟨⟨false, 124414335552078653⟩, ⟨false, 124414335552078849⟩⟩, ⟨⟨false, 313942354709080913⟩, ⟨false, 313942354709081319⟩⟩, ⟨⟨false, 586362848178706253⟩, ⟨false, 586362848178706911⟩⟩, ⟨⟨false, 858284403015603323⟩, ⟨false, 858284403015604191⟩⟩, ⟨⟨false, 1044403395023275403⟩, ⟨false, 1044403395023276391⟩⟩, ⟨⟨false, 1128003546653095118⟩, ⟨false, 1128003546653096196⟩⟩, ⟨⟨false, 1150256090066160688⟩, ⟨false, 1150256090066161776⟩⟩, ⟨⟨false, 1152921504606846564⟩, ⟨false, 1152921504606847654⟩⟩] }

private theorem rc0_b0_p54_eq :
    rc0_b0_p54 = buildProbSlabCache specTight_b0_p54.n
      specTight_b0_p54.rootBoxShift.pL specTight_b0_p54.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p54_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_1 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 0
      specTight_b0_p54.rootBoxShift t_b0_p54_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_2 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 1
      specTight_b0_p54.rootBoxShift t_b0_p54_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_3 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 2
      specTight_b0_p54.rootBoxShift t_b0_p54_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_4 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 3
      specTight_b0_p54.rootBoxShift t_b0_p54_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_5 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 4
      specTight_b0_p54.rootBoxShift t_b0_p54_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 10, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p54_6 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 5
      specTight_b0_p54.rootBoxShift t_b0_p54_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 10555083405430489⟩), (true, ⟨false, 7869770120635548⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 10, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p54_7 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 6
      specTight_b0_p54.rootBoxShift t_b0_p54_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_8 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_8 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 7
      specTight_b0_p54.rootBoxShift t_b0_p54_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_9 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 8
      specTight_b0_p54.rootBoxShift t_b0_p54_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_10 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 9
      specTight_b0_p54.rootBoxShift t_b0_p54_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p54_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p54_11 :
    checkSlimSubtree1011Fast sqN_b0_p54 rc0_b0_p54 specTight_b0_p54 10
      specTight_b0_p54.rootBoxShift t_b0_p54_11 = true := by
  prawitz_kernel_rfl

private def roots_b0_p54 : List SlimCountTree1011 :=
  [t_b0_p54_1, t_b0_p54_2, t_b0_p54_3, t_b0_p54_4, t_b0_p54_5, t_b0_p54_6, t_b0_p54_7, t_b0_p54_8, t_b0_p54_9, t_b0_p54_10, t_b0_p54_11]

private theorem roots_b0_p54_ok :
    checkSlimCountForest1011Fast specTight_b0_p54 roots_b0_p54 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p54_eq rc0_b0_p54_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p54_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p54_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p54_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p54_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p54_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p54_6
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p54_7
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p54_8
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p54_9
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p54_10
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p54_11
    (by decide))))))))))))

theorem b0_p54_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p54 P H) :
    Real.sqrt (spec_b0_p54.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p54.n H - gaussianCDF (H / Real.sqrt (spec_b0_p54.n : ℝ))) ≤
      spec_b0_p54.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p54) (checkScalarTightSpec_sound tight_b0_p54_ok hyp) roots_b0_p54_ok

theorem b0_p54_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p54 P H) :
    Real.sqrt (spec_b0_p54.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p54.n H - gaussianCDF (H / Real.sqrt (spec_b0_p54.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p54) (checkScalarTightSpec_sound tight_b0_p54_ok hyp) (by prawitz_kernel_rfl) roots_b0_p54_ok

end BerryEsseen.Data.Compact10To11.N10

end
