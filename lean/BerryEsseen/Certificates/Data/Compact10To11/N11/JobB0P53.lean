module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p53 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    lamMax := ⟨4879, 50000⟩, d0 := ⟨17711, 500000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨76, 40⟩, rPos := ⟨68, 40⟩,
    outer0 := ⟨42637, 100000⟩, outer1 := ⟨395699, 1000000⟩,
    hMinus := ⟨774829, 1000000⟩, hPlus := ⟨420511, 625000⟩,
    dCap := ⟨345287, 500000⟩,
    bCharge := ⟨59469, 200000⟩, gCharge := ⟨11101401, 1000000⟩, hCharge := ⟨4029837, 1000000⟩,
    gapA := ⟨982461, 1000000⟩, gapB := ⟨899439, 1000000⟩,
    quads := [
    { a := ⟨false, 4740473, 10000000⟩, fPlus := ⟨false, 571837, 2000000⟩, fMinus := ⟨false, 2875829, 10000000⟩, qBudget := ⟨5674281, 10000000⟩ },
    { a := ⟨false, 4740679, 10000000⟩, fPlus := ⟨false, 1429649, 5000000⟩, fMinus := ⟨false, 179751, 625000⟩, qBudget := ⟨5674681, 10000000⟩ },
    { a := ⟨false, 1851697, 5000000⟩, fPlus := ⟨false, 2869863, 10000000⟩, fMinus := ⟨false, 364787, 1250000⟩, qBudget := ⟨5720703, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 12663, 200000⟩, ⟨true, 42163, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p53 : FiniteCountSpec :=
  { spec_b0_p53 with rhoLo := ⟨1005411372, 1000000000⟩, thetaHiOpt := (some ⟨25493504, 1000000000⟩) }

private theorem tight_b0_p53_ok :
    checkScalarTightSpec spec_b0_p53 ⟨1005411372, 1000000000⟩ ⟨1005411372, 1000000000⟩
      (some ⟨25493504, 1000000000⟩) [⟨6523630, 1000000000⟩, ⟨6498522, 1000000000⟩, ⟨6498252, 1000000000⟩, ⟨6498249, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p53 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p53_eq :
    sqN_b0_p53 = sqrtCheckedF (DInterval.ofNat specTight_b0_p53.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p53 : ProbSlabCache :=
  { n := 11, pL := ⟨53, 100⟩, pU := ⟨54, 100⟩,
    massTbl := [(⟨false, 224975843266193⟩, ⟨false, 285020552188235⟩), (⟨false, 2905122845654744⟩, ⟨false, 3535467700547684⟩), (⟨false, 17051808007103980⟩, ⟨false, 19934020013726280⟩), (⟨false, 60052019503279320⟩, ⟨false, 67436365578350505⟩), (⟨false, 140991697964220840⟩, ⟨false, 152090526623513940⟩), (⟨false, 231716790567284946⟩, ⟨false, 240108873946058040⟩), (⟨false, 270761070620022444⟩, ⟨false, 272015362839856944⟩), (⟨false, 218090224055641080⟩, ⟨false, 228087416045842650⟩), (⟨false, 122965764627116895⟩, ⟨false, 133877396374733715⟩), (⟨false, 46221173937852430⟩, ⟨false, 52386807277069705⟩), (⟨false, 10424349866834805⟩, ⟨false, 12299511273746807⟩), (⟨false, 1068647084994670⟩, ⟨false, 1312596064787208⟩)],
    cumHiTbl := [⟨false, 285020552188235⟩, ⟨false, 3820488252735919⟩, ⟨false, 23754508266462199⟩, ⟨false, 91190873844812704⟩, ⟨false, 243281400468326644⟩, ⟨false, 483390274414384684⟩, ⟨false, 754151345034407590⟩, ⟨false, 972241569090049000⟩, ⟨false, 1095207333717166060⟩, ⟨false, 1141428507655018545⟩, ⟨false, 1151852857521853372⟩, ⟨false, 1152921504606848044⟩],
    cdfMidTbl := [⟨⟨false, 253385770073489⟩, ⟨false, 253385770073490⟩⟩, ⟨⟨false, 3460214279498183⟩, ⟨false, 3460214279498206⟩⟩, ⟨⟨false, 21908098715435953⟩, ⟨false, 21908098715436031⟩⟩, ⟨⟨false, 85583054671737313⟩, ⟨false, 85583054671737556⟩⟩, ⟨⟨false, 232103921065807063⟩, ⟨false, 232103921065807636⟩⟩, ⟨⟨false, 468112800483351835⟩, ⟨false, 468112800483352870⟩⟩, ⟨⟨false, 739649898307838791⟩, ⟨false, 739649898307840288⟩⟩, ⟨⟨false, 962802505582954771⟩, ⟨false, 962802505582956928⟩⟩, ⟨⟨false, 1091175242026166746⟩, ⟨false, 1091175242026169068⟩⟩, ⟨⟨false, 1140407796862810771⟩, ⟨false, 1140407796862813148⟩⟩, ⟨⟨false, 1151736578298339603⟩, ⟨false, 1151736578298342002⟩⟩, ⟨⟨false, 1152921504606845552⟩, ⟨false, 1152921504606847953⟩⟩] }

private theorem rc0_b0_p53_eq :
    rc0_b0_p53 = buildProbSlabCache specTight_b0_p53.n
      specTight_b0_p53.rootBoxShift.pL specTight_b0_p53.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p53_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_1 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 0
      specTight_b0_p53.rootBoxShift t_b0_p53_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_2 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 1
      specTight_b0_p53.rootBoxShift t_b0_p53_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_3 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 2
      specTight_b0_p53.rootBoxShift t_b0_p53_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_4 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 3
      specTight_b0_p53.rootBoxShift t_b0_p53_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_5 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 4
      specTight_b0_p53.rootBoxShift t_b0_p53_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p53_6 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 5
      specTight_b0_p53.rootBoxShift t_b0_p53_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 38772384701495767⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .emptyBetaVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 24627238104130599⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 27885806880811518⟩), (true, ⟨false, 22002558620203458⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 40117060459983708⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p53_7 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 6
      specTight_b0_p53.rootBoxShift t_b0_p53_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_8 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_8 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 7
      specTight_b0_p53.rootBoxShift t_b0_p53_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_9 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 8
      specTight_b0_p53.rootBoxShift t_b0_p53_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_10 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 9
      specTight_b0_p53.rootBoxShift t_b0_p53_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_11 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 10
      specTight_b0_p53.rootBoxShift t_b0_p53_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p53_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p53_12 :
    checkSlimSubtree1011Fast sqN_b0_p53 rc0_b0_p53 specTight_b0_p53 11
      specTight_b0_p53.rootBoxShift t_b0_p53_12 = true := by
  prawitz_kernel_rfl

private def roots_b0_p53 : List SlimCountTree1011 :=
  [t_b0_p53_1, t_b0_p53_2, t_b0_p53_3, t_b0_p53_4, t_b0_p53_5, t_b0_p53_6, t_b0_p53_7, t_b0_p53_8, t_b0_p53_9, t_b0_p53_10, t_b0_p53_11, t_b0_p53_12]

private theorem roots_b0_p53_ok :
    checkSlimCountForest1011Fast specTight_b0_p53 roots_b0_p53 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p53_eq rc0_b0_p53_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p53_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p53_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p53_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p53_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p53_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p53_6
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p53_7
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p53_8
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p53_9
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p53_10
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p53_11
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p53_12
    (by decide)))))))))))))

theorem b0_p53_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p53 P H) :
    Real.sqrt (spec_b0_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p53.n H - gaussianCDF (H / Real.sqrt (spec_b0_p53.n : ℝ))) ≤
      spec_b0_p53.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p53) (checkScalarTightSpec_sound tight_b0_p53_ok hyp) roots_b0_p53_ok

theorem b0_p53_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p53 P H) :
    Real.sqrt (spec_b0_p53.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p53.n H - gaussianCDF (H / Real.sqrt (spec_b0_p53.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p53) (checkScalarTightSpec_sound tight_b0_p53_ok hyp) (by prawitz_kernel_rfl) roots_b0_p53_ok

end BerryEsseen.Data.Compact10To11.N11

end
