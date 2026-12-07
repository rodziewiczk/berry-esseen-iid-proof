module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p51 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨20073, 125000⟩, d0 := ⟨60983, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨76, 40⟩, rPos := ⟨72, 40⟩,
    outer0 := ⟨7086, 15625⟩, outer1 := ⟨432793, 1000000⟩,
    hMinus := ⟨5101231, 5000000⟩, hPlus := ⟨843557, 1000000⟩,
    dCap := ⟨8278093, 10000000⟩,
    bCharge := ⟨7847, 40000⟩, gCharge := ⟨10357603, 1000000⟩, hCharge := ⟨983341, 250000⟩,
    gapA := ⟨885347, 1000000⟩, gapB := ⟨891053, 1000000⟩,
    quads := [
    { a := ⟨false, 2768623, 5000000⟩, fPlus := ⟨false, 1631359, 5000000⟩, fMinus := ⟨false, 3808543, 10000000⟩, qBudget := ⟨2826917, 5000000⟩ },
    { a := ⟨false, 221501, 400000⟩, fPlus := ⟨false, 3262867, 10000000⟩, fMinus := ⟨false, 3808801, 10000000⟩, qBudget := ⟨2827117, 5000000⟩ },
    { a := ⟨false, 2258489, 5000000⟩, fPlus := ⟨false, 1645387, 5000000⟩, fMinus := ⟨false, 1933629, 5000000⟩, qBudget := ⟨5722401, 10000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 12663, 200000⟩, ⟨false, 8787, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p51 : FiniteCountSpec :=
  { spec_b0_p51 with rhoLo := ⟨1000600140, 1000000000⟩, thetaHiOpt := (some ⟨35362929, 1000000000⟩) }

private theorem tight_b0_p51_ok :
    checkScalarTightSpec spec_b0_p51 ⟨1000600140, 1000000000⟩ ⟨1000600140, 1000000000⟩
      (some ⟨35362929, 1000000000⟩) [⟨9265390, 1000000000⟩, ⟨9152634, 1000000000⟩, ⟨9150215, 1000000000⟩, ⟨9150163, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p51 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p51_eq :
    sqN_b0_p51 = sqrtCheckedF (DInterval.ofNat specTight_b0_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p51 : ProbSlabCache :=
  { n := 11, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 359296801405807⟩, ⟨false, 450771676607583⟩), (⟨false, 4281620216752538⟩, ⟨false, 5160875726058239⟩), (⟨false, 23192109507409590⟩, ⟨false, 26857618574384730⟩), (⟨false, 75374355899081250⟩, ⟨false, 83861543711854260⟩), (⟨false, 163311104448009210⟩, ⟨false, 174568927726717260⟩), (⟨false, 247688508412814238⟩, ⟨false, 254371866116073552⟩), (⟨false, 264754391263667844⟩, ⟨false, 268329217447216002⟩), (⟨false, 196829066391356520⟩, ⟨false, 207635703977012190⟩), (⟨false, 102431452917950805⟩, ⟨false, 112469339654215005⟩), (⟨false, 35537442849084990⟩, ⟨false, 40613928208466525⟩), (⟨false, 7397590144095239⟩, ⟨false, 8799684445167748⟩), (⟨false, 699957508996025⟩, ⟨false, 866635589296824⟩)],
    cumHiTbl := [⟨false, 450771676607583⟩, ⟨false, 5611647402665822⟩, ⟨false, 32469265977050552⟩, ⟨false, 116330809688904812⟩, ⟨false, 290899737415622072⟩, ⟨false, 545271603531695624⟩, ⟨false, 810025994795363930⟩, ⟨false, 1006855061186720780⟩, ⟨false, 1109286514104671750⟩, ⟨false, 1144823956953756795⟩, ⟨false, 1152221547097852056⟩, ⟨false, 1152921504606848082⟩],
    cdfMidTbl := [⟨⟨false, 402678891550633⟩, ⟨false, 402678891550635⟩⟩, ⟨⟨false, 5106134398013181⟩, ⟨false, 5106134398013205⟩⟩, ⟨⟨false, 30078088891087561⟩, ⟨false, 30078088891087640⟩⟩, ⟨⟨false, 109627923307169866⟩, ⟨false, 109627923307170110⟩⟩, ⟨⟨false, 278568808768128136⟩, ⟨false, 278568808768128710⟩⟩, ⟨⟨false, 529715980762666186⟩, ⟨false, 529715980762667222⟩⟩, ⟨⟨false, 796398029375423194⟩, ⟨false, 796398029375424692⟩⟩, ⟨⟨false, 998667918971255164⟩, ⟨false, 998667918971256992⟩⟩, ⟨⟨false, 1106058633550485499⟩, ⟨false, 1106058633550487492⟩⟩, ⟨⟨false, 1144069779947945009⟩, ⟨false, 1144069779947947112⟩⟩, ⟨⟨false, 1152142250213797243⟩, ⟨false, 1152142250213799357⟩⟩, ⟨⟨false, 1152921504606845771⟩, ⟨false, 1152921504606847887⟩⟩] }

private theorem rc0_b0_p51_eq :
    rc0_b0_p51 = buildProbSlabCache specTight_b0_p51.n
      specTight_b0_p51.rootBoxShift.pL specTight_b0_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p51_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_1 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 0
      specTight_b0_p51.rootBoxShift t_b0_p51_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_2 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 1
      specTight_b0_p51.rootBoxShift t_b0_p51_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_3 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 2
      specTight_b0_p51.rootBoxShift t_b0_p51_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_4 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 3
      specTight_b0_p51.rootBoxShift t_b0_p51_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_5 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 4
      specTight_b0_p51.rootBoxShift t_b0_p51_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 55138638590739663⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 20767804183892319⟩), (true, ⟨false, 9688346105556502⟩)], [(false, ⟨false, 20761624780083035⟩), (false, ⟨false, 20761177902882342⟩), (false, ⟨false, 20761145793224291⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p51_6 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 5
      specTight_b0_p51.rootBoxShift t_b0_p51_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 62253836726791803⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 61147686183518729⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 51222949255337048⟩), (true, ⟨false, 38716467858789383⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 26651519421320110⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 48566657917147378⟩), (true, ⟨false, 35990468082016758⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 41453317848458064⟩), (true, ⟨false, 23812627816231415⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(true, ⟨false, 39860648547648894⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p51_7 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 6
      specTight_b0_p51.rootBoxShift t_b0_p51_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_8 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_8 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 7
      specTight_b0_p51.rootBoxShift t_b0_p51_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_9 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 8
      specTight_b0_p51.rootBoxShift t_b0_p51_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_10 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 9
      specTight_b0_p51.rootBoxShift t_b0_p51_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_11 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 10
      specTight_b0_p51.rootBoxShift t_b0_p51_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p51_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p51_12 :
    checkSlimSubtree1011Fast sqN_b0_p51 rc0_b0_p51 specTight_b0_p51 11
      specTight_b0_p51.rootBoxShift t_b0_p51_12 = true := by
  prawitz_kernel_rfl

private def roots_b0_p51 : List SlimCountTree1011 :=
  [t_b0_p51_1, t_b0_p51_2, t_b0_p51_3, t_b0_p51_4, t_b0_p51_5, t_b0_p51_6, t_b0_p51_7, t_b0_p51_8, t_b0_p51_9, t_b0_p51_10, t_b0_p51_11, t_b0_p51_12]

private theorem roots_b0_p51_ok :
    checkSlimCountForest1011Fast specTight_b0_p51 roots_b0_p51 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p51_eq rc0_b0_p51_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p51_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p51_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p51_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p51_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p51_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p51_6
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p51_7
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p51_8
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p51_9
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p51_10
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p51_11
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p51_12
    (by decide)))))))))))))

theorem b0_p51_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) ≤
      spec_b0_p51.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p51) (checkScalarTightSpec_sound tight_b0_p51_ok hyp) roots_b0_p51_ok

theorem b0_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p51 P H) :
    Real.sqrt (spec_b0_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p51.n H - gaussianCDF (H / Real.sqrt (spec_b0_p51.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p51) (checkScalarTightSpec_sound tight_b0_p51_ok hyp) (by prawitz_kernel_rfl) roots_b0_p51_ok

end BerryEsseen.Data.Compact10To11.N11

end
