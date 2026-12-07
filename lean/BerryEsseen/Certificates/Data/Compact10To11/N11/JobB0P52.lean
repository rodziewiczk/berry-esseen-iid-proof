module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_b0_p52 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    lamMax := ⟨25401, 200000⟩, d0 := ⟨46867, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨76, 40⟩, rPos := ⟨68, 40⟩,
    outer0 := ⟨439891, 1000000⟩, outer1 := ⟨7777, 20000⟩,
    hMinus := ⟨4660377, 5000000⟩, hPlus := ⟨1021757, 1250000⟩,
    dCap := ⟨932277, 1250000⟩,
    bCharge := ⟨3813, 15625⟩, gCharge := ⟨167293, 15625⟩, hCharge := ⟨1975473, 500000⟩,
    gapA := ⟨93639, 100000⟩, gapB := ⟨55521, 62500⟩,
    quads := [
    { a := ⟨false, 5049327, 10000000⟩, fPlus := ⟨false, 3256889, 10000000⟩, fMinus := ⟨false, 3428563, 10000000⟩, qBudget := ⟨5653271, 10000000⟩ },
    { a := ⟨false, 126239, 250000⟩, fPlus := ⟨false, 3257039, 10000000⟩, fMinus := ⟨false, 1714393, 5000000⟩, qBudget := ⟨5653671, 10000000⟩ },
    { a := ⟨false, 251159, 625000⟩, fPlus := ⟨false, 821081, 2500000⟩, fMinus := ⟨false, 1739617, 5000000⟩, qBudget := ⟨1139131, 2000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 10093, 125000⟩, ⟨true, 17049, 1000000⟩)),
    useAlloc := true }

private def specTight_b0_p52 : FiniteCountSpec :=
  { spec_b0_p52 with rhoLo := ⟨1002402242, 1000000000⟩, thetaHiOpt := (some ⟨30553595, 1000000000⟩) }

private theorem tight_b0_p52_ok :
    checkScalarTightSpec spec_b0_p52 ⟨1002402242, 1000000000⟩ ⟨1002402242, 1000000000⟩
      (some ⟨30553595, 1000000000⟩) [⟨7908069, 1000000000⟩, ⟨7851667, 1000000000⟩, ⟨7850783, 1000000000⟩, ⟨7850769, 1000000000⟩] = true := by
  decide +kernel

private def sqN_b0_p52 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_b0_p52_eq :
    sqN_b0_p52 = sqrtCheckedF (DInterval.ofNat specTight_b0_p52.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p52 : ProbSlabCache :=
  { n := 11, pL := ⟨52, 100⟩, pU := ⟨53, 100⟩,
    massTbl := [(⟨false, 285020552188233⟩, ⟨false, 359296801405809⟩), (⟨false, 3535467700547662⟩, ⟨false, 4281620216752560⟩), (⟨false, 19934020013726170⟩, ⟨false, 23192109507409700⟩), (⟨false, 67436365578350340⟩, ⟨false, 75374355899081415⟩), (⟨false, 152090526623513610⟩, ⟨false, 163311104448009540⟩), (⟨false, 240108873946057578⟩, ⟨false, 247688508412814700⟩), (⟨false, 268329217447215540⟩, ⟨false, 270761070620022906⟩), (⟨false, 207635703977011860⟩, ⟨false, 218090224055641410⟩), (⟨false, 112469339654214840⟩, ⟨false, 122965764627117060⟩), (⟨false, 40613928208466470⟩, ⟨false, 46221173937852485⟩), (⟨false, 8799684445167726⟩, ⟨false, 10424349866834827⟩), (⟨false, 866635589296822⟩, ⟨false, 1068647084994672⟩)],
    cumHiTbl := [⟨false, 359296801405809⟩, ⟨false, 4640917018158369⟩, ⟨false, 27833026525568069⟩, ⟨false, 103207382424649484⟩, ⟨false, 266518486872659024⟩, ⟨false, 514206995285473724⟩, ⟨false, 782536212732689726⟩, ⟨false, 990171916709701916⟩, ⟨false, 1102641256363916921⟩, ⟨false, 1143255184572383446⟩, ⟨false, 1152054869017551194⟩, ⟨false, 1152921504606848018⟩],
    cdfMidTbl := [⟨⟨false, 320205985453070⟩, ⟨false, 320205985453072⟩⟩, ⟨⟨false, 4213236650698297⟩, ⟨false, 4213236650698310⟩⟩, ⟨⟨false, 25727353484948227⟩, ⟨false, 25727353484948350⟩⟩, ⟨⟨false, 97063635619566442⟩, ⟨false, 97063635619566730⟩⟩, ⟨⟨false, 254754364548722722⟩, ⟨false, 254754364548723340⟩⟩, ⟨⟨false, 498760018786469662⟩, ⟨false, 498760018786470742⟩⟩, ⟨⟨false, 768450478733453122⟩, ⟨false, 768450478733454664⟩⟩, ⟨⟨false, 981363999744229642⟩, ⟨false, 981363999744231514⟩⟩, ⟨⟨false, 1099026735039658702⟩, ⟨false, 1099026735039660739⟩⟩, ⟨⟨false, 1142376163832711502⟩, ⟨false, 1142376163832713594⟩⟩, ⟨⟨false, 1151958669144860018⟩, ⟨false, 1151958669144862132⟩⟩, ⟨⟨false, 1152921504606846232⟩, ⟨false, 1152921504606848348⟩⟩] }

private theorem rc0_b0_p52_eq :
    rc0_b0_p52 = buildProbSlabCache specTight_b0_p52.n
      specTight_b0_p52.rootBoxShift.pL specTight_b0_p52.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p52_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_1 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 0
      specTight_b0_p52.rootBoxShift t_b0_p52_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_2 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 1
      specTight_b0_p52.rootBoxShift t_b0_p52_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_3 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 2
      specTight_b0_p52.rootBoxShift t_b0_p52_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_4 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 3
      specTight_b0_p52.rootBoxShift t_b0_p52_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_5 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 4
      specTight_b0_p52.rootBoxShift t_b0_p52_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_6 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 9063171400055855⟩), (true, ⟨false, 904238744564281⟩)], [(false, ⟨false, 9059497494012870⟩), (false, ⟨false, 9058746512418254⟩), (false, ⟨false, 9058593070866397⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p52_6 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 5
      specTight_b0_p52.rootBoxShift t_b0_p52_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_7 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 50227650625162885⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 47518524590081287⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[(true, ⟨false, 30788382063458165⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(true, ⟨false, 30788382063458165⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 52136699150931144⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyAllocVar⟩, [], [], 0, false⟩)))

private theorem ok_b0_p52_7 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 6
      specTight_b0_p52.rootBoxShift t_b0_p52_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_8 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_8 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 7
      specTight_b0_p52.rootBoxShift t_b0_p52_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_9 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 8
      specTight_b0_p52.rootBoxShift t_b0_p52_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_10 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_10 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 9
      specTight_b0_p52.rootBoxShift t_b0_p52_10 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_11 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_11 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 10
      specTight_b0_p52.rootBoxShift t_b0_p52_11 = true := by
  prawitz_kernel_rfl

private def t_b0_p52_12 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_b0_p52_12 :
    checkSlimSubtree1011Fast sqN_b0_p52 rc0_b0_p52 specTight_b0_p52 11
      specTight_b0_p52.rootBoxShift t_b0_p52_12 = true := by
  prawitz_kernel_rfl

private def roots_b0_p52 : List SlimCountTree1011 :=
  [t_b0_p52_1, t_b0_p52_2, t_b0_p52_3, t_b0_p52_4, t_b0_p52_5, t_b0_p52_6, t_b0_p52_7, t_b0_p52_8, t_b0_p52_9, t_b0_p52_10, t_b0_p52_11, t_b0_p52_12]

private theorem roots_b0_p52_ok :
    checkSlimCountForest1011Fast specTight_b0_p52 roots_b0_p52 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p52_eq rc0_b0_p52_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p52_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p52_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p52_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p52_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p52_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p52_6
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p52_7
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p52_8
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p52_9
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p52_10
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p52_11
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p52_12
    (by decide)))))))))))))

theorem b0_p52_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) ≤
      spec_b0_p52.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_b0_p52) (checkScalarTightSpec_sound tight_b0_p52_ok hyp) roots_b0_p52_ok

theorem b0_p52_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p52 P H) :
    Real.sqrt (spec_b0_p52.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p52.n H - gaussianCDF (H / Real.sqrt (spec_b0_p52.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_b0_p52) (checkScalarTightSpec_sound tight_b0_p52_ok hyp) (by prawitz_kernel_rfl) roots_b0_p52_ok

end BerryEsseen.Data.Compact10To11.N11

end
