module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p34 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    lamMax := ⟨168339, 250000⟩, d0 := ⟨131909, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨12, 5⟩,
    outer0 := ⟨60719, 125000⟩, outer1 := ⟨147157, 250000⟩,
    hMinus := ⟨1861869, 1000000⟩, hPlus := ⟨1861869, 1000000⟩,
    dCap := ⟨393401, 250000⟩,
    bCharge := ⟨96719, 1000000⟩, gCharge := ⟨2799063, 500000⟩, hCharge := ⟨2193319, 1000000⟩,
    gapA := ⟨347609, 1000000⟩, gapB := ⟨744759, 1000000⟩,
    quads := [
    { a := ⟨false, 533229, 500000⟩, fPlus := ⟨false, 90461, 125000⟩, fMinus := ⟨false, 626469, 500000⟩, qBudget := ⟨356147, 1000000⟩ },
    { a := ⟨false, 1125357, 1000000⟩, fPlus := ⟨false, 90461, 125000⟩, fMinus := ⟨false, 626469, 500000⟩, qBudget := ⟨207821, 500000⟩ },
    { a := ⟨false, 266723, 250000⟩, fPlus := ⟨false, 72367, 100000⟩, fMinus := ⟨false, 250691, 200000⟩, qBudget := ⟨356411, 1000000⟩ },
    { a := ⟨false, 45033, 40000⟩, fPlus := ⟨false, 72367, 100000⟩, fMinus := ⟨false, 250691, 200000⟩, qBudget := ⟨207959, 500000⟩ },
    { a := ⟨false, 1010699, 1000000⟩, fPlus := ⟨false, 144649, 200000⟩, fMinus := ⟨false, 632609, 500000⟩, qBudget := ⟨362417, 1000000⟩ },
    { a := ⟨false, 533707, 500000⟩, fPlus := ⟨false, 144649, 200000⟩, fMinus := ⟨false, 632609, 500000⟩, qBudget := ⟨422197, 1000000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 27591, 250000⟩, ⟨false, 307221, 1000000⟩)),
    useAlloc := true }

private def specTight_bn_p34 : FiniteCountSpec :=
  { spec_bn_p34 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨68050688, 1000000000⟩) }

private theorem tight_bn_p34_ok :
    checkScalarTightSpec spec_bn_p34 ⟨1142630472, 1000000000⟩ ⟨11, 10⟩
      (some ⟨68050688, 1000000000⟩) [⟨16385627, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p34 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p34_eq :
    sqN_bn_p34 = sqrtCheckedF (DInterval.ofNat specTight_bn_p34.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p34 : ProbSlabCache :=
  { n := 11, pL := ⟨34, 100⟩, pU := ⟨35, 100⟩,
    massTbl := [(⟨false, 10088966103466492⟩, ⟨false, 11933917488702556⟩), (⟨false, 59757722305147680⟩, ⟨false, 67625532435981157⟩), (⟨false, 160886175436936070⟩, ⟨false, 174186977486618140⟩), (⟨false, 259893052628896665⟩, ⟨false, 269198056115682540⟩), (⟨false, 277355572967672760⟩, ⟨false, 279884825908042740⟩), (⟨false, 200032201110018354⟩, ⟨false, 210990099530678622⟩), (⟨false, 103046891480918616⟩, ⟨false, 113610053593442406⟩), (⟨false, 37917687341463270⟩, ⟨false, 43696174459016310⟩), (⟨false, 9766677042498090⟩, ⟨false, 11764354662043005⟩), (⟨false, 1677106158812755⟩, ⟨false, 2111550836776975⟩), (⟨false, 172792755756456⟩, ⟨false, 227397782422140⟩), (⟨false, 8092222721377⟩, ⟨false, 11131359978706⟩)],
    cumHiTbl := [⟨false, 11933917488702556⟩, ⟨false, 79559449924683713⟩, ⟨false, 253746427411301853⟩, ⟨false, 522944483526984393⟩, ⟨false, 800300056494657483⟩, ⟨false, 1000332257604676299⟩, ⟨false, 1103379149085595377⟩, ⟨false, 1141296836427059307⟩, ⟨false, 1151063513469557562⟩, ⟨false, 1152740619628370427⟩, ⟨false, 1152913412384126916⟩, ⟨false, 1152921504606848294⟩],
    cdfMidTbl := [⟨⟨false, 10976251253248852⟩, ⟨false, 10976251253248854⟩⟩, ⟨⟨false, 74571477980087615⟩, ⟨false, 74571477980087639⟩⟩, ⟨⟨false, 242055090352296550⟩, ⟨false, 242055090352296684⟩⟩, ⟨⟨false, 506704767917542765⟩, ⟨false, 506704767917543064⟩⟩, ⟨⟨false, 785496031306885975⟩, ⟨false, 785496031306886604⟩⟩, ⟨⟨false, 991077985836737413⟩, ⟨false, 991077985836738504⟩⟩, ⟨⟨false, 1099361610741773455⟩, ⟨false, 1099361610741775008⟩⟩, ⟨⟨false, 1140100815313460725⟩, ⟨false, 1140100815313462938⟩⟩, ⟨⟨false, 1150829842471653145⟩, ⟨false, 1150829842471655523⟩⟩, ⟨⟨false, 1152713564797137265⟩, ⟨false, 1152713564797139753⟩⟩, ⟨⟨false, 1152912002721501241⟩, ⟨false, 1152912002721503740⟩⟩, ⟨⟨false, 1152921504606845525⟩, ⟨false, 1152921504606848026⟩⟩] }

private theorem rc0_bn_p34_eq :
    rc0_bn_p34 = buildProbSlabCache specTight_bn_p34.n
      specTight_bn_p34.rootBoxShift.pL specTight_bn_p34.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p34_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_1 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 0
      specTight_bn_p34.rootBoxShift t_bn_p34_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_2 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 1
      specTight_bn_p34.rootBoxShift t_bn_p34_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_3 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 2
      specTight_bn_p34.rootBoxShift t_bn_p34_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_4 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_5 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 161024009490020990⟩), (true, ⟨false, 161024010159259813⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 .leafJointInward .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157145173540191898⟩), (true, ⟨false, 157145175926137877⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6299488], [0, 0, 0, 5657447], [0, 0, 0, 5015405], [0, 0, 0, 4373363], [0, 0, 0, 4158623]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 159686355983122619⟩), (true, ⟨false, 159686357577170436⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8894144], [0, 0, 0, 8252103], [0, 0, 0, 7610061], [0, 0, 0, 6968019], [0, 0, 0, 6325977]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159686355983122619⟩), (true, ⟨false, 159686357577170436⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6325977], [0, 0, 0, 5683935], [0, 0, 0, 5041894], [0, 0, 0, 4399852], [0, 0, 0, 4172984]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p34_5 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168339, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_6 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160132773484750913⟩), (true, ⟨false, 160132774655104201⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9008746], [0, 0, 0, 8358428], [0, 0, 0, 7708109], [0, 0, 0, 7057791], [0, 0, 0, 6407473]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161596426281519876⟩), (true, ⟨false, 161596426311959455⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 8894060], [0, 0, 0, 8254320], [0, 0, 0, 7614579], [0, 0, 0, 6974839], [0, 0, 0, 6335098]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 162253754455412854⟩), (true, ⟨false, 162253755103916360⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6352029], [0, 0, 0, 5709988], [0, 0, 0, 5067946], [0, 0, 0, 4425904], [0, 0, 0, 4186820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155550991003777346⟩), (true, ⟨false, 147468357279348446⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154846779123000096⟩), (true, ⟨false, 144205319763543887⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9201927], [0, 0, 0, 8551608], [0, 0, 0, 7901290], [0, 0, 0, 7250972], [0, 0, 0, 6600654]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 160358668263159070⟩), (true, ⟨false, 156793594890367948⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159675110517227763⟩), (true, ⟨false, 153429264990409344⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 9015123], [0, 0, 0, 8375383], [0, 0, 0, 7735642], [0, 0, 0, 7095901], [0, 0, 0, 6456161]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160549217929442653⟩), (true, ⟨false, 157497696543168844⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6480690], [0, 0, 0, 5830372], [0, 0, 0, 5180054], [0, 0, 0, 4529736], [0, 0, 0, 4267308]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [268844, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 164177542270125013⟩), (true, ⟨false, 164177542040527543⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6360735], [0, 0, 0, 5720995], [0, 0, 0, 5081254], [0, 0, 0, 4441514], [0, 0, 0, 4180147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p34_6 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 4000000⟩, lamU := ⟨336678, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_7 : SlimCountTree1011 := .split 1 t_bn_p34_5 t_bn_p34_6

private theorem ok_bn_p34_7 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_7 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168339, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 4000000⟩, lamU := ⟨336678, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_5 ok_bn_p34_6

private def t_bn_p34_8 : SlimCountTree1011 := .split 3 t_bn_p34_4 t_bn_p34_7

private theorem ok_bn_p34_8 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_8 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_4 ok_bn_p34_7

private def t_bn_p34_9 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_9 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_10 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p34_10 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_11 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141785390708493444⟩), (true, ⟨false, 113590945443507781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 159207664098805205⟩), (true, ⟨false, 150881501879026888⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 6589636], [0, 0, 0, 5939318], [0, 0, 0, 5288999], [0, 0, 0, 4638681], [0, 0, 0, 4330766]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [421543, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 3 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2208751], [0, 0, 0, 2006333], [0, 0, 0, 1803915], [0, 0, 0, 1601497], [0, 0, 0, 1451175]⟩) (.active ⟨[0, 0, 0, 1298479], [0, 0, 0, 1500897], [0, 0, 0, 1703315], [0, 0, 0, 1905733], [0, 0, 0, 2056054]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))

private theorem ok_bn_p34_11 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_12 : SlimCountTree1011 := .split 3 t_bn_p34_10 t_bn_p34_11

private theorem ok_bn_p34_12 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_10 ok_bn_p34_11

private def t_bn_p34_13 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)))

private theorem ok_bn_p34_13 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_14 : SlimCountTree1011 := .split 1 t_bn_p34_12 t_bn_p34_13

private theorem ok_bn_p34_14 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_12 ok_bn_p34_13

private def t_bn_p34_15 : SlimCountTree1011 := .split 3 t_bn_p34_9 t_bn_p34_14

private theorem ok_bn_p34_15 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_15 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_9 ok_bn_p34_14

private def t_bn_p34_16 : SlimCountTree1011 := .split 1 t_bn_p34_8 t_bn_p34_15

private theorem ok_bn_p34_16 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_16 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_8 ok_bn_p34_15

private def t_bn_p34_17 : SlimCountTree1011 :=
  (.split 3 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 156736826794892228⟩), (true, ⟨false, 156736825016130715⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1357705], [0, 0, 0, 1940805], [0, 0, 0, 2523905], [0, 0, 0, 3107004], [0, 0, 0, 3690104]⟩) (.active ⟨[0, 0, 0, 2361692], [0, 0, 0, 1778592], [0, 0, 0, 1195492], [0, 0, 0, 612392], [0, 0, 0, 29293]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159686355917143178⟩), (true, ⟨false, 159686358270922202⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162253754455412854⟩), (true, ⟨false, 162253755103916360⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 164847814851097411⟩), (true, ⟨false, 164847815670096723⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 2267126], [0, 0, 0, 2759301], [0, 0, 0, 3251475], [0, 0, 0, 3743650], [0, 0, 0, 4235824]⟩) (.active ⟨[0, 0, 0, 1326044], [0, 0, 0, 833869], [0, 0, 0, 341695], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 164847814851097411⟩), (true, ⟨false, 164847815670096723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 166238873644362202⟩), (true, ⟨false, 166238871720146362⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p34_17 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_18 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141785390708493444⟩), (true, ⟨false, 113590945443507781⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 159207664098805205⟩), (true, ⟨false, 150881501879026888⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2532741], [0, 0, 0, 2823356], [0, 0, 0, 3113971], [0, 0, 0, 3404586], [0, 0, 0, 3695200]⟩) (.active ⟨[0, 0, 0, 1034079], [0, 0, 0, 743464], [0, 0, 0, 452849], [0, 0, 0, 162235], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 3 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1451175], [0, 0, 0, 1740232], [0, 0, 0, 2029290], [0, 0, 0, 2318347], [0, 0, 0, 2607405]⟩) (.active ⟨[0, 0, 0, 2056054], [0, 0, 0, 1766997], [0, 0, 0, 1477939], [0, 0, 0, 1188882], [0, 0, 0, 899824]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2607405], [0, 0, 0, 2896462], [0, 0, 0, 3185519], [0, 0, 0, 3474577], [0, 0, 0, 3763634]⟩) (.active ⟨[0, 0, 0, 899824], [0, 0, 0, 610767], [0, 0, 0, 321710], [0, 0, 0, 32652], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))

private theorem ok_bn_p34_18 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_19 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 165419433277708257⟩), (true, ⟨false, 162518709478395341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 162678191503166145⟩), (true, ⟨false, 153579634989985767⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 164129091245311511⟩), (true, ⟨false, 155943456398102301⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p34_19 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_20 : SlimCountTree1011 := .split 3 t_bn_p34_18 t_bn_p34_19

private theorem ok_bn_p34_20 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_18 ok_bn_p34_19

private def t_bn_p34_21 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 2 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 115595869413256774⟩), (true, ⟨false, 62588832425235381⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85861674623351402⟩), (true, ⟨false, 73605493796392230⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136509184143683508⟩), (true, ⟨false, 97054049203716217⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3793879], [0, 0, 0, 4082383], [0, 0, 0, 4370886], [0, 0, 0, 4659390], [0, 0, 0, 4947894]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)))

private theorem ok_bn_p34_21 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_22 : SlimCountTree1011 := .split 1 t_bn_p34_20 t_bn_p34_21

private theorem ok_bn_p34_22 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_20 ok_bn_p34_21

private def t_bn_p34_23 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 171564316268425806⟩), (true, ⟨false, 171564316710233593⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 175916648779833424⟩), (true, ⟨false, 174363668552431561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))))

private theorem ok_bn_p34_23 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_24 : SlimCountTree1011 := .split 3 t_bn_p34_22 t_bn_p34_23

private theorem ok_bn_p34_24 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_24 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_22 ok_bn_p34_23

private def t_bn_p34_25 : SlimCountTree1011 := .split 1 t_bn_p34_17 t_bn_p34_24

private theorem ok_bn_p34_25 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_25 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_17 ok_bn_p34_24

private def t_bn_p34_26 : SlimCountTree1011 := .split 3 t_bn_p34_16 t_bn_p34_25

private theorem ok_bn_p34_26 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_26 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_16 ok_bn_p34_25

private def t_bn_p34_27 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p34_27 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 1000000⟩, lamU := ⟨336678, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_28 : SlimCountTree1011 := .split 1 t_bn_p34_26 t_bn_p34_27

private theorem ok_bn_p34_28 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨168339, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_28 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 1000000⟩, lamU := ⟨336678, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_26 ok_bn_p34_27

private def t_bn_p34_29 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p34_29 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 500000⟩, lamU := ⟨336678, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_30 : SlimCountTree1011 := .split 1 t_bn_p34_28 t_bn_p34_29

private theorem ok_bn_p34_30 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 3
      specTight_bn_p34.rootBoxShift t_bn_p34_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨168339, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 500000⟩, lamU := ⟨336678, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_28 ok_bn_p34_29

private def t_bn_p34_31 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 166238873644362202⟩), (true, ⟨false, 166238871720146362⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))

private theorem ok_bn_p34_31 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_31 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_32 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 161024009490020990⟩), (true, ⟨false, 161024010159259813⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 .leafJointInward .leafJointInward) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 157145173540191898⟩), (true, ⟨false, 157145175926137877⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 159686355983122619⟩), (true, ⟨false, 159686357577170436⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12721180], [0, 0, 0, 10884572], [0, 0, 0, 9047963], [0, 0, 0, 7211355], [0, 0, 0, 5374747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p34_32 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168339, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_33 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 162253754455412854⟩), (true, ⟨false, 162253755103916360⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 164847814851097411⟩), (true, ⟨false, 164847815670096723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 155550991003777346⟩), (true, ⟨false, 147468357279348446⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16650554], [0, 0, 0, 15728935], [0, 0, 0, 14807316], [0, 0, 0, 13885696], [0, 0, 0, 12964077]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 154846779123000096⟩), (true, ⟨false, 144205319763543887⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 16727283], [0, 0, 0, 15805663], [0, 0, 0, 14884044], [0, 0, 0, 13962425], [0, 0, 0, 13040805]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 160358668263159070⟩), (true, ⟨false, 156793594890367948⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143629822702460786⟩), (true, ⟨false, 118307885329005945⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160132773484750913⟩), (true, ⟨false, 160132774655104201⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12767033], [0, 0, 0, 11845414], [0, 0, 0, 10923794], [0, 0, 0, 10002175], [0, 0, 0, 9080556]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 161596426281519876⟩), (true, ⟨false, 161596426311959455⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12747959], [0, 0, 0, 11831012], [0, 0, 0, 10914064], [0, 0, 0, 9997117], [0, 0, 0, 9080169]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 162253754455412854⟩), (true, ⟨false, 162253755103916360⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 160549217929442653⟩), (true, ⟨false, 157497696543168844⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 12870795], [0, 0, 0, 11949176], [0, 0, 0, 11027557], [0, 0, 0, 10105937], [0, 0, 0, 9184318]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 160358668263159070⟩), (true, ⟨false, 156793594890367948⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 159675110517227763⟩), (true, ⟨false, 153429264990409344⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 164847814851097411⟩), (true, ⟨false, 164847815670096723⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p34_33 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 4000000⟩, lamU := ⟨336678, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_34 : SlimCountTree1011 := .split 1 t_bn_p34_32 t_bn_p34_33

private theorem ok_bn_p34_34 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_34 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨168339, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 4000000⟩, lamU := ⟨336678, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_32 ok_bn_p34_33

private def t_bn_p34_35 : SlimCountTree1011 := .split 3 t_bn_p34_31 t_bn_p34_34

private theorem ok_bn_p34_35 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_31 ok_bn_p34_34

private def t_bn_p34_36 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 171564316268425806⟩), (true, ⟨false, 171564316710233593⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 165419433277708257⟩), (true, ⟨false, 162518709478395341⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 164129091245311511⟩), (true, ⟨false, 155943456398102301⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 164129091245311511⟩), (true, ⟨false, 155943456398102301⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward))))

private theorem ok_bn_p34_36 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_37 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141785390708493444⟩), (true, ⟨false, 113590945443507781⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141785390708493444⟩), (true, ⟨false, 113590945443507781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward))) (.split 3 (.split 0 .leafJointInward (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 138075346897784190⟩), (true, ⟨false, 103838509106398324⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 20991972], [0, 0, 0, 20075025], [0, 0, 0, 19158077], [0, 0, 0, 18241130], [0, 0, 0, 17324182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117238073106398281⟩), (true, ⟨false, 67001743784178739⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 89622606974534176⟩), (true, ⟨false, 77756142827661268⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) .leafJointInward)) (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 17341157], [0, 0, 0, 16424210], [0, 0, 0, 15507262], [0, 0, 0, 14590315], [0, 0, 0, 13673367]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))))

private theorem ok_bn_p34_37 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_38 : SlimCountTree1011 :=
  (.split 0 .leafJointInward (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 141785390708493444⟩), (true, ⟨false, 113590945443507781⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 143112766529919620⟩), (true, ⟨false, 114755766758305714⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 165419433277708257⟩), (true, ⟨false, 162518709478395341⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 2917568], [0, 0, 0, 2627011], [0, 0, 0, 2336453], [0, 0, 0, 2045896], [0, 0, 0, 1755339]⟩) (.active ⟨[0, 0, 0, 632198], [0, 0, 0, 922755], [0, 0, 0, 1213312], [0, 0, 0, 1503870], [0, 0, 0, 1794427]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 .leafJointInward (.split 2 (.leaf ⟨⟨[(false, ⟨false, 139379627416400761⟩), (true, ⟨false, 105214162259596184⟩)], [], (.coupledZero 12)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.leaf ⟨⟨[(false, ⟨false, 164129091245311511⟩), (true, ⟨false, 155943456398102301⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5059789], [0, 0, 0, 4564111], [0, 0, 0, 4068433], [0, 0, 0, 3572756], [0, 0, 0, 3077078]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 430151]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p34_38 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_39 : SlimCountTree1011 := .split 3 t_bn_p34_37 t_bn_p34_38

private theorem ok_bn_p34_39 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_39 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_37 ok_bn_p34_38

private def t_bn_p34_40 : SlimCountTree1011 :=
  (.split 3 (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward) (.split 2 (.split 0 .leafJointInward .leafJointInward) .leafJointInward)) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136509184143683508⟩), (true, ⟨false, 97054049203716217⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 4387430], [0, 0, 0, 4096873], [0, 0, 0, 3806316], [0, 0, 0, 3515759], [0, 0, 0, 3225202]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 240334]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 136509184143683508⟩), (true, ⟨false, 97054049203716217⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) .leafJointInward)))

private theorem ok_bn_p34_40 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_41 : SlimCountTree1011 := .split 1 t_bn_p34_39 t_bn_p34_40

private theorem ok_bn_p34_41 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_41 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨336678, 4000000⟩, lamU := ⟨505017, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨505017, 4000000⟩, lamU := ⟨673356, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_39 ok_bn_p34_40

private def t_bn_p34_42 : SlimCountTree1011 := .split 3 t_bn_p34_36 t_bn_p34_41

private theorem ok_bn_p34_42 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_42 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_36 ok_bn_p34_41

private def t_bn_p34_43 : SlimCountTree1011 := .split 1 t_bn_p34_35 t_bn_p34_42

private theorem ok_bn_p34_43 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_43 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨168339, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 2000000⟩, lamU := ⟨336678, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_35 ok_bn_p34_42

private def t_bn_p34_44 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 161024009490020990⟩), (true, ⟨false, 161024010159259813⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 166238873644362202⟩), (true, ⟨false, 166238871720146362⟩)], [], (.normalized 20 (.active ⟨[0, 0, 0, 705296], [0, 0, 0, 732882], [0, 0, 0, 952734], [0, 0, 0, 1172587], [0, 0, 0, 1392439]⟩) (.active ⟨[0, 0, 0, 2887873], [0, 0, 0, 2860288], [0, 0, 0, 2640436], [0, 0, 0, 2420584], [0, 0, 0, 2200731]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.split 0 .leafJointInward (.leaf ⟨⟨[(false, ⟨false, 170117795001950150⟩), (true, ⟨false, 170117795333874436⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1746571], [0, 0, 0, 1165458], [0, 0, 0, 584344], [0, 0, 0, 3229], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1760658], [0, 0, 0, 2341772], [0, 0, 0, 2922886], [0, 0, 0, 3504001], [0, 0, 0, 4085115]⟩))⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 171564316268425806⟩), (true, ⟨false, 171564316710233593⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)) (.split 0 .leafJointInward (.split 1 (.leaf ⟨⟨[(false, ⟨false, 162787367252668830⟩), (true, ⟨false, 149578726772206898⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) .leafJointInward)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p34_44 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_44 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_45 : SlimCountTree1011 := .split 3 t_bn_p34_43 t_bn_p34_44

private theorem ok_bn_p34_45 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_45 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_43 ok_bn_p34_44

private def t_bn_p34_46 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p34_46 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 1000000⟩, lamU := ⟨336678, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_47 : SlimCountTree1011 := .split 1 t_bn_p34_45 t_bn_p34_46

private theorem ok_bn_p34_47 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨168339, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_47 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨168339, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 1000000⟩, lamU := ⟨336678, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_45 ok_bn_p34_46

private def t_bn_p34_48 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p34_48 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 500000⟩, lamU := ⟨336678, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ } t_bn_p34_48 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_49 : SlimCountTree1011 := .split 1 t_bn_p34_47 t_bn_p34_48

private theorem ok_bn_p34_49 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 4
      specTight_bn_p34.rootBoxShift t_bn_p34_49 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨168339, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ }) (rBox := { pL := ⟨34, 100⟩, pU := ⟨35, 100⟩, lamL := ⟨168339, 500000⟩, lamU := ⟨336678, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨131909, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p34_47 ok_bn_p34_48

private def t_bn_p34_50 : SlimCountTree1011 :=
  (.split 1 (.split 1 (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 166238873437618533⟩), (true, ⟨false, 166238873697838276⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 166238873437618533⟩), (true, ⟨false, 166238873697838276⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 175916648779833424⟩), (true, ⟨false, 174363668552431561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 175916648779833424⟩), (true, ⟨false, 174363668552431561⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 177004409487377172⟩), (true, ⟨false, 177004409061604735⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p34_50 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 5
      specTight_bn_p34.rootBoxShift t_bn_p34_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_51 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_51 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 6
      specTight_bn_p34.rootBoxShift t_bn_p34_51 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_52 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_52 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 7
      specTight_bn_p34.rootBoxShift t_bn_p34_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_53 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_53 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 8
      specTight_bn_p34.rootBoxShift t_bn_p34_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_54 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_54 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 9
      specTight_bn_p34.rootBoxShift t_bn_p34_54 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_55 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_55 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 10
      specTight_bn_p34.rootBoxShift t_bn_p34_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p34_56 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p34_56 :
    checkSlimSubtree1011Fast sqN_bn_p34 rc0_bn_p34 specTight_bn_p34 11
      specTight_bn_p34.rootBoxShift t_bn_p34_56 = true := by
  prawitz_kernel_rfl

private def roots_bn_p34 : List SlimCountTree1011 :=
  [t_bn_p34_1, t_bn_p34_2, t_bn_p34_3, t_bn_p34_30, t_bn_p34_49, t_bn_p34_50, t_bn_p34_51, t_bn_p34_52, t_bn_p34_53, t_bn_p34_54, t_bn_p34_55, t_bn_p34_56]

private theorem roots_bn_p34_ok :
    checkSlimCountForest1011Fast specTight_bn_p34 roots_bn_p34 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p34_eq rc0_bn_p34_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p34_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p34_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p34_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p34_30
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p34_49
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p34_50
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p34_51
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p34_52
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p34_53
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p34_54
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p34_55
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p34_56
    (by decide)))))))))))))

theorem bn_p34_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p34 P H) :
    Real.sqrt (spec_bn_p34.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p34.n H - gaussianCDF (H / Real.sqrt (spec_bn_p34.n : ℝ))) ≤
      spec_bn_p34.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p34) (checkScalarTightSpec_sound tight_bn_p34_ok hyp) roots_bn_p34_ok

theorem bn_p34_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p34 P H) :
    Real.sqrt (spec_bn_p34.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p34.n H - gaussianCDF (H / Real.sqrt (spec_bn_p34.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p34) (checkScalarTightSpec_sound tight_bn_p34_ok hyp) (by prawitz_kernel_rfl) roots_bn_p34_ok

end BerryEsseen.Data.Compact10To11.N11

end
