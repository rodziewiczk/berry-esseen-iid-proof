module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N13

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p44 : FiniteCountSpec :=
  { n := 13, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    lamMax := ⟨68847, 250000⟩, d0 := ⟨101389, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨212871, 500000⟩, outer1 := ⟨11713, 25000⟩,
    hMinus := ⟨1511817, 1000000⟩, hPlus := ⟨1511817, 1000000⟩,
    dCap := ⟨454171, 500000⟩,
    bCharge := ⟨129, 12500⟩, gCharge := ⟨4428619, 500000⟩, hCharge := ⟨163047, 50000⟩,
    gapA := ⟨83299, 125000⟩, gapB := ⟨176093, 200000⟩,
    quads := [
    { a := ⟨false, 618563, 1000000⟩, fPlus := ⟨false, 10009, 31250⟩, fMinus := ⟨false, 459261, 1000000⟩, qBudget := ⟨424543, 1000000⟩ },
    { a := ⟨false, 27387, 40000⟩, fPlus := ⟨false, 10009, 31250⟩, fMinus := ⟨false, 459261, 1000000⟩, qBudget := ⟨32973, 62500⟩ },
    { a := ⟨false, 618761, 1000000⟩, fPlus := ⟨false, 5004, 15625⟩, fMinus := ⟨false, 229697, 500000⟩, qBudget := ⟨424787, 1000000⟩ },
    { a := ⟨false, 684911, 1000000⟩, fPlus := ⟨false, 5004, 15625⟩, fMinus := ⟨false, 229697, 500000⟩, qBudget := ⟨65979, 125000⟩ },
    { a := ⟨false, 506661, 1000000⟩, fPlus := ⟨false, 63807, 200000⟩, fMinus := ⟨false, 1161, 2500⟩, qBudget := ⟨6781, 15625⟩ },
    { a := ⟨false, 564273, 1000000⟩, fPlus := ⟨false, 63807, 200000⟩, fMinus := ⟨false, 1161, 2500⟩, qBudget := ⟨268899, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 24879, 500000⟩, ⟨false, 80097, 500000⟩)),
    useAlloc := false }

private def sqN_b0_p44 : Option DInterval := some ⟨⟨false, 4156917601445078721⟩, ⟨false, 4156917601445078722⟩⟩

private theorem sqN_b0_p44_eq :
    sqN_b0_p44 = sqrtCheckedF (DInterval.ofNat spec_b0_p44.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p44 : ProbSlabCache :=
  { n := 13, pL := ⟨44, 100⟩, pU := ⟨45, 100⟩,
    massTbl := [(⟨false, 485863979835082⟩, ⟨false, 614107060989765⟩), (⟨false, 5167825967336786⟩, ⟨false, 6272664980109736⟩), (⟨false, 25369327476016914⟩, ⟨false, 29571134906231646⟩), (⟨false, 76107982428050716⟩, ⟨false, 85193031515571980⟩), (⟨false, 155675418602831270⟩, ⟨false, 167343454762730675⟩), (⟨false, 229267434669624351⟩, ⟨false, 236671457450147577⟩), (⟨false, 247941526852534944⟩, ⟨false, 250109928730500696⟩), (⟨false, 194811199669847904⟩, ⟨false, 204635396234046492⟩), (⟨false, 114799456948303413⟩, ⟨false, 125571720416347062⟩), (⟨false, 50110874064735770⟩, ⟨false, 57078054734703145⟩), (⟨false, 15749131848916752⟩, ⟨false, 18680090640448380⟩), (⟨false, 3374813967624996⟩, ⟨false, 4168284688364472⟩), (⟨false, 441939924331841⟩, ⟨false, 568402457504258⟩), (⟨false, 26710654767309⟩, ⟨false, 35773581241526⟩)],
    cumHiTbl := [⟨false, 614107060989765⟩, ⟨false, 6886772041099501⟩, ⟨false, 36457906947331147⟩, ⟨false, 121650938462903127⟩, ⟨false, 288994393225633802⟩, ⟨false, 525665850675781379⟩, ⟨false, 773607377528318039⟩, ⟨false, 968418577198167659⟩, ⟨false, 1083218034146472359⟩, ⟨false, 1133328908211208844⟩, ⟨false, 1149078040060125882⟩, ⟨false, 1152452854027751034⟩, ⟨false, 1152894793952082901⟩, ⟨false, 1152921504606850211⟩],
    cdfMidTbl := [⟨⟨false, 546523096664190⟩, ⟨false, 546523096664191⟩⟩, ⟨⟨false, 6243164743875601⟩, ⟨false, 6243164743875628⟩⟩, ⟨⟨false, 33648629965595407⟩, ⟨false, 33648629965595512⟩⟩, ⟨⟨false, 114219051743564387⟩, ⟨false, 114219051743564778⟩⟩, ⟨⟨false, 275722825127330772⟩, ⟨false, 275722825127331878⟩⟩, ⟨⟨false, 508812054821739288⟩, ⟨false, 508812054821741681⟩⟩, ⟨⟨false, 758000540621167320⟩, ⟨false, 758000540621171429⟩⟩, ⟨⟨false, 957800317523411124⟩, ⟨false, 957800317523416949⟩⟩, ⟨⟨false, 1077950183363273268⟩, ⟨false, 1077950183363280380⟩⟩, ⟨⟨false, 1131470393872521608⟩, ⟨false, 1131470393872529435⟩⟩, ⟨⟨false, 1148635434360172378⟩, ⟨false, 1148635434360180491⟩⟩, ⟨⟨false, 1152388969012263082⟩, ⟨false, 1152388969012271273⟩⟩, ⟨⟨false, 1152890567486791714⟩, ⟨false, 1152890567486799918⟩⟩, ⟨⟨false, 1152921504606842336⟩, ⟨false, 1152921504606850542⟩⟩] }

private theorem rc0_b0_p44_eq :
    rc0_b0_p44 = buildProbSlabCache spec_b0_p44.n
      spec_b0_p44.rootBoxShift.pL spec_b0_p44.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p44_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_1 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 0
      spec_b0_p44.rootBoxShift t_b0_p44_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_2 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 1
      spec_b0_p44.rootBoxShift t_b0_p44_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_3 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 2
      spec_b0_p44.rootBoxShift t_b0_p44_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_4 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 3
      spec_b0_p44.rootBoxShift t_b0_p44_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_5 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 4
      spec_b0_p44.rootBoxShift t_b0_p44_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_6 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_7 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_7 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_8 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9679584], [0, 0, 0, 9101015], [0, 0, 0, 8522445], [0, 0, 0, 7943876], [0, 0, 0, 8527003]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12061695], [0, 0, 0, 10901287], [0, 0, 0, 9740879], [0, 0, 0, 8580471], [0, 0, 0, 8600562]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p44_8 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨68847, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_8 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_9 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 8733731], [0, 0, 0, 7914405], [0, 0, 0, 7095080], [0, 0, 0, 6275754], [0, 0, 0, 6240312]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17954971], [0, 0, 0, 16256017], [0, 0, 0, 14557064], [0, 0, 0, 12858111], [0, 0, 0, 13168393]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p44_9 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 2000000⟩, lamU := ⟨137694, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_9 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_10 : SlimCountTreeJ := .split 1 t_b0_p44_8 t_b0_p44_9

private theorem ok_b0_p44_10 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_10 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨68847, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 2000000⟩, lamU := ⟨137694, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_8 ok_b0_p44_9

private def t_b0_p44_11 : SlimCountTreeJ := .split 3 t_b0_p44_7 t_b0_p44_10

private theorem ok_b0_p44_11 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_11 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_7 ok_b0_p44_10

private def t_b0_p44_12 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12792618], [0, 0, 0, 11632211], [0, 0, 0, 10471803], [0, 0, 0, 9311395], [0, 0, 0, 9224988]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_b0_p44_12 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_12 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_13 : SlimCountTreeJ := .split 1 t_b0_p44_11 t_b0_p44_12

private theorem ok_b0_p44_13 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_13 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_11 ok_b0_p44_12

private def t_b0_p44_14 : SlimCountTreeJ := .split 3 t_b0_p44_6 t_b0_p44_13

private theorem ok_b0_p44_14 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_14 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_6 ok_b0_p44_13

private def t_b0_p44_15 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_15 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_15 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_16 : SlimCountTreeJ := .split 1 t_b0_p44_14 t_b0_p44_15

private theorem ok_b0_p44_16 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_14 ok_b0_p44_15

private def t_b0_p44_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6049457], [0, 0, 0, 7089964], [0, 0, 0, 8130471], [0, 0, 0, 9170977], [0, 0, 0, 10211484]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3206951], [0, 0, 0, 4321811], [0, 0, 0, 5436671], [0, 0, 0, 6551532], [0, 0, 0, 7666392]⟩) (.active ⟨[0, 0, 0, 16677], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_17 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4230060], [0, 0, 0, 4656252], [0, 0, 0, 5082443], [0, 0, 0, 5508635], [0, 0, 0, 5934826]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6402278], [0, 0, 0, 7434986], [0, 0, 0, 8467694], [0, 0, 0, 9500402], [0, 0, 0, 10533110]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5584341], [0, 0, 0, 6141771], [0, 0, 0, 6699202], [0, 0, 0, 7256632], [0, 0, 0, 7814062]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4576270], [0, 0, 0, 5229781], [0, 0, 0, 5883292], [0, 0, 0, 6536802], [0, 0, 0, 7190313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p44_18 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_18 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9266904], [0, 0, 0, 10740570], [0, 0, 0, 12214236], [0, 0, 0, 13687902], [0, 0, 0, 15161568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_b0_p44_19 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_20 : SlimCountTreeJ := .split 2 t_b0_p44_18 t_b0_p44_19

private theorem ok_b0_p44_20 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_18 ok_b0_p44_19

private def t_b0_p44_21 : SlimCountTreeJ := .split 1 t_b0_p44_17 t_b0_p44_20

private theorem ok_b0_p44_21 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_17 ok_b0_p44_20

private def t_b0_p44_22 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p44_22 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_23 : SlimCountTreeJ := .split 3 t_b0_p44_21 t_b0_p44_22

private theorem ok_b0_p44_23 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_21 ok_b0_p44_22

private def t_b0_p44_24 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6059178], [0, 0, 0, 6911561], [0, 0, 0, 7763944], [0, 0, 0, 8616327], [0, 0, 0, 9468710]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)) .leafJointInward) (.split 1 (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_24 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_25 : SlimCountTreeJ := .split 1 t_b0_p44_23 t_b0_p44_24

private theorem ok_b0_p44_25 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_23 ok_b0_p44_24

private def t_b0_p44_26 : SlimCountTreeJ := .split 3 t_b0_p44_16 t_b0_p44_25

private theorem ok_b0_p44_26 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 5
      spec_b0_p44.rootBoxShift t_b0_p44_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_16 ok_b0_p44_25

private def t_b0_p44_27 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_27 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_27 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_28 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 61217815880336907⟩), (false, ⟨false, 55850473698818142⟩), (false, ⟨false, 54508638153438450⟩), (false, ⟨false, 53837720380748604⟩), (false, ⟨false, 53502261494403681⟩), (false, ⟨false, 53481295314007123⟩), (false, ⟨false, 53470812223808844⟩), (true, ⟨false, 21469368726075059⟩), (true, ⟨false, 20127533180695367⟩), (true, ⟨false, 19792074294350444⟩), (true, ⟨false, 19781591204152165⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 32510747], [0, 0, 0, 30419069], [0, 0, 0, 28327392], [0, 0, 0, 26235714], [0, 0, 0, 24144036]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 62184349971160305⟩), (false, ⟨false, 56747513722689368⟩), (false, ⟨false, 54029095598453900⟩), (false, ⟨false, 53689293332924466⟩), (false, ⟨false, 53519392200159749⟩), (false, ⟨false, 53476916916968570⟩), (true, ⟨false, 21747344993883745⟩), (true, ⟨false, 20388135931766010⟩), (true, ⟨false, 19708531400707143⟩), (true, ⟨false, 19538630267942426⟩), (true, ⟨false, 19453679701560067⟩), (true, ⟨false, 19432442059964477⟩), (true, ⟨false, 19421823239166682⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 32414708], [0, 0, 0, 30335999], [0, 0, 0, 28257290], [0, 0, 0, 26178581], [0, 0, 0, 24099872]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p44_28 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_28 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_29 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p44_29 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_30 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))))))

private theorem ok_b0_p44_30 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_31 : SlimCountTreeJ := .split 3 t_b0_p44_29 t_b0_p44_30

private theorem ok_b0_p44_31 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_29 ok_b0_p44_30

private def t_b0_p44_32 : SlimCountTreeJ := .split 2 t_b0_p44_28 t_b0_p44_31

private theorem ok_b0_p44_32 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_28 ok_b0_p44_31

private def t_b0_p44_33 : SlimCountTreeJ := .split 1 t_b0_p44_27 t_b0_p44_32

private theorem ok_b0_p44_33 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_33 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_27 ok_b0_p44_32

private def t_b0_p44_34 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82506102347370188⟩), (false, ⟨false, 79799185729463255⟩), (false, ⟨false, 79122456574986522⟩), (false, ⟨false, 79037865430676930⟩), (false, ⟨false, 78995569858522134⟩), (true, ⟨false, 75793665301394100⟩), (true, ⟨false, 70379832065580235⟩), (true, ⟨false, 69703102911103502⟩), (true, ⟨false, 69533920622484318⟩), (true, ⟨false, 69449329478174726⟩), (true, ⟨false, 69428181692097328⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 26976076], [0, 0, 0, 25504042], [0, 0, 0, 24032008], [0, 0, 0, 22559973], [0, 0, 0, 21087939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))))))

private theorem ok_b0_p44_34 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_34 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_35 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29698634], [0, 0, 0, 27529983], [0, 0, 0, 25361331], [0, 0, 0, 23192680], [0, 0, 0, 21024028]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14146641], [0, 0, 0, 12665423], [0, 0, 0, 11184205], [0, 0, 0, 9702987], [0, 0, 0, 8221769]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20301298], [0, 0, 0, 18829264], [0, 0, 0, 17357230], [0, 0, 0, 15885195], [0, 0, 0, 14413161]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [8], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11248652], [0, 0, 0, 10513208], [0, 0, 0, 9777764], [0, 0, 0, 9042319], [0, 0, 0, 8306875]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_35 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨68847, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_35 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_36 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20712039], [0, 0, 0, 17767970], [0, 0, 0, 14823901], [0, 0, 0, 11879833], [0, 0, 0, 8935764]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p44_36 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 2000000⟩, lamU := ⟨137694, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_37 : SlimCountTreeJ := .split 1 t_b0_p44_35 t_b0_p44_36

private theorem ok_b0_p44_37 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨68847, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 2000000⟩, lamU := ⟨137694, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_35 ok_b0_p44_36

private def t_b0_p44_38 : SlimCountTreeJ := .split 3 t_b0_p44_34 t_b0_p44_37

private theorem ok_b0_p44_38 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_38 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_34 ok_b0_p44_37

private def t_b0_p44_39 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 23763859], [0, 0, 0, 21672182], [0, 0, 0, 19580504], [0, 0, 0, 17488827], [0, 0, 0, 15397149]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 23674986], [0, 0, 0, 22635632], [0, 0, 0, 21596277], [0, 0, 0, 20556923], [0, 0, 0, 19517568]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩))))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10906162], [0, 0, 0, 9396083], [0, 0, 0, 7886005], [0, 0, 0, 6375926], [0, 0, 0, 4865847]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 15410470], [0, 0, 0, 13330543], [0, 0, 0, 11250616], [0, 0, 0, 9170690], [0, 0, 0, 7090763]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))

private theorem ok_b0_p44_39 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_40 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19106199], [0, 0, 0, 18060360], [0, 0, 0, 17014521], [0, 0, 0, 15968683], [0, 0, 0, 14922844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26848535], [0, 0, 0, 25376501], [0, 0, 0, 23904466], [0, 0, 0, 22432432], [0, 0, 0, 20960398]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19105990], [0, 0, 0, 18066635], [0, 0, 0, 17027281], [0, 0, 0, 15987926], [0, 0, 0, 14948572]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_40 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨137694, 2000000⟩, lamU := ⟨206541, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_41 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 33770732427442243⟩), (false, ⟨false, 29754152733492108⟩), (false, ⟨false, 27745862886517041⟩), (false, ⟨false, 27494826655645157⟩), (false, ⟨false, 27479136891215664⟩), (true, ⟨false, 46469433512055005⟩), (true, ⟨false, 42452853818104870⟩), (true, ⟨false, 40444563971129803⟩), (true, ⟨false, 39942491509386036⟩), (true, ⟨false, 39926801744956543⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 17316894], [0, 0, 0, 16557589], [0, 0, 0, 15798284], [0, 0, 0, 15038979], [0, 0, 0, 14279674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 19440136], [0, 0, 0, 18394297], [0, 0, 0, 17348459], [0, 0, 0, 16302620], [0, 0, 0, 15256781]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17029657], [0, 0, 0, 16270352], [0, 0, 0, 15511047], [0, 0, 0, 14751742], [0, 0, 0, 13992437]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14012114], [0, 0, 0, 13252809], [0, 0, 0, 12493504], [0, 0, 0, 11734199], [0, 0, 0, 10974894]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 17179345], [0, 0, 0, 16424747], [0, 0, 0, 15670150], [0, 0, 0, 14915553], [0, 0, 0, 14160955]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14114320], [0, 0, 0, 13359723], [0, 0, 0, 12605126], [0, 0, 0, 11850528], [0, 0, 0, 11095931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16950732], [0, 0, 0, 16196135], [0, 0, 0, 15441538], [0, 0, 0, 14686940], [0, 0, 0, 13932343]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 12682752], [0, 0, 0, 12121735], [0, 0, 0, 11560717], [0, 0, 0, 10999699], [0, 0, 0, 10438682]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 14011123], [0, 0, 0, 13256526], [0, 0, 0, 12501929], [0, 0, 0, 11747331], [0, 0, 0, 10992734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_41 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨206541, 2000000⟩, lamU := ⟨275388, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_41 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_42 : SlimCountTreeJ := .split 1 t_b0_p44_40 t_b0_p44_41

private theorem ok_b0_p44_42 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨137694, 2000000⟩, lamU := ⟨206541, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨206541, 2000000⟩, lamU := ⟨275388, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_40 ok_b0_p44_41

private def t_b0_p44_43 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10769897], [0, 0, 0, 9259818], [0, 0, 0, 7749739], [0, 0, 0, 6239660], [0, 0, 0, 4729582]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10974894], [0, 0, 0, 9456284], [0, 0, 0, 7937673], [0, 0, 0, 6419063], [0, 0, 0, 4900453]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p44_43 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_44 : SlimCountTreeJ := .split 3 t_b0_p44_42 t_b0_p44_43

private theorem ok_b0_p44_44 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_42 ok_b0_p44_43

private def t_b0_p44_45 : SlimCountTreeJ := .split 2 t_b0_p44_39 t_b0_p44_44

private theorem ok_b0_p44_45 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_39 ok_b0_p44_44

private def t_b0_p44_46 : SlimCountTreeJ := .split 1 t_b0_p44_38 t_b0_p44_45

private theorem ok_b0_p44_46 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨68847, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 1000000⟩, lamU := ⟨137694, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_38 ok_b0_p44_45

private def t_b0_p44_47 : SlimCountTreeJ := .split 3 t_b0_p44_33 t_b0_p44_46

private theorem ok_b0_p44_47 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_47 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_33 ok_b0_p44_46

private def t_b0_p44_48 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_48 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_49 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 11437364], [0, 0, 0, 9927285], [0, 0, 0, 8417206], [0, 0, 0, 6907127], [0, 0, 0, 5397049]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)) .leafJointInward)

private theorem ok_b0_p44_49 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_50 : SlimCountTreeJ := .split 3 t_b0_p44_48 t_b0_p44_49

private theorem ok_b0_p44_50 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_48 ok_b0_p44_49

private def t_b0_p44_51 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p44_51 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_51 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_52 : SlimCountTreeJ := .split 2 t_b0_p44_50 t_b0_p44_51

private theorem ok_b0_p44_52 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_50 ok_b0_p44_51

private def t_b0_p44_53 : SlimCountTreeJ := .split 1 t_b0_p44_47 t_b0_p44_52

private theorem ok_b0_p44_53 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_53 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_47 ok_b0_p44_52

private def t_b0_p44_54 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p44_54 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_55 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.split 1 (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p44_55 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_56 : SlimCountTreeJ := .split 1 t_b0_p44_54 t_b0_p44_55

private theorem ok_b0_p44_56 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ } t_b0_p44_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 500000⟩, lamU := ⟨68847, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨68847, 500000⟩, lamU := ⟨137694, 500000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_54 ok_b0_p44_55

private def t_b0_p44_57 : SlimCountTreeJ := .split 3 t_b0_p44_53 t_b0_p44_56

private theorem ok_b0_p44_57 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 6
      spec_b0_p44.rootBoxShift t_b0_p44_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ }) (rBox := { pL := ⟨44, 100⟩, pU := ⟨45, 100⟩, lamL := ⟨0, 250000⟩, lamU := ⟨68847, 250000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨101389, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p44_53 ok_b0_p44_56

private def t_b0_p44_58 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.ownSingle 8)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p44_58 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 7
      spec_b0_p44.rootBoxShift t_b0_p44_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_59 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_59 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 8
      spec_b0_p44.rootBoxShift t_b0_p44_59 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_60 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 9
      spec_b0_p44.rootBoxShift t_b0_p44_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_61 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_61 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 10
      spec_b0_p44.rootBoxShift t_b0_p44_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_62 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 11
      spec_b0_p44.rootBoxShift t_b0_p44_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_63 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 12
      spec_b0_p44.rootBoxShift t_b0_p44_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p44_64 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p44_64 :
    checkJointSubtreeFast sqN_b0_p44 rc0_b0_p44 spec_b0_p44 13
      spec_b0_p44.rootBoxShift t_b0_p44_64 = true := by
  prawitz_kernel_rfl

private def roots_b0_p44 : List SlimCountTreeJ :=
  [t_b0_p44_1, t_b0_p44_2, t_b0_p44_3, t_b0_p44_4, t_b0_p44_5, t_b0_p44_26, t_b0_p44_57, t_b0_p44_58, t_b0_p44_59, t_b0_p44_60, t_b0_p44_61, t_b0_p44_62, t_b0_p44_63, t_b0_p44_64]

private theorem roots_b0_p44_ok :
    checkJointCountForestFast spec_b0_p44 roots_b0_p44 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p44_eq rc0_b0_p44_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p44_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p44_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p44_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p44_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p44_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p44_26
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p44_57
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p44_58
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p44_59
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p44_60
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p44_61
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p44_62
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p44_63
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p44_64
    (by decide)))))))))))))))

theorem b0_p44_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p44 P H) :
    Real.sqrt (spec_b0_p44.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p44.n H - gaussianCDF (H / Real.sqrt (spec_b0_p44.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p44_ok

end BerryEsseen.Data.Finite12To14.N13

end
