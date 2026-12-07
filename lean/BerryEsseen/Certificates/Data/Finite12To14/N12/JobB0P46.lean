module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N12

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p46 : FiniteCountSpec :=
  { n := 12, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    lamMax := ⟨227303, 1000000⟩, d0 := ⟨85829, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨405907, 1000000⟩, outer1 := ⟨244357, 500000⟩,
    hMinus := ⟨758307, 500000⟩, hPlus := ⟨758307, 500000⟩,
    dCap := ⟨104261, 125000⟩,
    bCharge := ⟨39317, 1000000⟩, gCharge := ⟨185199, 20000⟩, hCharge := ⟨874131, 250000⟩,
    gapA := ⟨735629, 1000000⟩, gapB := ⟨435893, 500000⟩,
    quads := [
    { a := ⟨false, 264019, 500000⟩, fPlus := ⟨false, 19873, 62500⟩, fMinus := ⟨false, 385629, 1000000⟩, qBudget := ⟨216169, 500000⟩ },
    { a := ⟨false, 298581, 500000⟩, fPlus := ⟨false, 19873, 62500⟩, fMinus := ⟨false, 385629, 1000000⟩, qBudget := ⟨136847, 250000⟩ },
    { a := ⟨false, 105637, 200000⟩, fPlus := ⟨false, 7949, 25000⟩, fMinus := ⟨false, 15429, 40000⟩, qBudget := ⟨21629, 50000⟩ },
    { a := ⟨false, 11947, 20000⟩, fPlus := ⟨false, 7949, 25000⟩, fMinus := ⟨false, 15429, 40000⟩, qBudget := ⟨136913, 250000⟩ },
    { a := ⟨false, 106109, 250000⟩, fPlus := ⟨false, 79411, 250000⟩, fMinus := ⟨false, 194673, 500000⟩, qBudget := ⟨441689, 1000000⟩ },
    { a := ⟨false, 242423, 500000⟩, fPlus := ⟨false, 79411, 250000⟩, fMinus := ⟨false, 194673, 500000⟩, qBudget := ⟨278809, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 3547, 200000⟩, ⟨false, 116683, 1000000⟩)),
    useAlloc := false }

private def sqN_b0_p46 : Option DInterval := some ⟨⟨false, 3993837246235628775⟩, ⟨false, 3993837246235628776⟩⟩

private theorem sqN_b0_p46_eq :
    sqN_b0_p46 = sqrtCheckedF (DInterval.ofNat spec_b0_p46.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p46 : ProbSlabCache :=
  { n := 12, pL := ⟨46, 100⟩, pU := ⟨47, 100⟩,
    massTbl := [(⟨false, 566382955047175⟩, ⟨false, 708801874985092⟩), (⟨false, 6027169559369928⟩, ⟨false, 7245530277625392⟩), (⟨false, 29396666624474094⟩, ⟨false, 33946651115541186⟩), (⟨false, 86895807003162520⟩, ⟨false, 96391725389808420⟩), (⟨false, 173381728124234520⟩, ⟨false, 184750806997132695⟩), (⟨false, 246005772734763360⟩, ⟨false, 251808507314610840⟩), (⟨false, 250254133812667908⟩, ⟨false, 254515406382821892⟩), (⟨false, 182725240561630272⟩, ⟨false, 193459149865110096⟩), (⟨false, 97284271595312340⟩, ⟨false, 107223821269577595⟩), (⟨false, 36831905295344500⟩, ⟨false, 42260122429099740⟩), (⟨false, 9412598019921360⟩, ⟨false, 11242787287741614⟩), (⟨false, 1457843464364928⟩, ⟨false, 1812730711917180⟩), (⟨false, 103488887902448⟩, ⟨false, 133959659528471⟩)],
    cumHiTbl := [⟨false, 708801874985092⟩, ⟨false, 7954332152610484⟩, ⟨false, 41900983268151670⟩, ⟨false, 138292708657960090⟩, ⟨false, 323043515655092785⟩, ⟨false, 574852022969703625⟩, ⟨false, 825106156782372457⟩, ⟨false, 1007831397344003521⟩, ⟨false, 1105115668939316356⟩, ⟨false, 1141947574234661296⟩, ⟨false, 1151360172254582788⟩, ⟨false, 1152818015718947740⟩, ⟨false, 1152921504606850190⟩],
    cdfMidTbl := [⟨⟨false, 633935575050683⟩, ⟨false, 633935575050684⟩⟩, ⟨⟨false, 7245824376513875⟩, ⟨false, 7245824376513900⟩⟩, ⟨⟨false, 38853124581639311⟩, ⟨false, 38853124581639402⟩⟩, ⟨⟨false, 130425676577797071⟩, ⟨false, 130425676577797382⟩⟩, ⟨⟨false, 309505643916077541⟩, ⟨false, 309505643916078347⟩⟩, ⟨⟨false, 558543953635107141⟩, ⟨false, 558543953635108739⟩⟩, ⟨⟨false, 811073454611879853⟩, ⟨false, 811073454611882375⟩⟩, ⟨⟨false, 999206247061865709⟩, ⟨false, 999206247061869023⟩⟩, ⟨⟨false, 1101404551371729174⟩, ⟨false, 1101404551371732983⟩⟩, ⟨⟨false, 1140883024064635894⟩, ⟨false, 1140883024064640143⟩⟩, ⟨⟨false, 1151176943579889136⟩, ⟨false, 1151176943579893451⟩⟩, ⟨⟨false, 1152803680223760928⟩, ⟨false, 1152803680223765267⟩⟩, ⟨⟨false, 1152921504606845100⟩, ⟨false, 1152921504606849440⟩⟩] }

private theorem rc0_b0_p46_eq :
    rc0_b0_p46 = buildProbSlabCache spec_b0_p46.n
      spec_b0_p46.rootBoxShift.pL spec_b0_p46.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_1 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 0
      spec_b0_p46.rootBoxShift t_b0_p46_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_2 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 1
      spec_b0_p46.rootBoxShift t_b0_p46_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_3 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 2
      spec_b0_p46.rootBoxShift t_b0_p46_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_4 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 3
      spec_b0_p46.rootBoxShift t_b0_p46_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_5 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 4
      spec_b0_p46.rootBoxShift t_b0_p46_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))

private theorem ok_b0_p46_6 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_7 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.ownSingle 6)⟩, [], [4], 1, true⟩))))

private theorem ok_b0_p46_7 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_8 : ProbSlabCache :=
  { n := 12, pL := ⟨92, 200⟩, pU := ⟨93, 200⟩,
    massTbl := [(⟨false, 633935575050683⟩, ⟨false, 708801874985092⟩), (⟨false, 6611888801463192⟩, ⟨false, 7245530277625392⟩), (⟨false, 31607300205125436⟩, ⟨false, 33946651115541186⟩), (⟨false, 91572551996157760⟩, ⟨false, 96391725389808420⟩), (⟨false, 179079967338280470⟩, ⟨false, 184750806997132695⟩), (⟨false, 249038309719029600⟩, ⟨false, 251808507314610840⟩), (⟨false, 250254133812667908⟩, ⟨false, 252529500976773636⟩), (⟨false, 182725240561630272⟩, ⟨false, 188132792449986648⟩), (⟨false, 97284271595312340⟩, ⟨false, 102198304309863960⟩), (⟨false, 36831905295344500⟩, ⟨false, 39478472692907160⟩), (⟨false, 9412598019921360⟩, ⟨false, 10293919515253308⟩), (⟨false, 1457843464364928⟩, ⟨false, 1626736643871816⟩), (⟨false, 103488887902448⟩, ⟨false, 117824383084173⟩)],
    cumHiTbl := [⟨false, 708801874985092⟩, ⟨false, 7954332152610484⟩, ⟨false, 41900983268151670⟩, ⟨false, 138292708657960090⟩, ⟨false, 323043515655092785⟩, ⟨false, 574852022969703625⟩, ⟨false, 825106156782372457⟩, ⟨false, 1007831397344003521⟩, ⟨false, 1105115668939316356⟩, ⟨false, 1141947574234661296⟩, ⟨false, 1151360172254582788⟩, ⟨false, 1152818015718947740⟩, ⟨false, 1152921504606850190⟩],
    cdfMidTbl := [⟨⟨false, 670411357165926⟩, ⟨false, 670411357165927⟩⟩, ⟨⟨false, 7592798393948970⟩, ⟨false, 7592798393948995⟩⟩, ⟨⟨false, 40353397509887334⟩, ⟨false, 40353397509887425⟩⟩, ⟨⟨false, 134317906602113634⟩, ⟨false, 134317906602113945⟩⟩, ⟨⟨false, 316237566646946949⟩, ⟨false, 316237566646947755⟩⟩, ⟨⟨false, 566694400941229389⟩, ⟨false, 566694400941230987⟩⟩, ⟨⟨false, 818121998159132649⟩, ⟨false, 818121998159135171⟩⟩, ⟨⟨false, 1003560292452735681⟩, ⟨false, 1003560292452738995⟩⟩, ⟨⟨false, 1103287282116446706⟩, ⟨false, 1103287282116450515⟩⟩, ⟨⟨false, 1141425769119623046⟩, ⟨false, 1141425769119627075⟩⟩, ⟨⟨false, 1151270820415791816⟩, ⟨false, 1151270820415795911⟩⟩, ⟨⟨false, 1152811060999124760⟩, ⟨false, 1152811060999128879⟩⟩, ⟨⟨false, 1152921504606844371⟩, ⟨false, 1152921504606848491⟩⟩] }

private theorem pc_b0_p46_8_eq :
    pc_b0_p46_8 = buildProbSlabCache spec_b0_p46.n ⟨92, 200⟩ ⟨93, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_9 : ProbSlabCache :=
  { n := 12, pL := ⟨93, 200⟩, pU := ⟨94, 200⟩,
    massTbl := [(⟨false, 566382955047175⟩, ⟨false, 633935575050684⟩), (⟨false, 6027169559369928⟩, ⟨false, 6611888801463216⟩), (⟨false, 29396666624474094⟩, ⟨false, 31607300205125502⟩), (⟨false, 86895807003162520⟩, ⟨false, 91572551996157980⟩), (⟨false, 173381728124234520⟩, ⟨false, 179079967338280965⟩), (⟨false, 246005772734763360⟩, ⟨false, 249038309719030392⟩), (⟨false, 252529500976772712⟩, ⟨false, 254515406382821892⟩), (⟨false, 188132792449985856⟩, ⟨false, 193459149865110096⟩), (⟨false, 102198304309863465⟩, ⟨false, 107223821269577595⟩), (⟨false, 39478472692906720⟩, ⟨false, 42260122429099740⟩), (⟨false, 10293919515253242⟩, ⟨false, 11242787287741614⟩), (⟨false, 1626736643871792⟩, ⟨false, 1812730711917180⟩), (⟨false, 117824383084172⟩, ⟨false, 133959659528471⟩)],
    cumHiTbl := [⟨false, 633935575050684⟩, ⟨false, 7245824376513900⟩, ⟨false, 38853124581639402⟩, ⟨false, 130425676577797382⟩, ⟨false, 309505643916078347⟩, ⟨false, 558543953635108739⟩, ⟨false, 811073454611882375⟩, ⟨false, 999206247061869023⟩, ⟨false, 1101404551371732983⟩, ⟨false, 1140883024064640143⟩, ⟨false, 1151176943579893451⟩, ⟨false, 1152803680223765267⟩, ⟨false, 1152921504606849440⟩],
    cdfMidTbl := [⟨⟨false, 599287315003663⟩, ⟨false, 599287315003664⟩⟩, ⟨⟨false, 6912905788563379⟩, ⟨false, 6912905788563392⟩⟩, ⟨⟨false, 37399087009484365⟩, ⟨false, 37399087009484444⟩⟩, ⟨⟨false, 126615298094182645⟩, ⟨false, 126615298094182944⟩⟩, ⟨⟨false, 302848729145294200⟩, ⟨false, 302848729145294994⟩⟩, ⟨⟨false, 550402919617090408⟩, ⟨false, 550402919617091994⟩⟩, ⟨⟨false, 803961945695010124⟩, ⟨false, 803961945695012634⟩⟩, ⟨⟨false, 994768939162096516⟩, ⟨false, 994768939162099818⟩⟩, ⟨⟨false, 1099466438511700666⟩, ⟨false, 1099466438511704463⟩⟩, ⟨⟨false, 1140318670913111206⟩, ⟨false, 1140318670913115223⟩⟩, ⟨⟨false, 1151078343390665800⟩, ⟨false, 1151078343390669883⟩⟩, ⟨⟨false, 1152795849795533668⟩, ⟨false, 1152795849795537775⟩⟩, ⟨⟨false, 1152921504606844424⟩, ⟨false, 1152921504606848532⟩⟩] }

private theorem pc_b0_p46_9_eq :
    pc_b0_p46_9 = buildProbSlabCache spec_b0_p46.n ⟨93, 200⟩ ⟨94, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_10 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p46_10 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_8 spec_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p46_11 : ProbSlabCache :=
  { n := 12, pL := ⟨184, 400⟩, pU := ⟨185, 400⟩,
    massTbl := [(⟨false, 670411357165926⟩, ⟨false, 708801874985092⟩), (⟨false, 6922387036783044⟩, ⟨false, 7245530277625392⟩), (⟨false, 32760599115938364⟩, ⟨false, 33946651115541186⟩), (⟨false, 93964509092226300⟩, ⟨false, 96391725389808420⟩), (⟨false, 181919660044833315⟩, ⟨false, 184750806997132695⟩), (⟨false, 250456834294282440⟩, ⟨false, 251808507314610840⟩), (⟨false, 250254133812667908⟩, ⟨false, 251427597217904184⟩), (⟨false, 182725240561630272⟩, ⟨false, 185438294293603824⟩), (⟨false, 97284271595312340⟩, ⟨false, 99726989663711520⟩), (⟨false, 36831905295344500⟩, ⟨false, 38138487003176560⟩), (⟨false, 9412598019921360⟩, ⟨false, 9845051296168836⟩), (⟨false, 1457843464364928⟩, ⟨false, 1540240583332968⟩), (⟨false, 103488887902448⟩, ⟨false, 110443607719612⟩)],
    cumHiTbl := [⟨false, 708801874985092⟩, ⟨false, 7954332152610484⟩, ⟨false, 41900983268151670⟩, ⟨false, 138292708657960090⟩, ⟨false, 323043515655092785⟩, ⟨false, 574852022969703625⟩, ⟨false, 825106156782372457⟩, ⟨false, 1007831397344003521⟩, ⟨false, 1105115668939316356⟩, ⟨false, 1141947574234661296⟩, ⟨false, 1151360172254582788⟩, ⟨false, 1152818015718947740⟩, ⟨false, 1152921504606850190⟩],
    cdfMidTbl := [⟨⟨false, 689361679259915⟩, ⟨false, 689361679259916⟩⟩, ⟨⟨false, 7771713223953419⟩, ⟨false, 7771713223953444⟩⟩, ⟨⟨false, 41121208490671445⟩, ⟨false, 41121208490671536⟩⟩, ⟨⟨false, 136294942082465225⟩, ⟨false, 136294942082465756⟩⟩, ⟨⟨false, 319631351165033285⟩, ⟨false, 319631351165034311⟩⟩, ⟨⟨false, 570772455393219149⟩, ⟨false, 570772455393220967⟩⟩, ⟨⟨false, 821622212632741205⟩, ⟨false, 821622212632743947⟩⟩, ⟨⟨false, 1005706190931813749⟩, ⟨false, 1005706190931817283⟩⟩, ⟨⟨false, 1104208203681752294⟩, ⟨false, 1104208203681756323⟩⟩, ⟨⟨false, 1141689247976392614⟩, ⟨false, 1141689247976396863⟩⟩, ⟨⟨false, 1151316049840468428⟩, ⟨false, 1151316049840472743⟩⟩, ⟨⟨false, 1152814590185477484⟩, ⟨false, 1152814590185481811⟩⟩, ⟨⟨false, 1152921504606844139⟩, ⟨false, 1152921504606848467⟩⟩] }

private theorem pc_b0_p46_11_eq :
    pc_b0_p46_11 = buildProbSlabCache spec_b0_p46.n ⟨184, 400⟩ ⟨185, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p46_12 : ProbSlabCache :=
  { n := 12, pL := ⟨185, 400⟩, pU := ⟨186, 400⟩,
    massTbl := [(⟨false, 633935575050683⟩, ⟨false, 670411357165927⟩), (⟨false, 6611888801463192⟩, ⟨false, 6922387036783068⟩), (⟨false, 31607300205125436⟩, ⟨false, 32760599115938430⟩), (⟨false, 91572551996157760⟩, ⟨false, 93964509092226520⟩), (⟨false, 179079967338280470⟩, ⟨false, 181919660044833810⟩), (⟨false, 249038309719029600⟩, ⟨false, 250456834294283232⟩), (⟨false, 251427597217903260⟩, ⟨false, 252529500976773636⟩), (⟨false, 185438294293603032⟩, ⟨false, 188132792449986648⟩), (⟨false, 99726989663711025⟩, ⟨false, 102198304309863960⟩), (⟨false, 38138487003176340⟩, ⟨false, 39478472692907160⟩), (⟨false, 9845051296168770⟩, ⟨false, 10293919515253308⟩), (⟨false, 1540240583332944⟩, ⟨false, 1626736643871816⟩), (⟨false, 110443607719611⟩, ⟨false, 117824383084173⟩)],
    cumHiTbl := [⟨false, 670411357165927⟩, ⟨false, 7592798393948995⟩, ⟨false, 40353397509887425⟩, ⟨false, 134317906602113945⟩, ⟨false, 316237566646947755⟩, ⟨false, 566694400941230987⟩, ⟨false, 818121998159135171⟩, ⟨false, 1003560292452738995⟩, ⟨false, 1103287282116450515⟩, ⟨false, 1141425769119627075⟩, ⟨false, 1151270820415795911⟩, ⟨false, 1152811060999128879⟩, ⟨false, 1152921504606848491⟩],
    cdfMidTbl := [⟨⟨false, 651939660754626⟩, ⟨false, 651939660754627⟩⟩, ⟨⟨false, 7417523273061366⟩, ⟨false, 7417523273061391⟩⟩, ⟨⟨false, 39597414557238288⟩, ⟨false, 39597414557238445⟩⟩, ⟨⟨false, 132361514529496728⟩, ⟨false, 132361514529497105⟩⟩, ⟨⟨false, 312862289475516828⟩, ⟨false, 312862289475517700⟩⟩, ⟨⟨false, 562618140309916980⟩, ⟨false, 562618140309918644⟩⟩, ⟨⟨false, 814605686781142776⟩, ⟨false, 814605686781146288⟩⟩, ⟨⟨false, 1001393658291282072⟩, ⟨false, 1001393658291287168⟩⟩, ⟨⟨false, 1102352774594111142⟩, ⟨false, 1102352774594116733⟩⟩, ⟨⟨false, 1141157055504082202⟩, ⟨false, 1141157055504088013⟩⟩, ⟨⟨false, 1151224459852053656⟩, ⟨false, 1151224459852059599⟩⟩, ⟨⟨false, 1152807425316388220⟩, ⟨false, 1152807425316394187⟩⟩, ⟨⟨false, 1152921504606844344⟩, ⟨false, 1152921504606850312⟩⟩] }

private theorem pc_b0_p46_12_eq :
    pc_b0_p46_12 = buildProbSlabCache spec_b0_p46.n ⟨185, 400⟩ ⟨186, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p46_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [10], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12162100], [0, 0, 0, 11012843], [0, 0, 0, 9863585], [0, 0, 0, 8714328], [0, 0, 0, 7565071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p46_13 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_11 spec_b0_p46 5
      { pL := ⟨184, 400⟩, pU := ⟨185, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14266703], [0, 0, 0, 13431140], [0, 0, 0, 12595578], [0, 0, 0, 11760016], [0, 0, 0, 10924453]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 14287690], [0, 0, 0, 13456771], [0, 0, 0, 12625852], [0, 0, 0, 11794932], [0, 0, 0, 10964013]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 17801721], [0, 0, 0, 16137643], [0, 0, 0, 14473565], [0, 0, 0, 12809487], [0, 0, 0, 11145409]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p46_14 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_12 spec_b0_p46 5
      { pL := ⟨185, 400⟩, pU := ⟨186, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_15 : SlimCountTreeJ := .split 0 t_b0_p46_13 t_b0_p46_14

private theorem ok_b0_p46_15 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_8 spec_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨184, 400⟩, pU := ⟨185, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨185, 400⟩, pU := ⟨186, 400⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_11_eq pc_b0_p46_12_eq ok_b0_p46_13 ok_b0_p46_14

private def t_b0_p46_16 : SlimCountTreeJ := .split 3 t_b0_p46_10 t_b0_p46_15

private theorem ok_b0_p46_16 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_8 spec_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_10 ok_b0_p46_15

private def t_b0_p46_17 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 25067507], [0, 0, 0, 23398932], [0, 0, 0, 21730356], [0, 0, 0, 20061781], [0, 0, 0, 18393205]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 12289899], [0, 0, 0, 11150239], [0, 0, 0, 10010579], [0, 0, 0, 8870920], [0, 0, 0, 7761434]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))

private theorem ok_b0_p46_17 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_8 spec_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨227303, 8000000⟩, lamU := ⟨454606, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_18 : SlimCountTreeJ := .split 1 t_b0_p46_16 t_b0_p46_17

private theorem ok_b0_p46_18 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_8 spec_b0_p46 5
      { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨227303, 8000000⟩, lamU := ⟨454606, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_16 ok_b0_p46_17

private def t_b0_p46_19 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1474181], [0, 0, 0, 3483116]⟩) (.active ⟨[0, 0, 0, 7801825], [0, 0, 0, 5792890], [0, 0, 0, 3783955], [0, 0, 0, 1775021], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p46_19 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_20 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 9840765], [0, 0, 0, 9286118], [0, 0, 0, 8731472], [0, 0, 0, 8176826], [0, 0, 0, 7622180]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p46_20 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_21 : SlimCountTreeJ := .split 3 t_b0_p46_19 t_b0_p46_20

private theorem ok_b0_p46_21 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_19 ok_b0_p46_20

private def t_b0_p46_22 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1584283], [0, 0, 0, 3517365], [0, 0, 0, 5450446]⟩) (.active ⟨[0, 0, 0, 5485726], [0, 0, 0, 3552644], [0, 0, 0, 1619563], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 16985440], [0, 0, 0, 15874669], [0, 0, 0, 14763897], [0, 0, 0, 13653126], [0, 0, 0, 12542354]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 4, true⟩))))

private theorem ok_b0_p46_22 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨227303, 8000000⟩, lamU := ⟨454606, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_22 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_23 : SlimCountTreeJ := .split 1 t_b0_p46_21 t_b0_p46_22

private theorem ok_b0_p46_23 :
    checkJointSubtreeFast sqN_b0_p46 pc_b0_p46_9 spec_b0_p46 5
      { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨227303, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨227303, 8000000⟩, lamU := ⟨454606, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_21 ok_b0_p46_22

private def t_b0_p46_24 : SlimCountTreeJ := .split 0 t_b0_p46_18 t_b0_p46_23

private theorem ok_b0_p46_24 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_24 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨92, 200⟩, pU := ⟨93, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨93, 200⟩, pU := ⟨94, 200⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p46_8_eq pc_b0_p46_9_eq ok_b0_p46_18 ok_b0_p46_23

private def t_b0_p46_25 : SlimCountTreeJ := .split 3 t_b0_p46_7 t_b0_p46_24

private theorem ok_b0_p46_25 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_25 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_7 ok_b0_p46_24

private def t_b0_p46_26 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 7)⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12138635], [0, 0, 0, 10565884], [0, 0, 0, 8993132], [0, 0, 0, 7420381], [0, 0, 0, 5847629]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 4)⟩, [], [4], 2, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 12090506], [0, 0, 0, 10481154], [0, 0, 0, 8871803], [0, 0, 0, 7262451], [0, 0, 0, 5785269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))))

private theorem ok_b0_p46_26 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_26 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_27 : SlimCountTreeJ := .split 1 t_b0_p46_25 t_b0_p46_26

private theorem ok_b0_p46_27 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_25 ok_b0_p46_26

private def t_b0_p46_28 : SlimCountTreeJ := .split 3 t_b0_p46_6 t_b0_p46_27

private theorem ok_b0_p46_28 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_6 ok_b0_p46_27

private def t_b0_p46_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_29 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_30 : SlimCountTreeJ := .split 1 t_b0_p46_28 t_b0_p46_29

private theorem ok_b0_p46_30 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_28 ok_b0_p46_29

private def t_b0_p46_31 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p46_31 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_32 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2411852], [0, 0, 0, 3104044], [0, 0, 0, 3898139], [0, 0, 0, 4692233], [0, 0, 0, 5486328]⟩) (.active ⟨[0, 0, 0, 710269], [0, 0, 0, 18077], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 1783861], [0, 0, 0, 2324476], [0, 0, 0, 2936115], [0, 0, 0, 3547754], [0, 0, 0, 4159393]⟩) (.active ⟨[0, 0, 0, 1375674], [0, 0, 0, 835060], [0, 0, 0, 223421], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_b0_p46_32 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_32 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_33 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18772487290318153⟩), (false, ⟨false, 18185888622328601⟩), (false, ⟨false, 18039238955331213⟩), (false, ⟨false, 17965914121832519⟩), (false, ⟨false, 17947582913457845⟩), (false, ⟨false, 17938417309270508⟩), (false, ⟨false, 17933834507176840⟩), (true, ⟨false, 27679368125325670⟩), (true, ⟨false, 27092769457336118⟩), (true, ⟨false, 26799470123341342⟩), (true, ⟨false, 26726145289842648⟩), (true, ⟨false, 26707814081467974⟩), (true, ⟨false, 26703231279374305⟩)], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 15975212643858605⟩), (false, ⟨false, 12777778038858899⟩), (false, ⟨false, 11179060736359046⟩), (false, ⟨false, 11154080778507485⟩), (false, ⟨false, 11141590799581705⟩), (true, ⟨false, 24284458891887261⟩), (true, ⟨false, 21087024286887555⟩), (true, ⟨false, 19488306984387702⟩), (true, ⟨false, 19388387152981461⟩), (true, ⟨false, 19363407195129900⟩), (true, ⟨false, 19360284700398455⟩)], [(false, ⟨false, 11044012839224048⟩), (false, ⟨false, 10995223859045219⟩), (false, ⟨false, 10983026614000512⟩), (false, ⟨false, 10976927991478158⟩), (false, ⟨false, 10973878680216981⟩), (false, ⟨false, 10972354024586393⟩), (false, ⟨false, 10971591696771099⟩), (false, ⟨false, 10971210532863452⟩), (true, ⟨false, 19314325481069998⟩), (true, ⟨false, 19291345871405770⟩), (true, ⟨false, 19279856066573656⟩), (true, ⟨false, 19276983615365627⟩), (true, ⟨false, 19275547389761613⟩), (true, ⟨false, 19274829276959606⟩), (true, ⟨false, 19274470220558602⟩), (false, ⟨false, 10960344383652481⟩), (false, ⟨false, 10954911309046995⟩), (false, ⟨false, 10952194771744252⟩), (false, ⟨false, 10950836503092881⟩), (false, ⟨false, 10950496935930038⟩), (true, ⟨false, 19271765375756510⟩), (true, ⟨false, 19270412953355464⟩), (true, ⟨false, 19269736742154941⟩), (true, ⟨false, 19269398636554680⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.ownSingle 3)⟩, [], [6], 3, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_b0_p46_33 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_34 : SlimCountTreeJ := .split 2 t_b0_p46_32 t_b0_p46_33

private theorem ok_b0_p46_34 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_32 ok_b0_p46_33

private def t_b0_p46_35 : SlimCountTreeJ := .split 1 t_b0_p46_31 t_b0_p46_34

private theorem ok_b0_p46_35 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_31 ok_b0_p46_34

private def t_b0_p46_36 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p46_36 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_36 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_37 : SlimCountTreeJ := .split 3 t_b0_p46_35 t_b0_p46_36

private theorem ok_b0_p46_37 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_37 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_35 ok_b0_p46_36

private def t_b0_p46_38 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) .leafJointInward))

private theorem ok_b0_p46_38 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_39 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 8131322656567875⟩), (false, ⟨false, 6776102213806562⟩), (false, ⟨false, 6098491992425906⟩), (false, ⟨false, 5929089437080742⟩), (false, ⟨false, 5886738798244451⟩), (false, ⟨false, 5881444968389914⟩), (true, ⟨false, 44168203689222177⟩), (true, ⟨false, 43490593467841520⟩), (true, ⟨false, 43151788357151192⟩), (true, ⟨false, 43141200697442119⟩), (true, ⟨false, 43138553782514850⟩)], [(true, ⟨false, 43027590145798278⟩), (true, ⟨false, 42972108327439992⟩), (true, ⟨false, 42958237872850420⟩), (true, ⟨false, 42954770259203027⟩), (true, ⟨false, 42953036452379330⟩), (true, ⟨false, 42951347937872561⟩)], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 5, true⟩))) .leafJointInward))

private theorem ok_b0_p46_39 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_39 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_40 : SlimCountTreeJ := .split 2 t_b0_p46_38 t_b0_p46_39

private theorem ok_b0_p46_40 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_40 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_38 ok_b0_p46_39

private def t_b0_p46_41 : SlimCountTreeJ := .split 1 t_b0_p46_37 t_b0_p46_40

private theorem ok_b0_p46_41 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_37 ok_b0_p46_40

private def t_b0_p46_42 : SlimCountTreeJ := .split 3 t_b0_p46_30 t_b0_p46_41

private theorem ok_b0_p46_42 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 5
      spec_b0_p46.rootBoxShift t_b0_p46_42 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_30 ok_b0_p46_41

private def t_b0_p46_43 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))))

private theorem ok_b0_p46_43 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_44 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))))

private theorem ok_b0_p46_44 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_45 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))))

private theorem ok_b0_p46_45 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_45 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_46 : SlimCountTreeJ := .split 3 t_b0_p46_44 t_b0_p46_45

private theorem ok_b0_p46_46 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_44 ok_b0_p46_45

private def t_b0_p46_47 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 927779], [0, 0, 0, 2145805], [0, 0, 0, 3363832]⟩) (.active ⟨[0, 0, 0, 4624511], [0, 0, 0, 3406485], [0, 0, 0, 2188458], [0, 0, 0, 970432], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))

private theorem ok_b0_p46_47 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_48 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16127609], [0, 0, 0, 14718648], [0, 0, 0, 13309688], [0, 0, 0, 11900728], [0, 0, 0, 10491767]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18150575], [0, 0, 0, 17181900], [0, 0, 0, 16213224], [0, 0, 0, 15244549], [0, 0, 0, 14275874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 16162013], [0, 0, 0, 14755448], [0, 0, 0, 13348883], [0, 0, 0, 11942318], [0, 0, 0, 10535753]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7761486], [0, 0, 0, 6713971], [0, 0, 0, 5666457], [0, 0, 0, 4618942], [0, 0, 0, 3571428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_b0_p46_48 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_48 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_49 : SlimCountTreeJ := .split 2 t_b0_p46_47 t_b0_p46_48

private theorem ok_b0_p46_49 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_47 ok_b0_p46_48

private def t_b0_p46_50 : SlimCountTreeJ := .split 1 t_b0_p46_46 t_b0_p46_49

private theorem ok_b0_p46_50 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨227303, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 4000000⟩, lamU := ⟨454606, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_46 ok_b0_p46_49

private def t_b0_p46_51 : SlimCountTreeJ := .split 3 t_b0_p46_43 t_b0_p46_50

private theorem ok_b0_p46_51 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_43 ok_b0_p46_50

private def t_b0_p46_52 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))) .leafJointInward))

private theorem ok_b0_p46_52 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_52 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_53 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 18888032082358634⟩), (false, ⟨false, 15729277606743157⟩), (false, ⟨false, 14149900368935419⟩), (false, ⟨false, 14051189291572435⟩), (false, ⟨false, 14026511522231689⟩), (false, ⟨false, 14014172637561316⟩), (false, ⟨false, 14008003195226129⟩), (false, ⟨false, 14004918474058536⟩), (true, ⟨false, 30086515589790173⟩), (true, ⟨false, 26927761114174696⟩), (true, ⟨false, 25348383876366958⟩), (true, ⟨false, 25150961721640990⟩), (true, ⟨false, 25101606182959498⟩)], [(false, ⟨false, 13825619056192179⟩), (false, ⟨false, 13735969347259000⟩), (false, ⟨false, 13691144492792411⟩), (false, ⟨false, 13668732065559116⟩), (false, ⟨false, 13657525851942469⟩), (false, ⟨false, 13651922745134145⟩), (false, ⟨false, 13649121191729983⟩), (false, ⟨false, 13647720415027902⟩), (false, ⟨false, 13647020026676862⟩), (false, ⟨false, 13646669832501342⟩), (true, ⟨false, 24935031239909463⟩), (true, ⟨false, 24851743768384445⟩), (true, ⟨false, 24810100032621936⟩), (true, ⟨false, 24804894565651622⟩), (true, ⟨false, 24802291832166465⟩), (true, ⟨false, 24800990465423887⟩), (true, ⟨false, 24800339782052598⟩), (true, ⟨false, 24800014440366953⟩), (false, ⟨false, 13613040248083415⟩), (false, ⟨false, 13596225455874451⟩), (false, ⟨false, 13587818059769969⟩), (false, ⟨false, 13583614361717728⟩), (false, ⟨false, 13581512512691608⟩), (false, ⟨false, 13580461588178548⟩), (false, ⟨false, 13579936125922018⟩), (false, ⟨false, 13579673394793753⟩), (true, ⟨false, 24783904943463707⟩), (true, ⟨false, 24779877569237895⟩), (true, ⟨false, 24778870725681442⟩), (true, ⟨false, 24778619014792328⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7531628207274297⟩), (false, ⟨false, 6276356839395247⟩), (false, ⟨false, 5648721155455722⟩), (false, ⟨false, 5334903313485960⟩), (false, ⟨false, 5177994392501079⟩), (false, ⟨false, 5158380777377968⟩), (false, ⟨false, 5153477373597190⟩), (false, ⟨false, 5151025671706801⟩), (true, ⟨false, 43568509239928599⟩), (true, ⟨false, 42313237872049549⟩), (true, ⟨false, 42274010641803328⟩)], [(true, ⟨false, 42176555491660374⟩), (true, ⟨false, 42127827916588897⟩), (true, ⟨false, 42103464129053158⟩), (true, ⟨false, 42091282235285289⟩), (true, ⟨false, 42088236761843321⟩), (true, ⟨false, 42086714025122337⟩), (true, ⟨false, 42085237015114410⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5212771008923934⟩), (false, ⟨false, 5049871914895061⟩), (false, ⟨false, 4968422367880624⟩), (false, ⟨false, 4927697594373406⟩), (false, ⟨false, 4907335207619797⟩), (false, ⟨false, 4897154014242992⟩), (false, ⟨false, 4892063417554590⟩), (false, ⟨false, 4889518119210389⟩), (true, ⟨false, 43472666471224730⟩), (true, ⟨false, 42169473718993746⟩), (true, ⟨false, 41843675530936000⟩), (true, ⟨false, 41680776436907127⟩), (true, ⟨false, 41599326889892690⟩), (true, ⟨false, 41589145696515885⟩), (true, ⟨false, 41586600398171684⟩)], [(true, ⟨false, 41401191321911282⟩), (true, ⟨false, 41378015187378731⟩), (true, ⟨false, 41366427120112456⟩), (true, ⟨false, 41363530103295887⟩), (true, ⟨false, 41362081594887602⟩)], .emptyVarId⟩, [], [], 0, false⟩))))) .leafJointInward)

private theorem ok_b0_p46_53 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_54 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 7422749745797984⟩), (false, ⟨false, 6185624788164986⟩), (false, ⟨false, 5567062309348487⟩), (false, ⟨false, 5257781069940238⟩), (false, ⟨false, 5103140450236113⟩), (false, ⟨false, 5025820140384051⟩), (false, ⟨false, 5020987621018297⟩), (false, ⟨false, 5018571361335420⟩), (true, ⟨false, 43459630778452286⟩), (true, ⟨false, 42222505820819288⟩), (true, ⟨false, 42145185510967225⟩), (true, ⟨false, 42125855433504209⟩), (true, ⟨false, 42121022914138455⟩), (true, ⟨false, 42118606654455578⟩)], [(true, ⟨false, 42023579691614933⟩), (true, ⟨false, 41976066210194610⟩), (true, ⟨false, 41952309469484449⟩), (true, ⟨false, 41940431099129368⟩), (true, ⟨false, 41934491913951828⟩), (true, ⟨false, 41931522321363058⟩), (true, ⟨false, 41930037525068673⟩), (true, ⟨false, 41927160007250111⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5212771008923934⟩), (false, ⟨false, 5049871914895061⟩), (false, ⟨false, 4968422367880624⟩), (false, ⟨false, 4927697594373406⟩), (false, ⟨false, 4907335207619797⟩), (false, ⟨false, 4897154014242992⟩), (false, ⟨false, 4892063417554590⟩), (false, ⟨false, 4889518119210389⟩), (true, ⟨false, 43472666471224730⟩), (true, ⟨false, 42169473718993746⟩), (true, ⟨false, 41843675530936000⟩), (true, ⟨false, 41680776436907127⟩), (true, ⟨false, 41599326889892690⟩), (true, ⟨false, 41589145696515885⟩), (true, ⟨false, 41586600398171684⟩)], [(true, ⟨false, 41401191321911282⟩), (true, ⟨false, 41378015187378731⟩), (true, ⟨false, 41366427120112456⟩), (true, ⟨false, 41363530103295887⟩), (true, ⟨false, 41362081594887602⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_b0_p46_54 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_54 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_55 : SlimCountTreeJ := .split 3 t_b0_p46_53 t_b0_p46_54

private theorem ok_b0_p46_55 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_55 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_53 ok_b0_p46_54

private def t_b0_p46_56 : SlimCountTreeJ := .split 2 t_b0_p46_52 t_b0_p46_55

private theorem ok_b0_p46_56 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_56 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_52 ok_b0_p46_55

private def t_b0_p46_57 : SlimCountTreeJ := .split 1 t_b0_p46_51 t_b0_p46_56

private theorem ok_b0_p46_57 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨227303, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨227303, 2000000⟩, lamU := ⟨454606, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_51 ok_b0_p46_56

private def t_b0_p46_58 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_b0_p46_58 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ } t_b0_p46_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_59 : SlimCountTreeJ := .split 3 t_b0_p46_57 t_b0_p46_58

private theorem ok_b0_p46_59 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 6
      spec_b0_p46.rootBoxShift t_b0_p46_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ }) (rBox := { pL := ⟨46, 100⟩, pU := ⟨47, 100⟩, lamL := ⟨0, 1000000⟩, lamU := ⟨227303, 1000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨85829, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p46_57 ok_b0_p46_58

private def t_b0_p46_60 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_60 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 7
      spec_b0_p46.rootBoxShift t_b0_p46_60 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_61 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_61 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 8
      spec_b0_p46.rootBoxShift t_b0_p46_61 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_62 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 9
      spec_b0_p46.rootBoxShift t_b0_p46_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_63 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_63 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 10
      spec_b0_p46.rootBoxShift t_b0_p46_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_64 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_64 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 11
      spec_b0_p46.rootBoxShift t_b0_p46_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p46_65 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p46_65 :
    checkJointSubtreeFast sqN_b0_p46 rc0_b0_p46 spec_b0_p46 12
      spec_b0_p46.rootBoxShift t_b0_p46_65 = true := by
  prawitz_kernel_rfl

private def roots_b0_p46 : List SlimCountTreeJ :=
  [t_b0_p46_1, t_b0_p46_2, t_b0_p46_3, t_b0_p46_4, t_b0_p46_5, t_b0_p46_42, t_b0_p46_59, t_b0_p46_60, t_b0_p46_61, t_b0_p46_62, t_b0_p46_63, t_b0_p46_64, t_b0_p46_65]

private theorem roots_b0_p46_ok :
    checkJointCountForestFast spec_b0_p46 roots_b0_p46 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p46_eq rc0_b0_p46_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p46_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p46_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p46_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p46_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p46_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p46_42
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p46_59
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p46_60
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p46_61
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p46_62
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p46_63
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p46_64
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p46_65
    (by decide))))))))))))))

theorem b0_p46_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p46 P H) :
    Real.sqrt (spec_b0_p46.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p46.n H - gaussianCDF (H / Real.sqrt (spec_b0_p46.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p46_ok

end BerryEsseen.Data.Finite12To14.N12

end
