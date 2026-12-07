module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_bn_p40 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    lamMax := ⟨498069, 1000000⟩, d0 := ⟨20329, 125000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨17, 10⟩, rPos := ⟨23, 10⟩,
    outer0 := ⟨236813, 500000⟩, outer1 := ⟨118393, 200000⟩,
    hMinus := ⟨1780149, 1000000⟩, hPlus := ⟨106513, 62500⟩,
    dCap := ⟨1159387, 1000000⟩,
    bCharge := ⟨431, 250000⟩, gCharge := ⟨3559161, 500000⟩, hCharge := ⟨2324301, 1000000⟩,
    gapA := ⟨29053, 62500⟩, gapB := ⟨207593, 250000⟩,
    quads := [
    { a := ⟨false, 47747, 50000⟩, fPlus := ⟨false, 110843, 250000⟩, fMinus := ⟨false, 709163, 1000000⟩, qBudget := ⟨462621, 1000000⟩ },
    { a := ⟨false, 502673, 500000⟩, fPlus := ⟨false, 110843, 250000⟩, fMinus := ⟨false, 709163, 1000000⟩, qBudget := ⟨522863, 1000000⟩ },
    { a := ⟨false, 191063, 200000⟩, fPlus := ⟨false, 44333, 100000⟩, fMinus := ⟨false, 22169, 31250⟩, qBudget := ⟨92577, 200000⟩ },
    { a := ⟨false, 4023, 4000⟩, fPlus := ⟨false, 44333, 100000⟩, fMinus := ⟨false, 22169, 31250⟩, qBudget := ⟨523139, 1000000⟩ },
    { a := ⟨false, 879767, 1000000⟩, fPlus := ⟨false, 88473, 200000⟩, fMinus := ⟨false, 28599, 40000⟩, qBudget := ⟨468891, 1000000⟩ },
    { a := ⟨false, 231763, 250000⟩, fPlus := ⟨false, 88473, 200000⟩, fMinus := ⟨false, 28599, 40000⟩, qBudget := ⟨264709, 500000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 5053, 62500⟩, ⟨false, 133611, 500000⟩)),
    useAlloc := false }

private def sqN_bn_p40 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_bn_p40_eq :
    sqN_bn_p40 = sqrtCheckedF (DInterval.ofNat spec_bn_p40.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p40 : ProbSlabCache :=
  { n := 14, pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    massTbl := [(⟨false, 714048815117852⟩, ⟨false, 903477299768183⟩), (⟨false, 6946847794536398⟩, ⟨false, 8432454797836370⟩), (⟨false, 31378558258371961⟩, ⟨false, 36540637457290967⟩), (⟨false, 87221755158864508⟩, ⟨false, 97441699886109124⟩), (⟨false, 166682252443422716⟩, ⟨false, 178643116457867061⟩), (⟨false, 231660079667130114⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 241476184737774987⟩), (⟨false, 181478721481004376⟩, ⟨false, 191777696353485528⟩), (⟨false, 105862587530585886⟩, ⟨false, 116610590791208514⟩), (⟨false, 47050038902482616⟩, ⟨false, 54022985564289742⟩), (⟨false, 15683346300827205⟩, ⟨false, 18770698374032605⟩), (⟨false, 3802023345655080⟩, ⟨false, 4743288957382976⟩), (⟨false, 633670557609180⟩, ⟨false, 824045962935195⟩), (⟨false, 64991852062466⟩, ⟨false, 88098786128668⟩), (⟨false, 3094850098213⟩, ⟨false, 4372942168614⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 803595063192013⟩, ⟨false, 803595063192015⟩⟩, ⟨⟨false, 8461383312433549⟩, ⟨false, 8461383312433579⟩⟩, ⟨⟨false, 42342269978195503⟩, ⟨false, 42342269978195624⟩⟩, ⟨⟨false, 134589389975732007⟩, ⟨false, 134589389975732492⟩⟩, ⟨⟨false, 307262045265238379⟩, ⟨false, 307262045265239865⟩⟩, ⟨⟨false, 542329021373640817⟩, ⟨false, 542329021373644305⟩⟩, ⟨⟨false, 782334379333060870⟩, ⟨false, 782334379333067361⟩⟩, ⟨⟨false, 969037226821299094⟩, ⟨false, 969037226821309017⟩⟩, ⟨⟨false, 1080235246281204472⟩, ⟨false, 1080235246281220401⟩⟩, ⟨⟨false, 1130694851750405400⟩, ⟨false, 1130694851750423331⟩⟩, ⟨⟨false, 1147868078821855850⟩, ⟨false, 1147868078821874782⟩⟩, ⟨⟨false, 1152118747707378910⟩, ⟨false, 1152118747707398570⟩⟩, ⟨⟨false, 1152842075816049805⟩, ⟨false, 1152842075816069647⟩⟩, ⟨⟨false, 1152917821875264211⟩, ⟨false, 1152917821875284081⟩⟩, ⟨⟨false, 1152921504606834659⟩, ⟨false, 1152921504606854530⟩⟩] }

private theorem rc0_bn_p40_eq :
    rc0_bn_p40 = buildProbSlabCache spec_bn_p40.n
      spec_bn_p40.rootBoxShift.pL spec_bn_p40.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p40_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_1 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 0
      spec_bn_p40.rootBoxShift t_bn_p40_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_2 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 1
      spec_bn_p40.rootBoxShift t_bn_p40_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_3 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 2
      spec_bn_p40.rootBoxShift t_bn_p40_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_4 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 3
      spec_bn_p40.rootBoxShift t_bn_p40_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_5 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 4
      spec_bn_p40.rootBoxShift t_bn_p40_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_6 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p40_6 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_7 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))) (.split 1 .leafRhoVarEmpty (.split 0 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127096017224026802⟩), (false, ⟨false, 126434058800984995⟩), (false, ⟨false, 126103079589464092⟩), (false, ⟨false, 125937589983703640⟩), (false, ⟨false, 125896217582263527⟩), (true, ⟨false, 127096017224026802⟩), (true, ⟨false, 126434058800984995⟩), (true, ⟨false, 126103079589464092⟩), (true, ⟨false, 125937589983703640⟩), (true, ⟨false, 125896217582263527⟩)], [(false, ⟨false, 125865481201017857⟩), (true, ⟨false, 125865481201017857⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.leafRhoFloor ⟨40074184, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.leafRhoFloor ⟨47216773, 1000000000⟩ ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩))))

private theorem ok_bn_p40_7 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_7 = true := by
  prawitz_kernel_rfl

private def pc_bn_p40_8 : ProbSlabCache :=
  { n := 14, pL := ⟨80, 200⟩, pU := ⟨81, 200⟩,
    massTbl := [(⟨false, 803595063192013⟩, ⟨false, 903477299768183⟩), (⟨false, 7657788249241536⟩, ⟨false, 8432454797836370⟩), (⟨false, 33880886665761954⟩, ⟨false, 36540637457290967⟩), (⟨false, 92247119997536504⟩, ⟨false, 97441699886109124⟩), (⟨false, 172672655289506372⟩, ⟨false, 178643116457867061⟩), (⟨false, 235066976108402438⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 240005357959423056⟩), (⟨false, 181478721481004376⟩, ⟨false, 186702847488241656⟩), (⟨false, 105862587530585886⟩, ⟨false, 111198019459911384⟩), (⟨false, 47050038902482616⟩, ⟨false, 50459605469202930⟩), (⟨false, 15683346300827205⟩, ⟨false, 17173227071451451⟩), (⟨false, 3802023345655080⟩, ⟨false, 4250668885523788⟩), (⟨false, 633670557609180⟩, ⟨false, 723328108671077⟩), (⟨false, 64991852062466⟩, ⟨false, 75746059214434⟩), (⟨false, 3094850098213⟩, ⟨false, 3682731570449⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 852178306785196⟩, ⟨false, 852178306785198⟩⟩, ⟨⟨false, 8889039827679892⟩, ⟨false, 8889039827679908⟩⟩, ⟨⟨false, 44079732637789911⟩, ⟨false, 44079732637790018⟩⟩, ⟨⟨false, 138903189414822531⟩, ⟨false, 138903189414823366⟩⟩, ⟨⟨false, 314564634971438550⟩, ⟨false, 314564634971440386⟩⟩, ⟨⟨false, 551229846139766492⟩, ⟨false, 551229846139770330⟩⟩, ⟨⟨false, 790370634830774696⟩, ⟨false, 790370634830781537⟩⟩, ⟨⟨false, 974479024450629968⟩, ⟨false, 974479024450640241⟩⟩, ⟨⟨false, 1082998980047688974⟩, ⟨false, 1082998980047702250⟩⟩, ⟨⟨false, 1131734580748181680⟩, ⟨false, 1131734580748196958⟩⟩, ⟨⟨false, 1148149709854413536⟩, ⟨false, 1148149709854430816⟩⟩, ⟨⟨false, 1152170760879294972⟩, ⟨false, 1152170760879312616⟩⟩, ⟨⟨false, 1152847946250640091⟩, ⟨false, 1152847946250657826⟩⟩, ⟨⟨false, 1152918127676315375⟩, ⟨false, 1152918127676333124⟩⟩, ⟨⟨false, 1152921504606839499⟩, ⟨false, 1152921504606857250⟩⟩] }

private theorem pc_bn_p40_8_eq :
    pc_bn_p40_8 = buildProbSlabCache spec_bn_p40.n ⟨80, 200⟩ ⟨81, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p40_9 : ProbSlabCache :=
  { n := 14, pL := ⟨81, 200⟩, pU := ⟨82, 200⟩,
    massTbl := [(⟨false, 714048815117852⟩, ⟨false, 803595063192015⟩), (⟨false, 6946847794536398⟩, ⟨false, 7657788249241564⟩), (⟨false, 31378558258371961⟩, ⟨false, 33880886665762045⟩), (⟨false, 87221755158864508⟩, ⟨false, 92247119997536868⟩), (⟨false, 166682252443422716⟩, ⟨false, 172672655289507373⟩), (⟨false, 231660079667130114⟩, ⟨false, 235066976108404440⟩), (⟨false, 240005357959420053⟩, ⟨false, 241476184737774987⟩), (⟨false, 186702847488238224⟩, ⟨false, 191777696353485528⟩), (⟨false, 111198019459905378⟩, ⟨false, 116610590791208514⟩), (⟨false, 50459605469200928⟩, ⟨false, 54022985564289742⟩), (⟨false, 17173227071450450⟩, ⟨false, 18770698374032605⟩), (⟨false, 4250668885523060⟩, ⟨false, 4743288957382976⟩), (⟨false, 723328108670895⟩, ⟨false, 824045962935195⟩), (⟨false, 75746059214406⟩, ⟨false, 88098786128668⟩), (⟨false, 3682731570448⟩, ⟨false, 4372942168614⟩)],
    cumHiTbl := [⟨false, 803595063192015⟩, ⟨false, 8461383312433579⟩, ⟨false, 42342269978195624⟩, ⟨false, 134589389975732492⟩, ⟨false, 307262045265239865⟩, ⟨false, 542329021373644305⟩, ⟨false, 782334379333067361⟩, ⟨false, 969037226821309017⟩, ⟨false, 1080235246281220401⟩, ⟨false, 1130694851750423331⟩, ⟨false, 1147868078821874782⟩, ⟨false, 1152118747707398570⟩, ⟨false, 1152842075816069647⟩, ⟨false, 1152917821875284081⟩, ⟨false, 1152921504606854530⟩],
    cdfMidTbl := [⟨⟨false, 757594312094185⟩, ⟨false, 757594312094186⟩⟩, ⟨⟨false, 8052236591414553⟩, ⟨false, 8052236591414582⟩⟩, ⟨⟨false, 40662673278924780⟩, ⟨false, 40662673278924991⟩⟩, ⟨⟨false, 130375773364396188⟩, ⟨false, 130375773364396763⟩⟩, ⟨⟨false, 300054664137866266⟩, ⟨false, 300054664137867842⟩⟩, ⟨⟨false, 533452632037238542⟩, ⟨false, 533452632037242120⟩⟩, ⟨⟨false, 774236611578994192⟩, ⟨false, 774236611579000773⟩⟩, ⟨⟨false, 963496593087403432⟩, ⟨false, 963496593087413445⟩⟩, ⟨⟨false, 1077391972254646105⟩, ⟨false, 1077391972254659121⟩⟩, ⟨⟨false, 1129614044840471247⟩, ⟨false, 1129614044840486265⟩⟩, ⟨⟨false, 1147572268113655441⟩, ⟨false, 1147572268113671460⟩⟩, ⟨⟨false, 1152063546047723821⟩, ⟨false, 1152063546047740204⟩⟩, ⟨⟨false, 1152835780544826253⟩, ⟨false, 1152835780544842727⟩⟩, ⟨⟨false, 1152917490524071749⟩, ⟨false, 1152917490524088251⟩⟩, ⟨⟨false, 1152921504606837577⟩, ⟨false, 1152921504606854080⟩⟩] }

private theorem pc_bn_p40_9_eq :
    pc_bn_p40_9 = buildProbSlabCache spec_bn_p40.n ⟨81, 200⟩ ⟨82, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p40_10 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98136097144954225⟩), (false, ⟨false, 81780080954128521⟩), (false, ⟨false, 79735578930275308⟩), (false, ⟨false, 79224453424312004⟩), (false, ⟨false, 79160562736066591⟩), (true, ⟨false, 112718364972644619⟩), (true, ⟨false, 104540356877231767⟩), (true, ⟨false, 100451352829525341⟩), (true, ⟨false, 99429101817598734⟩), (true, ⟨false, 98917976311635431⟩), (true, ⟨false, 98854085623390018⟩), (true, ⟨false, 98822140279267311⟩)], [(true, ⟨false, 98801573904157062⟩)], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩))))))

private theorem ok_bn_p40_10 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_11 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))))))

private theorem ok_bn_p40_11 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_11 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_12 : SlimCountTreeJ := .split 0 t_bn_p40_10 t_bn_p40_11

private theorem ok_bn_p40_12 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_12 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_10 ok_bn_p40_11

private def t_bn_p40_13 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 93816139511623719⟩), (false, ⟨false, 87383444791476642⟩), (false, ⟨false, 84167097431403103⟩), (false, ⟨false, 83363010591384718⟩), (false, ⟨false, 83161988881380122⟩), (false, ⟨false, 83111733453878973⟩), (true, ⟨false, 77192336641764922⟩), (true, ⟨false, 64326947201470768⟩), (true, ⟨false, 61110599841397229⟩), (true, ⟨false, 59502426161360460⟩), (true, ⟨false, 59100382741351267⟩), (true, ⟨false, 58899361031346671⟩), (true, ⟨false, 58798850176344373⟩), (true, ⟨false, 58748594748843224⟩), (true, ⟨false, 58723467035092649⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 6, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p40_13 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_13 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 49223423418610846⟩), (false, ⟨false, 39015900554558395⟩), (false, ⟨false, 37739960196551838⟩), (false, ⟨false, 37580467651801018⟩), (false, ⟨false, 37500721379425608⟩), (false, ⟨false, 37460848243237903⟩), (true, ⟨false, 60799581793823459⟩), (true, ⟨false, 50592058929771008⟩), (true, ⟨false, 49954088750767729⟩), (true, ⟨false, 49635103661266090⟩), (true, ⟨false, 49475611116515270⟩), (true, ⟨false, 49435737980327565⟩), (true, ⟨false, 49415801412233712⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_14 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_14 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_15 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 4, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13099700], [0, 0, 0, 12408488], [0, 0, 0, 11717277], [0, 0, 0, 11026066], [0, 0, 0, 10334855]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p40_15 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_16 : SlimCountTreeJ := .split 3 t_bn_p40_14 t_bn_p40_15

private theorem ok_bn_p40_16 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_14 ok_bn_p40_15

private def t_bn_p40_17 : SlimCountTreeJ := .split 2 t_bn_p40_13 t_bn_p40_16

private theorem ok_bn_p40_17 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_17 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_13 ok_bn_p40_16

private def t_bn_p40_18 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩))))

private theorem ok_bn_p40_18 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_18 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79634173878118044⟩), (false, ⟨false, 66361811565098370⟩), (false, ⟨false, 63043720986843451⟩), (false, ⟨false, 62628959664561586⟩), (false, ⟨false, 62525269333991119⟩), (false, ⟨false, 62473424168705886⟩), (false, ⟨false, 62447501586063269⟩), (true, ⟨false, 96614653248280160⟩), (true, ⟨false, 89978472091770323⟩), (true, ⟨false, 86660381513515404⟩), (true, ⟨false, 85001336224387945⟩), (true, ⟨false, 84586574902106080⟩), (true, ⟨false, 84482884571535613⟩), (true, ⟨false, 84431039406250380⟩)], [(true, ⟨false, 84414571984366569⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p40_19 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_19 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_20 : SlimCountTreeJ := .split 2 t_bn_p40_18 t_bn_p40_19

private theorem ok_bn_p40_20 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_20 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_18 ok_bn_p40_19

private def t_bn_p40_21 : SlimCountTreeJ := .split 0 t_bn_p40_17 t_bn_p40_20

private theorem ok_bn_p40_21 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_21 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_17 ok_bn_p40_20

private def t_bn_p40_22 : SlimCountTreeJ := .split 1 t_bn_p40_12 t_bn_p40_21

private theorem ok_bn_p40_22 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_22 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_12 ok_bn_p40_21

private def t_bn_p40_23 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 143555689095638183⟩), (false, ⟨false, 133301711303092598⟩), (false, ⟨false, 128174722406819806⟩), (false, ⟨false, 127533848794785707⟩), (false, ⟨false, 127213411988768657⟩), (true, ⟨false, 143555689095638183⟩), (true, ⟨false, 133301711303092598⟩), (true, ⟨false, 128174722406819806⟩), (true, ⟨false, 127533848794785707⟩), (true, ⟨false, 127213411988768657⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p40_23 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_24 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 118873672863419691⟩), (false, ⟨false, 114628184546868987⟩), (false, ⟨false, 112505440388593635⟩), (false, ⟨false, 111444068309455959⟩), (false, ⟨false, 111311396799563749⟩), (true, ⟨false, 118873672863419691⟩), (true, ⟨false, 114628184546868987⟩), (true, ⟨false, 112505440388593635⟩), (true, ⟨false, 111444068309455959⟩), (true, ⟨false, 111311396799563749⟩)], [], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))))

private theorem ok_bn_p40_24 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_25 : SlimCountTreeJ := .split 0 t_bn_p40_23 t_bn_p40_24

private theorem ok_bn_p40_25 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_25 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_23 ok_bn_p40_24

private def t_bn_p40_26 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 101196035647898313⟩), (false, ⟨false, 84330029706581927⟩), (false, ⟨false, 82221778963917378⟩), (false, ⟨false, 81958247621084309⟩), (false, ⟨false, 81925306203230175⟩), (true, ⟨false, 118612809425351039⟩), (true, ⟨false, 110179806454692846⟩), (true, ⟨false, 105963304969363749⟩), (true, ⟨false, 105699773626530680⟩), (true, ⟨false, 105568007955114146⟩), (true, ⟨false, 105535066537260012⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 90330018883537243⟩), (false, ⟨false, 75275015736281036⟩), (false, ⟨false, 73393140342874010⟩), (false, ⟨false, 72452202646170497⟩), (false, ⟨false, 71981733797818740⟩), (true, ⟨false, 110299509221150898⟩), (true, ⟨false, 102772007647522794⟩), (true, ⟨false, 99008256860708742⟩), (true, ⟨false, 98537788012356985⟩), (true, ⟨false, 98420170800269046⟩), (true, ⟨false, 98361362194225076⟩), (true, ⟨false, 98331957891203091⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_26 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_27 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 85309002339730056⟩), (false, ⟨false, 71090835283108380⟩), (false, ⟨false, 69313564401030670⟩), (false, ⟨false, 68869246680511242⟩), (false, ⟨false, 68647087820251528⟩), (false, ⟨false, 68536008390121671⟩), (false, ⟨false, 68480468675056743⟩), (true, ⟨false, 104784761614462219⟩), (true, ⟨false, 97675678086151381⟩), (true, ⟨false, 94121136321995962⟩)], [(true, ⟨false, 94102912352990282⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_27 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_27 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_28 : SlimCountTreeJ := .split 0 t_bn_p40_26 t_bn_p40_27

private theorem ok_bn_p40_28 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_28 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_26 ok_bn_p40_27

private def t_bn_p40_29 : SlimCountTreeJ := .split 1 t_bn_p40_25 t_bn_p40_28

private theorem ok_bn_p40_29 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_29 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_25 ok_bn_p40_28

private def t_bn_p40_30 : SlimCountTreeJ := .split 3 t_bn_p40_22 t_bn_p40_29

private theorem ok_bn_p40_30 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_30 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_22 ok_bn_p40_29

private def t_bn_p40_31 : SlimCountTreeJ := .split 1 t_bn_p40_7 t_bn_p40_30

private theorem ok_bn_p40_31 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_31 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_7 ok_bn_p40_30

private def t_bn_p40_32 : SlimCountTreeJ := .split 3 t_bn_p40_6 t_bn_p40_31

private theorem ok_bn_p40_32 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_6 ok_bn_p40_31

private def t_bn_p40_33 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_33 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_33 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_34 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49751643138953235⟩), (false, ⟨false, 35492740886366798⟩), (false, ⟨false, 28363289760073579⟩), (false, ⟨false, 26580926978500274⟩), (false, ⟨false, 26358131630803611⟩), (false, ⟨false, 26330282212341528⟩), (false, ⟨false, 26316357503110486⟩), (true, ⟨false, 41400203526139438⟩), (true, ⟨false, 27141301273553001⟩), (true, ⟨false, 20011850147259782⟩), (true, ⟨false, 18229487365686477⟩), (true, ⟨false, 17338305974899825⟩), (true, ⟨false, 17115510627203162⟩), (true, ⟨false, 17059811790278996⟩), (true, ⟨false, 17031962371816913⟩), (true, ⟨false, 17018037662585871⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 63735695562542553⟩), (false, ⟨false, 55305589048423868⟩), (false, ⟨false, 55042148219857659⟩), (false, ⟨false, 55009218116286882⟩), (false, ⟨false, 55000985590394188⟩), (true, ⟨false, 16860213028237369⟩), (true, ⟨false, 8430106514118684⟩), (true, ⟨false, 7376343199853848⟩), (true, ⟨false, 7112902371287639⟩), (true, ⟨false, 6981181957004534⟩), (true, ⟨false, 6972949431111840⟩)], [(false, ⟨false, 54997018059605082⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p40_34 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_35 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_35 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_35 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_36 : SlimCountTreeJ := .split 2 t_bn_p40_34 t_bn_p40_35

private theorem ok_bn_p40_36 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_34 ok_bn_p40_35

private def t_bn_p40_37 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_37 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_38 : SlimCountTreeJ := .split 0 t_bn_p40_36 t_bn_p40_37

private theorem ok_bn_p40_38 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_38 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_36 ok_bn_p40_37

private def t_bn_p40_39 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_39 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_40 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 25837557698475760⟩), (true, ⟨false, 22607862986166290⟩), (true, ⟨false, 22204151147127606⟩), (true, ⟨false, 22178919157187688⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61116129460449243⟩), (false, ⟨false, 53995805997377213⟩), (false, ⟨false, 52215725131609205⟩), (false, ⟨false, 51770704915167203⟩), (false, ⟨false, 51548194806946202⟩), (false, ⟨false, 51520381043418576⟩), (false, ⟨false, 51513427602536669⟩), (true, ⟨false, 14240646926144059⟩), (true, ⟨false, 7120323463072029⟩), (true, ⟨false, 5340242597304021⟩), (true, ⟨false, 4450202164420017⟩), (true, ⟨false, 4227692056199016⟩), (true, ⟨false, 4116437002088515⟩), (true, ⟨false, 4060809475033265⟩), (true, ⟨false, 4046902593269452⟩), (true, ⟨false, 4039949152387546⟩)], [(false, ⟨false, 51477193656691110⟩), (false, ⟨false, 51472664413460415⟩), (false, ⟨false, 51470399791845067⟩)], (.ownSingle 11)⟩, [], [4], 1, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.leaf ⟨⟨[(true, ⟨false, 22084399973316069⟩), (true, ⟨false, 19323849976651560⟩), (true, ⟨false, 17943574978319305⟩), (true, ⟨false, 17253437479153178⟩), (true, ⟨false, 16908368729570114⟩), (true, ⟨false, 16735834354778582⟩), (true, ⟨false, 16725050956354111⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58493330886162423⟩), (false, ⟨false, 52684406710233803⟩), (false, ⟨false, 49779944622269493⟩), (false, ⟨false, 48327713578287338⟩), (false, ⟨false, 48146184697789568⟩), (false, ⟨false, 48140511920274012⟩), (true, ⟨false, 11617848351857239⟩), (true, ⟨false, 5808924175928619⟩), (true, ⟨false, 2904462087964309⟩), (true, ⟨false, 1452231043982154⟩), (true, ⟨false, 1089173282986615⟩), (true, ⟨false, 1077827727955504⟩), (true, ⟨false, 1072154950439948⟩)], [(false, ⟨false, 47824254573781805⟩), (false, ⟨false, 47745190237158753⟩), (false, ⟨false, 47705658068847227⟩), (false, ⟨false, 47685891984691464⟩), (false, ⟨false, 47676008942613582⟩), (false, ⟨false, 47671067421574641⟩), (false, ⟨false, 47668596661055171⟩), (false, ⟨false, 47667361280795436⟩), (false, ⟨false, 47666743590665568⟩), (false, ⟨false, 47666434745600634⟩), (true, ⟨false, 804116212829961⟩), (true, ⟨false, 770611370628712⟩), (true, ⟨false, 753858949528088⟩), (true, ⟨false, 749670844252932⟩), (true, ⟨false, 748623817934143⟩), (false, ⟨false, 47660255431449888⟩), (false, ⟨false, 47657165774374515⟩), (false, ⟨false, 47655620945836828⟩), (false, ⟨false, 47655427842269617⟩), (true, ⟨false, 747161662039740⟩), (true, ⟨false, 746796123066139⟩)], (.ownSingle 11)⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_40 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_40 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_41 : SlimCountTreeJ := .split 3 t_bn_p40_39 t_bn_p40_40

private theorem ok_bn_p40_41 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_39 ok_bn_p40_40

private def t_bn_p40_42 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_42 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_42 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_43 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 19648196902376599⟩), (false, ⟨false, 17192172289579524⟩), (false, ⟨false, 15964159983180986⟩), (false, ⟨false, 15887409214031077⟩), (false, ⟨false, 15849033829456122⟩), (false, ⟨false, 15829846137168645⟩), (true, ⟨false, 50462982335643062⟩), (true, ⟨false, 49848976182443793⟩), (true, ⟨false, 49695474644143975⟩), (true, ⟨false, 49618723874994066⟩), (true, ⟨false, 49580348490419112⟩), (true, ⟨false, 49561160798131635⟩), (true, ⟨false, 49551566951987896⟩)], [(true, ⟨false, 48966042529527851⟩), (true, ⟨false, 48819661423912839⟩), (true, ⟨false, 48783066147509086⟩), (true, ⟨false, 48778491737958616⟩)], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_43 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_43 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_44 : SlimCountTreeJ := .split 3 t_bn_p40_42 t_bn_p40_43

private theorem ok_bn_p40_44 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_44 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_42 ok_bn_p40_43

private def t_bn_p40_45 : SlimCountTreeJ := .split 2 t_bn_p40_41 t_bn_p40_44

private theorem ok_bn_p40_45 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_41 ok_bn_p40_44

private def t_bn_p40_46 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_46 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_46 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_47 : SlimCountTreeJ := .split 0 t_bn_p40_45 t_bn_p40_46

private theorem ok_bn_p40_47 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_47 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_45 ok_bn_p40_46

private def t_bn_p40_48 : SlimCountTreeJ := .split 1 t_bn_p40_38 t_bn_p40_47

private theorem ok_bn_p40_48 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_38 ok_bn_p40_47

private def t_bn_p40_49 : SlimCountTreeJ := .split 3 t_bn_p40_33 t_bn_p40_48

private theorem ok_bn_p40_49 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_49 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_33 ok_bn_p40_48

private def t_bn_p40_50 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 57345177029612123⟩), (false, ⟨false, 53132416275997950⟩), (false, ⟨false, 51026035899190864⟩), (false, ⟨false, 49972845710787321⟩), (false, ⟨false, 49446250616585549⟩), (false, ⟨false, 49314601843035106⟩), (false, ⟨false, 49306373794688203⟩), (true, ⟨false, 16851043014456691⟩), (true, ⟨false, 12638282260842518⟩), (true, ⟨false, 12374984713741632⟩), (true, ⟨false, 12342072520354021⟩)], [(false, ⟨false, 48767693754476918⟩), (false, ⟨false, 48498353734371275⟩), (false, ⟨false, 48363683724318454⟩), (false, ⟨false, 48296348719292043⟩), (false, ⟨false, 48262681216778838⟩), (false, ⟨false, 48245847465522235⟩), (false, ⟨false, 48237430589893934⟩), (false, ⟨false, 48233222152079783⟩), (false, ⟨false, 48106936139234840⟩), (false, ⟨false, 48075364636023604⟩), (false, ⟨false, 48059578884417986⟩), (false, ⟨false, 48051686008615177⟩), (false, ⟨false, 48047739570713772⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 3 (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 1 (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)))

private theorem ok_bn_p40_50 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_50 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_51 : SlimCountTreeJ := .split 1 t_bn_p40_49 t_bn_p40_50

private theorem ok_bn_p40_51 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_49 ok_bn_p40_50

private def t_bn_p40_52 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 83285544583765900⟩), (false, ⟨false, 72588637465052301⟩), (false, ⟨false, 72505067878187351⟩), (false, ⟨false, 72484175481471113⟩), (true, ⟨false, 64181442712281594⟩), (true, ⟨false, 53484535593567995⟩), (true, ⟨false, 48136082034211195⟩), (true, ⟨false, 46798968644371995⟩), (true, ⟨false, 46130411949452395⟩), (true, ⟨false, 45963272775722495⟩), (true, ⟨false, 45942380379006257⟩)], [(false, ⟨false, 72471143236937424⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58444754568945058⟩), (false, ⟨false, 49142025585153883⟩), (false, ⟨false, 44490661093258296⟩), (false, ⟨false, 42164978847310502⟩), (false, ⟨false, 41002137724336605⟩), (false, ⟨false, 40711427443593131⟩), (false, ⟨false, 40566072303221394⟩), (false, ⟨false, 40493394733035525⟩), (false, ⟨false, 40457055947942591⟩), (false, ⟨false, 40438886555396124⟩), (true, ⟨false, 50093314956131261⟩), (true, ⟨false, 31487856988548912⟩), (true, ⟨false, 30325015865575015⟩), (true, ⟨false, 29743595304088066⟩), (true, ⟨false, 29452885023344592⟩), (true, ⟨false, 29380207453158723⟩), (true, ⟨false, 29362038060612256⟩)], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_52 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_52 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_53 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_53 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_53 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_54 : SlimCountTreeJ := .split 3 t_bn_p40_52 t_bn_p40_53

private theorem ok_bn_p40_54 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_52 ok_bn_p40_53

private def t_bn_p40_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50207498319893575⟩), (false, ⟨false, 40024808772676195⟩), (false, ⟨false, 37479136385871850⟩), (false, ⟨false, 36206300192469677⟩), (false, ⟨false, 35569882095768591⟩), (false, ⟨false, 35410777571593319⟩), (false, ⟨false, 35371001440549501⟩), (false, ⟨false, 35351113375027592⟩), (true, ⟨false, 63738352496810572⟩), (true, ⟨false, 53555662949593192⟩), (true, ⟨false, 51009990562788847⟩), (true, ⟨false, 49737154369386674⟩), (true, ⟨false, 49100736272685588⟩), (true, ⟨false, 49060960141641770⟩), (true, ⟨false, 49041072076119861⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12424782], [0, 0, 0, 11910889], [0, 0, 0, 11396997], [0, 0, 0, 10883105], [0, 0, 0, 10369213]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39717229677396282⟩), (false, ⟨false, 29787922258047211⟩), (false, ⟨false, 24823268548372676⟩), (false, ⟨false, 23582105120954042⟩), (false, ⟨false, 22961523407244725⟩), (false, ⟨false, 22883950693031060⟩), (true, ⟨false, 74228621139307865⟩), (true, ⟨false, 64299313719958794⟩), (true, ⟨false, 61816986865121526⟩), (true, ⟨false, 61739414150907861⟩), (true, ⟨false, 61700627793801028⟩), (true, ⟨false, 61681234615247612⟩)], [(true, ⟨false, 61674601352759004⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 12334684], [0, 0, 0, 11820791], [0, 0, 0, 11306899], [0, 0, 0, 10793007], [0, 0, 0, 10279115]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 45756885011618293⟩), (false, ⟨false, 36705676492649257⟩), (false, ⟨false, 32180072233164739⟩), (false, ⟨false, 29917270103422480⟩), (false, ⟨false, 29634419837204697⟩), (false, ⟨false, 29492994704095806⟩), (true, ⟨false, 58922473809574805⟩), (true, ⟨false, 49871265290605769⟩), (true, ⟨false, 45345661031121251⟩), (true, ⟨false, 43082858901378992⟩), (true, ⟨false, 42800008635161209⟩), (true, ⟨false, 42658583502052318⟩), (true, ⟨false, 42623227218775095⟩), (true, ⟨false, 42605549077136483⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 16596618], [0, 0, 0, 15914326], [0, 0, 0, 15232033], [0, 0, 0, 14549741], [0, 0, 0, 13867449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11902047], [0, 0, 0, 11394786], [0, 0, 0, 10887524], [0, 0, 0, 10380263], [0, 0, 0, 9873002]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46695095400016684⟩), (false, ⟨false, 28656007358453432⟩), (false, ⟨false, 27528564355855728⟩), (false, ⟨false, 27246703605206302⟩), (false, ⟨false, 27229087308290712⟩), (true, ⟨false, 61842974125059634⟩), (true, ⟨false, 43803886083496382⟩), (true, ⟨false, 42676443080898678⟩), (true, ⟨false, 42112721579599826⟩), (true, ⟨false, 42077488985768647⟩), (true, ⟨false, 42059872688853058⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12495550], [0, 0, 0, 11981658], [0, 0, 0, 11467766], [0, 0, 0, 10953873], [0, 0, 0, 10439981]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 34945436231088311⟩), (false, ⟨false, 17472718115544155⟩), (false, ⟨false, 15288628351101135⟩), (false, ⟨false, 14196583468879625⟩), (false, ⟨false, 14162457066310202⟩), (true, ⟨false, 73592633293988007⟩), (true, ⟨false, 56119915178443851⟩), (true, ⟨false, 55846903957888473⟩), (true, ⟨false, 55778651152749628⟩)], [(true, ⟨false, 55711731410211151⟩), (true, ⟨false, 55678271538941913⟩), (true, ⟨false, 55669906571124603⟩), (true, ⟨false, 55665724087215948⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 12398518], [0, 0, 0, 11884625], [0, 0, 0, 11370733], [0, 0, 0, 10856841], [0, 0, 0, 10342949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6, 8], 7, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 42295189122604202⟩), (false, ⟨false, 26498177963724925⟩), (false, ⟨false, 22548925174005106⟩), (false, ⟨false, 21561611976575151⟩), (false, ⟨false, 21314783677217662⟩), (false, ⟨false, 21253076602378289⟩), (true, ⟨false, 57034984051336007⟩), (true, ⟨false, 41237972892456730⟩), (true, ⟨false, 37288720102736911⟩), (true, ⟨false, 36301406905306956⟩), (true, ⟨false, 35807750306591978⟩), (true, ⟨false, 35684336156913233⟩), (true, ⟨false, 35622629082073861⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30584365286787013⟩), (false, ⟨false, 15292182643393506⟩), (false, ⟨false, 11469136982545129⟩), (false, ⟨false, 9557614152120941⟩), (false, ⟨false, 9079733444514894⟩), (false, ⟨false, 9064799672402205⟩), (true, ⟨false, 68745807887153196⟩), (true, ⟨false, 53453625243759689⟩), (true, ⟨false, 49630579582911312⟩), (true, ⟨false, 49391639229108288⟩), (true, ⟨false, 49331904140657532⟩)], [(true, ⟨false, 48982827217523427⟩), (true, ⟨false, 48939192602131663⟩), (true, ⟨false, 48917375294435781⟩), (true, ⟨false, 48906466640587840⟩)], (.coupledZero 14)⟩, [], [6], 4, true⟩)))))

private theorem ok_bn_p40_55 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_55 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_56 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13271685], [0, 0, 0, 12580473], [0, 0, 0, 11889262], [0, 0, 0, 11198051], [0, 0, 0, 10506839]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13180780], [0, 0, 0, 12489568], [0, 0, 0, 11798357], [0, 0, 0, 11107146], [0, 0, 0, 10415934]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13124917], [0, 0, 0, 12442625], [0, 0, 0, 11760332], [0, 0, 0, 11078040], [0, 0, 0, 10395747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9935443], [0, 0, 0, 9421551], [0, 0, 0, 8907659], [0, 0, 0, 8393767], [0, 0, 0, 7879874]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9859727], [0, 0, 0, 9345835], [0, 0, 0, 8831943], [0, 0, 0, 8318050], [0, 0, 0, 7804158]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9892358], [0, 0, 0, 9385097], [0, 0, 0, 8877835], [0, 0, 0, 8370574], [0, 0, 0, 7863313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9817026], [0, 0, 0, 9309765], [0, 0, 0, 8802503], [0, 0, 0, 8295242], [0, 0, 0, 7787981]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_56 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_56 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_57 : SlimCountTreeJ := .split 3 t_bn_p40_55 t_bn_p40_56

private theorem ok_bn_p40_57 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_57 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_55 ok_bn_p40_56

private def t_bn_p40_58 : SlimCountTreeJ := .split 2 t_bn_p40_54 t_bn_p40_57

private theorem ok_bn_p40_58 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_58 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_54 ok_bn_p40_57

private def t_bn_p40_59 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 66325358423025289⟩), (false, ⟨false, 61462889450845262⟩), (false, ⟨false, 60247272207800255⟩), (false, ⟨false, 59639463586277752⟩), (false, ⟨false, 59601475547432595⟩), (false, ⟨false, 59591978537721306⟩), (true, ⟨false, 19449875888720105⟩), (true, ⟨false, 14587406916540078⟩), (true, ⟨false, 12156172430450065⟩), (true, ⟨false, 11548363808927561⟩), (true, ⟨false, 11244459498166309⟩), (true, ⟨false, 11206471459321152⟩), (true, ⟨false, 11187477439898574⟩), (true, ⟨false, 11177980430187285⟩)], [(false, ⟨false, 59588873924439221⟩)], (.coupledZero 11)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p40_59 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_59 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_60 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 70313223801457776⟩), (false, ⟨false, 67383506143063702⟩), (false, ⟨false, 67017291435764442⟩), (false, ⟨false, 66971514597352034⟩), (false, ⟨false, 66948626178145830⟩), (false, ⟨false, 66937181968542728⟩), (true, ⟨false, 24301263768668529⟩), (true, ⟨false, 18225947826501396⟩), (true, ⟨false, 17846240580115950⟩), (true, ⟨false, 17751313768519588⟩), (true, ⟨false, 17703850362721407⟩), (true, ⟨false, 17691984511271862⟩)], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p40_60 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_60 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_61 : SlimCountTreeJ := .split 3 t_bn_p40_59 t_bn_p40_60

private theorem ok_bn_p40_61 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_59 ok_bn_p40_60

private def t_bn_p40_62 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))

private theorem ok_bn_p40_62 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ } t_bn_p40_62 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_63 : SlimCountTreeJ := .split 4 t_bn_p40_61 t_bn_p40_62

private theorem ok_bn_p40_63 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_63 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_61 ok_bn_p40_62

private def t_bn_p40_64 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78670953213796795⟩), (false, ⟨false, 69183893457780294⟩), (false, ⟨false, 68590952223029262⟩), (false, ⟨false, 68294481605653746⟩), (false, ⟨false, 68257422778481806⟩), (false, ⟨false, 68238893364895836⟩), (true, ⟨false, 56922358536099006⟩), (true, ⟨false, 47435298780082505⟩), (true, ⟨false, 42691768902074254⟩), (true, ⟨false, 40320003963070129⟩), (true, ⟨false, 39727062728319097⟩), (true, ⟨false, 39430592110943581⟩), (true, ⟨false, 39282356802255823⟩), (true, ⟨false, 39208239147911944⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p40_64 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_64 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_65 : SlimCountTreeJ := .split 3 t_bn_p40_63 t_bn_p40_64

private theorem ok_bn_p40_65 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_63 ok_bn_p40_64

private def t_bn_p40_66 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))

private theorem ok_bn_p40_66 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_66 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_67 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 6, true⟩) (.split 4 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13650524], [0, 0, 0, 13567247], [0, 0, 0, 13483970], [0, 0, 0, 13400693], [0, 0, 0, 13317416]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 41016047217517036⟩), (false, ⟨false, 39551188388319999⟩), (false, ⟨false, 39459634711495184⟩), (true, ⟨false, 45865078679850289⟩), (true, ⟨false, 42889191941752332⟩), (true, ⟨false, 41401248572703354⟩), (true, ⟨false, 40657276888178865⟩), (true, ⟨false, 40285291045916620⟩), (true, ⟨false, 40192294585351059⟩), (true, ⟨false, 40180670027780363⟩)], [(true, ⟨false, 39897503070706711⟩), (true, ⟨false, 39755919592169885⟩), (true, ⟨false, 39720523722535678⟩), (true, ⟨false, 39711674755127126⟩)], .fast⟩, [], [4], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35156611900728888⟩), (false, ⟨false, 34424182486130369⟩), (false, ⟨false, 34378405647717961⟩), (false, ⟨false, 34366961438114859⟩), (true, ⟨false, 45498044995033427⟩), (true, ⟨false, 40327341964262563⟩), (true, ⟨false, 37741990448877131⟩), (true, ⟨false, 37580405979165541⟩), (true, ⟨false, 37560207920451592⟩), (true, ⟨false, 37550108891094617⟩)], [(true, ⟨false, 37152144015496346⟩), (true, ⟨false, 36953161577697211⟩), (true, ⟨false, 36928288772972319⟩), (true, ⟨false, 36915852370609873⟩), (true, ⟨false, 36909634169428650⟩), (true, ⟨false, 36906525068838038⟩)], (.coupledZero 14)⟩, [], [4], 5, true⟩))))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)))

private theorem ok_bn_p40_67 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_67 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_68 : SlimCountTreeJ := .split 3 t_bn_p40_66 t_bn_p40_67

private theorem ok_bn_p40_68 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 32⟩, uShiftU := ⟨9, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 32⟩, uShiftU := ⟨10, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_66 ok_bn_p40_67

private def t_bn_p40_69 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_69 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ } t_bn_p40_69 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_70 : SlimCountTreeJ := .split 4 t_bn_p40_68 t_bn_p40_69

private theorem ok_bn_p40_70 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_70 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_68 ok_bn_p40_69

private def t_bn_p40_71 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13148750], [0, 0, 0, 12475471], [0, 0, 0, 11802192], [0, 0, 0, 11128912], [0, 0, 0, 10455633]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 13094691], [0, 0, 0, 12430513], [0, 0, 0, 11766334], [0, 0, 0, 11102155], [0, 0, 0, 10437977]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_71 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_71 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_72 : SlimCountTreeJ := .split 3 t_bn_p40_70 t_bn_p40_71

private theorem ok_bn_p40_72 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_72 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_70 ok_bn_p40_71

private def t_bn_p40_73 : SlimCountTreeJ := .split 2 t_bn_p40_65 t_bn_p40_72

private theorem ok_bn_p40_73 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_73 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_65 ok_bn_p40_72

private def t_bn_p40_74 : SlimCountTreeJ := .split 0 t_bn_p40_58 t_bn_p40_73

private theorem ok_bn_p40_74 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_74 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_58 ok_bn_p40_73

private def t_bn_p40_75 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56186155664436183⟩), (false, ⟨false, 39840823705982975⟩), (false, ⟨false, 35754490716369673⟩), (false, ⟨false, 33711324221563022⟩), (false, ⟨false, 32689740974159696⟩), (false, ⟨false, 32434345162308864⟩), (false, ⟨false, 32370496209346156⟩), (false, ⟨false, 32338571732864802⟩), (false, ⟨false, 32322609494624125⟩), (true, ⟨false, 46939216985578002⟩), (true, ⟨false, 30593885027124794⟩), (true, ⟨false, 22421219047898190⟩), (true, ⟨false, 21910427424196527⟩), (true, ⟨false, 21655031612345695⟩), (true, ⟨false, 21527333706420279⟩)], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 64749009616745320⟩), (false, ⟨false, 50135750550603998⟩), (false, ⟨false, 42829121017533337⟩), (false, ⟨false, 41002463634265671⟩), (false, ⟨false, 40089134942631838⟩), (false, ⟨false, 39632470596814922⟩), (false, ⟨false, 39404138423906464⟩), (false, ⟨false, 39375596902292906⟩), (true, ⟨false, 29226518132282644⟩), (true, ⟨false, 14613259066141322⟩), (true, ⟨false, 7306629533070661⟩), (true, ⟨false, 3653314766535330⟩), (true, ⟨false, 2739986074901497⟩), (true, ⟨false, 2511653901993039⟩), (true, ⟨false, 2454570858765924⟩)], [(false, ⟨false, 38893958725064127⟩), (false, ⟨false, 38653139636449737⟩), (false, ⟨false, 38532730092142542⟩), (false, ⟨false, 38472525319988945⟩), (false, ⟨false, 38442422933912146⟩), (false, ⟨false, 38427371740873747⟩), (false, ⟨false, 38419846144354547⟩), (false, ⟨false, 38416083346094947⟩), (false, ⟨false, 38414201946965147⟩), (false, ⟨false, 38413261247400247⟩), (false, ⟨false, 38232588137216648⟩), (false, ⟨false, 38142251582124849⟩), (false, ⟨false, 38097083304578949⟩), (false, ⟨false, 38074499165805999⟩), (false, ⟨false, 38068853131112761⟩), (false, ⟨false, 38066030113766142⟩), (false, ⟨false, 38064618605092833⟩), (false, ⟨false, 38063912850756178⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 51793625811625853⟩), (false, ⟨false, 37737643400633818⟩), (false, ⟨false, 30709652195137800⟩), (false, ⟨false, 27195656592389791⟩), (false, ⟨false, 25438658791015787⟩), (false, ⟨false, 24560159890328785⟩), (false, ⟨false, 24505253709035847⟩), (true, ⟨false, 42181901937402110⟩), (true, ⟨false, 28125919526410075⟩), (true, ⟨false, 21097928320914057⟩), (true, ⟨false, 17583932718166048⟩), (true, ⟨false, 15826934916792044⟩), (true, ⟨false, 14948436016105042⟩), (true, ⟨false, 14728811290933291⟩), (true, ⟨false, 14715084745610056⟩)], [(false, ⟨false, 24093457349338815⟩), (false, ⟨false, 23887559169490299⟩), (false, ⟨false, 23784610079566041⟩), (false, ⟨false, 23733135534603912⟩), (false, ⟨false, 23707398262122847⟩), (false, ⟨false, 23694529625882315⟩), (false, ⟨false, 23688095307762049⟩), (false, ⟨false, 23684878148701916⟩), (false, ⟨false, 23683269569171849⟩), (false, ⟨false, 23682465279406816⟩), (false, ⟨false, 23682063134524299⟩), (false, ⟨false, 23681862062083041⟩), (true, ⟨false, 14392510930514048⟩), (true, ⟨false, 14231224022966044⟩), (true, ⟨false, 14150580569192042⟩), (true, ⟨false, 14110258842305041⟩), (true, ⟨false, 14090097978861540⟩), (true, ⟨false, 14080017547139790⟩), (true, ⟨false, 14074977331278915⟩), (true, ⟨false, 14072457223348477⟩), (true, ⟨false, 14071197169383258⟩), (true, ⟨false, 14070567142400649⟩), (true, ⟨false, 14070252128909344⟩), (true, ⟨false, 14070094622163692⟩), (false, ⟨false, 23681761525862412⟩), (false, ⟨false, 23681711257752097⟩), (false, ⟨false, 23681686123696940⟩), (false, ⟨false, 23681673556669361⟩), (false, ⟨false, 23681667273155572⟩), (false, ⟨false, 23681664131398677⟩), (false, ⟨false, 23681662560520230⟩), (false, ⟨false, 23681661775081006⟩), (false, ⟨false, 23681661382361394⟩), (false, ⟨false, 23681661186001588⟩), (false, ⟨false, 23681661087821685⟩), (false, ⟨false, 23681661038731734⟩), (true, ⟨false, 14070015868790866⟩), (true, ⟨false, 14069976492104453⟩), (true, ⟨false, 14069956803761246⟩), (true, ⟨false, 14069946959589643⟩), (true, ⟨false, 14069942037503841⟩), (true, ⟨false, 14069939576460940⟩), (true, ⟨false, 14069938345939490⟩), (true, ⟨false, 14069937730678765⟩), (true, ⟨false, 14069937423048402⟩), (true, ⟨false, 14069937269233221⟩), (true, ⟨false, 14069937192325630⟩), (true, ⟨false, 14069937153871835⟩)], .emptySharpBox⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 68157963919775228⟩), (false, ⟨false, 53383030398485809⟩), (false, ⟨false, 45995563637841099⟩), (false, ⟨false, 42301830257518744⟩), (false, ⟨false, 40454963567357567⟩), (false, ⟨false, 39531530222276978⟩), (false, ⟨false, 39416101054141904⟩), (false, ⟨false, 39358386470074367⟩), (false, ⟨false, 39329529178040599⟩), (false, ⟨false, 39315100532023715⟩), (true, ⟨false, 29549867042578838⟩), (true, ⟨false, 14774933521289419⟩), (true, ⟨false, 7387466760644709⟩), (true, ⟨false, 3693733380322354⟩), (true, ⟨false, 1846866690161177⟩), (true, ⟨false, 923433345080588⟩), (true, ⟨false, 461716672540294⟩), (true, ⟨false, 432859380506525⟩)], [(false, ⟨false, 38961598704610052⟩), (false, ⟨false, 38784847790903221⟩), (false, ⟨false, 38696472334049805⟩), (false, ⟨false, 38652284605623097⟩), (false, ⟨false, 38630190741409743⟩), (false, ⟨false, 38619143809303066⟩), (false, ⟨false, 38613620343249728⟩), (false, ⟨false, 38610858610223059⟩), (false, ⟨false, 38609477743709724⟩), (false, ⟨false, 38608787310453057⟩), (false, ⟨false, 38608442093824723⟩), (false, ⟨false, 38608269485510556⟩), (true, ⟨false, 216429690253262⟩), (true, ⟨false, 108214845126631⟩), (true, ⟨false, 54107422563315⟩), (true, ⟨false, 27053711281657⟩), (true, ⟨false, 13526855640828⟩), (true, ⟨false, 6763427820414⟩), (true, ⟨false, 3381713910207⟩), (true, ⟨false, 1690856955103⟩), (true, ⟨false, 845428477551⟩), (true, ⟨false, 422714238775⟩), (true, ⟨false, 211357119387⟩), (true, ⟨false, 105678559693⟩), (false, ⟨false, 38608183181353473⟩), (false, ⟨false, 38608140029274931⟩), (false, ⟨false, 38608118453235660⟩), (false, ⟨false, 38608107665216025⟩), (false, ⟨false, 38608102271206207⟩), (false, ⟨false, 38608099574201298⟩), (false, ⟨false, 38608098225698844⟩), (false, ⟨false, 38608097551447617⟩), (false, ⟨false, 38608097214322003⟩), (false, ⟨false, 38608097045759196⟩), (false, ⟨false, 38608096961477793⟩), (false, ⟨false, 38608096919337091⟩), (true, ⟨false, 52839279846⟩), (true, ⟨false, 26419639923⟩), (true, ⟨false, 13209819961⟩), (true, ⟨false, 6604909980⟩), (true, ⟨false, 3302454990⟩), (true, ⟨false, 1651227495⟩), (true, ⟨false, 825613747⟩), (true, ⟨false, 412806873⟩), (true, ⟨false, 206403436⟩), (true, ⟨false, 103201718⟩), (true, ⟨false, 51600859⟩), (true, ⟨false, 25800429⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_75 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_75 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_76 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63578810882441335⟩), (false, ⟨false, 53557981098713443⟩), (false, ⟨false, 48547566206849497⟩), (false, ⟨false, 46042358760917524⟩), (false, ⟨false, 44789755037951537⟩), (false, ⟨false, 44476604107210040⟩), (false, ⟨false, 44437460240867353⟩), (true, ⟨false, 54331872203583154⟩), (true, ⟨false, 34290212636127370⟩), (true, ⟨false, 33037608913161383⟩), (true, ⟨false, 32411307051678390⟩), (true, ⟨false, 32254731586307641⟩), (true, ⟨false, 32176443853622267⟩), (true, ⟨false, 32137299987279580⟩), (true, ⟨false, 32117728054108236⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14165833], [0, 0, 0, 13474622], [0, 0, 0, 12783411], [0, 0, 0, 12092200], [0, 0, 0, 11400988]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59860988965409812⟩), (false, ⟨false, 41771324977525797⟩), (false, ⟨false, 39510116979040295⟩), (false, ⟨false, 38944814979418919⟩), (false, ⟨false, 38662163979608231⟩), (false, ⟨false, 38520838479702887⟩), (true, ⟨false, 50249265091186069⟩), (true, ⟨false, 32159601103302054⟩), (true, ⟨false, 27637185106331050⟩), (true, ⟨false, 27071883106709674⟩), (true, ⟨false, 26789232106898986⟩), (true, ⟨false, 26718569356946314⟩), (true, ⟨false, 26683237981969978⟩)], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75501449709810012⟩), (false, ⟨false, 57054773293503201⟩), (false, ⟨false, 54748938741464849⟩), (false, ⟨false, 53596021465445673⟩), (false, ⟨false, 53307792146440879⟩), (true, ⟨false, 36893352832613622⟩), (true, ⟨false, 18446676416306811⟩), (true, ⟨false, 13835007312230108⟩), (true, ⟨false, 11529172760191756⟩), (true, ⟨false, 10376255484172580⟩), (true, ⟨false, 10232140824670183⟩), (true, ⟨false, 10160083494918984⟩), (true, ⟨false, 10124054830043385⟩)], [(false, ⟨false, 53192950777149906⟩), (false, ⟨false, 53135530092504419⟩), (false, ⟨false, 53106819750181676⟩), (false, ⟨false, 53092464579020304⟩), (false, ⟨false, 53085286993439618⟩), (false, ⟨false, 53081698200649275⟩), (false, ⟨false, 53025160695479537⟩), (false, ⟨false, 53011026319187102⟩), (false, ⟨false, 53003959131040885⟩), (false, ⟨false, 53000425536967776⟩)], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61265532508752110⟩), (false, ⟨false, 43502131880108185⟩), (false, ⟨false, 39061281722947204⟩), (false, ⟨false, 36840856644366713⟩), (false, ⟨false, 36285750374721590⟩), (false, ⟨false, 36268403303795179⟩), (true, ⟨false, 51129270033671523⟩), (true, ⟨false, 33365869405027598⟩), (true, ⟨false, 24484169090705636⟩), (true, ⟨false, 24345392523294355⟩), (true, ⟨false, 24310698381441534⟩), (true, ⟨false, 24293351310515124⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 14268985], [0, 0, 0, 13577773], [0, 0, 0, 12886562], [0, 0, 0, 12195351], [0, 0, 0, 11504140]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71779887886072977⟩), (false, ⟨false, 55346728411577132⟩), (false, ⟨false, 47130148674329209⟩), (false, ⟨false, 46616612440751213⟩), (false, ⟨false, 46359844323962215⟩), (false, ⟨false, 46327748309363590⟩), (true, ⟨false, 32866318948991690⟩), (true, ⟨false, 16433159474495845⟩), (true, ⟨false, 8216579737247922⟩), (true, ⟨false, 6162434802935941⟩), (true, ⟨false, 5135362335779951⟩), (true, ⟨false, 4878594218990953⟩), (true, ⟨false, 4846498204392328⟩), (true, ⟨false, 4830450197093015⟩)], [(false, ⟨false, 45864362098595946⟩), (false, ⟨false, 45632668993212124⟩), (false, ⟨false, 45516822440520213⟩), (false, ⟨false, 45458899164174257⟩), (false, ⟨false, 45429937526001279⟩), (false, ⟨false, 45415456706914790⟩), (false, ⟨false, 45408216297371546⟩), (false, ⟨false, 45404596092599924⟩), (false, ⟨false, 45402785990214113⟩), (false, ⟨false, 45301391973758912⟩), (false, ⟨false, 45250694965531312⟩), (false, ⟨false, 45225346461417512⟩), (false, ⟨false, 45212672209360612⟩), (false, ⟨false, 45206335083332162⟩), (false, ⟨false, 45203166520317937⟩), (false, ⟨false, 45201582238810824⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57590596704909480⟩), (false, ⟨false, 41766487998148501⟩), (false, ⟨false, 33854433644768012⟩), (false, ⟨false, 29898406468077767⟩), (true, ⟨false, 47055610130155187⟩), (true, ⟨false, 31231501423394208⟩), (true, ⟨false, 23319447070013719⟩), (true, ⟨false, 19363419893323474⟩), (true, ⟨false, 18868916496237193⟩), (true, ⟨false, 18621664797694053⟩), (true, ⟨false, 18590758335376160⟩), (true, ⟨false, 18575305104217214⟩)], [(false, ⟨false, 29651154769534626⟩), (false, ⟨false, 29527528920263056⟩), (false, ⟨false, 29465715995627271⟩), (false, ⟨false, 29434809533309378⟩), (false, ⟨false, 29419356302150432⟩), (false, ⟨false, 29411629686570959⟩), (false, ⟨false, 29407766378781222⟩), (false, ⟨false, 29405834724886354⟩), (false, ⟨false, 29404989154712159⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_76 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_76 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_77 : SlimCountTreeJ := .split 3 t_bn_p40_75 t_bn_p40_76

private theorem ok_bn_p40_77 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_75 ok_bn_p40_76

private def t_bn_p40_78 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43188006193217947⟩), (false, ⟨false, 27467876033491414⟩), (false, ⟨false, 19607810953628148⟩), (false, ⟨false, 19116556886136693⟩), (false, ⟨false, 18870929852390966⟩), (false, ⟨false, 18748116335518102⟩), (false, ⟨false, 18717412956299886⟩), (true, ⟨false, 59937366456796238⟩), (true, ⟨false, 44217236297069705⟩), (true, ⟨false, 36357171217206439⟩), (true, ⟨false, 35374663082223530⟩), (true, ⟨false, 35129036048477803⟩), (true, ⟨false, 35006222531604939⟩), (true, ⟨false, 34944815773168507⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 30189856721999712⟩), (false, ⟨false, 15094928360999856⟩), (false, ⟨false, 7547464180499928⟩), (false, ⟨false, 5660598135374946⟩), (false, ⟨false, 5631115853419868⟩), (true, ⟨false, 72935515928014473⟩), (true, ⟨false, 57840587567014617⟩), (true, ⟨false, 50293123386514689⟩), (true, ⟨false, 50057265130874066⟩), (true, ⟨false, 49939336003053754⟩), (true, ⟨false, 49880371439143598⟩), (true, ⟨false, 49865630298166059⟩)], [(true, ⟨false, 49420632104906602⟩), (true, ⟨false, 49198133008276874⟩), (true, ⟨false, 49086883459962010⟩), (true, ⟨false, 49031258685804578⟩), (true, ⟨false, 49017352492265220⟩), (true, ⟨false, 49010399395495541⟩), (true, ⟨false, 49006922847110701⟩), (true, ⟨false, 49005184572918281⟩), (true, ⟨false, 49002128164047722⟩), (true, ⟨false, 49000599959612443⟩)], (.coupledZero 13)⟩, [], [4, 6], 6, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25882858201386921⟩), (false, ⟨false, 12941429100693460⟩), (false, ⟨false, 6470714550346730⟩), (false, ⟨false, 3235357275173365⟩), (false, ⟨false, 1617678637586682⟩), (false, ⟨false, 808839318793341⟩), (false, ⟨false, 707734403944173⟩), (false, ⟨false, 657181946519589⟩), (true, ⟨false, 68092669547641042⟩), (true, ⟨false, 55151240446947581⟩), (true, ⟨false, 48680525896600851⟩), (true, ⟨false, 45445168621427486⟩), (true, ⟨false, 43827489983840803⟩), (true, ⟨false, 43423070324444132⟩), (true, ⟨false, 43220860494745797⟩), (true, ⟨false, 43119755579896629⟩), (true, ⟨false, 43069203122472045⟩)], [(false, ⟨false, 328590973259794⟩), (false, ⟨false, 164295486629897⟩), (false, ⟨false, 82147743314948⟩), (false, ⟨false, 41073871657474⟩), (false, ⟨false, 20536935828737⟩), (false, ⟨false, 10268467914368⟩), (false, ⟨false, 5134233957184⟩), (false, ⟨false, 2567116978592⟩), (false, ⟨false, 1283558489296⟩), (false, ⟨false, 641779244648⟩), (false, ⟨false, 320889622324⟩), (false, ⟨false, 160444811162⟩), (true, ⟨false, 42639507234363083⟩), (true, ⟨false, 42424659290308602⟩), (true, ⟨false, 42317235318281361⟩), (true, ⟨false, 42263523332267741⟩), (true, ⟨false, 42236667339260931⟩), (true, ⟨false, 42223239342757526⟩), (true, ⟨false, 42216525344505823⟩), (true, ⟨false, 42213168345379972⟩), (true, ⟨false, 42211489845817046⟩), (true, ⟨false, 42210650596035583⟩), (true, ⟨false, 42210230971144852⟩), (true, ⟨false, 42210021158699486⟩), (false, ⟨false, 80222405581⟩), (false, ⟨false, 40111202790⟩), (false, ⟨false, 20055601395⟩), (false, ⟨false, 10027800697⟩), (false, ⟨false, 5013900348⟩), (false, ⟨false, 2506950174⟩), (false, ⟨false, 1253475087⟩), (false, ⟨false, 626737543⟩), (false, ⟨false, 313368771⟩), (false, ⟨false, 156684385⟩), (false, ⟨false, 78342192⟩), (false, ⟨false, 39171096⟩), (true, ⟨false, 42209916252476803⟩), (true, ⟨false, 42209863799365462⟩), (true, ⟨false, 42209837572809791⟩), (true, ⟨false, 42209824459531956⟩), (true, ⟨false, 42209817902893038⟩), (true, ⟨false, 42209814624573579⟩), (true, ⟨false, 42209812985413850⟩), (true, ⟨false, 42209812165833985⟩), (true, ⟨false, 42209811756044053⟩), (true, ⟨false, 42209811551149087⟩), (true, ⟨false, 42209811448701604⟩), (true, ⟨false, 42209811397477862⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p40_78 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_78 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_79 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50580661411223099⟩), (false, ⟨false, 31164203642493990⟩), (false, ⟨false, 29950675031948420⟩), (false, ⟨false, 29798983955630223⟩), (true, ⟨false, 67330021674801390⟩), (true, ⟨false, 47913563906072281⟩), (true, ⟨false, 46700035295526711⟩), (true, ⟨false, 46396653142890318⟩), (true, ⟨false, 46244962066572122⟩), (true, ⟨false, 46207039297492573⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 10431339], [0, 0, 0, 9917447], [0, 0, 0, 9403555], [0, 0, 0, 8889662], [0, 0, 0, 8375770]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9919971], [0, 0, 0, 9406079], [0, 0, 0, 8892187], [0, 0, 0, 8378294], [0, 0, 0, 7864402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 46905605160290345⟩), (false, ⟨false, 29373217827555617⟩), (false, ⟨false, 24990120994371935⟩), (false, ⟨false, 24853149218334944⟩), (false, ⟨false, 24818906274325696⟩), (true, ⟨false, 63204648896305535⟩), (true, ⟨false, 45672261563570807⟩), (true, ⟨false, 41289164730387125⟩), (true, ⟨false, 40741277626239164⟩)], [], (.coupledZero 13)⟩, [], [4], 7, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9876105], [0, 0, 0, 9368843], [0, 0, 0, 8861582], [0, 0, 0, 8354321], [0, 0, 0, 7847059]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 47029615307694207⟩), (false, ⟨false, 29949490466713168⟩), (false, ⟨false, 21409428046222648⟩), (false, ⟨false, 21342708808562565⟩), (false, ⟨false, 21309349189732524⟩), (true, ⟨false, 65365187234729427⟩), (true, ⟨false, 48285062393748388⟩), (true, ⟨false, 39744999973257868⟩), (true, ⟨false, 39211246071977210⟩), (true, ⟨false, 39144526834317127⟩), (true, ⟨false, 39111167215487086⟩), (true, ⟨false, 39094487406072065⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 43401305523745982⟩), (false, ⟨false, 28186247584719871⟩), (false, ⟨false, 20578718615206816⟩), (false, ⟨false, 16774954130450288⟩), (false, ⟨false, 16299483569855722⟩), (false, ⟨false, 16061748289558439⟩), (false, ⟨false, 15942880649409797⟩), (false, ⟨false, 15883446829335476⟩), (false, ⟨false, 15853729919298316⟩), (false, ⟨false, 15838871464279736⟩), (true, ⟨false, 61244901311318684⟩), (true, ⟨false, 46029843372292573⟩), (true, ⟨false, 38422314402779518⟩), (true, ⟨false, 34618549918022990⟩), (true, ⟨false, 33667608796833858⟩), (true, ⟨false, 33429873516536575⟩), (true, ⟨false, 33311005876387933⟩)], [(false, ⟨false, 15480411236956489⟩), (false, ⟨false, 15301181123294865⟩), (false, ⟨false, 15256373594879459⟩), (false, ⟨false, 15233969830671756⟩), (false, ⟨false, 15222767948567904⟩), (false, ⟨false, 15217167007515978⟩), (false, ⟨false, 15214366536990015⟩), (false, ⟨false, 15212966301727034⟩), (false, ⟨false, 15212266184095543⟩), (true, ⟨false, 33154992098692841⟩), (true, ⟨false, 33076985209845295⟩), (true, ⟨false, 33037981765421522⟩), (true, ⟨false, 33028230904315578⟩), (true, ⟨false, 33025793189039092⟩), (true, ⟨false, 33025183760219970⟩), (false, ⟨false, 15177249363183015⟩), (false, ⟨false, 15159740952726751⟩), (false, ⟨false, 15150986747498619⟩), (false, ⟨false, 15146609644884553⟩), (false, ⟨false, 15144421093577520⟩), (false, ⟨false, 15143326817924003⟩), (false, ⟨false, 15142779680097245⟩), (true, ⟨false, 33007915023290645⟩), (true, ⟨false, 33003597839058314⟩), (true, ⟨false, 33001439246942148⟩), (true, ⟨false, 33000359950884065⟩), (true, ⟨false, 32999820302855024⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward)))

private theorem ok_bn_p40_79 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_79 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_80 : SlimCountTreeJ := .split 3 t_bn_p40_78 t_bn_p40_79

private theorem ok_bn_p40_80 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_80 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_78 ok_bn_p40_79

private def t_bn_p40_81 : SlimCountTreeJ := .split 2 t_bn_p40_77 t_bn_p40_80

private theorem ok_bn_p40_81 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_77 ok_bn_p40_80

private def t_bn_p40_82 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 61126251758544599⟩), (false, ⟨false, 54949245736666828⟩), (false, ⟨false, 51860742725727943⟩), (false, ⟨false, 50316491220258500⟩), (false, ⟨false, 50268233360712579⟩), (false, ⟨false, 50256168895826099⟩), (true, ⟨false, 24708024087511081⟩), (true, ⟨false, 21619521076572195⟩), (true, ⟨false, 21233458200204834⟩), (true, ⟨false, 21040426762021153⟩), (true, ⟨false, 21028362297134673⟩)], [(false, ⟨false, 50153856578370832⟩), (false, ⟨false, 50128278499007015⟩), (false, ⟨false, 50115489459325107⟩), (false, ⟨false, 50109094939484153⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 47302286689494123⟩), (false, ⟨false, 46975076287444351⟩), (false, ⟨false, 46811471086419465⟩), (true, ⟨false, 20941465731185381⟩), (true, ⟨false, 18323782514787208⟩), (true, ⟨false, 17014940906588121⟩), (true, ⟨false, 16360520102488578⟩), (true, ⟨false, 16033309700438806⟩), (true, ⟨false, 15869704499413920⟩), (true, ⟨false, 15787901898901477⟩), (true, ⟨false, 15747000598645256⟩)], [(false, ⟨false, 46491929678167734⟩), (false, ⟨false, 46332158974041869⟩), (false, ⟨false, 46252273621978936⟩), (false, ⟨false, 46212330945947470⟩), (false, ⟨false, 46202345276939603⟩), (false, ⟨false, 46197352442435670⟩)], (.coupledZero 13)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p40_82 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_82 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_83 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55774092381575715⟩), (false, ⟨false, 39822651740468268⟩), (false, ⟨false, 35834791580191406⟩), (false, ⟨false, 33840861500052975⟩), (false, ⟨false, 32843896459983760⟩), (false, ⟨false, 32345413939949152⟩), (false, ⟨false, 32096172679931848⟩), (false, ⟨false, 31971552049923196⟩), (false, ⟨false, 31955974471172114⟩), (true, ⟨false, 45798266905758720⟩), (true, ⟨false, 29846826264651273⟩), (true, ⟨false, 21871105944097550⟩), (true, ⟨false, 20874140904028334⟩), (true, ⟨false, 20624899644011030⟩), (true, ⟨false, 20609322065259948⟩)], [], (.coupledZero 11)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 64197750646674791⟩), (false, ⟨false, 50147037043795878⟩), (false, ⟨false, 43121680242356422⟩), (false, ⟨false, 39609001841636694⟩), (false, ⟨false, 37852662641276830⟩), (false, ⟨false, 37742891441254338⟩), (false, ⟨false, 37688005841243092⟩), (true, ⟨false, 28101427205757825⟩), (true, ⟨false, 14050713602878912⟩), (true, ⟨false, 7025356801439456⟩), (true, ⟨false, 3512678400719728⟩), (true, ⟨false, 1756339200359864⟩), (true, ⟨false, 1317254400269898⟩), (true, ⟨false, 1097712000224915⟩), (true, ⟨false, 1042826400213669⟩), (true, ⟨false, 1015383600208046⟩), (true, ⟨false, 1001662200205234⟩)], [(false, ⟨false, 36892164641080029⟩), (false, ⟨false, 36494244040998497⟩), (false, ⟨false, 36295283740957731⟩), (false, ⟨false, 36195803590937348⟩), (false, ⟨false, 36146063515927157⟩), (false, ⟨false, 36121193478422061⟩), (false, ⟨false, 36108758459669513⟩), (false, ⟨false, 36102540950293239⟩), (false, ⟨false, 36099432195605102⟩), (false, ⟨false, 36097877818261034⟩), (false, ⟨false, 36097100629589000⟩), (false, ⟨false, 36096712035252983⟩), (true, ⟨false, 500831100102617⟩), (true, ⟨false, 250415550051308⟩), (true, ⟨false, 125207775025654⟩), (true, ⟨false, 62603887512827⟩), (true, ⟨false, 31301943756413⟩), (true, ⟨false, 15650971878206⟩), (true, ⟨false, 7825485939103⟩), (true, ⟨false, 3912742969551⟩), (true, ⟨false, 1956371484775⟩), (true, ⟨false, 978185742387⟩), (true, ⟨false, 489092871193⟩), (true, ⟨false, 244546435596⟩), (false, ⟨false, 36096517738084974⟩), (false, ⟨false, 36096420589500970⟩), (false, ⟨false, 36096372015208968⟩), (false, ⟨false, 36096347728062967⟩), (false, ⟨false, 36096335584489966⟩), (false, ⟨false, 36096329512703466⟩), (false, ⟨false, 36096326476810216⟩), (false, ⟨false, 36096324958863591⟩), (false, ⟨false, 36096324199890278⟩), (false, ⟨false, 36096323820403622⟩), (false, ⟨false, 36096323630660294⟩), (false, ⟨false, 36096323535788630⟩), (true, ⟨false, 122273217798⟩), (true, ⟨false, 61136608899⟩), (true, ⟨false, 30568304449⟩), (true, ⟨false, 15284152224⟩), (true, ⟨false, 7642076112⟩), (true, ⟨false, 3821038056⟩), (true, ⟨false, 1910519028⟩), (true, ⟨false, 955259514⟩), (true, ⟨false, 477629757⟩), (true, ⟨false, 238814878⟩), (true, ⟨false, 119407439⟩), (true, ⟨false, 59703719⟩)], .emptySharpBox⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_83 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_83 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_84 : SlimCountTreeJ := .split 3 t_bn_p40_82 t_bn_p40_83

private theorem ok_bn_p40_84 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_84 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_82 ok_bn_p40_83

private def t_bn_p40_85 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 21972882437955555⟩), (false, ⟨false, 21606667730656295⟩), (false, ⟨false, 21423560377006665⟩), (false, ⟨false, 21332006700181850⟩), (false, ⟨false, 21320562490578748⟩), (true, ⟨false, 44605470167141424⟩), (true, ⟨false, 40316489416745819⟩), (true, ⟨false, 39244244229146917⟩), (true, ⟨false, 38976182932247191⟩), (true, ⟨false, 38942675270134725⟩), (true, ⟨false, 38925921439078492⟩)], [(true, ⟨false, 38208648046983524⟩), (true, ⟨false, 38118988872971653⟩), (true, ⟨false, 38074159285965717⟩), (true, ⟨false, 38062951889214233⟩), (true, ⟨false, 38060150040026362⟩)], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupled 11 ⟨[0, 0, 3429793], [0, 0, 3389757], [0, 0, 3349721], [0, 0, 3309685], [0, 0, 3269648]⟩)⟩, [], [4], 2, true⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_85 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_85 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_86 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 2 (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 17578305950364444⟩), (false, ⟨false, 16113447121167407⟩), (false, ⟨false, 15747232413868147⟩), (false, ⟨false, 15741510309066596⟩), (true, ⟨false, 43292824262598325⟩), (true, ⟨false, 36676795500345884⟩), (true, ⟨false, 35849791905064328⟩), (true, ⟨false, 35436290107423550⟩), (true, ⟨false, 35229539208603161⟩), (true, ⟨false, 35126163759192967⟩), (true, ⟨false, 35074476034487870⟩)], [(true, ⟨false, 34447762372438566⟩), (true, ⟨false, 34291083956926240⟩), (true, ⟨false, 34212744749170077⟩), (true, ⟨false, 34173575145291995⟩), (true, ⟨false, 34153990343352954⟩), (true, ⟨false, 34144197942383434⟩), (true, ⟨false, 34139301741898674⟩), (true, ⟨false, 34136853641656294⟩), (true, ⟨false, 34135629591535104⟩), (false, ⟨false, 15710083436601828⟩), (false, ⟨false, 15694370000369444⟩), (false, ⟨false, 15686513282253252⟩), (false, ⟨false, 15685531192488728⟩), (true, ⟨false, 34103794725492591⟩), (true, ⟨false, 34095836008981962⟩), (true, ⟨false, 34091856650726648⟩), (true, ⟨false, 34089866971598991⟩), (true, ⟨false, 34088872132035162⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_86 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_86 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_87 : SlimCountTreeJ := .split 1 t_bn_p40_85 t_bn_p40_86

private theorem ok_bn_p40_87 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_87 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_85 ok_bn_p40_86

private def t_bn_p40_88 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9916459], [0, 0, 0, 9415899], [0, 0, 0, 8915338], [0, 0, 0, 8414778], [0, 0, 0, 7914218]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9833547], [0, 0, 0, 9332986], [0, 0, 0, 8832426], [0, 0, 0, 8331866], [0, 0, 0, 7831306]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 25562428552047054⟩), (false, ⟨false, 12781214276023527⟩), (false, ⟨false, 6390607138011763⟩), (false, ⟨false, 3195303569005881⟩), (false, ⟨false, 1597651784502940⟩), (false, ⟨false, 1497798547971506⟩), (false, ⟨false, 1472835238838647⟩), (false, ⟨false, 1460353584272218⟩), (true, ⟨false, 66736749300385562⟩), (true, ⟨false, 53955535024362035⟩), (true, ⟨false, 47564927886350271⟩), (true, ⟨false, 44369624317344389⟩), (true, ⟨false, 43570798425092918⟩), (true, ⟨false, 43171385478967183⟩), (true, ⟨false, 43071532242435749⟩)], [(false, ⟨false, 1095265188204163⟩), (false, ⟨false, 1003993089187149⟩), (false, ⟨false, 981175064432895⟩), (false, ⟨false, 969766052055768⟩), (false, ⟨false, 966913798961486⟩), (false, ⟨false, 965487672414345⟩), (false, ⟨false, 964774609140775⟩), (true, ⟨false, 42597229368911438⟩), (true, ⟨false, 42360077932149283⟩), (true, ⟨false, 42241502213768205⟩), (true, ⟨false, 42182214354577666⟩), (true, ⟨false, 42152570424982397⟩), (true, ⟨false, 42137748460184762⟩), (true, ⟨false, 42130337477785945⟩), (true, ⟨false, 42126631986586536⟩), (true, ⟨false, 42124779240986832⟩), (true, ⟨false, 42123852868186980⟩), (true, ⟨false, 42123389681787054⟩), (false, ⟨false, 844177782998178⟩), (false, ⟨false, 783879369926879⟩), (false, ⟨false, 753730163391230⟩), (false, ⟨false, 738655560123405⟩), (false, ⟨false, 737713397419166⟩), (false, ⟨false, 737242316067046⟩), (false, ⟨false, 737006775390986⟩), (true, ⟨false, 42004756065105985⟩), (true, ⟨false, 41945439256765451⟩), (true, ⟨false, 41915780852595184⟩), (true, ⟨false, 41900951650510050⟩), (true, ⟨false, 41893537049467483⟩), (true, ⟨false, 41889829748946200⟩), (true, ⟨false, 41887976098685558⟩), (true, ⟨false, 41887049273555237⟩), (true, ⟨false, 41886585860990077⟩), (true, ⟨false, 41886354154707497⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_88 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_88 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_89 : SlimCountTreeJ := .split 3 t_bn_p40_87 t_bn_p40_88

private theorem ok_bn_p40_89 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_89 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_87 ok_bn_p40_88

private def t_bn_p40_90 : SlimCountTreeJ := .split 2 t_bn_p40_84 t_bn_p40_89

private theorem ok_bn_p40_90 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_90 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_84 ok_bn_p40_89

private def t_bn_p40_91 : SlimCountTreeJ := .split 0 t_bn_p40_81 t_bn_p40_90

private theorem ok_bn_p40_91 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_91 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_81 ok_bn_p40_90

private def t_bn_p40_92 : SlimCountTreeJ := .split 1 t_bn_p40_74 t_bn_p40_91

private theorem ok_bn_p40_92 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_92 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_74 ok_bn_p40_91

private def t_bn_p40_93 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_93 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_93 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_94 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1145197], [0, 0, 0, 1562089], [0, 0, 0, 1978980], [0, 0, 0, 2395871], [0, 0, 0, 2812763]⟩) (.active ⟨[0, 0, 0, 2101223], [0, 0, 0, 1684331], [0, 0, 0, 1267440], [0, 0, 0, 850549], [0, 0, 0, 433657]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 962239], [0, 0, 0, 1582129], [0, 0, 0, 2202018], [0, 0, 0, 2821907], [0, 0, 0, 3441796]⟩) (.active ⟨[0, 0, 0, 2284181], [0, 0, 0, 1664291], [0, 0, 0, 1044402], [0, 0, 0, 424513], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1266623], [0, 0, 0, 2098247], [0, 0, 0, 2929871], [0, 0, 0, 3761495], [0, 0, 0, 4593120]⟩) (.active ⟨[0, 0, 0, 1970506], [0, 0, 0, 1138881], [0, 0, 0, 307257], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)))))

private theorem ok_bn_p40_94 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_94 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_95 : SlimCountTreeJ := .split 3 t_bn_p40_93 t_bn_p40_94

private theorem ok_bn_p40_95 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_95 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_93 ok_bn_p40_94

private def t_bn_p40_96 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10388174], [0, 0, 0, 9696962], [0, 0, 0, 9005751], [0, 0, 0, 8314540], [0, 0, 0, 7623329]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88431268651154705⟩), (false, ⟨false, 73692723875962254⟩), (false, ⟨false, 71850405779063197⟩), (false, ⟨false, 70929246730613669⟩), (false, ⟨false, 70698956968501287⟩), (false, ⟨false, 70641384527973191⟩), (true, ⟨false, 111148908384853368⟩), (true, ⟨false, 103779635997257142⟩), (true, ⟨false, 101937317900358085⟩), (true, ⟨false, 101016158851908557⟩), (true, ⟨false, 100555579327683793⟩), (true, ⟨false, 100440434446627602⟩)], [(true, ⟨false, 100421459154949640⟩)], (.coupledZero 14)⟩, [], [4, 6], 7, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81751341155199276⟩), (false, ⟨false, 68126117629332730⟩), (false, ⟨false, 64719811747866093⟩), (false, ⟨false, 63868235277499434⟩), (false, ⟨false, 63442447042316104⟩), (false, ⟨false, 63389223512918187⟩), (true, ⟨false, 107516139197132406⟩), (true, ⟨false, 100703527434199133⟩), (true, ⟨false, 97297221552732496⟩), (true, ⟨false, 96445645082365837⟩), (true, ⟨false, 96339198023570004⟩), (true, ⟨false, 96312586258871046⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5941929], [0, 0, 0, 5428037], [0, 0, 0, 4914144], [0, 0, 0, 4400252], [0, 0, 0, 3886360]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81994218386466033⟩), (false, ⟨false, 68328515322055027⟩), (false, ⟨false, 64912089555952275⟩), (false, ⟨false, 64485036335189431⟩), (false, ⟨false, 64271509724808009⟩), (false, ⟨false, 64218128072212653⟩), (false, ⟨false, 64191437245914975⟩), (true, ⟨false, 107435180120043487⟩), (true, ⟨false, 100602328587837984⟩), (true, ⟨false, 97185902821735232⟩), (true, ⟨false, 96972376211353810⟩), (true, ⟨false, 96918994558758454⟩), (true, ⟨false, 96892303732460776⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5890418], [0, 0, 0, 5383157], [0, 0, 0, 4875896], [0, 0, 0, 4368634], [0, 0, 0, 3861373]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_96 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_96 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_97 : SlimCountTreeJ := .split 2 t_bn_p40_95 t_bn_p40_96

private theorem ok_bn_p40_97 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_97 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_95 ok_bn_p40_96

private def t_bn_p40_98 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4, 6], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_98 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_98 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_99 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1239433], [0, 0, 0, 2068630], [0, 0, 0, 2897826], [0, 0, 0, 3727022], [0, 0, 0, 4556219]⟩) (.active ⟨[0, 0, 0, 1988687], [0, 0, 0, 1159491], [0, 0, 0, 330294], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1286738], [0, 0, 0, 2113240], [0, 0, 0, 2939742], [0, 0, 0, 3766244], [0, 0, 0, 4592746]⟩) (.active ⟨[0, 0, 0, 1932655], [0, 0, 0, 1106153], [0, 0, 0, 279650], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_99 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_99 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_100 : SlimCountTreeJ := .split 3 t_bn_p40_98 t_bn_p40_99

private theorem ok_bn_p40_100 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_100 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_98 ok_bn_p40_99

private def t_bn_p40_101 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 82168080116742605⟩), (false, ⟨false, 68473400097285504⟩), (false, ⟨false, 65049730092421228⟩), (false, ⟨false, 64942740404769219⟩), (false, ⟨false, 64889245560943214⟩), (true, ⟨false, 107292596139346484⟩), (true, ⟨false, 100445256129617933⟩), (true, ⟨false, 98733421127185795⟩), (true, ⟨false, 97877503625969726⟩), (true, ⟨false, 97449544875361692⟩), (true, ⟨false, 97396050031535687⟩), (true, ⟨false, 97369302609622685⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 1898008], [0, 0, 0, 2727204], [0, 0, 0, 3556401], [0, 0, 0, 4385597], [0, 0, 0, 5159168]⟩) (.active ⟨[0, 0, 0, 1330112], [0, 0, 0, 500916], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1062453], [0, 0, 0, 1676930], [0, 0, 0, 2291406], [0, 0, 0, 2905883], [0, 0, 0, 3520359]⟩) (.active ⟨[0, 0, 0, 2156939], [0, 0, 0, 1542463], [0, 0, 0, 927986], [0, 0, 0, 313510], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_101 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_101 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_102 : SlimCountTreeJ := .split 2 t_bn_p40_100 t_bn_p40_101

private theorem ok_bn_p40_102 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_102 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_100 ok_bn_p40_101

private def t_bn_p40_103 : SlimCountTreeJ := .split 0 t_bn_p40_97 t_bn_p40_102

private theorem ok_bn_p40_103 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_103 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_97 ok_bn_p40_102

private def t_bn_p40_104 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 404319], [0, 0, 0, 1238102]⟩) (.active ⟨[0, 0, 0, 5322050], [0, 0, 0, 4488267], [0, 0, 0, 3654485], [0, 0, 0, 2820702], [0, 0, 0, 1986920]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66808146313824258⟩), (false, ⟨false, 55979982672250635⟩), (false, ⟨false, 50565900851463823⟩), (false, ⟨false, 49889140623865471⟩), (false, ⟨false, 49719950566965883⟩), (false, ⟨false, 49677653052740986⟩), (false, ⟨false, 49656504295628537⟩), (true, ⟨false, 57561207634966077⟩), (true, ⟨false, 46733043993392454⟩), (true, ⟨false, 41318962172605642⟩), (true, ⟨false, 38611921262212236⟩), (true, ⟨false, 37258400807015533⟩), (true, ⟨false, 36920020693216357⟩), (true, ⟨false, 36835425664766563⟩), (true, ⟨false, 36793128150541666⟩), (true, ⟨false, 36771979393429217⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11356342], [0, 0, 0, 11010737], [0, 0, 0, 10665131], [0, 0, 0, 10319525], [0, 0, 0, 9973920]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69077056620675455⟩), (false, ⟨false, 57681665402389033⟩), (false, ⟨false, 54832817597817427⟩), (false, ⟨false, 53408393695531624⟩), (false, ⟨false, 53319367201638761⟩), (false, ⟨false, 53297110578165545⟩), (true, ⟨false, 59830117941817274⟩), (true, ⟨false, 48434726723530852⟩), (true, ⟨false, 42737031114387641⟩), (true, ⟨false, 41312607212101838⟩), (true, ⟨false, 40600395260958936⟩), (true, ⟨false, 40244289285387485⟩), (true, ⟨false, 40066236297601760⟩), (true, ⟨false, 40021723050655328⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9942747], [0, 0, 0, 9597141], [0, 0, 0, 9251535], [0, 0, 0, 8905930], [0, 0, 0, 8560324]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63428565948032389⟩), (false, ⟨false, 53491839708434737⟩), (false, ⟨false, 48523476588635911⟩), (false, ⟨false, 46039295028736498⟩), (false, ⟨false, 44797204248786792⟩), (false, ⟨false, 44486681553799365⟩), (false, ⟨false, 44409050880052508⟩), (false, ⟨false, 44370235543179080⟩), (true, ⟨false, 53816842073808646⟩), (true, ⟨false, 33943389594613343⟩), (true, ⟨false, 32701298814663636⟩), (true, ⟨false, 32080253424688783⟩), (true, ⟨false, 31769730729701356⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66685406534475366⟩), (false, ⟨false, 55934470148266970⟩), (false, ⟨false, 50559001955162772⟩), (false, ⟨false, 49887068431024747⟩), (false, ⟨false, 49719085049990240⟩), (false, ⟨false, 49635093359472987⟩), (true, ⟨false, 57073682660251623⟩), (true, ⟨false, 46322746274043227⟩), (true, ⟨false, 40947278080939029⟩), (true, ⟨false, 38259543984386930⟩), (true, ⟨false, 36915676936110880⟩), (true, ⟨false, 36579710174041867⟩), (true, ⟨false, 36495718483524614⟩), (true, ⟨false, 36474720560895300⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13618460], [0, 0, 0, 13148578], [0, 0, 0, 12678695], [0, 0, 0, 12208813], [0, 0, 0, 11738931]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 6, true⟩)))))

private theorem ok_bn_p40_104 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_104 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_105 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 114177], [0, 0, 0, 531069], [0, 0, 0, 947960], [0, 0, 0, 1364851]⟩) (.active ⟨[0, 0, 0, 3506571], [0, 0, 0, 3089680], [0, 0, 0, 2672788], [0, 0, 0, 2255897], [0, 0, 0, 1839006]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64472328586335966⟩), (false, ⟨false, 45105529918900113⟩), (false, ⟨false, 42684680085470631⟩), (false, ⟨false, 42079467627113260⟩), (false, ⟨false, 41776861397934575⟩), (false, ⟨false, 41625558283345232⟩), (false, ⟨false, 41606645394021564⟩), (true, ⟨false, 54336066111255379⟩), (true, ⟨false, 34969267443819526⟩), (true, ⟨false, 30127567776960563⟩), (true, ⟨false, 29522355318603192⟩), (true, ⟨false, 29219749089424507⟩), (true, ⟨false, 29068445974835164⟩), (true, ⟨false, 28992794417540493⟩), (true, ⟨false, 28973881528216825⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11459242], [0, 0, 0, 11113636], [0, 0, 0, 10768030], [0, 0, 0, 10422425], [0, 0, 0, 10076819]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66600835794135651⟩), (false, ⟨false, 46196291584217299⟩), (false, ⟨false, 44921007571097402⟩), (false, ⟨false, 44602186567817427⟩), (false, ⟨false, 44582260255112428⟩), (true, ⟨false, 56446927081984307⟩), (true, ⟨false, 36042382872065955⟩), (true, ⟨false, 33491814845826161⟩), (true, ⟨false, 32216530832706264⟩), (true, ⟨false, 31578888826146315⟩), (true, ⟨false, 31499183575326321⟩), (true, ⟨false, 31459330949916324⟩), (true, ⟨false, 31439404637211326⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 13827524], [0, 0, 0, 13351500], [0, 0, 0, 12875476], [0, 0, 0, 12399451], [0, 0, 0, 11923427]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65357529355713458⟩), (false, ⟨false, 46133101468394866⟩), (false, ⟨false, 41326994496565218⟩), (false, ⟨false, 40726231125086512⟩), (false, ⟨false, 40425849439347159⟩), (false, ⟨false, 40275658596477482⟩), (true, ⟨false, 54760527677220114⟩), (true, ⟨false, 35536099789901522⟩), (true, ⟨false, 30729992818071874⟩), (true, ⟨false, 28326939332157050⟩), (true, ⟨false, 27726175960678344⟩), (true, ⟨false, 27425794274938991⟩)], [], (.normalized 12 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78557729062410567⟩), (false, ⟨false, 58735648999745927⟩), (false, ⟨false, 58580788999256359⟩), (false, ⟨false, 58542073999133967⟩), (true, ⟨false, 39644160125329280⟩), (true, ⟨false, 19822080062664640⟩), (true, ⟨false, 14866560046998480⟩), (true, ⟨false, 14247120045040210⟩), (true, ⟨false, 13937400044061075⟩), (true, ⟨false, 13859970043816291⟩)], [(false, ⟨false, 58537281883640301⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 386313], [0, 0, 0, 1217938], [0, 0, 0, 2049562]⟩) (.active ⟨[0, 0, 0, 4471702], [0, 0, 0, 3640078], [0, 0, 0, 2808454], [0, 0, 0, 1976830], [0, 0, 0, 1145205]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 61134206287982740⟩), (false, ⟨false, 43538292789685131⟩), (false, ⟨false, 39139314415110729⟩), (false, ⟨false, 36939825227823528⟩), (false, ⟨false, 36389952931001727⟩), (false, ⟨false, 36252484856796277⟩), (false, ⟨false, 36235301347520595⟩), (true, ⟨false, 50599219713228447⟩), (true, ⟨false, 33003306214930838⟩), (true, ⟨false, 24205349465782034⟩), (true, ⟨false, 23930413317371133⟩)], [], (.coupledZero 13)⟩, [], [3], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64368437881247070⟩), (false, ⟨false, 45155408586317296⟩), (false, ⟨false, 42753779924451074⟩), (false, ⟨false, 42153372758984518⟩), (false, ⟨false, 41853169176251240⟩), (false, ⟨false, 41703067384884601⟩), (false, ⟨false, 41628016489201282⟩), (false, ⟨false, 41609253765280452⟩), (true, ⟨false, 53833451306492777⟩), (true, ⟨false, 34620422011563003⟩), (true, ⟨false, 29817164687830559⟩), (true, ⟨false, 29216757522364003⟩), (true, ⟨false, 28916553939630725⟩), (true, ⟨false, 28766452148264086⟩), (true, ⟨false, 28691401252580767⟩), (true, ⟨false, 28653875804739107⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9989103], [0, 0, 0, 9647957], [0, 0, 0, 9306810], [0, 0, 0, 8965664], [0, 0, 0, 8624518]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)))))

private theorem ok_bn_p40_105 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_105 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_106 : SlimCountTreeJ := .split 1 t_bn_p40_104 t_bn_p40_105

private theorem ok_bn_p40_106 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_106 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_104 ok_bn_p40_105

private def t_bn_p40_107 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 82075206091893690⟩), (false, ⟨false, 70367213974243930⟩), (false, ⟨false, 70275745285824791⟩), (false, ⟨false, 70230010941615221⟩), (true, ⟨false, 46831968470599039⟩), (true, ⟨false, 35123976352949279⟩), (true, ⟨false, 29269980294124399⟩), (true, ⟨false, 26342982264711959⟩), (true, ⟨false, 25977107511035404⟩), (true, ⟨false, 25885638822616265⟩), (true, ⟨false, 25839904478406695⟩), (true, ⟨false, 25817037306301910⟩)], [(false, ⟨false, 70221469248910064⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 1917158], [0, 0, 0, 2334049], [0, 0, 0, 2750940], [0, 0, 0, 3167832], [0, 0, 0, 3584723]⟩) (.active ⟨[0, 0, 0, 1307864], [0, 0, 0, 890972], [0, 0, 0, 474081], [0, 0, 0, 57190], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2905667], [0, 0, 0, 3322558], [0, 0, 0, 3739450], [0, 0, 0, 4156341], [0, 0, 0, 4573232]⟩) (.active ⟨[0, 0, 0, 319354], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 69077056620675455⟩), (false, ⟨false, 57681665402389033⟩), (false, ⟨false, 54832817597817427⟩), (false, ⟨false, 53408393695531624⟩), (false, ⟨false, 53319367201638761⟩), (false, ⟨false, 53297110578165545⟩), (true, ⟨false, 59830117941817274⟩), (true, ⟨false, 48434726723530852⟩), (true, ⟨false, 42737031114387641⟩), (true, ⟨false, 41312607212101838⟩), (true, ⟨false, 40600395260958936⟩), (true, ⟨false, 40244289285387485⟩), (true, ⟨false, 40066236297601760⟩), (true, ⟨false, 40021723050655328⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8560324], [0, 0, 0, 8214718], [0, 0, 0, 7869113], [0, 0, 0, 7523507], [0, 0, 0, 7177902]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2282842], [0, 0, 0, 2592787], [0, 0, 0, 2902731], [0, 0, 0, 3212676], [0, 0, 0, 3522620]⟩) (.active ⟨[0, 0, 0, 942179], [0, 0, 0, 632235], [0, 0, 0, 322290], [0, 0, 0, 12346], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1212454], [0, 0, 0, 1628266], [0, 0, 0, 2044078], [0, 0, 0, 2459890], [0, 0, 0, 2875703]⟩) (.active ⟨[0, 0, 0, 2003377], [0, 0, 0, 1587565], [0, 0, 0, 1171753], [0, 0, 0, 755941], [0, 0, 0, 340129]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 2875703], [0, 0, 0, 3291515], [0, 0, 0, 3707327], [0, 0, 0, 4123139], [0, 0, 0, 4538951]⟩) (.active ⟨[0, 0, 0, 340129], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69259449218358236⟩), (false, ⟨false, 57865002161179122⟩), (false, ⟨false, 55016390396884343⟩), (false, ⟨false, 54304237455810648⟩), (false, ⟨false, 53948160985273801⟩), (false, ⟨false, 53770122750005377⟩), (true, ⟨false, 59647725344134493⟩), (true, ⟨false, 48253278286955379⟩), (true, ⟨false, 42556054758365822⟩), (true, ⟨false, 41131748876218433⟩), (true, ⟨false, 40419595935144738⟩), (true, ⟨false, 40241557699876314⟩), (true, ⟨false, 40197048141059208⟩), (true, ⟨false, 40174793361650655⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6310335], [0, 0, 0, 5803074], [0, 0, 0, 5295812], [0, 0, 0, 4788551], [0, 0, 0, 4281290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩))))

private theorem ok_bn_p40_107 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_107 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_108 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80827929876658174⟩), (false, ⟨false, 70272971626792728⟩), (false, ⟨false, 64995492501860005⟩), (false, ⟨false, 63676122720626824⟩), (false, ⟨false, 63016437830010233⟩), (false, ⟨false, 62995822677178464⟩), (true, ⟨false, 42219832999461784⟩), (true, ⟨false, 21109916499730892⟩), (true, ⟨false, 18471176937264530⟩), (true, ⟨false, 17811492046647939⟩), (true, ⟨false, 17481649601339644⟩), (true, ⟨false, 17316728378685496⟩), (true, ⟨false, 17275498073021959⟩)], [(false, ⟨false, 62989868642559327⟩), (false, ⟨false, 62983916061561923⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 2025954], [0, 0, 0, 2442845], [0, 0, 0, 2859737], [0, 0, 0, 3276628], [0, 0, 0, 3693519]⟩) (.active ⟨[0, 0, 0, 1177903], [0, 0, 0, 761012], [0, 0, 0, 344120], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80827929876658174⟩), (false, ⟨false, 70272971626792728⟩), (false, ⟨false, 64995492501860005⟩), (false, ⟨false, 63676122720626824⟩), (false, ⟨false, 63016437830010233⟩), (false, ⟨false, 62995822677178464⟩), (true, ⟨false, 42219832999461784⟩), (true, ⟨false, 21109916499730892⟩), (true, ⟨false, 18471176937264530⟩), (true, ⟨false, 17811492046647939⟩), (true, ⟨false, 17481649601339644⟩), (true, ⟨false, 17316728378685496⟩), (true, ⟨false, 17275498073021959⟩)], [(false, ⟨false, 62989868642559327⟩), (false, ⟨false, 62983916061561923⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 2746007], [0, 0, 0, 3055952], [0, 0, 0, 3365896], [0, 0, 0, 3675841], [0, 0, 0, 3985785]⟩) (.active ⟨[0, 0, 0, 457850], [0, 0, 0, 147905], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 8025361], [0, 0, 0, 7679755], [0, 0, 0, 7334149], [0, 0, 0, 6988544], [0, 0, 0, 6642938]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65357529355713458⟩), (false, ⟨false, 46133101468394866⟩), (false, ⟨false, 41326994496565218⟩), (false, ⟨false, 40726231125086512⟩), (false, ⟨false, 40425849439347159⟩), (false, ⟨false, 40275658596477482⟩), (true, ⟨false, 54760527677220114⟩), (true, ⟨false, 35536099789901522⟩), (true, ⟨false, 30729992818071874⟩), (true, ⟨false, 28326939332157050⟩), (true, ⟨false, 27726175960678344⟩), (true, ⟨false, 27425794274938991⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4938800], [0, 0, 0, 4681854], [0, 0, 0, 4424908], [0, 0, 0, 4167962], [0, 0, 0, 3911016]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65357529355713458⟩), (false, ⟨false, 46133101468394866⟩), (false, ⟨false, 41326994496565218⟩), (false, ⟨false, 40726231125086512⟩), (false, ⟨false, 40425849439347159⟩), (false, ⟨false, 40275658596477482⟩), (true, ⟨false, 54760527677220114⟩), (true, ⟨false, 35536099789901522⟩), (true, ⟨false, 30729992818071874⟩), (true, ⟨false, 28326939332157050⟩), (true, ⟨false, 27726175960678344⟩), (true, ⟨false, 27425794274938991⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1305039], [0, 0, 0, 1720852], [0, 0, 0, 2136664], [0, 0, 0, 2552476], [0, 0, 0, 2968288]⟩) (.active ⟨[0, 0, 0, 1889728], [0, 0, 0, 1473916], [0, 0, 0, 1058103], [0, 0, 0, 642291], [0, 0, 0, 226479]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2206822], [0, 0, 0, 2515964], [0, 0, 0, 2825107], [0, 0, 0, 3134249], [0, 0, 0, 3443391]⟩) (.active ⟨[0, 0, 0, 987945], [0, 0, 0, 678803], [0, 0, 0, 369661], [0, 0, 0, 60518], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66791374725437125⟩), (false, ⟨false, 46366877008412324⟩), (false, ⟨false, 45728611454755298⟩), (false, ⟨false, 45688719857651733⟩), (true, ⟨false, 56256388150682832⟩), (true, ⟨false, 35831890433658031⟩), (true, ⟨false, 33278828219029930⟩), (true, ⟨false, 32640562665372905⟩), (true, ⟨false, 32321429888544392⟩), (true, ⟨false, 32161863500130136⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6387343], [0, 0, 0, 6133712], [0, 0, 0, 5880082], [0, 0, 0, 5626451], [0, 0, 0, 5372820]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4905723], [0, 0, 0, 4652092], [0, 0, 0, 4398461], [0, 0, 0, 4144831], [0, 0, 0, 3891200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4944565], [0, 0, 0, 4690934], [0, 0, 0, 4437303], [0, 0, 0, 4183673], [0, 0, 0, 3930042]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))))))

private theorem ok_bn_p40_108 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_108 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_109 : SlimCountTreeJ := .split 1 t_bn_p40_107 t_bn_p40_108

private theorem ok_bn_p40_109 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_109 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_107 ok_bn_p40_108

private def t_bn_p40_110 : SlimCountTreeJ := .split 3 t_bn_p40_106 t_bn_p40_109

private theorem ok_bn_p40_110 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_110 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_106 ok_bn_p40_109

private def t_bn_p40_111 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7869760], [0, 0, 0, 7355867], [0, 0, 0, 6841975], [0, 0, 0, 6328083], [0, 0, 0, 5814190]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10472538], [0, 0, 0, 9781326], [0, 0, 0, 9090115], [0, 0, 0, 8398904], [0, 0, 0, 7707693]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10537574], [0, 0, 0, 9855282], [0, 0, 0, 9172990], [0, 0, 0, 8490697], [0, 0, 0, 7808405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10425457], [0, 0, 0, 9743165], [0, 0, 0, 9060873], [0, 0, 0, 8378580], [0, 0, 0, 7696288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52356095474542369⟩), (false, ⟨false, 32612730550137249⟩), (false, ⟨false, 30144809934586609⟩), (false, ⟨false, 29527829780698949⟩), (false, ⟨false, 29450707261462991⟩), (false, ⟨false, 29412146001845012⟩), (true, ⟨false, 70691667401577589⟩), (true, ⟨false, 50948302477172469⟩), (true, ⟨false, 48480381861621829⟩), (true, ⟨false, 47863401707734169⟩), (true, ⟨false, 47554911630790339⟩), (true, ⟨false, 47400666592318424⟩), (true, ⟨false, 47362105332700445⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11282853], [0, 0, 0, 10591642], [0, 0, 0, 9900431], [0, 0, 0, 9209219], [0, 0, 0, 8518008]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 50179146700083572⟩), (false, ⟨false, 31575168172888666⟩), (false, ⟨false, 26924173541089939⟩), (false, ⟨false, 26633486376602518⟩), (true, ⟨false, 68022742487656274⟩), (true, ⟨false, 49418763960461368⟩), (true, ⟨false, 44767769328662641⟩), (true, ⟨false, 44186394999687800⟩), (true, ⟨false, 44113723208565944⟩), (true, ⟨false, 44077387313005016⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11207647], [0, 0, 0, 10525355], [0, 0, 0, 9843062], [0, 0, 0, 9160770], [0, 0, 0, 8478478]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward)))

private theorem ok_bn_p40_111 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_111 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_112 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7820382], [0, 0, 0, 7129171], [0, 0, 0, 6437960], [0, 0, 0, 5746749], [0, 0, 0, 5055537]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7759659], [0, 0, 0, 7077367], [0, 0, 0, 6395074], [0, 0, 0, 5712782], [0, 0, 0, 5030490]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52356095474542369⟩), (false, ⟨false, 32612730550137249⟩), (false, ⟨false, 30144809934586609⟩), (false, ⟨false, 29527829780698949⟩), (false, ⟨false, 29450707261462991⟩), (false, ⟨false, 29412146001845012⟩), (true, ⟨false, 70691667401577589⟩), (true, ⟨false, 50948302477172469⟩), (true, ⟨false, 48480381861621829⟩), (true, ⟨false, 47863401707734169⟩), (true, ⟨false, 47554911630790339⟩), (true, ⟨false, 47400666592318424⟩), (true, ⟨false, 47362105332700445⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6332852], [0, 0, 0, 5818960], [0, 0, 0, 5305067], [0, 0, 0, 4791175], [0, 0, 0, 4277283]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [450846, 0, 0, 0], [1070735, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52602083544273628⟩), (false, ⟨false, 32786636594983694⟩), (false, ⟨false, 30309705726322452⟩), (false, ⟨false, 30290354703911036⟩), (true, ⟨false, 70445679331846330⟩), (true, ⟨false, 50630232382556396⟩), (true, ⟨false, 48153301513895154⟩), (true, ⟨false, 47843685155312498⟩), (true, ⟨false, 47804983110489666⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6277221], [0, 0, 0, 5769960], [0, 0, 0, 5262698], [0, 0, 0, 4755437], [0, 0, 0, 4248176]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p40_112 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_112 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_113 : SlimCountTreeJ := .split 3 t_bn_p40_111 t_bn_p40_112

private theorem ok_bn_p40_113 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_113 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_111 ok_bn_p40_112

private def t_bn_p40_114 : SlimCountTreeJ := .split 2 t_bn_p40_110 t_bn_p40_113

private theorem ok_bn_p40_114 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_114 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_110 ok_bn_p40_113

private def t_bn_p40_115 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63273581093698715⟩), (false, ⟨false, 53422988595114241⟩), (false, ⟨false, 48497692345822004⟩), (false, ⟨false, 46035044221175886⟩), (false, ⟨false, 44803720158852827⟩), (false, ⟨false, 44495889143272062⟩), (false, ⟨false, 44341973635481679⟩), (false, ⟨false, 44265015881586488⟩), (false, ⟨false, 44245776443112690⟩), (true, ⟨false, 53297755617881720⟩), (true, ⟨false, 33596570620712773⟩), (true, ⟨false, 32365246558389713⟩), (true, ⟨false, 31749584527228183⟩), (true, ⟨false, 31441753511647418⟩), (true, ⟨false, 31403274634699822⟩), (true, ⟨false, 31384035196226024⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 11189317], [0, 0, 0, 10516038], [0, 0, 0, 9842759], [0, 0, 0, 9169480], [0, 0, 0, 8496201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 59491976283700411⟩), (false, ⟨false, 41778095955489194⟩), (false, ⟨false, 39563860914462791⟩), (false, ⟨false, 38456743393949590⟩), (false, ⟨false, 38179964013821289⟩), (false, ⟨false, 38162665302563270⟩), (true, ⟨false, 49152534239201936⟩), (true, ⟨false, 31438653910990719⟩), (true, ⟨false, 27010183828937914⟩), (true, ⟨false, 25903066308424713⟩), (true, ⟨false, 25833871463392637⟩), (true, ⟨false, 25799274040876599⟩), (true, ⟨false, 25781975329618580⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 75143937366477294⟩), (false, ⟨false, 57184255562298441⟩), (false, ⟨false, 52694335111253728⟩), (false, ⟨false, 52413715083063433⟩), (false, ⟨false, 52273405068968285⟩), (false, ⟨false, 52203250061920711⟩), (true, ⟨false, 35919363608357705⟩), (true, ⟨false, 17959681804178852⟩), (true, ⟨false, 8979840902089426⟩), (true, ⟨false, 8909685895041852⟩)], [(false, ⟨false, 52000458244673818⟩), (false, ⟨false, 51899062336050371⟩), (false, ⟨false, 51848364381738648⟩), (false, ⟨false, 51823015404582786⟩), (false, ⟨false, 51810340916004855⟩), (false, ⟨false, 51804003671715890⟩), (false, ⟨false, 51800835049571407⟩), (false, ⟨false, 51751709028901673⟩), (false, ⟨false, 51727146018566806⟩), (false, ⟨false, 51714864513399372⟩), (false, ⟨false, 51708723760815655⟩), (false, ⟨false, 51705653384523797⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60998136998672018⟩), (false, ⟨false, 43573926418709205⟩), (false, ⟨false, 39217873773718502⟩), (false, ⟨false, 37039847451223150⟩), (false, ⟨false, 36495340870599312⟩), (false, ⟨false, 36223087580287393⟩), (false, ⟨false, 36155024257709413⟩), (false, ⟨false, 36120992596420423⟩), (true, ⟨false, 50065163976162982⟩), (true, ⟨false, 32640953396200169⟩), (true, ⟨false, 23928848106218763⟩), (true, ⟨false, 23656594815906844⟩), (true, ⟨false, 23520468170750884⟩)], [], (.normalized 12 (.active ⟨[0, 0, 0, 15550577], [0, 0, 0, 14623227], [0, 0, 0, 13695877], [0, 0, 0, 12768527], [0, 0, 0, 11841178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71364952673799615⟩), (false, ⟨false, 55453092055631363⟩), (false, ⟨false, 47497161746547237⟩), (false, ⟨false, 45508179169276205⟩), (false, ⟨false, 45010933524958447⟩), (false, ⟨false, 44886622113879007⟩), (false, ⟨false, 44871083187494077⟩), (true, ⟨false, 31823721236336503⟩), (true, ⟨false, 15911860618168251⟩), (true, ⟨false, 7955930309084125⟩), (true, ⟨false, 3977965154542062⟩), (true, ⟨false, 3480719510224304⟩), (true, ⟨false, 3449641657454444⟩)], [(false, ⟨false, 44204851718740206⟩), (false, ⟨false, 43871735984363270⟩), (false, ⟨false, 43705178117174802⟩), (false, ⟨false, 43621899183580568⟩), (false, ⟨false, 43580259716783451⟩), (false, ⟨false, 43559439983384893⟩), (false, ⟨false, 43549030116685614⟩), (false, ⟨false, 43543825183335974⟩), (false, ⟨false, 43541222716661154⟩), (false, ⟨false, 43539921483323744⟩), (false, ⟨false, 43508681717340457⟩), (false, ⟨false, 43493061834348814⟩), (false, ⟨false, 43485251892852992⟩), (false, ⟨false, 43481346922105081⟩), (false, ⟨false, 43479394436731126⟩), (false, ⟨false, 43478418194044148⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 57259555749699070⟩), (false, ⟨false, 41810188354003906⟩), (false, ⟨false, 34085504656156324⟩), (false, ⟨false, 30223162807232533⟩), (false, ⟨false, 29740370076117059⟩), (false, ⟨false, 29498973710559322⟩), (false, ⟨false, 29483886437711963⟩), (true, ⟨false, 45929118160437048⟩), (true, ⟨false, 30479750764741884⟩), (true, ⟨false, 22755067066894302⟩), (true, ⟨false, 18892725217970511⟩), (true, ⟨false, 17927139755739563⟩), (true, ⟨false, 17685743390181826⟩), (true, ⟨false, 17565045207402957⟩)], [(false, ⟨false, 29093503252786560⟩), (false, ⟨false, 28898311660323858⟩), (false, ⟨false, 28849513762208182⟩), (false, ⟨false, 28825114813150344⟩), (false, ⟨false, 28812915338621425⟩), (false, ⟨false, 28806815601356966⟩), (false, ⟨false, 28803765732724736⟩), (false, ⟨false, 28802240798408621⟩), (false, ⟨false, 28801478331250564⟩), (true, ⟨false, 17485837024954324⟩), (true, ⟨false, 17446232933730008⟩), (true, ⟨false, 17426430888117850⟩), (true, ⟨false, 17416529865311771⟩), (true, ⟨false, 17411579353908731⟩), (true, ⟨false, 17409104098207211⟩), (true, ⟨false, 17408485284281831⟩), (false, ⟨false, 28763343059798348⟩), (false, ⟨false, 28753809241935294⟩), (false, ⟨false, 28749042333003767⟩), (false, ⟨false, 28746658878538003⟩), (false, ⟨false, 28745467151305121⟩), (false, ⟨false, 28744871287688680⟩), (true, ⟨false, 17389906363069056⟩), (true, ⟨false, 17385261632765862⟩), (true, ⟨false, 17384100450190063⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_115 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_115 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_116 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 1252608], [0, 0, 0, 1667206], [0, 0, 0, 2081804], [0, 0, 0, 2496402], [0, 0, 0, 2911001]⟩) (.active ⟨[0, 0, 0, 1954314], [0, 0, 0, 1539716], [0, 0, 0, 1125118], [0, 0, 0, 710520], [0, 0, 0, 295921]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 69441500019154862⟩), (false, ⟨false, 58048927789206352⟩), (false, ⟨false, 55200784731719224⟩), (false, ⟨false, 54488748967347442⟩), (false, ⟨false, 54310740026254496⟩), (false, ⟨false, 54221735555708023⟩), (false, ⟨false, 54199484438071405⟩), (true, ⟨false, 59465674543337867⟩), (true, ⟨false, 48073102313389357⟩), (true, ⟨false, 42376816198415102⟩), (true, ⟨false, 40952744669671538⟩), (true, ⟨false, 40596726787485647⟩), (true, ⟨false, 40418717846392701⟩), (true, ⟨false, 40329713375846228⟩), (true, ⟨false, 40285211140572992⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6254805], [0, 0, 0, 5754245], [0, 0, 0, 5253684], [0, 0, 0, 4753124], [0, 0, 0, 4252564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1033623], [0, 0, 0, 1648099], [0, 0, 0, 2262576], [0, 0, 0, 2877052], [0, 0, 0, 3491529]⟩) (.active ⟨[0, 0, 0, 2164667], [0, 0, 0, 1550190], [0, 0, 0, 935714], [0, 0, 0, 321237], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))))

private theorem ok_bn_p40_116 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_116 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_117 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 950550], [0, 0, 0, 1567030], [0, 0, 0, 2183509], [0, 0, 0, 2799989], [0, 0, 0, 3416468]⟩) (.active ⟨[0, 0, 0, 2235404], [0, 0, 0, 1618925], [0, 0, 0, 1002445], [0, 0, 0, 385966], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64259957664462502⟩), (false, ⟨false, 45204836751604447⟩), (false, ⟨false, 42822946637497190⟩), (false, ⟨false, 41632001580443561⟩), (false, ⟨false, 41557567514377709⟩), (true, ⟨false, 53326984641953466⟩), (true, ⟨false, 34271863729095411⟩), (true, ⟨false, 29508083500880897⟩), (true, ⟨false, 28317138443827268⟩), (true, ⟨false, 28298529927310805⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8552347], [0, 0, 0, 8215707], [0, 0, 0, 7879067], [0, 0, 0, 7542428], [0, 0, 0, 7205788]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 6551676], [0, 0, 0, 6215036], [0, 0, 0, 5878397], [0, 0, 0, 5541757], [0, 0, 0, 5205117]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4909331], [0, 0, 0, 4659051], [0, 0, 0, 4408771], [0, 0, 0, 4158490], [0, 0, 0, 3908210]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 982317], [0, 0, 0, 1596794], [0, 0, 0, 2211270], [0, 0, 0, 2825747], [0, 0, 0, 3440223]⟩) (.active ⟨[0, 0, 0, 2195099], [0, 0, 0, 1580622], [0, 0, 0, 966146], [0, 0, 0, 351669], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60857378781178887⟩), (false, ⟨false, 43609099869743814⟩), (false, ⟨false, 39297030141885046⟩), (false, ⟨false, 37140995277955662⟩), (false, ⟨false, 36062977845990970⟩), (false, ⟨false, 35995601756493176⟩), (false, ⟨false, 35961913711744279⟩), (true, ⟨false, 49526941191916865⟩), (true, ⟨false, 32278662280481792⟩), (true, ⟨false, 23654522824764256⟩), (true, ⟨false, 23115514108781910⟩), (true, ⟨false, 23048138019284116⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64146945016115798⟩), (false, ⟨false, 45253882987212270⟩), (false, ⟨false, 42892250233599329⟩), (false, ⟨false, 41711433856792858⟩), (false, ⟨false, 41563831809692049⟩), (false, ⟨false, 41490030786141644⟩), (false, ⟨false, 41453130274366442⟩), (true, ⟨false, 52816507426853776⟩), (true, ⟨false, 33923445397950248⟩), (true, ⟨false, 29200179890724366⟩), (true, ⟨false, 28019363513917895⟩), (true, ⟨false, 27871761466817086⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 5315733], [0, 0, 0, 5068836], [0, 0, 0, 4821939], [0, 0, 0, 4575042], [0, 0, 0, 4328144]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_117 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_117 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_118 : SlimCountTreeJ := .split 1 t_bn_p40_116 t_bn_p40_117

private theorem ok_bn_p40_118 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_118 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_116 ok_bn_p40_117

private def t_bn_p40_119 : SlimCountTreeJ := .split 3 t_bn_p40_115 t_bn_p40_118

private theorem ok_bn_p40_119 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_119 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_115 ok_bn_p40_118

private def t_bn_p40_120 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10504881], [0, 0, 0, 9831602], [0, 0, 0, 9158323], [0, 0, 0, 8485044], [0, 0, 0, 7811765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 46852336630866739⟩), (false, ⟨false, 29963597275119967⟩), (false, ⟨false, 25741412436183274⟩), (false, ⟨false, 23630320016714927⟩), (false, ⟨false, 22574773806980754⟩), (false, ⟨false, 22047000702113667⟩), (false, ⟨false, 22014014883059474⟩), (false, ⟨false, 21997521973532377⟩), (true, ⟨false, 64210964343968260⟩), (true, ⟨false, 47322224988221488⟩), (true, ⟨false, 43100040149284795⟩), (true, ⟨false, 40988947729816448⟩), (true, ⟨false, 39933401520082275⟩), (true, ⟨false, 39405628415215188⟩), (true, ⟨false, 39141741862781645⟩), (true, ⟨false, 39009798586564873⟩), (true, ⟨false, 38943826948456487⟩), (true, ⟨false, 38910841129402294⟩), (true, ⟨false, 38894348219875198⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 43154158825598523⟩), (false, ⟨false, 28167284652376446⟩), (false, ⟨false, 20673847565765408⟩), (false, ⟨false, 16927129022459889⟩), (false, ⟨false, 16458789204546699⟩), (false, ⟨false, 16400246727307550⟩), (false, ⟨false, 16385611107997762⟩), (true, ⟨false, 60034515084537596⟩), (true, ⟨false, 45047640911315519⟩), (true, ⟨false, 37554203824704481⟩), (true, ⟨false, 33807485281398962⟩), (true, ⟨false, 33339145463485772⟩), (true, ⟨false, 33104975554529177⟩), (true, ⟨false, 32987890600050879⟩), (true, ⟨false, 32929348122811730⟩), (true, ⟨false, 32914712503501943⟩)], [(false, ⟨false, 16185286068695050⟩), (false, ⟨false, 16085123549043694⟩), (false, ⟨false, 16035042289218016⟩), (false, ⟨false, 16010001659305177⟩), (false, ⟨false, 15997481344348757⟩), (false, ⟨false, 15991221186870547⟩), (false, ⟨false, 15988091108131442⟩), (false, ⟨false, 15986526068761890⟩), (false, ⟨false, 15985743549077114⟩), (true, ⟨false, 32870119600917435⟩), (true, ⟨false, 32858971375271308⟩), (true, ⟨false, 32853397262448244⟩), (true, ⟨false, 32850610206036712⟩), (true, ⟨false, 32849216677830946⟩), (true, ⟨false, 32848519913728063⟩), (false, ⟨false, 15941910219859571⟩), (false, ⟨false, 15919993555250799⟩), (false, ⟨false, 15909035222946413⟩), (false, ⟨false, 15906295639870316⟩), (false, ⟨false, 15904925848332268⟩), (false, ⟨false, 15904240952563244⟩), (true, ⟨false, 32826740592043417⟩), (true, ⟨false, 32821295761622255⟩), (true, ⟨false, 32819934554016964⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 29048761901497977⟩), (false, ⟨false, 14524380950748988⟩), (false, ⟨false, 7262190475374494⟩), (false, ⟨false, 5446642856530870⟩), (false, ⟨false, 4538869047109058⟩), (false, ⟨false, 4084982142398152⟩), (false, ⟨false, 4028246279309288⟩), (true, ⟨false, 74139912008638142⟩), (true, ⟨false, 59615531057889153⟩), (true, ⟨false, 52353340582514659⟩), (true, ⟨false, 50537792963671035⟩), (true, ⟨false, 50310849511315582⟩)], [(true, ⟨false, 49658387085793654⟩), (true, ⟨false, 49332155873032690⟩), (true, ⟨false, 49250598069842449⟩), (true, ⟨false, 49209819168247328⟩), (true, ⟨false, 49189429717449768⟩), (true, ⟨false, 49179234992050988⟩), (true, ⟨false, 49174137629351598⟩), (true, ⟨false, 49171588948001903⟩), (true, ⟨false, 49170314607327055⟩), (false, ⟨false, 3902363583080872⟩), (false, ⟨false, 3900396665952303⟩), (false, ⟨false, 3899413207388018⟩), (true, ⟨false, 49162347489162627⟩), (true, ⟨false, 49158363930080413⟩), (true, ⟨false, 49156372150539306⟩), (true, ⟨false, 49155376260768752⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_120 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_120 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_121 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7696503], [0, 0, 0, 7023224], [0, 0, 0, 6349945], [0, 0, 0, 5676666], [0, 0, 0, 5003387]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 7689931], [0, 0, 0, 7025753], [0, 0, 0, 6361574], [0, 0, 0, 5697396], [0, 0, 0, 5033217]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52844567581509218⟩), (false, ⟨false, 32959712750441207⟩), (false, ⟨false, 31716909323499456⟩), (false, ⟨false, 31095507610028580⟩), (true, ⟨false, 70203195294610739⟩), (true, ⟨false, 50318340463542728⟩), (true, ⟨false, 49075537036600977⟩), (true, ⟨false, 48454135323130101⟩), (true, ⟨false, 48298784894762382⟩), (true, ⟨false, 48221109680578522⟩), (true, ⟨false, 48201690877032557⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6220121], [0, 0, 0, 5719561], [0, 0, 0, 5219000], [0, 0, 0, 4718440], [0, 0, 0, 4217880]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 50041548092015251⟩), (false, ⟨false, 31610979285584810⟩), (false, ⟨false, 29307158184781005⟩), (false, ⟨false, 28155247634379102⟩), (false, ⟨false, 27579292359178151⟩), (false, ⟨false, 27291314721577675⟩), (false, ⟨false, 27273316119227645⟩), (true, ⟨false, 66921904350954324⟩), (true, ⟨false, 48491335544523883⟩), (true, ⟨false, 43883693342916273⟩), (true, ⟨false, 43865694740566243⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8330869], [0, 0, 0, 7666690], [0, 0, 0, 7002511], [0, 0, 0, 6338333], [0, 0, 0, 5674154]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p40_121 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_121 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_122 : SlimCountTreeJ := .split 3 t_bn_p40_120 t_bn_p40_121

private theorem ok_bn_p40_122 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_122 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_120 ok_bn_p40_121

private def t_bn_p40_123 : SlimCountTreeJ := .split 2 t_bn_p40_119 t_bn_p40_122

private theorem ok_bn_p40_123 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_123 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_119 ok_bn_p40_122

private def t_bn_p40_124 : SlimCountTreeJ := .split 0 t_bn_p40_114 t_bn_p40_123

private theorem ok_bn_p40_124 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_124 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_114 ok_bn_p40_123

private def t_bn_p40_125 : SlimCountTreeJ := .split 1 t_bn_p40_103 t_bn_p40_124

private theorem ok_bn_p40_125 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_125 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_103 ok_bn_p40_124

private def t_bn_p40_126 : SlimCountTreeJ := .split 3 t_bn_p40_92 t_bn_p40_125

private theorem ok_bn_p40_126 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_126 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_92 ok_bn_p40_125

private def t_bn_p40_127 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74528688205130782⟩), (false, ⟨false, 58115425084858679⟩), (false, ⟨false, 49908793524722628⟩), (false, ⟨false, 48882964579705621⟩), (false, ⟨false, 48754735961578495⟩), (false, ⟨false, 48690621652514932⟩), (false, ⟨false, 48674593075249041⟩), (true, ⟨false, 32826526240544205⟩), (true, ⟨false, 16413263120272102⟩), (true, ⟨false, 8206631560136051⟩), (true, ⟨false, 6154973670102038⟩), (true, ⟨false, 5129144725085031⟩), (true, ⟨false, 4616230252576528⟩), (true, ⟨false, 4488001634449402⟩), (true, ⟨false, 4423887325385839⟩)], [(false, ⟨false, 47803039186416233⟩), (false, ⟨false, 47367262241999829⟩), (false, ⟨false, 47149373769791627⟩), (false, ⟨false, 47040429533687526⟩), (false, ⟨false, 46985957415635475⟩), (false, ⟨false, 46958721356609450⟩), (false, ⟨false, 46945103327096437⟩), (false, ⟨false, 46938294312339931⟩), (false, ⟨false, 46934889804961678⟩), (false, ⟨false, 46933187551272551⟩), (false, ⟨false, 46769718001688614⟩), (false, ⟨false, 46687983226896645⟩), (false, ⟨false, 46647115839500661⟩), (false, ⟨false, 46626682145802669⟩), (false, ⟨false, 46616465298953673⟩), (false, ⟨false, 46611356875529175⟩), (false, ⟨false, 46608802663816926⟩), (false, ⟨false, 46607525557960801⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59248899406717747⟩), (false, ⟨false, 43525170358221066⟩), (false, ⟨false, 35663305833972726⟩), (false, ⟨false, 31732373571848556⟩), (false, ⟨false, 30749640506317513⟩), (false, ⟨false, 30503957239934752⟩), (false, ⟨false, 30381115606743372⟩), (true, ⟨false, 48106315038957240⟩), (true, ⟨false, 32382585990460559⟩), (true, ⟨false, 24520721466212219⟩), (true, ⟨false, 20589789204088049⟩), (true, ⟨false, 19607056138557006⟩), (true, ⟨false, 19115689605791485⟩), (true, ⟨false, 18870006339408724⟩), (true, ⟨false, 18747164706217344⟩), (true, ⟨false, 18685743889621654⟩), (true, ⟨false, 18670388685472731⟩)], [(false, ⟨false, 29736197032488625⟩), (false, ⟨false, 29413737745361252⟩), (false, ⟨false, 29252508101797565⟩), (false, ⟨false, 29171893280015722⟩), (false, ⟨false, 29131585869124800⟩), (false, ⟨false, 29111432163679339⟩), (false, ⟨false, 29101355310956609⟩), (false, ⟨false, 29096316884595244⟩), (false, ⟨false, 29093797671414561⟩), (false, ⟨false, 29092538064824220⟩), (false, ⟨false, 29091908261529049⟩), (true, ⟨false, 18167505749595518⟩), (true, ⟨false, 17916064281656911⟩), (true, ⟨false, 17790343547687608⟩), (true, ⟨false, 17727483180702956⟩), (true, ⟨false, 17696052997210630⟩), (true, ⟨false, 17680337905464467⟩), (true, ⟨false, 17672480359591386⟩), (true, ⟨false, 17668551586654845⟩), (true, ⟨false, 17666587200186575⟩), (true, ⟨false, 17665605006952440⟩), (true, ⟨false, 17665113910335372⟩), (false, ⟨false, 28769291523577883⟩), (false, ⟨false, 28607983154602300⟩), (false, ⟨false, 28527328970114508⟩), (false, ⟨false, 28487001877870612⟩), (false, ⟨false, 28466838331748664⟩), (false, ⟨false, 28456756558687690⟩), (false, ⟨false, 28451715672157203⟩), (false, ⟨false, 28449195228891960⟩), (false, ⟨false, 28447935007259338⟩), (false, ⟨false, 28447304896443027⟩), (false, ⟨false, 28446989841034872⟩), (true, ⟨false, 17413549668242498⟩), (true, ⟨false, 17287767547196061⟩), (true, ⟨false, 17224876486672843⟩), (true, ⟨false, 17209153721542038⟩), (true, ⟨false, 17201292338976636⟩), (true, ⟨false, 17197361647693935⟩), (true, ⟨false, 17195396302052584⟩), (true, ⟨false, 17194413629231909⟩), (true, ⟨false, 17193922292821571⟩), (true, ⟨false, 17193676624616402⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_127 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_127 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_128 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 77594892185027010⟩), (false, ⟨false, 59770327961441759⟩), (false, ⟨false, 55314186905545446⟩), (false, ⟨false, 53086116377597289⟩), (false, ⟨false, 51972081113623211⟩), (false, ⟨false, 51693572297629691⟩), (false, ⟨false, 51554317889632931⟩), (true, ⟨false, 35649128447170502⟩), (true, ⟨false, 17824564223585251⟩), (true, ⟨false, 8912282111792625⟩), (true, ⟨false, 6684211583844468⟩), (true, ⟨false, 6405702767850948⟩), (true, ⟨false, 6266448359854188⟩)], [(false, ⟨false, 50953783255146904⟩), (false, ⟨false, 50653515937903891⟩), (false, ⟨false, 50578449108593137⟩), (false, ⟨false, 50540915693937760⟩), (false, ⟨false, 50522148986610072⟩), (false, ⟨false, 50512765632946228⟩), (false, ⟨false, 50508073956114306⟩), (false, ⟨false, 50505728117698345⟩), (false, ⟨false, 50489009437268966⟩), (false, ⟨false, 50480650097054276⟩), (false, ⟨false, 50476470426946931⟩), (false, ⟨false, 50474380591893259⟩)], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 79567057463801847⟩), (false, ⟨false, 60756410600829177⟩), (false, ⟨false, 56053748885086009⟩), (false, ⟨false, 55465916170618113⟩), (false, ⟨false, 55318957992001139⟩), (false, ⟨false, 55245478902692652⟩), (true, ⟨false, 37621293725945339⟩), (true, ⟨false, 18810646862972669⟩), (true, ⟨false, 9405323431486334⟩), (true, ⟨false, 9111407074252386⟩), (true, ⟨false, 8964448895635412⟩), (true, ⟨false, 8927709350981168⟩), (true, ⟨false, 8909339578654046⟩)], [(false, ⟨false, 54829862803791522⟩), (false, ⟨false, 54725958779066239⟩), (false, ⟨false, 54674006766703598⟩), (false, ⟨false, 54648030760522277⟩), (false, ⟨false, 54635042757431617⟩), (false, ⟨false, 54628548755886287⟩), (false, ⟨false, 54625301755113622⟩), (false, ⟨false, 54612919393768644⟩), (false, ⟨false, 54606728213096155⟩), (false, ⟨false, 54603632622759910⟩)], (.coupledZero 13)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 77459206057544460⟩), (false, ⟨false, 59868186082737600⟩), (false, ⟨false, 51072676095334170⟩), (false, ⟨false, 51038318634445875⟩), (false, ⟨false, 51021139904001727⟩), (true, ⟨false, 35182039949613719⟩), (true, ⟨false, 17591019974806859⟩), (true, ⟨false, 8795509987403429⟩), (true, ⟨false, 6596632490552571⟩), (true, ⟨false, 6046913116339856⟩), (true, ⟨false, 5772053429233499⟩), (true, ⟨false, 5703338507456909⟩), (true, ⟨false, 5686159777012761⟩)], [(false, ⟨false, 50474641541747290⟩), (false, ⟨false, 50201392360620071⟩), (false, ⟨false, 50064767770056462⟩), (false, ⟨false, 49996455474774657⟩), (false, ⟨false, 49962299327133755⟩), (false, ⟨false, 49945221253313304⟩), (false, ⟨false, 49936682216403078⟩), (false, ⟨false, 49932412697947965⟩), (false, ⟨false, 49930277938720409⟩), (false, ⟨false, 49870488002542364⟩), (false, ⟨false, 49840593034453342⟩), (false, ⟨false, 49825645550408831⟩), (false, ⟨false, 49818171808386575⟩), (false, ⟨false, 49814434937375447⟩), (false, ⟨false, 49812566501869883⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 62131756177412829⟩), (false, ⟨false, 45047799334658584⟩), (false, ⟨false, 36505820913281462⟩), (false, ⟨false, 34370326307937181⟩), (false, ⟨false, 33302579005265041⟩), (false, ⟨false, 33035642179597006⟩), (false, ⟨false, 32968907973179997⟩), (false, ⟨false, 32935540869971492⟩), (true, ⟨false, 51112264454784683⟩), (true, ⟨false, 34028307612030438⟩), (true, ⟨false, 25486329190653316⟩), (true, ⟨false, 21215339979964755⟩), (true, ⟨false, 20948403154296719⟩), (true, ⟨false, 20881668947879710⟩)], [(false, ⟨false, 32624809721342295⟩), (false, ⟨false, 32547126934184995⟩), (false, ⟨false, 32508285540606345⟩), (false, ⟨false, 32488864843817020⟩), (false, ⟨false, 32479154495422358⟩), (false, ⟨false, 32474299321225027⟩), (false, ⟨false, 32471871734126361⟩), (false, ⟨false, 32470657940577028⟩), (false, ⟨false, 32466256753615433⟩), (false, ⟨false, 32465156456875034⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 64103921456187666⟩), (false, ⟨false, 46033881974046003⟩), (false, ⟨false, 36998862232975171⟩), (false, ⟨false, 36716517866066707⟩), (false, ⟨false, 36575345682612475⟩), (true, ⟨false, 53084429733559520⟩), (true, ⟨false, 35014390251417857⟩), (true, ⟨false, 25979370510347025⟩), (true, ⟨false, 24849993042713171⟩), (true, ⟨false, 24285304308896244⟩), (true, ⟨false, 24002959941987780⟩), (true, ⟨false, 23932373850260664⟩), (true, ⟨false, 23914727327328885⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 62046488169882598⟩), (false, ⟨false, 45115632787584880⟩), (false, ⟨false, 36650205096436021⟩), (false, ⟨false, 34533848173648806⟩), (false, ⟨false, 33475669712255198⟩), (false, ⟨false, 33211125096906796⟩), (false, ⟨false, 33078852789232595⟩), (false, ⟨false, 33012716635395494⟩), (false, ⟨false, 32979648558476944⟩), (false, ⟨false, 32963114520017669⟩), (true, ⟨false, 50594757837275582⟩), (true, ⟨false, 33663902454977864⟩), (true, ⟨false, 25198474763829005⟩), (true, ⟨false, 20965760918254575⟩), (true, ⟨false, 20701216302906173⟩), (true, ⟨false, 20568943995231972⟩), (true, ⟨false, 20535875918313421⟩)], [(false, ⟨false, 32664468450347012⟩), (false, ⟨false, 32589806932929347⟩), (false, ⟨false, 32552476174220515⟩), (false, ⟨false, 32533810794866099⟩), (false, ⟨false, 32524478105188891⟩), (false, ⟨false, 32519811760350287⟩), (false, ⟨false, 32517478587930985⟩), (false, ⟨false, 32516312001721334⟩), (false, ⟨false, 32482471887686692⟩), (false, ⟨false, 32465551830669371⟩), (false, ⟨false, 32457091802160710⟩), (false, ⟨false, 32454976795033545⟩), (false, ⟨false, 32453919291469962⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_128 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_128 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_129 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79567057463801847⟩), (false, ⟨false, 60756410600829177⟩), (false, ⟨false, 56053748885086009⟩), (false, ⟨false, 55465916170618113⟩), (false, ⟨false, 55318957992001139⟩), (false, ⟨false, 55245478902692652⟩), (true, ⟨false, 37621293725945339⟩), (true, ⟨false, 18810646862972669⟩), (true, ⟨false, 9405323431486334⟩), (true, ⟨false, 9111407074252386⟩), (true, ⟨false, 8964448895635412⟩), (true, ⟨false, 8927709350981168⟩), (true, ⟨false, 8909339578654046⟩)], [(false, ⟨false, 54829862803791522⟩), (false, ⟨false, 54725958779066239⟩), (false, ⟨false, 54674006766703598⟩), (false, ⟨false, 54648030760522277⟩), (false, ⟨false, 54635042757431617⟩), (false, ⟨false, 54628548755886287⟩), (false, ⟨false, 54625301755113622⟩), (false, ⟨false, 54612919393768644⟩), (false, ⟨false, 54606728213096155⟩), (false, ⟨false, 54603632622759910⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 2147918], [0, 0, 0, 2564809], [0, 0, 0, 2981700], [0, 0, 0, 3398592], [0, 0, 0, 3815483]⟩) (.active ⟨[0, 0, 0, 1035005], [0, 0, 0, 618114], [0, 0, 0, 201223], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79732758648838964⟩), (false, ⟨false, 61004962378384852⟩), (false, ⟨false, 56323013310771324⟩), (false, ⟨false, 55737769677319633⟩), (false, ⟨false, 55445147860593787⟩), (false, ⟨false, 55298836952230864⟩), (false, ⟨false, 55280548088685498⟩), (true, ⟨false, 37455592540908223⟩), (true, ⟨false, 18727796270454111⟩), (true, ⟨false, 9363898135227055⟩), (true, ⟨false, 8778654501775364⟩), (true, ⟨false, 8742076774684633⟩), (true, ⟨false, 8723787911139267⟩)], [(false, ⟨false, 54874192401786911⟩), (false, ⟨false, 54772603480062264⟩), (false, ⟨false, 54721809019199941⟩), (false, ⟨false, 54696411788768779⟩), (false, ⟨false, 54683713173553198⟩), (false, ⟨false, 54677363865945408⟩), (false, ⟨false, 54674189212141513⟩), (false, ⟨false, 54625763340640689⟩), (false, ⟨false, 54601550404890277⟩), (false, ⟨false, 54589443937015071⟩), (false, ⟨false, 54586417320046269⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 2120066], [0, 0, 0, 2535878], [0, 0, 0, 2951690], [0, 0, 0, 3367502], [0, 0, 0, 3783314]⟩) (.active ⟨[0, 0, 0, 1053866], [0, 0, 0, 638054], [0, 0, 0, 222242], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64103921456187666⟩), (false, ⟨false, 46033881974046003⟩), (false, ⟨false, 36998862232975171⟩), (false, ⟨false, 36716517866066707⟩), (false, ⟨false, 36575345682612475⟩), (true, ⟨false, 53084429733559520⟩), (true, ⟨false, 35014390251417857⟩), (true, ⟨false, 25979370510347025⟩), (true, ⟨false, 24849993042713171⟩), (true, ⟨false, 24285304308896244⟩), (true, ⟨false, 24002959941987780⟩), (true, ⟨false, 23932373850260664⟩), (true, ⟨false, 23914727327328885⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64320040761177101⟩), (false, ⟨false, 46252409083232131⟩), (false, ⟨false, 37218593244259646⟩), (false, ⟨false, 37148016558017673⟩), (true, ⟨false, 52868310428570085⟩), (true, ⟨false, 34800678750625115⟩), (true, ⟨false, 25766862911652630⟩), (true, ⟨false, 24637635931781069⟩), (true, ⟨false, 24073022441845289⟩), (true, ⟨false, 24037734098724302⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_129 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_129 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_130 : SlimCountTreeJ := .split 3 t_bn_p40_128 t_bn_p40_129

private theorem ok_bn_p40_130 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_130 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_128 ok_bn_p40_129

private def t_bn_p40_131 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 74202237556726908⟩), (false, ⟨false, 58285901673979948⟩), (false, ⟨false, 50327733732606468⟩), (false, ⟨false, 48338191747263098⟩), (false, ⟨false, 47343420754591413⟩), (false, ⟨false, 47281247567549432⟩), (false, ⟨false, 47250160974028442⟩), (false, ⟨false, 47234617677267947⟩), (true, ⟨false, 31832671765493920⟩), (true, ⟨false, 15916335882746960⟩), (true, ⟨false, 7958167941373480⟩), (true, ⟨false, 3979083970686740⟩), (true, ⟨false, 3481698474350897⟩), (true, ⟨false, 3233005726182976⟩), (true, ⟨false, 3108659352099015⟩), (true, ⟨false, 3077572758578025⟩), (true, ⟨false, 3062029461817530⟩)], [(false, ⟨false, 46018354705759207⟩), (false, ⟨false, 45410223220004837⟩), (false, ⟨false, 45106157477127652⟩), (false, ⟨false, 44954124605689059⟩), (false, ⟨false, 44878108169969763⟩), (false, ⟨false, 44840099952110115⟩), (false, ⟨false, 44821095843180291⟩), (false, ⟨false, 44811593788715379⟩), (false, ⟨false, 44806842761482923⟩), (false, ⟨false, 44804467247866695⟩), (false, ⟨false, 44803279491058581⟩), (true, ⟨false, 2679275779090338⟩), (true, ⟨false, 2487898937726742⟩), (true, ⟨false, 2392210517044944⟩), (true, ⟨false, 2344366306704045⟩), (true, ⟨false, 2332405254118820⟩), (false, ⟨false, 44798526143988609⟩), (false, ⟨false, 44796149470453623⟩), (false, ⟨false, 44794961133686130⟩), (false, ⟨false, 44794366965302383⟩), (true, ⟨false, 2330127514612844⟩), (true, ⟨false, 2328988644859856⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 59014005668942663⟩), (false, ⟨false, 43630191431548994⟩), (false, ⟨false, 35938284312852160⟩), (false, ⟨false, 32092330753503743⟩), (false, ⟨false, 30169353973829534⟩), (false, ⟨false, 30109260949464715⟩), (false, ⟨false, 30079214437282305⟩), (true, ⟨false, 47020903653278166⟩), (true, ⟨false, 31637089415884497⟩), (true, ⟨false, 23945182297187663⟩), (true, ⟨false, 20099228737839246⟩), (true, ⟨false, 18176251958165037⟩), (true, ⟨false, 17935879860705761⟩), (true, ⟨false, 17815693811976123⟩), (true, ⟨false, 17755600787611304⟩), (true, ⟨false, 17725554275428894⟩), (true, ⟨false, 17710531019337689⟩)], [(false, ⟨false, 29162795815718815⟩), (false, ⟨false, 28704586504937070⟩), (false, ⟨false, 28475481849546198⟩), (false, ⟨false, 28360929521850762⟩), (false, ⟨false, 28303653358003044⟩), (false, ⟨false, 28275015276079185⟩), (false, ⟨false, 28260696235117255⟩), (false, ⟨false, 28253536714636290⟩), (false, ⟨false, 28249956954395808⟩), (false, ⟨false, 28248167074275567⟩), (false, ⟨false, 28247272134215446⟩), (false, ⟨false, 28246824664185386⟩), (true, ⟨false, 16981903098914259⟩), (true, ⟨false, 16617589138702544⟩), (true, ⟨false, 16435432158596686⟩), (true, ⟨false, 16344353668543757⟩), (true, ⟨false, 16298814423517293⟩), (true, ⟨false, 16276044801004061⟩), (true, ⟨false, 16264659989747445⟩), (true, ⟨false, 16258967584119137⟩), (true, ⟨false, 16256121381304983⟩), (true, ⟨false, 16254698279897906⟩), (true, ⟨false, 16253986729194367⟩), (true, ⟨false, 16253630953842598⟩), (false, ⟨false, 28246600929170356⟩), (false, ⟨false, 28246489061662841⟩), (false, ⟨false, 28246433127909083⟩), (false, ⟨false, 28246405161032204⟩), (false, ⟨false, 28246391177593765⟩), (false, ⟨false, 28246384185874545⟩), (false, ⟨false, 28246380690014935⟩), (false, ⟨false, 28246378942085130⟩), (false, ⟨false, 28246378068120228⟩), (false, ⟨false, 28246377631137777⟩), (false, ⟨false, 28246377412646551⟩), (false, ⟨false, 28246377303400938⟩), (true, ⟨false, 16253453066166713⟩), (true, ⟨false, 16253364122328771⟩), (true, ⟨false, 16253319650409800⟩), (true, ⟨false, 16253297414450314⟩), (true, ⟨false, 16253286296470571⟩), (true, ⟨false, 16253280737480700⟩), (true, ⟨false, 16253277957985764⟩), (true, ⟨false, 16253276568238296⟩), (true, ⟨false, 16253275873364562⟩), (true, ⟨false, 16253275525927695⟩), (true, ⟨false, 16253275352209262⟩), (true, ⟨false, 16253275265350045⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 2 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 79901453165922201⟩), (false, ⟨false, 61258004154009708⟩), (false, ⟨false, 56597141901031585⟩), (false, ⟨false, 55431926337787054⟩), (false, ⟨false, 55286274392381487⟩), (false, ⟨false, 55268067899205791⟩), (true, ⟨false, 37286898023824985⟩), (true, ⟨false, 18643449011912492⟩), (true, ⟨false, 9321724505956246⟩), (true, ⟨false, 8739116724333980⟩), (true, ⟨false, 8593464778928413⟩), (true, ⟨false, 8520638806225630⟩)], [(false, ⟨false, 54872645625546148⟩), (false, ⟨false, 54674934488716326⟩), (false, ⟨false, 54576078920301415⟩), (false, ⟨false, 54551365028197687⟩), (false, ⟨false, 54539008082145823⟩), (false, ⟨false, 54532829609119891⟩), (false, ⟨false, 54529740372606925⟩), (false, ⟨false, 54523922411068590⟩), (false, ⟨false, 54521013430299422⟩)], (.normalized 14 (.active ⟨[0, 0, 0, 1555269], [0, 0, 0, 2171748], [0, 0, 0, 2788228], [0, 0, 0, 3404707], [0, 0, 0, 4021187]⟩) (.active ⟨[0, 0, 0, 1609946], [0, 0, 0, 993467], [0, 0, 0, 376987], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 77184231821138636⟩), (false, ⟨false, 60071146162217524⟩), (false, ⟨false, 51514603332756968⟩), (false, ⟨false, 50445035479074398⟩), (false, ⟨false, 49910251552233113⟩), (false, ⟨false, 49776555570522792⟩), (false, ⟨false, 49743131575095211⟩), (true, ⟨false, 34226171317842223⟩), (true, ⟨false, 17113085658921111⟩), (true, ⟨false, 8556542829460555⟩), (true, ⟨false, 6417407122095416⟩), (true, ⟨false, 5347839268412846⟩), (true, ⟨false, 4813055341571561⟩), (true, ⟨false, 4545663378150919⟩), (true, ⟨false, 4411967396440598⟩), (true, ⟨false, 4378543401013017⟩)], [(false, ⟨false, 48894997691120361⟩), (false, ⟨false, 48470930749132936⟩), (false, ⟨false, 48364914013636079⟩), (false, ⟨false, 48311905645887651⟩), (false, ⟨false, 48285401462013437⟩), (false, ⟨false, 48272149370076330⟩), (false, ⟨false, 48265523324107776⟩), (false, ⟨false, 48262210301123499⟩), (false, ⟨false, 48260553789631361⟩), (false, ⟨false, 48239840925231615⟩), (false, ⟨false, 48229484493031742⟩), (false, ⟨false, 48224306276931805⟩), (false, ⟨false, 48221717168881837⟩), (false, ⟨false, 48220422614856853⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64535765323730215⟩), (false, ⟨false, 46472734375897513⟩), (false, ⟨false, 41956976638939337⟩), (false, ⟨false, 39699097770460249⟩), (false, ⟨false, 38570158336220705⟩), (false, ⟨false, 38005688619100933⟩), (false, ⟨false, 37723453760541047⟩), (false, ⟨false, 37652895045901075⟩), (true, ⟨false, 52652585866016972⟩), (true, ⟨false, 34589554918184270⟩), (true, ⟨false, 25558039444267919⟩), (true, ⟨false, 24429100010028375⟩), (true, ⟨false, 24146865151468489⟩), (true, ⟨false, 24129225472808496⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 8618560], [0, 0, 0, 7945280], [0, 0, 0, 7272001], [0, 0, 0, 6598722], [0, 0, 0, 5925443]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 61862237397311491⟩), (false, ⟨false, 45250472199754550⟩), (false, ⟨false, 36944589600976079⟩), (false, ⟨false, 32791648301586844⟩), (true, ⟨false, 49548165741669367⟩), (true, ⟨false, 32936400544112426⟩), (true, ⟨false, 24630517945333955⟩), (true, ⟨false, 20477576645944720⟩), (true, ⟨false, 19958458983521065⟩), (true, ⟨false, 19698900152309238⟩), (true, ⟨false, 19682677725358498⟩)], [(false, ⟨false, 32532089470375016⟩), (false, ⟨false, 32402310054769102⟩), (false, ⟨false, 32337420346966145⟩), (false, ⟨false, 32304975493064667⟩), (false, ⟨false, 32288753066113928⟩), (false, ⟨false, 32280641852638558⟩), (false, ⟨false, 32276586245900873⟩), (false, ⟨false, 32274558442532031⟩), (false, ⟨false, 32273544540847610⟩), (false, ⟨false, 32216750204306203⟩), (false, ⟨false, 32188353036035500⟩), (false, ⟨false, 32174154451900148⟩), (false, ⟨false, 32167055159832472⟩), (false, ⟨false, 32163505513798634⟩), (false, ⟨false, 32161730690781715⟩), (false, ⟨false, 32160843279273256⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_131 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_131 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_132 : SlimCountTreeJ := .split 0 t_bn_p40_130 t_bn_p40_131

private theorem ok_bn_p40_132 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_132 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_130 ok_bn_p40_131

private def t_bn_p40_133 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_133 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_133 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_134 : SlimCountTreeJ := .split 1 t_bn_p40_132 t_bn_p40_133

private theorem ok_bn_p40_134 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_134 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_132 ok_bn_p40_133

private def t_bn_p40_135 : SlimCountTreeJ := .split 3 t_bn_p40_127 t_bn_p40_134

private theorem ok_bn_p40_135 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_135 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_127 ok_bn_p40_134

private def t_bn_p40_136 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_136 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_136 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_137 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 43825773781158413⟩), (false, ⟨false, 28974481189118037⟩), (false, ⟨false, 21548834893097849⟩), (false, ⟨false, 17836011745087755⟩), (false, ⟨false, 15979600171082708⟩), (false, ⟨false, 15965096955660793⟩), (true, ⟨false, 62209135541062415⟩), (true, ⟨false, 47357842949022039⟩), (true, ⟨false, 39932196653001851⟩), (true, ⟨false, 36219373504991757⟩), (true, ⟨false, 34362961930986710⟩), (true, ⟨false, 34130910484236079⟩), (true, ⟨false, 34101904053392250⟩), (true, ⟨false, 34087400837970335⟩)], [(false, ⟨false, 15044142776369227⟩), (false, ⟨false, 14813904231546335⟩), (false, ⟨false, 14698784959134889⟩), (false, ⟨false, 14641225322929166⟩), (false, ⟨false, 14612445504826305⟩), (false, ⟨false, 14598055595774874⟩), (false, ⟨false, 14590860641249159⟩), (false, ⟨false, 14587263163986301⟩), (false, ⟨false, 14585464425354872⟩), (false, ⟨false, 14584565056039158⟩), (false, ⟨false, 14584115371381301⟩), (true, ⟨false, 33296975597475999⟩), (true, ⟨false, 32901762977228831⟩), (true, ⟨false, 32704156667105247⟩), (true, ⟨false, 32605353512043455⟩), (true, ⟨false, 32555951934512559⟩), (true, ⟨false, 32531251145747111⟩), (true, ⟨false, 32518900751364387⟩), (true, ⟨false, 32512725554173025⟩), (true, ⟨false, 32509637955577344⟩), (true, ⟨false, 32508094156279504⟩), (true, ⟨false, 32507322256630584⟩), (true, ⟨false, 32506936306806124⟩), (false, ⟨false, 14353651984229481⟩), (false, ⟨false, 14238420290653571⟩), (false, ⟨false, 14180804443865616⟩), (false, ⟨false, 14151996520471639⟩), (false, ⟨false, 14137592558774650⟩), (false, ⟨false, 14130390577926156⟩), (false, ⟨false, 14126789587501909⟩), (false, ⟨false, 14124989092289785⟩), (false, ⟨false, 14124088844683723⟩), (false, ⟨false, 14123638720880692⟩), (false, ⟨false, 14123413658979177⟩), (false, ⟨false, 14123301128028419⟩), (true, ⟨false, 32506743331893894⟩), (true, ⟨false, 32506646844437779⟩), (true, ⟨false, 32506598600709721⟩), (true, ⟨false, 32506574478845692⟩), (true, ⟨false, 32506562417913678⟩), (true, ⟨false, 32506556387447671⟩), (true, ⟨false, 32506553372214667⟩), (true, ⟨false, 32506551864598165⟩), (true, ⟨false, 32506551110789914⟩), (true, ⟨false, 32506550733885789⟩), (true, ⟨false, 32506550545433726⟩), (true, ⟨false, 32506550451207695⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 49360023665038707⟩), (false, ⟨false, 31770495249239955⟩), (false, ⟨false, 27373113145290267⟩), (false, ⟨false, 25174422093315423⟩), (false, ⟨false, 24075076567328001⟩), (false, ⟨false, 24057899293484447⟩), (true, ⟨false, 67828327524708479⟩), (true, ⟨false, 50238799108909727⟩), (true, ⟨false, 45841417004960039⟩), (true, ⟨false, 43642725952985195⟩), (true, ⟨false, 42543380426997773⟩), (true, ⟨false, 42268544045500917⟩), (true, ⟨false, 42131125854752489⟩), (true, ⟨false, 42062416759378275⟩), (true, ⟨false, 42045239485534721⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6245266], [0, 0, 0, 5749957], [0, 0, 0, 5254648], [0, 0, 0, 4759339], [0, 0, 0, 4266412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_137 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_137 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_138 : SlimCountTreeJ := .split 3 t_bn_p40_136 t_bn_p40_137

private theorem ok_bn_p40_138 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_138 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_136 ok_bn_p40_137

private def t_bn_p40_139 : SlimCountTreeJ := .split 2 t_bn_p40_135 t_bn_p40_138

private theorem ok_bn_p40_139 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_139 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_135 ok_bn_p40_138

private def t_bn_p40_140 : SlimCountTreeJ := .split 1 t_bn_p40_126 t_bn_p40_139

private theorem ok_bn_p40_140 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_140 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_126 ok_bn_p40_139

private def t_bn_p40_141 : SlimCountTreeJ := .split 3 t_bn_p40_51 t_bn_p40_140

private theorem ok_bn_p40_141 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_141 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_51 ok_bn_p40_140

private def t_bn_p40_142 : SlimCountTreeJ := .split 1 t_bn_p40_32 t_bn_p40_141

private theorem ok_bn_p40_142 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_142 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_32 ok_bn_p40_141

private def t_bn_p40_143 : SlimCountTreeJ :=
  (.split 3 (.leafRhoFloor ⟨40074184, 1000000000⟩ ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p40_143 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_143 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_144 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_144 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ } t_bn_p40_144 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_145 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_145 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ } t_bn_p40_145 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_146 : SlimCountTreeJ := .split 4 t_bn_p40_144 t_bn_p40_145

private theorem ok_bn_p40_146 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_146 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_144 ok_bn_p40_145

private def t_bn_p40_147 : SlimCountTreeJ :=
  (.slim (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 7, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 6, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 6, true⟩))))

private theorem ok_bn_p40_147 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_147 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_148 : SlimCountTreeJ := .split 3 t_bn_p40_146 t_bn_p40_147

private theorem ok_bn_p40_148 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_148 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_146 ok_bn_p40_147

private def t_bn_p40_149 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 128907576969339257⟩), (false, ⟨false, 128541362262039997⟩), (false, ⟨false, 128358254908390367⟩), (false, ⟨false, 128266701231565552⟩), (false, ⟨false, 128220924393153145⟩), (false, ⟨false, 128198035973946941⟩), (true, ⟨false, 23437469172483196⟩), (true, ⟨false, 11718734586241598⟩), (true, ⟨false, 10253892762961398⟩), (true, ⟨false, 9887682307141348⟩), (true, ⟨false, 9796129693186335⟩), (true, ⟨false, 9750353386208829⟩), (true, ⟨false, 9738909309464452⟩)], [(false, ⟨false, 128195348149328243⟩), (true, ⟨false, 9734153982653190⟩)], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 329540], [0, 0, 342862], [0, 0, 356183], [0, 0, 369505], [0, 0, 382827]⟩)⟩, [], [4], 5, true⟩))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 128907304874669860⟩), (false, ⟨false, 128357987065200180⟩), (false, ⟨false, 128220657612832760⟩), (false, ⟨false, 128203491431286832⟩), (true, ⟨false, 35156339806059492⟩), (true, ⟨false, 32959068568180773⟩), (true, ⟨false, 31860432949241414⟩), (true, ⟨false, 31311115139771734⟩), (true, ⟨false, 31242450413588024⟩), (true, ⟨false, 31208118050496169⟩)], [(false, ⟨false, 128195080169967819⟩), (true, ⟨false, 31192879711604325⟩)], (.coupledZero 16)⟩, [], [4, 6], 5, true⟩)))

private theorem ok_bn_p40_149 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ } t_bn_p40_149 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_150 : SlimCountTreeJ := .split 4 t_bn_p40_148 t_bn_p40_149

private theorem ok_bn_p40_150 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_150 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_148 ok_bn_p40_149

private def t_bn_p40_151 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_bn_p40_151 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_151 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_152 : SlimCountTreeJ := .split 3 t_bn_p40_150 t_bn_p40_151

private theorem ok_bn_p40_152 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_152 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_150 ok_bn_p40_151

private def t_bn_p40_153 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p40_153 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_153 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_154 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 271647], [0, 0, 284887], [0, 0, 298126], [0, 0, 311366], [0, 0, 324605]⟩)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 6, true⟩)))

private theorem ok_bn_p40_154 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ } t_bn_p40_154 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_155 : SlimCountTreeJ := .split 4 t_bn_p40_153 t_bn_p40_154

private theorem ok_bn_p40_155 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_155 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_153 ok_bn_p40_154

private def t_bn_p40_156 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p40_156 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_156 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_157 : SlimCountTreeJ := .split 3 t_bn_p40_155 t_bn_p40_156

private theorem ok_bn_p40_157 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_157 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_155 ok_bn_p40_156

private def t_bn_p40_158 : SlimCountTreeJ := .split 0 t_bn_p40_152 t_bn_p40_157

private theorem ok_bn_p40_158 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_158 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_152 ok_bn_p40_157

private def t_bn_p40_159 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4, 6], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 101421086478236225⟩), (false, ⟨false, 84517572065196854⟩), (false, ⟨false, 84253454652493113⟩), (false, ⟨false, 84121395946141243⟩), (true, ⟨false, 118537792481905069⟩), (true, ⟨false, 110086035275385383⟩), (true, ⟨false, 107973095973755461⟩), (true, ⟨false, 107444861148347980⟩), (true, ⟨false, 107411846471760012⟩)], [], (.coupledZero 14)⟩, [], [4], 5, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p40_159 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_159 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_160 : SlimCountTreeJ := .split 1 t_bn_p40_158 t_bn_p40_159

private theorem ok_bn_p40_160 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_160 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_158 ok_bn_p40_159

private def t_bn_p40_161 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_bn_p40_161 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_161 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_162 : SlimCountTreeJ := .split 3 t_bn_p40_160 t_bn_p40_161

private theorem ok_bn_p40_162 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_162 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_160 ok_bn_p40_161

private def t_bn_p40_163 : SlimCountTreeJ := .split 1 t_bn_p40_143 t_bn_p40_162

private theorem ok_bn_p40_163 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_163 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_143 ok_bn_p40_162

private def t_bn_p40_164 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))

private theorem ok_bn_p40_164 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_164 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_165 : SlimCountTreeJ := .split 3 t_bn_p40_163 t_bn_p40_164

private theorem ok_bn_p40_165 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_165 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_163 ok_bn_p40_164

private def t_bn_p40_166 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3360824], [0, 0, 0, 3170629], [0, 0, 0, 2656736], [0, 0, 0, 2142844], [0, 0, 0, 1628952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 97428], [0, 0, 0, 611320], [0, 0, 0, 1125212], [0, 0, 0, 1639105]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71559012930839648⟩), (false, ⟨false, 65268366143707237⟩), (false, ⟨false, 62123042750141031⟩), (false, ⟨false, 61336711901749479⟩), (false, ⟨false, 60943546477553703⟩), (false, ⟨false, 60894400799529231⟩), (false, ⟨false, 60869827960516995⟩), (true, ⟨false, 63207573318025851⟩), (true, ⟨false, 50626279743761029⟩), (true, ⟨false, 49053618046977926⟩), (true, ⟨false, 48267287198586374⟩), (true, ⟨false, 48070704486488486⟩), (true, ⟨false, 48021558808464014⟩), (true, ⟨false, 47996985969451778⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3966684], [0, 0, 0, 4276628], [0, 0, 0, 4586573], [0, 0, 0, 4896517], [0, 0, 0, 5206462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3679746], [0, 0, 0, 3334141], [0, 0, 0, 2988535], [0, 0, 0, 2642929], [0, 0, 0, 2297324]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 257885], [0, 0, 0, 603491], [0, 0, 0, 949096]⟩))⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71724219495884035⟩), (false, ⟨false, 65433983760109943⟩), (false, ⟨false, 62288865892222897⟩), (false, ⟨false, 61502586425251135⟩), (false, ⟨false, 61404301491879664⟩), (false, ⟨false, 61355159025193929⟩), (false, ⟨false, 61330587791851061⟩), (true, ⟨false, 63042366752981463⟩), (true, ⟨false, 50461895281433279⟩), (true, ⟨false, 48889336347489756⟩), (true, ⟨false, 48496196614003875⟩), (true, ⟨false, 48299626747260934⟩), (true, ⟨false, 48201341813889464⟩), (true, ⟨false, 48152199347203729⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5293844], [0, 0, 0, 5314104], [0, 0, 0, 4972958], [0, 0, 0, 4631812], [0, 0, 0, 4290665]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 3673191], [0, 0, 0, 3332045], [0, 0, 0, 2990899], [0, 0, 0, 2649753], [0, 0, 0, 2308607]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 246229], [0, 0, 0, 587375], [0, 0, 0, 928522]⟩))⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p40_166 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_166 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_167 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_167 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_167 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_168 : SlimCountTreeJ := .split 3 t_bn_p40_166 t_bn_p40_167

private theorem ok_bn_p40_168 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_168 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_166 ok_bn_p40_167

private def t_bn_p40_169 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 5, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 81751341155199276⟩), (false, ⟨false, 68126117629332730⟩), (false, ⟨false, 64719811747866093⟩), (false, ⟨false, 63868235277499434⟩), (false, ⟨false, 63442447042316104⟩), (false, ⟨false, 63389223512918187⟩), (true, ⟨false, 107516139197132406⟩), (true, ⟨false, 100703527434199133⟩), (true, ⟨false, 97297221552732496⟩), (true, ⟨false, 96445645082365837⟩), (true, ⟨false, 96339198023570004⟩), (true, ⟨false, 96312586258871046⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3886360], [0, 0, 0, 3372468], [0, 0, 0, 2858576], [0, 0, 0, 2344683], [0, 0, 0, 1830791]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 387844], [0, 0, 0, 901737], [0, 0, 0, 1415629]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81994218386466033⟩), (false, ⟨false, 68328515322055027⟩), (false, ⟨false, 64912089555952275⟩), (false, ⟨false, 64485036335189431⟩), (false, ⟨false, 64271509724808009⟩), (false, ⟨false, 64218128072212653⟩), (false, ⟨false, 64191437245914975⟩), (true, ⟨false, 107435180120043487⟩), (true, ⟨false, 100602328587837984⟩), (true, ⟨false, 97185902821735232⟩), (true, ⟨false, 96972376211353810⟩), (true, ⟨false, 96918994558758454⟩), (true, ⟨false, 96892303732460776⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5193744], [0, 0, 0, 4511451], [0, 0, 0, 3829159], [0, 0, 0, 3146867], [0, 0, 0, 2464574]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 90262], [0, 0, 0, 772554]⟩))⟩, [], [4, 6], 6, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 59809353761911274⟩), (false, ⟨false, 47511245150656000⟩), (false, ⟨false, 46742613362452545⟩), (false, ⟨false, 46358297468350817⟩), (false, ⟨false, 46166139521299953⟩), (false, ⟨false, 46142119777918595⟩), (true, ⟨false, 74957232486954224⟩), (true, ⟨false, 62659123875698950⟩), (true, ⟨false, 61890492087495495⟩), (true, ⟨false, 61866472344114137⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60013395660066847⟩), (false, ⟨false, 47685338446261547⟩), (false, ⟨false, 46914834870398715⟩), (true, ⟨false, 74753190588798652⟩), (true, ⟨false, 62425133374993352⟩), (true, ⟨false, 62328820428010498⟩), (true, ⟨false, 62280663954519071⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p40_169 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_169 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_170 : SlimCountTreeJ := .split 2 t_bn_p40_168 t_bn_p40_169

private theorem ok_bn_p40_170 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_170 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_168 ok_bn_p40_169

private def t_bn_p40_171 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 6, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p40_171 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ } t_bn_p40_171 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_172 : SlimCountTreeJ :=
  (.slim (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩))) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 4, true⟩))))))

private theorem ok_bn_p40_172 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ } t_bn_p40_172 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_173 : SlimCountTreeJ := .split 3 t_bn_p40_171 t_bn_p40_172

private theorem ok_bn_p40_173 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ } t_bn_p40_173 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_171 ok_bn_p40_172

private def t_bn_p40_174 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_174 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨40658, 1000000⟩, a0U := ⟨60987, 1000000⟩ } t_bn_p40_174 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_175 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(true, ⟨false, 29296951750102099⟩), (true, ⟨false, 21972713812576574⟩), (true, ⟨false, 18310594843813811⟩), (true, ⟨false, 17395065101623120⟩), (true, ⟨false, 16937300230527775⟩), (true, ⟨false, 16708417794980102⟩), (true, ⟨false, 16651197186093184⟩), (true, ⟨false, 16622586881649725⟩), (true, ⟨false, 16608281729427995⟩)], [], (.coupledZero 13)⟩, [], [6], 4, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 250829], [0, 0, 255751], [0, 0, 260673], [0, 0, 265594], [0, 0, 270516]⟩)⟩, [], [6], 5, true⟩))))

private theorem ok_bn_p40_175 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨60987, 1000000⟩, a0U := ⟨81316, 1000000⟩ } t_bn_p40_175 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_176 : SlimCountTreeJ := .split 4 t_bn_p40_174 t_bn_p40_175

private theorem ok_bn_p40_176 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ } t_bn_p40_176 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨40658, 1000000⟩, a0U := ⟨60987, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨60987, 1000000⟩, a0U := ⟨81316, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_174 ok_bn_p40_175

private def t_bn_p40_177 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩))) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_177 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨40658, 1000000⟩, a0U := ⟨60987, 1000000⟩ } t_bn_p40_177 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_178 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 270516], [0, 0, 275437], [0, 0, 280359], [0, 0, 285280], [0, 0, 290202]⟩)⟩, [], [4], 5, true⟩)) (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupled 14 ⟨[0, 0, 290202], [0, 0, 295124], [0, 0, 300045], [0, 0, 304967], [0, 0, 309888]⟩)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p40_178 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨60987, 1000000⟩, a0U := ⟨81316, 1000000⟩ } t_bn_p40_178 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_179 : SlimCountTreeJ := .split 4 t_bn_p40_177 t_bn_p40_178

private theorem ok_bn_p40_179 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ } t_bn_p40_179 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨40658, 1000000⟩, a0U := ⟨60987, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨60987, 1000000⟩, a0U := ⟨81316, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_177 ok_bn_p40_178

private def t_bn_p40_180 : SlimCountTreeJ := .split 3 t_bn_p40_176 t_bn_p40_179

private theorem ok_bn_p40_180 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ } t_bn_p40_180 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨32, 64⟩, uShiftU := ⟨33, 64⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨33, 64⟩, uShiftU := ⟨34, 64⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_176 ok_bn_p40_179

private def t_bn_p40_181 : SlimCountTreeJ := .split 4 t_bn_p40_173 t_bn_p40_180

private theorem ok_bn_p40_181 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_181 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_173 ok_bn_p40_180

private def t_bn_p40_182 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 3 (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 8, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p40_182 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ } t_bn_p40_182 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_183 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 4 (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩)) (.split 3 (.split 4 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupled 13 ⟨[0, 0, 416816], [0, 0, 423435], [0, 0, 430055], [0, 0, 436675], [0, 0, 443295]⟩)⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 5, true⟩)))

private theorem ok_bn_p40_183 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ } t_bn_p40_183 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_184 : SlimCountTreeJ := .split 4 t_bn_p40_182 t_bn_p40_183

private theorem ok_bn_p40_184 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_184 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 500000⟩, a0U := ⟨20329, 500000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨20329, 500000⟩, a0U := ⟨40658, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_182 ok_bn_p40_183

private def t_bn_p40_185 : SlimCountTreeJ := .split 3 t_bn_p40_181 t_bn_p40_184

private theorem ok_bn_p40_185 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ } t_bn_p40_185 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨16, 32⟩, uShiftU := ⟨17, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨17, 32⟩, uShiftU := ⟨18, 32⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_181 ok_bn_p40_184

private def t_bn_p40_186 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], (.coupled 11 ⟨[0, 0, 539285], [0, 0, 642594], [0, 0, 745902], [0, 0, 849210], [0, 0, 952518]⟩)⟩, [], [4], 4, true⟩))

private theorem ok_bn_p40_186 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ } t_bn_p40_186 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_187 : SlimCountTreeJ := .split 4 t_bn_p40_185 t_bn_p40_186

private theorem ok_bn_p40_187 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_187 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 250000⟩, a0U := ⟨20329, 250000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨20329, 250000⟩, a0U := ⟨40658, 250000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_185 ok_bn_p40_186

private def t_bn_p40_188 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71889112448323328⟩), (false, ⟨false, 65599710474668299⟩), (false, ⟨false, 62455009487840784⟩), (false, ⟨false, 62061921864487344⟩), (false, ⟨false, 61865378052810624⟩), (false, ⟨false, 61767106146972264⟩), (false, ⟨false, 61742538170512674⟩), (true, ⟨false, 62877473800542170⟩), (true, ⟨false, 50298669853232112⟩), (true, ⟨false, 48726319359818354⟩), (true, ⟨false, 48333231736464914⟩), (true, ⟨false, 48284095783545734⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5251004], [0, 0, 0, 5281162], [0, 0, 0, 4944523], [0, 0, 0, 4607883], [0, 0, 0, 4271243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3362972], [0, 0, 0, 3462200], [0, 0, 0, 3215303], [0, 0, 0, 2968405], [0, 0, 0, 2721508]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 4090], [0, 0, 0, 250987], [0, 0, 0, 497884]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p40_188 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_188 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_189 : SlimCountTreeJ := .split 1 t_bn_p40_187 t_bn_p40_188

private theorem ok_bn_p40_189 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_189 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_187 ok_bn_p40_188

private def t_bn_p40_190 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 6, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p40_190 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_190 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_191 : SlimCountTreeJ := .split 3 t_bn_p40_189 t_bn_p40_190

private theorem ok_bn_p40_191 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_191 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_189 ok_bn_p40_190

private def t_bn_p40_192 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 82463515032686644⟩), (false, ⟨false, 68719595860572203⟩), (false, ⟨false, 67001605964057898⟩), (false, ⟨false, 66142611015800745⟩), (false, ⟨false, 66115767423667709⟩), (true, ⟨false, 107278747904636617⟩), (true, ⟨false, 100406788318579396⟩), (true, ⟨false, 98688798422065091⟩), (true, ⟨false, 98474049685000802⟩), (true, ⟨false, 98366675316468658⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 2896210], [0, 0, 0, 2520352], [0, 0, 0, 2144494], [0, 0, 0, 1768637], [0, 0, 0, 1392779]⟩) (.active ⟨[0, 0, 0, 323183], [0, 0, 0, 699041], [0, 0, 0, 1074898], [0, 0, 0, 1450756], [0, 0, 0, 1826614]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4, 6], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60214509277901583⟩), (false, ⟨false, 47857619040811574⟩), (false, ⟨false, 47664542630857042⟩), (false, ⟨false, 47616273528368409⟩), (true, ⟨false, 74552076970963915⟩), (true, ⟨false, 68373631852418910⟩), (true, ⟨false, 65284409293146408⟩), (true, ⟨false, 63739798013510157⟩), (true, ⟨false, 62967492373692031⟩), (true, ⟨false, 62774415963737499⟩), (true, ⟨false, 62677877758760233⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 60412825357882210⟩), (false, ⟨false, 54220509355503045⟩), (false, ⟨false, 51124351354313463⟩), (false, ⟨false, 49576272353718672⟩), (false, ⟨false, 48802232853421276⟩), (false, ⟨false, 48415213103272578⟩), (false, ⟨false, 48318458165735403⟩), (false, ⟨false, 48270080696966816⟩), (true, ⟨false, 74353760890983289⟩), (true, ⟨false, 68161444888604124⟩), (true, ⟨false, 65065286887414542⟩), (true, ⟨false, 63517207886819751⟩), (true, ⟨false, 63130188136671053⟩), (true, ⟨false, 63033433199133878⟩), (true, ⟨false, 63009244464749584⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_192 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_192 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_193 : SlimCountTreeJ := .split 2 t_bn_p40_191 t_bn_p40_192

private theorem ok_bn_p40_193 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_193 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_191 ok_bn_p40_192

private def t_bn_p40_194 : SlimCountTreeJ := .split 0 t_bn_p40_170 t_bn_p40_193

private theorem ok_bn_p40_194 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_194 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_170 ok_bn_p40_193

private def t_bn_p40_195 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 82075206091893690⟩), (false, ⟨false, 70367213974243930⟩), (false, ⟨false, 70275745285824791⟩), (false, ⟨false, 70230010941615221⟩), (true, ⟨false, 46831968470599039⟩), (true, ⟨false, 35123976352949279⟩), (true, ⟨false, 29269980294124399⟩), (true, ⟨false, 26342982264711959⟩), (true, ⟨false, 25977107511035404⟩), (true, ⟨false, 25885638822616265⟩), (true, ⟨false, 25839904478406695⟩), (true, ⟨false, 25817037306301910⟩)], [(false, ⟨false, 70221469248910064⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 2963172], [0, 0, 0, 3433565], [0, 0, 0, 3903959], [0, 0, 0, 4374352], [0, 0, 0, 4844746]⟩) (.active ⟨[0, 0, 0, 261849], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5154623], [0, 0, 0, 5142825], [0, 0, 0, 5559716], [0, 0, 0, 5976608], [0, 0, 0, 6393499]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5207599], [0, 0, 0, 5197138], [0, 0, 0, 5614029], [0, 0, 0, 6030920], [0, 0, 0, 6447812]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4762398], [0, 0, 0, 5072343], [0, 0, 0, 5382287], [0, 0, 0, 5692232], [0, 0, 0, 6002177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2560730], [0, 0, 0, 2579620], [0, 0, 0, 2194692], [0, 0, 0, 1809765], [0, 0, 0, 1424837]⟩) (.active ⟨[0, 0, 0, 655101], [0, 0, 0, 636212], [0, 0, 0, 1021139], [0, 0, 0, 1406067], [0, 0, 0, 1790994]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4689201], [0, 0, 0, 5105012], [0, 0, 0, 5520825], [0, 0, 0, 5936637], [0, 0, 0, 6352449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5181559], [0, 0, 0, 5159077], [0, 0, 0, 5574889], [0, 0, 0, 5990701], [0, 0, 0, 6406513]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4731852], [0, 0, 0, 5040994], [0, 0, 0, 5350137], [0, 0, 0, 5659279], [0, 0, 0, 5968421]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p40_195 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_195 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_196 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3459768], [0, 0, 0, 3769712], [0, 0, 0, 4079657], [0, 0, 0, 4389601], [0, 0, 0, 4699546]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3494278], [0, 0, 0, 3804222], [0, 0, 0, 4114167], [0, 0, 0, 4424111], [0, 0, 0, 4734056]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 4699546], [0, 0, 0, 5009491], [0, 0, 0, 5319435], [0, 0, 0, 5629380], [0, 0, 0, 5939324]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3592365], [0, 0, 0, 3827562], [0, 0, 0, 4062759], [0, 0, 0, 4297955], [0, 0, 0, 4533152]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 5260516], [0, 0, 0, 5251401], [0, 0, 0, 5668293], [0, 0, 0, 6085184], [0, 0, 0, 6502075]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3950314], [0, 0, 0, 3944547], [0, 0, 0, 4254491], [0, 0, 0, 4564436], [0, 0, 0, 4874381]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66592012675600272⟩), (false, ⟨false, 46165371963532266⟩), (false, ⟨false, 45527039441280140⟩), (false, ⟨false, 45207873180154077⟩), (false, ⟨false, 45167977397513319⟩), (true, ⟨false, 56455750200519685⟩), (true, ⟨false, 36029109488451679⟩), (true, ⟨false, 33475779399443178⟩), (true, ⟨false, 32199114354938927⟩), (true, ⟨false, 32039531224375895⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4081641], [0, 0, 0, 4316838], [0, 0, 0, 4552035], [0, 0, 0, 4787231], [0, 0, 0, 5022428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 80980665906600622⟩), (false, ⟨false, 70463891664220788⟩), (false, ⟨false, 65205504543030871⟩), (false, ⟨false, 63890907762733391⟩), (false, ⟨false, 63233609372584651⟩), (false, ⟨false, 63069284775047466⟩), (false, ⟨false, 63028203625663169⟩), (true, ⟨false, 42067096969519335⟩), (true, ⟨false, 21033548484759667⟩), (true, ⟨false, 18404354924164708⟩), (true, ⟨false, 17747056534015968⟩), (true, ⟨false, 17418407338941598⟩), (true, ⟨false, 17254082741404413⟩), (true, ⟨false, 17171920442635821⟩), (true, ⟨false, 17130839293251525⟩)], [(false, ⟨false, 63016428901694134⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3003836], [0, 0, 0, 3238423], [0, 0, 0, 3473011], [0, 0, 0, 3707599], [0, 0, 0, 3942187]⟩) (.active ⟨[0, 0, 0, 190931], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3570391], [0, 0, 0, 3804979], [0, 0, 0, 4039567], [0, 0, 0, 4274155], [0, 0, 0, 4508743]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 66791374725437125⟩), (false, ⟨false, 46366877008412324⟩), (false, ⟨false, 45728611454755298⟩), (false, ⟨false, 45688719857651733⟩), (true, ⟨false, 56256388150682832⟩), (true, ⟨false, 35831890433658031⟩), (true, ⟨false, 33278828219029930⟩), (true, ⟨false, 32640562665372905⟩), (true, ⟨false, 32321429888544392⟩), (true, ⟨false, 32161863500130136⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4358298], [0, 0, 0, 4416307], [0, 0, 0, 4725449], [0, 0, 0, 5034591], [0, 0, 0, 5343734]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66791374725437125⟩), (false, ⟨false, 46366877008412324⟩), (false, ⟨false, 45728611454755298⟩), (false, ⟨false, 45688719857651733⟩), (true, ⟨false, 56256388150682832⟩), (true, ⟨false, 35831890433658031⟩), (true, ⟨false, 33278828219029930⟩), (true, ⟨false, 32640562665372905⟩), (true, ⟨false, 32321429888544392⟩), (true, ⟨false, 32161863500130136⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4055010], [0, 0, 0, 4289598], [0, 0, 0, 4524186], [0, 0, 0, 4758774], [0, 0, 0, 4993361]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))))

private theorem ok_bn_p40_196 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_196 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_197 : SlimCountTreeJ := .split 1 t_bn_p40_195 t_bn_p40_196

private theorem ok_bn_p40_197 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_197 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_195 ok_bn_p40_196

private def t_bn_p40_198 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3446514], [0, 0, 0, 3809881], [0, 0, 0, 4173249], [0, 0, 0, 4536617], [0, 0, 0, 4899985]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4554659], [0, 0, 0, 5025052], [0, 0, 0, 5495446], [0, 0, 0, 5965839], [0, 0, 0, 6436233]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4529044], [0, 0, 0, 4998220], [0, 0, 0, 5467396], [0, 0, 0, 5936571], [0, 0, 0, 6405747]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4533152], [0, 0, 0, 4768349], [0, 0, 0, 5003545], [0, 0, 0, 5238742], [0, 0, 0, 5473939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 80827929876658174⟩), (false, ⟨false, 70272971626792728⟩), (false, ⟨false, 64995492501860005⟩), (false, ⟨false, 63676122720626824⟩), (false, ⟨false, 63016437830010233⟩), (false, ⟨false, 62995822677178464⟩), (true, ⟨false, 42219832999461784⟩), (true, ⟨false, 21109916499730892⟩), (true, ⟨false, 18471176937264530⟩), (true, ⟨false, 17811492046647939⟩), (true, ⟨false, 17481649601339644⟩), (true, ⟨false, 17316728378685496⟩), (true, ⟨false, 17275498073021959⟩)], [(false, ⟨false, 62989868642559327⟩), (false, ⟨false, 62983916061561923⟩)], (.normalized 17 (.active ⟨[0, 0, 0, 3544018], [0, 0, 0, 3686578], [0, 0, 0, 3829139], [0, 0, 0, 3971700], [0, 0, 0, 4114261]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66592012675600272⟩), (false, ⟨false, 46165371963532266⟩), (false, ⟨false, 45527039441280140⟩), (false, ⟨false, 45207873180154077⟩), (false, ⟨false, 45167977397513319⟩), (true, ⟨false, 56455750200519685⟩), (true, ⟨false, 36029109488451679⟩), (true, ⟨false, 33475779399443178⟩), (true, ⟨false, 32199114354938927⟩), (true, ⟨false, 32039531224375895⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3879706], [0, 0, 0, 4243074], [0, 0, 0, 4606442], [0, 0, 0, 4969809], [0, 0, 0, 5333177]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4508743], [0, 0, 0, 4743330], [0, 0, 0, 4977918], [0, 0, 0, 5212506], [0, 0, 0, 5447094]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 17 (.active ⟨[0, 0, 0, 3290112], [0, 0, 0, 3432303], [0, 0, 0, 3574495], [0, 0, 0, 3716687], [0, 0, 0, 3858879]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66791374725437125⟩), (false, ⟨false, 46366877008412324⟩), (false, ⟨false, 45728611454755298⟩), (false, ⟨false, 45688719857651733⟩), (true, ⟨false, 56256388150682832⟩), (true, ⟨false, 35831890433658031⟩), (true, ⟨false, 33278828219029930⟩), (true, ⟨false, 32640562665372905⟩), (true, ⟨false, 32321429888544392⟩), (true, ⟨false, 32161863500130136⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4993361], [0, 0, 0, 5462537], [0, 0, 0, 5931713], [0, 0, 0, 6400889], [0, 0, 0, 6870064]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p40_198 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_198 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_199 : SlimCountTreeJ := .split 3 t_bn_p40_197 t_bn_p40_198

private theorem ok_bn_p40_199 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_199 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_197 ok_bn_p40_198

private def t_bn_p40_200 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56078907149457219⟩), (false, ⟨false, 44996116830534134⟩), (false, ⟨false, 39454721671072592⟩), (false, ⟨false, 38069372881207206⟩), (false, ⟨false, 37896204282474032⟩), (true, ⟨false, 72828267413035510⟩), (true, ⟨false, 61745477094112425⟩), (true, ⟨false, 56204081934650883⟩), (true, ⟨false, 54818733144785497⟩), (true, ⟨false, 54732148845418910⟩), (true, ⟨false, 54688856695735616⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5654786], [0, 0, 0, 6460109], [0, 0, 0, 7293892], [0, 0, 0, 8127674], [0, 0, 0, 8961457]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56304065413238769⟩), (false, ⟨false, 45188256683634299⟩), (false, ⟨false, 39630352318832064⟩), (false, ⟨false, 38935614273231784⟩), (false, ⟨false, 38761929761831714⟩), (false, ⟨false, 38718508633981696⟩), (false, ⟨false, 38696798070056687⟩), (true, ⟨false, 72603109149253959⟩), (true, ⟨false, 61487300419649489⟩), (true, ⟨false, 55929396054847254⟩), (true, ⟨false, 55234658009246974⟩), (true, ⟨false, 55147815753546939⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5616778], [0, 0, 0, 6411703], [0, 0, 0, 7243328], [0, 0, 0, 8074952], [0, 0, 0, 8906576]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52356095474542369⟩), (false, ⟨false, 32612730550137249⟩), (false, ⟨false, 30144809934586609⟩), (false, ⟨false, 29527829780698949⟩), (false, ⟨false, 29450707261462991⟩), (false, ⟨false, 29412146001845012⟩), (true, ⟨false, 70691667401577589⟩), (true, ⟨false, 50948302477172469⟩), (true, ⟨false, 48480381861621829⟩), (true, ⟨false, 47863401707734169⟩), (true, ⟨false, 47554911630790339⟩), (true, ⟨false, 47400666592318424⟩), (true, ⟨false, 47362105332700445⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5753163], [0, 0, 0, 6583328], [0, 0, 0, 7417111], [0, 0, 0, 8250893], [0, 0, 0, 9084676]⟩) (.active ⟨[2545688, 0, 0, 0], [1858094, 0, 0, 0], [1166883, 0, 0, 0], [475671, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52602083544273628⟩), (false, ⟨false, 32786636594983694⟩), (false, ⟨false, 30309705726322452⟩), (false, ⟨false, 30290354703911036⟩), (true, ⟨false, 70445679331846330⟩), (true, ⟨false, 50630232382556396⟩), (true, ⟨false, 48153301513895154⟩), (true, ⟨false, 47843685155312498⟩), (true, ⟨false, 47804983110489666⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5714013], [0, 0, 0, 6533685], [0, 0, 0, 7365309], [0, 0, 0, 8196933], [0, 0, 0, 9028557]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 5, true⟩)) .leafJointInward)))

private theorem ok_bn_p40_200 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_200 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_201 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56078907149457219⟩), (false, ⟨false, 44996116830534134⟩), (false, ⟨false, 39454721671072592⟩), (false, ⟨false, 38069372881207206⟩), (false, ⟨false, 37896204282474032⟩), (true, ⟨false, 72828267413035510⟩), (true, ⟨false, 61745477094112425⟩), (true, ⟨false, 56204081934650883⟩), (true, ⟨false, 54818733144785497⟩), (true, ⟨false, 54732148845418910⟩), (true, ⟨false, 54688856695735616⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 6662541], [0, 0, 0, 7282430], [0, 0, 0, 7902319], [0, 0, 0, 8522209], [0, 0, 0, 9142098]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6089147], [0, 0, 0, 6707432], [0, 0, 0, 7325717], [0, 0, 0, 7944001], [0, 0, 0, 8562286]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4717734], [0, 0, 0, 4952931], [0, 0, 0, 5188127], [0, 0, 0, 5423324], [0, 0, 0, 5658521]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5658521], [0, 0, 0, 5893717], [0, 0, 0, 6128914], [0, 0, 0, 6364111], [0, 0, 0, 6599307]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6180934], [0, 0, 0, 6490076], [0, 0, 0, 6799218], [0, 0, 0, 7108361], [0, 0, 0, 7417503]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5628658], [0, 0, 0, 5863245], [0, 0, 0, 6097833], [0, 0, 0, 6332421], [0, 0, 0, 6567009]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward)))

private theorem ok_bn_p40_201 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_201 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_202 : SlimCountTreeJ := .split 3 t_bn_p40_200 t_bn_p40_201

private theorem ok_bn_p40_202 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_202 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_200 ok_bn_p40_201

private def t_bn_p40_203 : SlimCountTreeJ := .split 2 t_bn_p40_199 t_bn_p40_202

private theorem ok_bn_p40_203 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_203 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_199 ok_bn_p40_202

private def t_bn_p40_204 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4662933], [0, 0, 0, 4778270], [0, 0, 0, 4441630], [0, 0, 0, 4104991], [0, 0, 0, 3768351]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2801642], [0, 0, 0, 2551362], [0, 0, 0, 2301082], [0, 0, 0, 2050802], [0, 0, 0, 1800521]⟩) (.active ⟨[0, 0, 0, 405280], [0, 0, 0, 655560], [0, 0, 0, 905840], [0, 0, 0, 1156120], [0, 0, 0, 1406401]⟩))⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4627401], [0, 0, 0, 4756678], [0, 0, 0, 4424589], [0, 0, 0, 4092500], [0, 0, 0, 3760410]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 2793074], [0, 0, 0, 2546177], [0, 0, 0, 2299280], [0, 0, 0, 2052383], [0, 0, 0, 1805485]⟩) (.active ⟨[0, 0, 0, 405215], [0, 0, 0, 652113], [0, 0, 0, 899010], [0, 0, 0, 1145907], [0, 0, 0, 1392804]⟩))⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2592534], [0, 0, 0, 2822978], [0, 0, 0, 2633056], [0, 0, 0, 2443135], [0, 0, 0, 2253214]⟩) (.active ⟨[0, 0, 0, 593420], [0, 0, 0, 362977], [0, 0, 0, 552898], [0, 0, 0, 742819], [0, 0, 0, 932741]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 81136168317119773⟩), (false, ⟨false, 70658269677369727⟩), (false, ⟨false, 65419320357494704⟩), (false, ⟨false, 64109583027525948⟩), (false, ⟨false, 63454714362541570⟩), (false, ⟨false, 63127280030049381⟩), (false, ⟨false, 63045421446926333⟩), (false, ⟨false, 63004492155364809⟩), (true, ⟨false, 41911594559000184⟩), (true, ⟨false, 20955797279500092⟩), (true, ⟨false, 18336322619562580⟩), (true, ⟨false, 17026585289593824⟩), (true, ⟨false, 16944726706470776⟩)], [(false, ⟨false, 62998686511224856⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 2605755], [0, 0, 0, 2415834], [0, 0, 0, 2225913], [0, 0, 0, 2035992], [0, 0, 0, 1846070]⟩) (.active ⟨[0, 0, 0, 580199], [0, 0, 0, 770121], [0, 0, 0, 960042], [0, 0, 0, 1149963], [0, 0, 0, 1339884]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66990367949314497⟩), (false, ⟨false, 46570041894030445⟩), (false, ⟨false, 46250974299416631⟩), (false, ⟨false, 46171207400763177⟩), (false, ⟨false, 46131323951436450⟩), (true, ⟨false, 56057394926805461⟩), (true, ⟨false, 35637068871521409⟩), (true, ⟨false, 33084528114610902⟩), (true, ⟨false, 32446392925383275⟩), (true, ⟨false, 32286859128076368⟩), (true, ⟨false, 32246975678749641⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3284776], [0, 0, 0, 3559690], [0, 0, 0, 4027496], [0, 0, 0, 4495302], [0, 0, 0, 4963108]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 1986182], [0, 0, 0, 2024143], [0, 0, 0, 1734690], [0, 0, 0, 1445236], [0, 0, 0, 1155783]⟩) (.active ⟨[0, 0, 0, 1191234], [0, 0, 0, 1153273], [0, 0, 0, 1442726], [0, 0, 0, 1732180], [0, 0, 0, 2021633]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67189100232690990⟩), (false, ⟨false, 46774960595499866⟩), (false, ⟨false, 46615475129584310⟩), (false, ⟨false, 46535732396626532⟩), (true, ⟨false, 55858662643428968⟩), (true, ⟨false, 35444523006237844⟩), (true, ⟨false, 32892755551588953⟩), (true, ⟨false, 32573784619757841⟩), (true, ⟨false, 32414299153842285⟩), (true, ⟨false, 32334556420884507⟩), (true, ⟨false, 32294685054405618⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4297835], [0, 0, 0, 4655277], [0, 0, 0, 5269754], [0, 0, 0, 5884230], [0, 0, 0, 6498707]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)))))

private theorem ok_bn_p40_204 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_204 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_205 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 1366298], [0, 0, 0, 986456], [0, 0, 0, 606613], [0, 0, 0, 226771], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1840624], [0, 0, 0, 2220466], [0, 0, 0, 2600309], [0, 0, 0, 2980151], [0, 0, 0, 3359994]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81136168317119773⟩), (false, ⟨false, 70658269677369727⟩), (false, ⟨false, 65419320357494704⟩), (false, ⟨false, 64109583027525948⟩), (false, ⟨false, 63454714362541570⟩), (false, ⟨false, 63127280030049381⟩), (false, ⟨false, 63045421446926333⟩), (false, ⟨false, 63004492155364809⟩), (true, ⟨false, 41911594559000184⟩), (true, ⟨false, 20955797279500092⟩), (true, ⟨false, 18336322619562580⟩), (true, ⟨false, 17026585289593824⟩), (true, ⟨false, 16944726706470776⟩)], [(false, ⟨false, 62998686511224856⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 1426046], [0, 0, 0, 1132626], [0, 0, 0, 839207], [0, 0, 0, 545788], [0, 0, 0, 252369]⟩) (.active ⟨[0, 0, 0, 1759909], [0, 0, 0, 2053328], [0, 0, 0, 2346748], [0, 0, 0, 2640167], [0, 0, 0, 2933586]⟩))⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66990367949314497⟩), (false, ⟨false, 46570041894030445⟩), (false, ⟨false, 46250974299416631⟩), (false, ⟨false, 46171207400763177⟩), (false, ⟨false, 46131323951436450⟩), (true, ⟨false, 56057394926805461⟩), (true, ⟨false, 35637068871521409⟩), (true, ⟨false, 33084528114610902⟩), (true, ⟨false, 32446392925383275⟩), (true, ⟨false, 32286859128076368⟩), (true, ⟨false, 32246975678749641⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 4963108], [0, 0, 0, 5430914], [0, 0, 0, 5898720], [0, 0, 0, 6366526], [0, 0, 0, 6834332]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3502093], [0, 0, 0, 3862288], [0, 0, 0, 4222483], [0, 0, 0, 4582678], [0, 0, 0, 4942873]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)))))

private theorem ok_bn_p40_205 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_205 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_206 : SlimCountTreeJ := .split 3 t_bn_p40_204 t_bn_p40_205

private theorem ok_bn_p40_206 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_206 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_204 ok_bn_p40_205

private def t_bn_p40_207 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56526004432542742⟩), (false, ⟨false, 45378404711827159⟩), (false, ⟨false, 39804604851469367⟩), (false, ⟨false, 39456242360197005⟩), (false, ⟨false, 39434469704492482⟩), (true, ⟨false, 72381170129949987⟩), (true, ⟨false, 61233570409234404⟩), (true, ⟨false, 55659770548876612⟩), (true, ⟨false, 55572679926058521⟩), (true, ⟨false, 55550907270353998⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5577279], [0, 0, 0, 6361828], [0, 0, 0, 7191024], [0, 0, 0, 8020221], [0, 0, 0, 8849417]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56744867605286356⟩), (false, ⟨false, 45566677657374514⟩), (false, ⟨false, 42772130170396553⟩), (false, ⟨false, 41374856426907573⟩), (false, ⟨false, 40676219555163083⟩), (false, ⟨false, 40326901119290838⟩), (false, ⟨false, 40152241901354715⟩), (true, ⟨false, 72162306957206373⟩), (true, ⟨false, 60984117009294531⟩), (true, ⟨false, 58189569522316570⟩), (true, ⟨false, 56792295778827590⟩), (true, ⟨false, 56093658907083100⟩), (true, ⟨false, 55918999689146977⟩), (true, ⟨false, 55897167286904961⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5536333], [0, 0, 0, 6310042], [0, 0, 0, 7136544], [0, 0, 0, 7963046], [0, 0, 0, 8789548]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52844567581509218⟩), (false, ⟨false, 32959712750441207⟩), (false, ⟨false, 31716909323499456⟩), (false, ⟨false, 31095507610028580⟩), (true, ⟨false, 70203195294610739⟩), (true, ⟨false, 50318340463542728⟩), (true, ⟨false, 49075537036600977⟩), (true, ⟨false, 48454135323130101⟩), (true, ⟨false, 48298784894762382⟩), (true, ⟨false, 48221109680578522⟩), (true, ⟨false, 48201690877032557⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5673263], [0, 0, 0, 6482654], [0, 0, 0, 7311850], [0, 0, 0, 8141046], [0, 0, 0, 8970243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53083703308590442⟩), (false, ⟨false, 33132056893872406⟩), (false, ⟨false, 31885078992952528⟩), (false, ⟨false, 31865594963250654⟩), (true, ⟨false, 69964059567529515⟩), (true, ⟨false, 50012413152811479⟩), (true, ⟨false, 48765435251891601⟩), (true, ⟨false, 48609563014276616⟩), (true, ⟨false, 48570594954872869⟩), (true, ⟨false, 48551110925170996⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 5630967], [0, 0, 0, 6429853], [0, 0, 0, 7256355], [0, 0, 0, 8082857], [0, 0, 0, 8909359]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_207 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_207 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_208 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6051531], [0, 0, 0, 6668010], [0, 0, 0, 7284490], [0, 0, 0, 7900969], [0, 0, 0, 8517449]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6142756], [0, 0, 0, 6450996], [0, 0, 0, 6759236], [0, 0, 0, 7067476], [0, 0, 0, 7375715]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7375715], [0, 0, 0, 7683955], [0, 0, 0, 7992195], [0, 0, 0, 8300435], [0, 0, 0, 8608674]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 6102590], [0, 0, 0, 6409828], [0, 0, 0, 6717067], [0, 0, 0, 7024305], [0, 0, 0, 7331543]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 7331543], [0, 0, 0, 7638781], [0, 0, 0, 7946020], [0, 0, 0, 8253258], [0, 0, 0, 8560496]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 4, true⟩)))))

private theorem ok_bn_p40_208 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_208 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_209 : SlimCountTreeJ := .split 3 t_bn_p40_207 t_bn_p40_208

private theorem ok_bn_p40_209 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_209 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_207 ok_bn_p40_208

private def t_bn_p40_210 : SlimCountTreeJ := .split 2 t_bn_p40_206 t_bn_p40_209

private theorem ok_bn_p40_210 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_210 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_206 ok_bn_p40_209

private def t_bn_p40_211 : SlimCountTreeJ := .split 0 t_bn_p40_203 t_bn_p40_210

private theorem ok_bn_p40_211 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_211 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_203 ok_bn_p40_210

private def t_bn_p40_212 : SlimCountTreeJ := .split 1 t_bn_p40_194 t_bn_p40_211

private theorem ok_bn_p40_212 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_212 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_194 ok_bn_p40_211

private def t_bn_p40_213 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 88431268651154705⟩), (false, ⟨false, 73692723875962254⟩), (false, ⟨false, 71850405779063197⟩), (false, ⟨false, 70929246730613669⟩), (false, ⟨false, 70698956968501287⟩), (false, ⟨false, 70641384527973191⟩), (true, ⟨false, 111148908384853368⟩), (true, ⟨false, 103779635997257142⟩), (true, ⟨false, 101937317900358085⟩), (true, ⟨false, 101016158851908557⟩), (true, ⟨false, 100555579327683793⟩), (true, ⟨false, 100440434446627602⟩)], [(true, ⟨false, 100421459154949640⟩)], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 6, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 88926009870128722⟩), (false, ⟨false, 74105008225107268⟩), (false, ⟨false, 73178695622293427⟩), (true, ⟨false, 110983994645195362⟩), (true, ⟨false, 103573493822684635⟩), (true, ⟨false, 102647181219870794⟩), (true, ⟨false, 102415603069167333⟩), (true, ⟨false, 102386655800329400⟩)], [], (.coupledZero 16)⟩, [], [6], 7, true⟩))))

private theorem ok_bn_p40_213 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_213 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_214 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 102554253858751988⟩), (false, ⟨false, 95966023682816803⟩), (false, ⟨false, 94318966138833006⟩), (false, ⟨false, 93907201752837057⟩), (false, ⟨false, 93701319559839082⟩), (true, ⟨false, 79058762111222221⟩), (true, ⟨false, 65882301759351851⟩), (true, ⟨false, 62588186671384258⟩), (true, ⟨false, 60941129127400462⟩), (true, ⟨false, 60117600355408564⟩), (true, ⟨false, 59705835969412615⟩), (true, ⟨false, 59499953776414640⟩), (true, ⟨false, 59448483228165146⟩), (true, ⟨false, 59422747954040399⟩)], [], (.coupledZero 18)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 5, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5019128], [0, 0, 0, 5382496], [0, 0, 0, 5745864], [0, 0, 0, 6109231], [0, 0, 0, 6472599]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 5, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 6, true⟩)))

private theorem ok_bn_p40_214 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_214 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_215 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 8726886], [0, 0, 0, 9346776], [0, 0, 0, 9966665], [0, 0, 0, 10586554], [0, 0, 0, 11206443]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 75575475248742486⟩), (false, ⟨false, 62979562707285405⟩), (false, ⟨false, 59830584571921134⟩), (false, ⟨false, 59043340038080066⟩), (false, ⟨false, 58649717771159532⟩), (false, ⟨false, 58452906637699265⟩), (false, ⟨false, 58354501070969132⟩), (false, ⟨false, 58305298287604065⟩), (false, ⟨false, 58280696895921532⟩), (true, ⟨false, 103715349479578566⟩), (true, ⟨false, 97417393208850025⟩), (true, ⟨false, 94268415073485755⟩), (true, ⟨false, 93874792806565221⟩), (true, ⟨false, 93776387239835087⟩), (true, ⟨false, 93727184456470020⟩)], [(true, ⟨false, 93711171929559464⟩)], (.coupledZero 16)⟩, [], [6], 5, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 6599307], [0, 0, 0, 7069701], [0, 0, 0, 7540094], [0, 0, 0, 8010488], [0, 0, 0, 8480881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)) .leafJointInward))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [6], 6, true⟩)))))

private theorem ok_bn_p40_215 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_215 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_216 : SlimCountTreeJ := .split 2 t_bn_p40_214 t_bn_p40_215

private theorem ok_bn_p40_216 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_216 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_214 ok_bn_p40_215

private def t_bn_p40_217 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p40_217 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_217 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_218 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 76093220547700293⟩), (false, ⟨false, 63411017123083577⟩), (false, ⟨false, 61825741695006487⟩), (false, ⟨false, 61033103980967942⟩), (false, ⟨false, 60636785123948670⟩), (false, ⟨false, 60438625695439034⟩), (false, ⟨false, 60339545981184216⟩), (false, ⟨false, 60290006124056807⟩), (true, ⟨false, 103542767713259298⟩), (true, ⟨false, 97201666000950940⟩), (true, ⟨false, 95616390572873850⟩), (true, ⟨false, 95418231144364213⟩), (true, ⟨false, 95319151430109395⟩), (true, ⟨false, 95269611572981986⟩)], [], (.coupledZero 15)⟩, [], [6], 6, true⟩)) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [6], 5, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 6, true⟩))))

private theorem ok_bn_p40_218 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_218 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_219 : SlimCountTreeJ := .split 2 t_bn_p40_217 t_bn_p40_218

private theorem ok_bn_p40_219 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_219 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_217 ok_bn_p40_218

private def t_bn_p40_220 : SlimCountTreeJ := .split 0 t_bn_p40_216 t_bn_p40_219

private theorem ok_bn_p40_220 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_220 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_216 ok_bn_p40_219

private def t_bn_p40_221 : SlimCountTreeJ := .split 1 t_bn_p40_213 t_bn_p40_220

private theorem ok_bn_p40_221 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_221 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_213 ok_bn_p40_220

private def t_bn_p40_222 : SlimCountTreeJ := .split 3 t_bn_p40_212 t_bn_p40_221

private theorem ok_bn_p40_222 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_222 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_212 ok_bn_p40_221

private def t_bn_p40_223 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64103921456187666⟩), (false, ⟨false, 46033881974046003⟩), (false, ⟨false, 36998862232975171⟩), (false, ⟨false, 36716517866066707⟩), (false, ⟨false, 36575345682612475⟩), (true, ⟨false, 53084429733559520⟩), (true, ⟨false, 35014390251417857⟩), (true, ⟨false, 25979370510347025⟩), (true, ⟨false, 24849993042713171⟩), (true, ⟨false, 24285304308896244⟩), (true, ⟨false, 24002959941987780⟩), (true, ⟨false, 23932373850260664⟩), (true, ⟨false, 23914727327328885⟩)], [], (.normalized 13 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64320040761177101⟩), (false, ⟨false, 46252409083232131⟩), (false, ⟨false, 37218593244259646⟩), (false, ⟨false, 37148016558017673⟩), (true, ⟨false, 52868310428570085⟩), (true, ⟨false, 34800678750625115⟩), (true, ⟨false, 25766862911652630⟩), (true, ⟨false, 24637635931781069⟩), (true, ⟨false, 24073022441845289⟩), (true, ⟨false, 24037734098724302⟩)], [], (.normalized 14 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_223 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_223 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_224 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64184915970742864⟩), (false, ⟨false, 46049721897580775⟩), (false, ⟨false, 41515923379290253⟩), (false, ⟨false, 39249024120144992⟩), (false, ⟨false, 38115574490572361⟩), (true, ⟨false, 53003435219004323⟩), (true, ⟨false, 34868241145842234⟩), (true, ⟨false, 25800644109261190⟩), (true, ⟨false, 25233919294474874⟩), (true, ⟨false, 25092238090778295⟩), (true, ⟨false, 25074527940316222⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 5064872], [0, 0, 0, 5533066], [0, 0, 0, 6001260], [0, 0, 0, 6469455], [0, 0, 0, 6937649]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_224 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_224 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_225 : SlimCountTreeJ := .split 3 t_bn_p40_223 t_bn_p40_224

private theorem ok_bn_p40_225 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_225 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_223 ok_bn_p40_224

private def t_bn_p40_226 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 79901453165922201⟩), (false, ⟨false, 61258004154009708⟩), (false, ⟨false, 56597141901031585⟩), (false, ⟨false, 55431926337787054⟩), (false, ⟨false, 55286274392381487⟩), (false, ⟨false, 55268067899205791⟩), (true, ⟨false, 37286898023824985⟩), (true, ⟨false, 18643449011912492⟩), (true, ⟨false, 9321724505956246⟩), (true, ⟨false, 8739116724333980⟩), (true, ⟨false, 8593464778928413⟩), (true, ⟨false, 8520638806225630⟩)], [(false, ⟨false, 54872645625546148⟩), (false, ⟨false, 54674934488716326⟩), (false, ⟨false, 54576078920301415⟩), (false, ⟨false, 54551365028197687⟩), (false, ⟨false, 54539008082145823⟩), (false, ⟨false, 54532829609119891⟩), (false, ⟨false, 54529740372606925⟩), (false, ⟨false, 54523922411068590⟩), (false, ⟨false, 54521013430299422⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3051415], [0, 0, 0, 3235302], [0, 0, 0, 3045381], [0, 0, 0, 2855460], [0, 0, 0, 2665539]⟩) (.active ⟨[0, 0, 0, 113799], [0, 0, 0, 0], [0, 0, 0, 119834], [0, 0, 0, 309755], [0, 0, 0, 499676]⟩))⟩, [], [6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 80073205846521800⟩), (false, ⟨false, 61515633174909106⟩), (false, ⟨false, 56876240007005932⟩), (false, ⟨false, 55716391715030138⟩), (false, ⟨false, 55426429642036189⟩), (false, ⟨false, 55281448605539215⟩), (false, ⟨false, 55208958087290728⟩), (true, ⟨false, 37115145343225387⟩), (true, ⟨false, 18557572671612693⟩), (true, ⟨false, 9278786335806346⟩), (true, ⟨false, 8698862189818449⟩), (true, ⟨false, 8408900116824500⟩), (true, ⟨false, 8263919080327526⟩), (true, ⟨false, 8245796450765404⟩)], [(false, ⟨false, 54826117537790905⟩), (false, ⟨false, 54634697263040994⟩), (false, ⟨false, 54538987125666038⟩), (false, ⟨false, 54491132056978560⟩), (false, ⟨false, 54467204522634821⟩), (false, ⟨false, 54455240755462952⟩), (false, ⟨false, 54449258871877017⟩), (false, ⟨false, 54446267930084050⟩), (false, ⟨false, 54423830024953605⟩), (false, ⟨false, 54412611072388382⟩), (false, ⟨false, 54407001596105771⟩), (false, ⟨false, 54404196857964465⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 3029322], [0, 0, 0, 3026851], [0, 0, 0, 2652142], [0, 0, 0, 2277434], [0, 0, 0, 1902726]⟩) (.active ⟨[0, 0, 0, 127446], [0, 0, 0, 129918], [0, 0, 0, 504626], [0, 0, 0, 879334], [0, 0, 0, 1254043]⟩))⟩, [], [6], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64535765323730215⟩), (false, ⟨false, 46472734375897513⟩), (false, ⟨false, 41956976638939337⟩), (false, ⟨false, 39699097770460249⟩), (false, ⟨false, 38570158336220705⟩), (false, ⟨false, 38005688619100933⟩), (false, ⟨false, 37723453760541047⟩), (false, ⟨false, 37652895045901075⟩), (true, ⟨false, 52652585866016972⟩), (true, ⟨false, 34589554918184270⟩), (true, ⟨false, 25558039444267919⟩), (true, ⟨false, 24429100010028375⟩), (true, ⟨false, 24146865151468489⟩), (true, ⟨false, 24129225472808496⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4405367], [0, 0, 0, 4781980], [0, 0, 0, 5398459], [0, 0, 0, 6014939], [0, 0, 0, 6631418]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64751211422694655⟩), (false, ⟨false, 46694959212446132⟩), (false, ⟨false, 42180896159884001⟩), (false, ⟨false, 39923864633602935⟩), (false, ⟨false, 38795348870462402⟩), (false, ⟨false, 38231090988892136⟩), (false, ⟨false, 38090026518499569⟩), (true, ⟨false, 52437139767052531⟩), (true, ⟨false, 34380887556804008⟩), (true, ⟨false, 25352761451679746⟩), (true, ⟨false, 24224245688539213⟩), (true, ⟨false, 24153713453342929⟩)], [], (.coupledZero 15)⟩, [], [6], 6, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_226 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_226 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_227 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 80073205846521800⟩), (false, ⟨false, 61515633174909106⟩), (false, ⟨false, 56876240007005932⟩), (false, ⟨false, 55716391715030138⟩), (false, ⟨false, 55426429642036189⟩), (false, ⟨false, 55281448605539215⟩), (false, ⟨false, 55208958087290728⟩), (true, ⟨false, 37115145343225387⟩), (true, ⟨false, 18557572671612693⟩), (true, ⟨false, 9278786335806346⟩), (true, ⟨false, 8698862189818449⟩), (true, ⟨false, 8408900116824500⟩), (true, ⟨false, 8263919080327526⟩), (true, ⟨false, 8245796450765404⟩)], [(false, ⟨false, 54826117537790905⟩), (false, ⟨false, 54634697263040994⟩), (false, ⟨false, 54538987125666038⟩), (false, ⟨false, 54491132056978560⟩), (false, ⟨false, 54467204522634821⟩), (false, ⟨false, 54455240755462952⟩), (false, ⟨false, 54449258871877017⟩), (false, ⟨false, 54446267930084050⟩), (false, ⟨false, 54423830024953605⟩), (false, ⟨false, 54412611072388382⟩), (false, ⟨false, 54407001596105771⟩), (false, ⟨false, 54404196857964465⟩)], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64612824755037056⟩), (false, ⟨false, 46487379210959733⟩), (false, ⟨false, 41956017824940402⟩), (false, ⟨false, 39690337131930737⟩), (false, ⟨false, 39123916958678320⟩), (false, ⟨false, 39053114437021768⟩), (true, ⟨false, 52575526434710130⟩), (true, ⟨false, 34450080890632807⟩), (true, ⟨false, 25387358118594146⟩), (true, ⟨false, 25245753075281041⟩), (true, ⟨false, 25174950553624489⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 3863833], [0, 0, 0, 4223268], [0, 0, 0, 4582703], [0, 0, 0, 4942138], [0, 0, 0, 5301573]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_227 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_227 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_228 : SlimCountTreeJ := .split 3 t_bn_p40_226 t_bn_p40_227

private theorem ok_bn_p40_228 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_228 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨8, 16⟩, uShiftU := ⟨9, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨9, 16⟩, uShiftU := ⟨10, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_226 ok_bn_p40_227

private def t_bn_p40_229 : SlimCountTreeJ := .split 0 t_bn_p40_225 t_bn_p40_228

private theorem ok_bn_p40_229 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_229 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_225 ok_bn_p40_228

private def t_bn_p40_230 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_230 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_230 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_231 : SlimCountTreeJ := .split 1 t_bn_p40_229 t_bn_p40_230

private theorem ok_bn_p40_231 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_231 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_229 ok_bn_p40_230

private def t_bn_p40_232 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 1 (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 3563242], [0, 0, 0, 3676666], [0, 0, 0, 3790091], [0, 0, 0, 3903515], [0, 0, 0, 4016939]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], (.normalized 18 (.active ⟨[0, 0, 0, 3547899], [0, 0, 0, 3661030], [0, 0, 0, 3774161], [0, 0, 0, 3887291], [0, 0, 0, 4000422]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64184915970742864⟩), (false, ⟨false, 46049721897580775⟩), (false, ⟨false, 41515923379290253⟩), (false, ⟨false, 39249024120144992⟩), (false, ⟨false, 38115574490572361⟩), (true, ⟨false, 53003435219004323⟩), (true, ⟨false, 34868241145842234⟩), (true, ⟨false, 25800644109261190⟩), (true, ⟨false, 25233919294474874⟩), (true, ⟨false, 25092238090778295⟩), (true, ⟨false, 25074527940316222⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 5359169], [0, 0, 0, 5720837], [0, 0, 0, 6082506], [0, 0, 0, 6444175], [0, 0, 0, 6805844]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 64165467778753847⟩), (false, ⟨false, 45983454544239116⟩), (false, ⟨false, 41437951235610433⟩), (false, ⟨false, 40301575408453262⟩), (false, ⟨false, 39733387494874677⟩), (false, ⟨false, 39591340516480030⟩), (false, ⟨false, 39555828771881368⟩), (false, ⟨false, 39538072899582037⟩), (true, ⟨false, 53022883410993340⟩), (true, ⟨false, 34840870176478609⟩), (true, ⟨false, 30295366867849926⟩), (true, ⟨false, 28022615213535585⟩), (true, ⟨false, 26886239386378414⟩), (true, ⟨false, 26318051472799829⟩)], [], (.coupledZero 19)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p40_232 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_232 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_233 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 79901453165922201⟩), (false, ⟨false, 61258004154009708⟩), (false, ⟨false, 56597141901031585⟩), (false, ⟨false, 55431926337787054⟩), (false, ⟨false, 55286274392381487⟩), (false, ⟨false, 55268067899205791⟩), (true, ⟨false, 37286898023824985⟩), (true, ⟨false, 18643449011912492⟩), (true, ⟨false, 9321724505956246⟩), (true, ⟨false, 8739116724333980⟩), (true, ⟨false, 8593464778928413⟩), (true, ⟨false, 8520638806225630⟩)], [(false, ⟨false, 54872645625546148⟩), (false, ⟨false, 54674934488716326⟩), (false, ⟨false, 54576078920301415⟩), (false, ⟨false, 54551365028197687⟩), (false, ⟨false, 54539008082145823⟩), (false, ⟨false, 54532829609119891⟩), (false, ⟨false, 54529740372606925⟩), (false, ⟨false, 54523922411068590⟩), (false, ⟨false, 54521013430299422⟩)], (.coupledZero 17)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 80073205846521800⟩), (false, ⟨false, 61515633174909106⟩), (false, ⟨false, 56876240007005932⟩), (false, ⟨false, 55716391715030138⟩), (false, ⟨false, 55426429642036189⟩), (false, ⟨false, 55281448605539215⟩), (false, ⟨false, 55208958087290728⟩), (true, ⟨false, 37115145343225387⟩), (true, ⟨false, 18557572671612693⟩), (true, ⟨false, 9278786335806346⟩), (true, ⟨false, 8698862189818449⟩), (true, ⟨false, 8408900116824500⟩), (true, ⟨false, 8263919080327526⟩), (true, ⟨false, 8245796450765404⟩)], [(false, ⟨false, 54826117537790905⟩), (false, ⟨false, 54634697263040994⟩), (false, ⟨false, 54538987125666038⟩), (false, ⟨false, 54491132056978560⟩), (false, ⟨false, 54467204522634821⟩), (false, ⟨false, 54455240755462952⟩), (false, ⟨false, 54449258871877017⟩), (false, ⟨false, 54446267930084050⟩), (false, ⟨false, 54423830024953605⟩), (false, ⟨false, 54412611072388382⟩), (false, ⟨false, 54407001596105771⟩), (false, ⟨false, 54404196857964465⟩)], (.coupledZero 17)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64612824755037056⟩), (false, ⟨false, 46487379210959733⟩), (false, ⟨false, 41956017824940402⟩), (false, ⟨false, 39690337131930737⟩), (false, ⟨false, 39123916958678320⟩), (false, ⟨false, 39053114437021768⟩), (true, ⟨false, 52575526434710130⟩), (true, ⟨false, 34450080890632807⟩), (true, ⟨false, 25387358118594146⟩), (true, ⟨false, 25245753075281041⟩), (true, ⟨false, 25174950553624489⟩)], [], (.coupledZero 16)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 64590726602705842⟩), (false, ⟨false, 46418551898430584⟩), (false, ⟨false, 41875508222361769⟩), (false, ⟨false, 40739747303344565⟩), (false, ⟨false, 40455807073590264⟩), (true, ⟨false, 52597624587041345⟩), (true, ⟨false, 34425449882766087⟩), (true, ⟨false, 29882406206697272⟩), (true, ⟨false, 27610884368662865⟩), (true, ⟨false, 26475123449645661⟩), (true, ⟨false, 26439630920926373⟩), (true, ⟨false, 26421884656566729⟩)], [], (.coupledZero 18)⟩, [], [4], 5, true⟩))))

private theorem ok_bn_p40_233 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_233 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_234 : SlimCountTreeJ := .split 0 t_bn_p40_232 t_bn_p40_233

private theorem ok_bn_p40_234 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_234 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_232 ok_bn_p40_233

private def t_bn_p40_235 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_235 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_235 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_236 : SlimCountTreeJ := .split 1 t_bn_p40_234 t_bn_p40_235

private theorem ok_bn_p40_236 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_236 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_234 ok_bn_p40_235

private def t_bn_p40_237 : SlimCountTreeJ := .split 3 t_bn_p40_231 t_bn_p40_236

private theorem ok_bn_p40_237 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_237 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_231 ok_bn_p40_236

private def t_bn_p40_238 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 49170077481538225⟩), (false, ⟨false, 31687464597785314⟩), (false, ⟨false, 22946158155908859⟩), (false, ⟨false, 22672992329600219⟩), (false, ⟨false, 22536409416445899⟩), (false, ⟨false, 22468117959868739⟩), (false, ⟨false, 22451045095724449⟩), (true, ⟨false, 68018273708208962⟩), (true, ⟨false, 50535660824456051⟩), (true, ⟨false, 41794354382579596⟩), (true, ⟨false, 41248022729962317⟩), (true, ⟨false, 40974856903653678⟩), (true, ⟨false, 40838273990499358⟩), (true, ⟨false, 40804128262210778⟩), (true, ⟨false, 40787055398066488⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49429216998867506⟩), (false, ⟨false, 31874285249983153⟩), (false, ⟨false, 27485552312762065⟩), (false, ⟨false, 25291185844151521⟩), (false, ⟨false, 24194002609846249⟩), (false, ⟨false, 23645410992693613⟩), (false, ⟨false, 23371115184117295⟩), (false, ⟨false, 23302541231973215⟩), (true, ⟨false, 67759134190879681⟩), (true, ⟨false, 50204202441995328⟩), (true, ⟨false, 41426736567553152⟩), (true, ⟨false, 41289588663264993⟩), (true, ⟨false, 41221014711120913⟩), (true, ⟨false, 41186727735048873⟩), (true, ⟨false, 41169584247012853⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 4257294], [0, 0, 0, 4871771], [0, 0, 0, 5486247], [0, 0, 0, 6100724], [0, 0, 0, 6715200]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 49360023665038707⟩), (false, ⟨false, 31770495249239955⟩), (false, ⟨false, 27373113145290267⟩), (false, ⟨false, 25174422093315423⟩), (false, ⟨false, 24075076567328001⟩), (false, ⟨false, 24057899293484447⟩), (true, ⟨false, 67828327524708479⟩), (true, ⟨false, 50238799108909727⟩), (true, ⟨false, 45841417004960039⟩), (true, ⟨false, 43642725952985195⟩), (true, ⟨false, 42543380426997773⟩), (true, ⟨false, 42268544045500917⟩), (true, ⟨false, 42131125854752489⟩), (true, ⟨false, 42062416759378275⟩), (true, ⟨false, 42045239485534721⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 9037575], [0, 0, 0, 9862334], [0, 0, 0, 10687092], [0, 0, 0, 11511851], [0, 0, 0, 12336609]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_238 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_238 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_239 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49402494714921592⟩), (false, ⟨false, 31762841655999627⟩), (false, ⟨false, 27352928391269135⟩), (false, ⟨false, 26250450075086512⟩), (false, ⟨false, 25699210916995200⟩), (false, ⟨false, 25423591337949544⟩), (false, ⟨false, 25389138890568837⟩), (true, ⟨false, 67785856474825594⟩), (true, ⟨false, 50146203415903629⟩), (true, ⟨false, 45736290151173137⟩), (true, ⟨false, 43531333518807891⟩), (true, ⟨false, 43393523729285063⟩), (true, ⟨false, 43324618834523649⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 6965203], [0, 0, 0, 7430505], [0, 0, 0, 7895808], [0, 0, 0, 8361110], [0, 0, 0, 8826412]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49402494714921592⟩), (false, ⟨false, 31762841655999627⟩), (false, ⟨false, 27352928391269135⟩), (false, ⟨false, 26250450075086512⟩), (false, ⟨false, 25699210916995200⟩), (false, ⟨false, 25423591337949544⟩), (false, ⟨false, 25389138890568837⟩), (true, ⟨false, 67785856474825594⟩), (true, ⟨false, 50146203415903629⟩), (true, ⟨false, 45736290151173137⟩), (true, ⟨false, 43531333518807891⟩), (true, ⟨false, 43393523729285063⟩), (true, ⟨false, 43324618834523649⟩)], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_239 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_239 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_240 : SlimCountTreeJ := .split 3 t_bn_p40_238 t_bn_p40_239

private theorem ok_bn_p40_240 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_240 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_238 ok_bn_p40_239

private def t_bn_p40_241 : SlimCountTreeJ := .split 2 t_bn_p40_237 t_bn_p40_240

private theorem ok_bn_p40_241 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_241 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_237 ok_bn_p40_240

private def t_bn_p40_242 : SlimCountTreeJ := .split 1 t_bn_p40_222 t_bn_p40_241

private theorem ok_bn_p40_242 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_242 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_222 ok_bn_p40_241

private def t_bn_p40_243 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 22)⟩, [], [4], 4, true⟩))))))

private theorem ok_bn_p40_243 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_243 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_244 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_244 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_244 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_245 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 30)⟩, [], [4], 5, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 26)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 28)⟩, [], [4], 5, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_245 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_245 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_246 : SlimCountTreeJ := .split 3 t_bn_p40_244 t_bn_p40_245

private theorem ok_bn_p40_246 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_246 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨6, 8⟩, uShiftU := ⟨7, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨7, 8⟩, uShiftU := ⟨8, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_244 ok_bn_p40_245

private def t_bn_p40_247 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) .leafJointInward) (.split 1 (.split 0 .leafJointInward (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49402494714921592⟩), (false, ⟨false, 31762841655999627⟩), (false, ⟨false, 27352928391269135⟩), (false, ⟨false, 26250450075086512⟩), (false, ⟨false, 25699210916995200⟩), (false, ⟨false, 25423591337949544⟩), (false, ⟨false, 25389138890568837⟩), (true, ⟨false, 67785856474825594⟩), (true, ⟨false, 50146203415903629⟩), (true, ⟨false, 45736290151173137⟩), (true, ⟨false, 43531333518807891⟩), (true, ⟨false, 43393523729285063⟩), (true, ⟨false, 43324618834523649⟩)], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward))) .leafJointInward))

private theorem ok_bn_p40_247 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_247 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_248 : SlimCountTreeJ := .split 2 t_bn_p40_246 t_bn_p40_247

private theorem ok_bn_p40_248 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_248 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_246 ok_bn_p40_247

private def t_bn_p40_249 : SlimCountTreeJ := .split 1 t_bn_p40_243 t_bn_p40_248

private theorem ok_bn_p40_249 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_249 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_243 ok_bn_p40_248

private def t_bn_p40_250 : SlimCountTreeJ := .split 3 t_bn_p40_242 t_bn_p40_249

private theorem ok_bn_p40_250 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_250 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_242 ok_bn_p40_249

private def t_bn_p40_251 : SlimCountTreeJ := .split 1 t_bn_p40_165 t_bn_p40_250

private theorem ok_bn_p40_251 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_251 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_165 ok_bn_p40_250

private def t_bn_p40_252 : SlimCountTreeJ := .split 3 t_bn_p40_142 t_bn_p40_251

private theorem ok_bn_p40_252 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_252 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_142 ok_bn_p40_251

private def t_bn_p40_253 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 46084323656733959⟩), (false, ⟨false, 43584237860879902⟩), (false, ⟨false, 42334194962952873⟩), (false, ⟨false, 42021684238471116⟩), (false, ⟨false, 41865428876230237⟩), (false, ⟨false, 41845896955950127⟩), (true, ⟨false, 10000343183416228⟩), (true, ⟨false, 5000171591708114⟩), (true, ⟨false, 3750128693781085⟩), (true, ⟨false, 3593873331540206⟩)], [(false, ⟨false, 41125657395621077⟩), (false, ⟨false, 40765537615456552⟩), (false, ⟨false, 40585477725374290⟩), (false, ⟨false, 40495447780333159⟩), (false, ⟨false, 40450432807812593⟩), (false, ⟨false, 40427925321552310⟩), (false, ⟨false, 40416671578422169⟩), (false, ⟨false, 40411044706857098⟩), (false, ⟨false, 40408231271074563⟩), (false, ⟨false, 40406824553183295⟩), (false, ⟨false, 40373052333809345⟩), (false, ⟨false, 40356166224122370⟩), (false, ⟨false, 40347723169278882⟩), (false, ⟨false, 40343501641857138⟩), (false, ⟨false, 40341390878146266⟩), (false, ⟨false, 40340335496290830⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_253 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_253 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_254 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 53350662889324642⟩), (false, ⟨false, 52332563507531397⟩), (false, ⟨false, 52205301084807241⟩), (false, ⟨false, 52189393281966721⟩), (false, ⟨false, 52181439380546461⟩), (true, ⟨false, 16289590108691912⟩), (true, ⟨false, 12217192581518934⟩), (true, ⟨false, 11199093199725689⟩), (true, ⟨false, 10690043508829067⟩), (true, ⟨false, 10435518663380756⟩)], [(false, ⟨false, 51236416468051852⟩), (false, ⟨false, 50763905011804548⟩), (false, ⟨false, 50645777147742722⟩), (false, ⟨false, 50586713215711809⟩), (false, ⟨false, 50557181249696352⟩), (false, ⟨false, 50542415266688624⟩), (false, ⟨false, 50535032275184760⟩)], .emptyVarId⟩, [], [], 0, false⟩))) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_254 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_254 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_255 : SlimCountTreeJ := .split 3 t_bn_p40_253 t_bn_p40_254

private theorem ok_bn_p40_255 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_255 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_253 ok_bn_p40_254

private def t_bn_p40_256 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p40_256 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_256 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_257 : SlimCountTreeJ := .split 1 t_bn_p40_255 t_bn_p40_256

private theorem ok_bn_p40_257 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_257 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_255 ok_bn_p40_256

private def t_bn_p40_258 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_258 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_258 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_259 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_259 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_259 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_260 : SlimCountTreeJ := .split 3 t_bn_p40_258 t_bn_p40_259

private theorem ok_bn_p40_260 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_260 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_258 ok_bn_p40_259

private def t_bn_p40_261 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p40_261 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_261 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_262 : SlimCountTreeJ := .split 1 t_bn_p40_260 t_bn_p40_261

private theorem ok_bn_p40_262 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_262 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_260 ok_bn_p40_261

private def t_bn_p40_263 : SlimCountTreeJ := .split 3 t_bn_p40_257 t_bn_p40_262

private theorem ok_bn_p40_263 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_263 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_257 ok_bn_p40_262

private def t_bn_p40_264 : SlimCountTreeJ := .split 1 t_bn_p40_252 t_bn_p40_263

private theorem ok_bn_p40_264 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 5
      spec_bn_p40.rootBoxShift t_bn_p40_264 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_252 ok_bn_p40_263

private def t_bn_p40_265 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))))

private theorem ok_bn_p40_265 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_265 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_266 : SlimCountTreeJ :=
  (.split 3 (.split 1 .leafRhoVarEmpty (.split 0 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leafRhoFloor ⟨47216773, 1000000000⟩ ⟨⟨[(false, ⟨false, 127294682590782385⟩), (false, ⟨false, 126963186021535555⟩), (false, ⟨false, 126797437736912140⟩), (true, ⟨false, 127294682590782385⟩), (true, ⟨false, 126963186021535555⟩), (true, ⟨false, 126797437736912140⟩)], [], (.coupledZero 12)⟩, [], [6], 4, true⟩))) (.leafRhoFloor ⟨40074184, 1000000000⟩ ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩))

private theorem ok_bn_p40_266 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_266 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_267 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 138428703870062009⟩), (false, ⟨false, 128540939307914722⟩), (false, ⟨false, 128231946665347619⟩), (false, ⟨false, 128193322585026731⟩), (true, ⟨false, 138428703870062009⟩), (true, ⟨false, 128540939307914722⟩), (true, ⟨false, 128231946665347619⟩), (true, ⟨false, 128193322585026731⟩)], [], (.coupledZero 14)⟩, [], [6, 8], 6, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 138428703870062009⟩), (false, ⟨false, 128540939307914722⟩), (false, ⟨false, 128231946665347619⟩), (true, ⟨false, 138428703870062009⟩), (true, ⟨false, 128540939307914722⟩), (true, ⟨false, 128231946665347619⟩)], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.split 4 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 142090916012920028⟩), (false, ⟨false, 134034257522201751⟩), (false, ⟨false, 130005928276842613⟩), (false, ⟨false, 128998845965502828⟩), (false, ⟨false, 128495304809832936⟩), (true, ⟨false, 32226633962873107⟩), (true, ⟨false, 31723092807203214⟩), (true, ⟨false, 31471322229368268⟩), (true, ⟨false, 31455586568253583⟩)], [(false, ⟨false, 128486822305013301⟩)], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))))

private theorem ok_bn_p40_267 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_267 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_268 : SlimCountTreeJ :=
  (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 117820859453100457⟩), (false, ⟨false, 109189868989379618⟩), (false, ⟨false, 108110995181414513⟩), (false, ⟨false, 107976135955418874⟩), (false, ⟨false, 107908706342421055⟩), (false, ⟨false, 107874991535922145⟩), (true, ⟨false, 103571885564650062⟩), (true, ⟨false, 86309904637208385⟩), (true, ⟨false, 85231030829243280⟩), (true, ⟨false, 85163601216245460⟩), (true, ⟨false, 85129886409746550⟩)], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 67293701449383115⟩), (false, ⟨false, 63608286312064342⟩), (false, ⟨false, 62686932527734649⟩), (false, ⟨false, 62571763304693437⟩), (true, ⟨false, 79191708172227925⟩), (true, ⟨false, 77349000603568538⟩), (true, ⟨false, 76427646819238845⟩), (true, ⟨false, 75966969927073998⟩), (true, ⟨false, 75736631480991575⟩), (true, ⟨false, 75707839175231272⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10730792], [0, 0, 0, 10259824], [0, 0, 0, 9788857], [0, 0, 0, 9317889], [0, 0, 0, 8846922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 67454625623199213⟩), (false, ⟨false, 63763294769399327⟩), (false, ⟨false, 63301878412674341⟩), (false, ⟨false, 63244201368083717⟩), (true, ⟨false, 79030783998411826⟩), (true, ⟨false, 77185118571511883⟩), (true, ⟨false, 76262285858061911⟩), (true, ⟨false, 76146931768880664⟩), (true, ⟨false, 76089254724290041⟩)], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58265587057595279⟩), (false, ⟨false, 54623987866495574⟩), (false, ⟨false, 52803188270945721⟩), (false, ⟨false, 51892788473170795⟩), (false, ⟨false, 51437588574283332⟩), (false, ⟨false, 51209988624839600⟩), (true, ⟨false, 117352616092813400⟩), (true, ⟨false, 102786219328414580⟩), (true, ⟨false, 95503020946215170⟩), (true, ⟨false, 91861421755115465⟩), (true, ⟨false, 90040622159565613⟩), (true, ⟨false, 89130222361790687⟩), (true, ⟨false, 88675022462903224⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11111011], [0, 0, 0, 10641093], [0, 0, 0, 10171175], [0, 0, 0, 9701257], [0, 0, 0, 9231339]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 94695257734862601⟩), (false, ⟨false, 78912714779052167⟩), (false, ⟨false, 76939896909575862⟩), (false, ⟨false, 75953487974837710⟩), (false, ⟨false, 75706885741153172⟩), (false, ⟨false, 75645235182732037⟩), (true, ⟨false, 114920323709990172⟩), (true, ⟨false, 107029052232084955⟩), (true, ⟨false, 103083416493132346⟩), (true, ⟨false, 102590212025763270⟩), (true, ⟨false, 102528561467342135⟩)], [(true, ⟨false, 102508467840512981⟩)], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)))))))

private theorem ok_bn_p40_268 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_268 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_269 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p40_269 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_269 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_270 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_270 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_270 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_271 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[(false, ⟨false, 101681268579758534⟩), (false, ⟨false, 84734390483132111⟩), (false, ⟨false, 84469595512872323⟩), (false, ⟨false, 84337198027742429⟩), (false, ⟨false, 84270999285177482⟩), (false, ⟨false, 84237899913895008⟩), (true, ⟨false, 118451065114730966⟩), (true, ⟨false, 109977626066417754⟩), (true, ⟨false, 107859266304339451⟩), (true, ⟨false, 107329676363819875⟩), (true, ⟨false, 107296576992537401⟩)], [], (.coupledZero 14)⟩, [], [6], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p40_271 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_271 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_272 : SlimCountTreeJ := .split 3 t_bn_p40_270 t_bn_p40_271

private theorem ok_bn_p40_272 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_272 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_270 ok_bn_p40_271

private def t_bn_p40_273 : SlimCountTreeJ := .split 2 t_bn_p40_269 t_bn_p40_272

private theorem ok_bn_p40_273 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_273 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_269 ok_bn_p40_272

private def t_bn_p40_274 : SlimCountTreeJ := .split 0 t_bn_p40_268 t_bn_p40_273

private theorem ok_bn_p40_274 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_274 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_268 ok_bn_p40_273

private def t_bn_p40_275 : SlimCountTreeJ := .split 1 t_bn_p40_267 t_bn_p40_274

private theorem ok_bn_p40_275 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_275 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 16000000⟩, lamU := ⟨1494207, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 16000000⟩, lamU := ⟨1992276, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_267 ok_bn_p40_274

private def t_bn_p40_276 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[(false, ⟨false, 143555689095638183⟩), (false, ⟨false, 133301711303092598⟩), (false, ⟨false, 130738216854956202⟩), (false, ⟨false, 129456469630888004⟩), (false, ⟨false, 128815596018853905⟩), (false, ⟨false, 128775541418101773⟩), (true, ⟨false, 143555689095638183⟩), (true, ⟨false, 133301711303092598⟩), (true, ⟨false, 130738216854956202⟩), (true, ⟨false, 129456469630888004⟩), (true, ⟨false, 128815596018853905⟩), (true, ⟨false, 128775541418101773⟩)], [], (.coupledZero 14)⟩, [], [6], 6, true⟩)) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 7, true⟩)))))

private theorem ok_bn_p40_276 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_276 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_277 : SlimCountTreeJ := .split 3 t_bn_p40_275 t_bn_p40_276

private theorem ok_bn_p40_277 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_277 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_275 ok_bn_p40_276

private def t_bn_p40_278 : SlimCountTreeJ := .split 1 t_bn_p40_266 t_bn_p40_277

private theorem ok_bn_p40_278 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_278 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨498069, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 8000000⟩, lamU := ⟨996138, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_266 ok_bn_p40_277

private def t_bn_p40_279 : SlimCountTreeJ := .split 3 t_bn_p40_265 t_bn_p40_278

private theorem ok_bn_p40_279 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_279 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_265 ok_bn_p40_278

private def t_bn_p40_280 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))

private theorem ok_bn_p40_280 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_280 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_281 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_281 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_281 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_282 : SlimCountTreeJ := .split 1 t_bn_p40_280 t_bn_p40_281

private theorem ok_bn_p40_282 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_282 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_280 ok_bn_p40_281

private def t_bn_p40_283 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p40_283 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_283 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_284 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p40_284 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_284 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_285 : SlimCountTreeJ := .split 2 t_bn_p40_283 t_bn_p40_284

private theorem ok_bn_p40_285 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_285 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_283 ok_bn_p40_284

private def t_bn_p40_286 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))))

private theorem ok_bn_p40_286 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_286 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_287 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))))))

private theorem ok_bn_p40_287 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_287 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_288 : SlimCountTreeJ := .split 2 t_bn_p40_286 t_bn_p40_287

private theorem ok_bn_p40_288 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_288 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_286 ok_bn_p40_287

private def t_bn_p40_289 : SlimCountTreeJ := .split 0 t_bn_p40_285 t_bn_p40_288

private theorem ok_bn_p40_289 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_289 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_285 ok_bn_p40_288

private def t_bn_p40_290 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79806335762919242⟩), (false, ⟨false, 69506776041488529⟩), (false, ⟨false, 64356996180773172⟩), (false, ⟨false, 61782106250415494⟩), (false, ⟨false, 61138383767826074⟩), (false, ⟨false, 61118267440245154⟩), (true, ⟨false, 41198238885722852⟩), (true, ⟨false, 20599119442861426⟩), (true, ⟨false, 18024229512503747⟩), (true, ⟨false, 16736784547324908⟩), (true, ⟨false, 16093062064735488⟩), (true, ⟨false, 15932131444088133⟩), (true, ⟨false, 15891898788926294⟩)], [(false, ⟨false, 61112771793135034⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79780702610811552⟩), (false, ⟨false, 69563919192378985⟩), (false, ⟨false, 64455527483162702⟩), (false, ⟨false, 61901331628554560⟩), (false, ⟨false, 61262782664902524⟩), (false, ⟨false, 60943508183076506⟩), (false, ⟨false, 60863689562620001⟩), (false, ⟨false, 60823780252391749⟩), (true, ⟨false, 40867133673730265⟩), (true, ⟨false, 20433566836865132⟩), (true, ⟨false, 17879370982256990⟩), (true, ⟨false, 16602273054952919⟩), (true, ⟨false, 15963724091300884⟩), (true, ⟨false, 15644449609474866⟩), (true, ⟨false, 15564630989018361⟩), (true, ⟨false, 15524721678790109⟩), (true, ⟨false, 15504767023675983⟩)], [(false, ⟨false, 60813081907022945⟩), (false, ⟨false, 60807732734338543⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_290 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_290 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_291 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69259449218358236⟩), (false, ⟨false, 57865002161179122⟩), (false, ⟨false, 55016390396884343⟩), (false, ⟨false, 54304237455810648⟩), (false, ⟨false, 53948160985273801⟩), (false, ⟨false, 53770122750005377⟩), (true, ⟨false, 59647725344134493⟩), (true, ⟨false, 48253278286955379⟩), (true, ⟨false, 42556054758365822⟩), (true, ⟨false, 41131748876218433⟩), (true, ⟨false, 40419595935144738⟩), (true, ⟨false, 40241557699876314⟩), (true, ⟨false, 40197048141059208⟩), (true, ⟨false, 40174793361650655⟩)], [], .fast⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_291 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_291 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_292 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65357529355713458⟩), (false, ⟨false, 46133101468394866⟩), (false, ⟨false, 41326994496565218⟩), (false, ⟨false, 40726231125086512⟩), (false, ⟨false, 40425849439347159⟩), (false, ⟨false, 40275658596477482⟩), (true, ⟨false, 54760527677220114⟩), (true, ⟨false, 35536099789901522⟩), (true, ⟨false, 30729992818071874⟩), (true, ⟨false, 28326939332157050⟩), (true, ⟨false, 27726175960678344⟩), (true, ⟨false, 27425794274938991⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 66592012675600272⟩), (false, ⟨false, 46165371963532266⟩), (false, ⟨false, 45527039441280140⟩), (false, ⟨false, 45207873180154077⟩), (false, ⟨false, 45167977397513319⟩), (true, ⟨false, 56455750200519685⟩), (true, ⟨false, 36029109488451679⟩), (true, ⟨false, 33475779399443178⟩), (true, ⟨false, 32199114354938927⟩), (true, ⟨false, 32039531224375895⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 12497572], [0, 0, 0, 12262088], [0, 0, 0, 12026605], [0, 0, 0, 11791121], [0, 0, 0, 11555637]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64364091471611909⟩), (false, ⟨false, 45742834910849434⟩), (false, ⟨false, 41087520770658815⟩), (false, ⟨false, 39923692235611160⟩), (false, ⟨false, 39341777968087333⟩), (false, ⟨false, 39050820834325419⟩), (false, ⟨false, 38905342267444462⟩), (false, ⟨false, 38832602984003984⟩), (false, ⟨false, 38796233342283745⟩), (false, ⟨false, 38778048521423625⟩), (true, ⟨false, 53350241870732417⟩), (true, ⟨false, 34728985309969942⟩), (true, ⟨false, 30073671169779323⟩), (true, ⟨false, 27746014099684014⟩), (true, ⟨false, 26582185564636359⟩), (true, ⟨false, 26000271297112532⟩), (true, ⟨false, 25854792730231575⟩), (true, ⟨false, 25782053446791096⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 66800830586079964⟩), (false, ⟨false, 46398396664065624⟩), (false, ⟨false, 45123244543939727⟩), (false, ⟨false, 45103320292062759⟩), (true, ⟨false, 56246932290039994⟩), (true, ⟨false, 35844498368025654⟩), (true, ⟨false, 33294194127773861⟩), (true, ⟨false, 32019042007647965⟩), (true, ⟨false, 31700253977616491⟩), (true, ⟨false, 31620556970108622⟩), (true, ⟨false, 31580708466354688⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 16459755], [0, 0, 0, 16150123], [0, 0, 0, 15840492], [0, 0, 0, 15530860], [0, 0, 0, 15221229]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65565953316906532⟩), (false, ⟨false, 46343765833496746⟩), (false, ⟨false, 41538218962644299⟩), (false, ⟨false, 40937525603787743⟩), (false, ⟨false, 40862438933930673⟩), (false, ⟨false, 40824895599002138⟩), (false, ⟨false, 40806123931537871⟩), (true, ⟨false, 54552103716027040⟩), (true, ⟨false, 35329916232617254⟩), (true, ⟨false, 30524369361764807⟩), (true, ⟨false, 28121595926338584⟩), (true, ⟨false, 27821249246910306⟩), (true, ⟨false, 27671075907196167⟩), (true, ⟨false, 27595989237339097⟩), (true, ⟨false, 27558445902410562⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_292 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_292 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_293 : SlimCountTreeJ := .split 1 t_bn_p40_291 t_bn_p40_292

private theorem ok_bn_p40_293 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_293 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_291 ok_bn_p40_292

private def t_bn_p40_294 : SlimCountTreeJ := .split 3 t_bn_p40_290 t_bn_p40_293

private theorem ok_bn_p40_294 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_294 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_290 ok_bn_p40_293

private def t_bn_p40_295 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_bn_p40_295 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_295 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_296 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54195320221274569⟩), (false, ⟨false, 33265226694363848⟩), (false, ⟨false, 33101710338684857⟩), (true, ⟨false, 71782148498031773⟩), (true, ⟨false, 50852054971121052⟩), (true, ⟨false, 50525022259763071⟩), (true, ⟨false, 50484143170843323⟩), (true, ⟨false, 50463703626383449⟩)], [], .fast⟩, [], [4], 3, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43080757678238984⟩), (false, ⟨false, 32310568258679238⟩), (false, ⟨false, 26925473548899365⟩), (false, ⟨false, 24232926194009428⟩), (false, ⟨false, 23559789355286944⟩), (false, ⟨false, 23223220935925702⟩), (false, ⟨false, 23054936726245081⟩), (false, ⟨false, 22970794621404770⟩), (false, ⟨false, 22928723568984615⟩), (false, ⟨false, 22907688042774537⟩), (true, ⟨false, 85826416884253745⟩), (true, ⟨false, 75056227464693999⟩), (true, ⟨false, 72363680109804062⟩), (true, ⟨false, 71017406432359094⟩), (true, ⟨false, 70680838012997852⟩), (true, ⟨false, 70596695908157541⟩)], [(true, ⟨false, 70583096769142822⟩)], .fast⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54431736398245197⟩), (false, ⟨false, 43932020303574381⟩), (false, ⟨false, 38682162256238973⟩), (false, ⟨false, 36057233232571269⟩), (false, ⟨false, 34744768720737417⟩), (false, ⟨false, 34088536464820491⟩), (false, ⟨false, 33924478400841259⟩), (true, ⟨false, 71545732321061146⟩), (true, ⟨false, 61046016226390330⟩), (true, ⟨false, 55796158179054922⟩), (true, ⟨false, 53171229155387218⟩), (true, ⟨false, 51858764643553366⟩), (true, ⟨false, 51202532387636440⟩), (true, ⟨false, 51038474323657208⟩), (true, ⟨false, 50956445291667592⟩), (true, ⟨false, 50915430775672784⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 43348681608119304⟩), (false, ⟨false, 32511511206089478⟩), (false, ⟨false, 27092926005074565⟩), (false, ⟨false, 24383633404567108⟩), (false, ⟨false, 24044971829503676⟩), (false, ⟨false, 23960306435737818⟩), (true, ⟨false, 85558492954373425⟩), (true, ⟨false, 74721322552343599⟩), (true, ⟨false, 72012029951836142⟩), (true, ⟨false, 71673368376772710⟩), (true, ⟨false, 71504037589240994⟩), (true, ⟨false, 71419372195475136⟩), (true, ⟨false, 71398205847033671⟩)], [(true, ⟨false, 71391079774157504⟩)], .fast⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_296 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_296 = true := by
  prawitz_kernel_rfl

private def pc_bn_p40_297 : ProbSlabCache :=
  { n := 14, pL := ⟨160, 400⟩, pU := ⟨161, 400⟩,
    massTbl := [(⟨false, 852178306785196⟩, ⟨false, 903477299768183⟩), (⟨false, 8036861520894696⟩, ⟨false, 8432454797836370⟩), (⟨false, 35190692810110019⟩, ⟨false, 36540637457290967⟩), (⟨false, 94823456777032984⟩, ⟨false, 97441699886109124⟩), (⟨false, 175661445556616019⟩, ⟨false, 178643116457867061⟩), (⟨false, 236665211168327942⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 239140788691011207⟩), (⟨false, 181478721481004376⟩, ⟨false, 184108389619858704⟩), (⟨false, 105862587530585886⟩, ⟨false, 108519955597062009⟩), (⟨false, 47050038902482616⟩, ⟨false, 48735600700494708⟩), (⟨false, 15683346300827205⟩, ⟨false, 16415129106233858⟩), (⟨false, 3802023345655080⟩, ⟨false, 4021051024881800⟩), (⟨false, 633670557609180⟩, ⟨false, 677185371345210⟩), (⟨false, 64991852062466⟩, ⟨false, 70181425675298⟩), (⟨false, 3094850098213⟩, ⟨false, 3376930524126⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 877479763968892⟩, ⟨false, 877479763968894⟩⟩, ⟨⟨false, 9110035211309606⟩, ⟨false, 9110035211309636⟩⟩, ⟨⟨false, 44970634252805198⟩, ⟨false, 44970634252805319⟩⟩, ⟨⟨false, 141098002038359030⟩, ⟨false, 141098002038359515⟩⟩, ⟨⟨false, 318251308745451746⟩, ⟨false, 318251308745454233⟩⟩, ⟨⟨false, 555688517317379110⟩, ⟨false, 555688517317385601⟩⟩, ⟨⟨false, 794364959754505804⟩, ⟨false, 794364959754515298⟩⟩, ⟨⟨false, 977162783845926628⟩, ⟨false, 977162783845939554⟩⟩, ⟨⟨false, 1084351382680325710⟩, ⟨false, 1084351382680341639⟩⟩, ⟨⟨false, 1132239399696112658⟩, ⟨false, 1132239399696130589⟩⟩, ⟨⟨false, 1148285384520817493⟩, ⟨false, 1148285384520836425⟩⟩, ⟨⟨false, 1152195622614368373⟩, ⟨false, 1152195622614388033⟩⟩, ⟨⟨false, 1152850730353423597⟩, ⟨false, 1152850730353443348⟩⟩, ⟨⟨false, 1152918271572063947⟩, ⟨false, 1152918271572083712⟩⟩, ⟨⟨false, 1152921504606836323⟩, ⟨false, 1152921504606856089⟩⟩] }

private theorem pc_bn_p40_297_eq :
    pc_bn_p40_297 = buildProbSlabCache spec_bn_p40.n ⟨160, 400⟩ ⟨161, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p40_298 : ProbSlabCache :=
  { n := 14, pL := ⟨161, 400⟩, pU := ⟨162, 400⟩,
    massTbl := [(⟨false, 803595063192013⟩, ⟨false, 852178306785198⟩), (⟨false, 7657788249241536⟩, ⟨false, 8036861520894710⟩), (⟨false, 33880886665761954⟩, ⟨false, 35190692810110110⟩), (⟨false, 92247119997536504⟩, ⟨false, 94823456777033348⟩), (⟨false, 172672655289506372⟩, ⟨false, 175661445556617020⟩), (⟨false, 235066976108402438⟩, ⟨false, 236665211168329944⟩), (⟨false, 239140788691008204⟩, ⟨false, 240005357959423056⟩), (⟨false, 184108389619855272⟩, ⟨false, 186702847488241656⟩), (⟨false, 108519955597059006⟩, ⟨false, 111198019459911384⟩), (⟨false, 48735600700492706⟩, ⟨false, 50459605469202930⟩), (⟨false, 16415129106231856⟩, ⟨false, 17173227071451451⟩), (⟨false, 4021051024881436⟩, ⟨false, 4250668885523788⟩), (⟨false, 677185371345119⟩, ⟨false, 723328108671077⟩), (⟨false, 70181425675284⟩, ⟨false, 75746059214434⟩), (⟨false, 3376930524124⟩, ⟨false, 3682731570449⟩)],
    cumHiTbl := [⟨false, 852178306785198⟩, ⟨false, 8889039827679908⟩, ⟨false, 44079732637790018⟩, ⟨false, 138903189414823366⟩, ⟨false, 314564634971440386⟩, ⟨false, 551229846139770330⟩, ⟨false, 790370634830781537⟩, ⟨false, 974479024450640241⟩, ⟨false, 1082998980047702250⟩, ⟨false, 1131734580748196958⟩, ⟨false, 1148149709854430816⟩, ⟨false, 1152170760879312616⟩, ⟨false, 1152847946250657826⟩, ⟨false, 1152918127676333124⟩, ⟨false, 1152921504606857250⟩],
    cdfMidTbl := [⟨⟨false, 827555688902308⟩, ⟨false, 827555688902310⟩⟩, ⟨⟨false, 8672853016399658⟩, ⟨false, 8672853016399674⟩⟩, ⟨⟨false, 43203674272334025⟩, ⟨false, 43203674272334132⟩⟩, ⟨⟨false, 136733697464508321⟩, ⟨false, 136733697464508792⟩⟩, ⟨⟨false, 310901502706538921⟩, ⟨false, 310901502706540393⟩⟩, ⟨⟨false, 546776559700987793⟩, ⟨false, 546776559700991267⟩⟩, ⟨⟨false, 786360344006669609⟩, ⟨false, 786360344006676086⟩⟩, ⟨⟨false, 971770496341464425⟩, ⟨false, 971770496341474334⟩⟩, ⟨⟨false, 1081626983351152844⟩, ⟨false, 1081626983351165756⟩⟩, ⟨⟨false, 1131219779024289560⟩, ⟨false, 1131219779024304474⟩⟩, ⟨⟨false, 1148010631228087232⟩, ⟨false, 1148010631228103147⟩⟩, ⟨⟨false, 1152145142576916184⟩, ⟨false, 1152145142576932463⟩⟩, ⟨⟨false, 1152845062475067021⟩, ⟨false, 1152845062475083391⟩⟩, ⟨⟨false, 1152917977852297367⟩, ⟨false, 1152917977852313765⟩⟩, ⟨⟨false, 1152921504606841452⟩, ⟨false, 1152921504606857852⟩⟩] }

private theorem pc_bn_p40_298_eq :
    pc_bn_p40_298 = buildProbSlabCache spec_bn_p40.n ⟨161, 400⟩ ⟨162, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p40_299 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 52356095474542369⟩), (false, ⟨false, 32612730550137249⟩), (false, ⟨false, 30144809934586609⟩), (false, ⟨false, 29527829780698949⟩), (false, ⟨false, 29450707261462991⟩), (false, ⟨false, 29412146001845012⟩), (true, ⟨false, 70691667401577589⟩), (true, ⟨false, 50948302477172469⟩), (true, ⟨false, 48480381861621829⟩), (true, ⟨false, 47863401707734169⟩), (true, ⟨false, 47554911630790339⟩), (true, ⟨false, 47400666592318424⟩), (true, ⟨false, 47362105332700445⟩)], [], .fast⟩, [], [4, 6], 5, true⟩)) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) (.split 0 .leafJointInward (.slim (.leaf ⟨⟨[(false, ⟨false, 50507079070667669⟩), (false, ⟨false, 32013261992117650⟩), (false, ⟨false, 27389807722480145⟩), (false, ⟨false, 25078080587661393⟩), (false, ⟨false, 24500148803956705⟩), (false, ⟨false, 24211182912104361⟩), (false, ⟨false, 24138941439141275⟩), (false, ⟨false, 24102820702659732⟩), (false, ⟨false, 24084760334418960⟩), (true, ⟨false, 69610977962265904⟩), (true, ⟨false, 51117160883715885⟩), (true, ⟨false, 46493706614078380⟩), (true, ⟨false, 44181979479259628⟩), (true, ⟨false, 43026115911850252⟩), (true, ⟨false, 42737150019997908⟩), (true, ⟨false, 42664908547034822⟩), (true, ⟨false, 42646848178794050⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 12434214], [0, 0, 0, 12198617], [0, 0, 0, 11963020], [0, 0, 0, 11727423], [0, 0, 0, 11491826]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))) .leafJointInward)

private theorem ok_bn_p40_299 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_297 spec_bn_p40 6
      { pL := ⟨160, 400⟩, pU := ⟨161, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_299 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_300 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49529832509486430⟩), (false, ⟨false, 31545310842264954⟩), (false, ⟨false, 27049180425459585⟩), (false, ⟨false, 24801115217056900⟩), (false, ⟨false, 23677082612855558⟩), (false, ⟨false, 23536578537330390⟩), (false, ⟨false, 23501452518449098⟩), (true, ⟨false, 68184500832857895⟩), (true, ⟨false, 50199979165636419⟩), (true, ⟨false, 45703848748831050⟩), (true, ⟨false, 43455783540428365⟩), (true, ⟨false, 42331750936227023⟩), (true, ⟨false, 41769734634126352⟩), (true, ⟨false, 41699482596363768⟩), (true, ⟨false, 41664356577482476⟩), (true, ⟨false, 41646793568041830⟩)], [], .fast⟩, [], [4], 3, true⟩))) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p40_300 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_298 spec_bn_p40 6
      { pL := ⟨161, 400⟩, pU := ⟨162, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_300 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_301 : SlimCountTreeJ := .split 0 t_bn_p40_299 t_bn_p40_300

private theorem ok_bn_p40_301 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_301 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨160, 400⟩, pU := ⟨161, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨161, 400⟩, pU := ⟨162, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_297_eq pc_bn_p40_298_eq ok_bn_p40_299 ok_bn_p40_300

private def t_bn_p40_302 : SlimCountTreeJ := .split 1 t_bn_p40_296 t_bn_p40_301

private theorem ok_bn_p40_302 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_302 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_296 ok_bn_p40_301

private def t_bn_p40_303 : SlimCountTreeJ := .split 3 t_bn_p40_295 t_bn_p40_302

private theorem ok_bn_p40_303 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_303 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_295 ok_bn_p40_302

private def t_bn_p40_304 : SlimCountTreeJ := .split 2 t_bn_p40_294 t_bn_p40_303

private theorem ok_bn_p40_304 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_304 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_294 ok_bn_p40_303

private def t_bn_p40_305 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81136168317119773⟩), (false, ⟨false, 70658269677369727⟩), (false, ⟨false, 65419320357494704⟩), (false, ⟨false, 64109583027525948⟩), (false, ⟨false, 63454714362541570⟩), (false, ⟨false, 63127280030049381⟩), (false, ⟨false, 63045421446926333⟩), (false, ⟨false, 63004492155364809⟩), (true, ⟨false, 41911594559000184⟩), (true, ⟨false, 20955797279500092⟩), (true, ⟨false, 18336322619562580⟩), (true, ⟨false, 17026585289593824⟩), (true, ⟨false, 16944726706470776⟩)], [(false, ⟨false, 62998686511224856⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 81294497156791535⟩), (false, ⟨false, 70856180726959429⟩), (false, ⟨false, 65637022512043376⟩), (false, ⟨false, 63027443404585349⟩), (false, ⟨false, 62945894057477285⟩), (false, ⟨false, 62925506720700269⟩), (true, ⟨false, 41753265719328423⟩), (true, ⟨false, 20876632859664211⟩), (true, ⟨false, 18267053752206184⟩), (true, ⟨false, 16962264198477171⟩), (true, ⟨false, 16799165504261044⟩), (true, ⟨false, 16717616157152980⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_305 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_305 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_306 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66851850539168556⟩), (false, ⟨false, 56405080817958632⟩), (false, ⟨false, 51181695957353670⟩), (false, ⟨false, 48570003527051189⟩), (false, ⟨false, 47917080419475569⟩), (false, ⟨false, 47590618865687759⟩), (false, ⟨false, 47509003477240806⟩), (false, ⟨false, 47468195783017330⟩), (false, ⟨false, 47447791935905592⟩), (true, ⟨false, 56377233789560711⟩), (true, ⟨false, 35483694347140864⟩), (true, ⟨false, 34177848131989623⟩), (true, ⟨false, 33851386578201813⟩), (true, ⟨false, 33769771189754860⟩), (true, ⟨false, 33728963495531384⟩), (true, ⟨false, 33708559648419646⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 16422106], [0, 0, 0, 16113267], [0, 0, 0, 15804429], [0, 0, 0, 15495590], [0, 0, 0, 15186752]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65142047886878160⟩), (false, ⟨false, 45204737147760017⟩), (false, ⟨false, 44893216667461296⟩), (false, ⟨false, 44737456427311935⟩), (false, ⟨false, 44698516367274595⟩), (true, ⟨false, 54285633740154763⟩), (true, ⟨false, 34348323001036620⟩), (true, ⟨false, 31856159158646852⟩), (true, ⟨false, 31233118198049410⟩), (true, ⟨false, 31077357957900049⟩), (true, ⟨false, 31038417897862709⟩), (true, ⟨false, 31018947867844039⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 16432501], [0, 0, 0, 16124555], [0, 0, 0, 15816610], [0, 0, 0, 15508664], [0, 0, 0, 15200719]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p40_306 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_306 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_307 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 62719785993369255⟩), (false, ⟨false, 45029062639665697⟩), (false, ⟨false, 36183700962813918⟩), (false, ⟨false, 36114596574713513⟩), (false, ⟨false, 36080044380663310⟩), (true, ⟨false, 51289859651655261⟩), (true, ⟨false, 33599136297951703⟩), (true, ⟨false, 24753774621099924⟩), (true, ⟨false, 23648104411493451⟩), (true, ⟨false, 23371686859091833⟩), (true, ⟨false, 23233478082891024⟩), (true, ⟨false, 23164373694790619⟩), (true, ⟨false, 23129821500740417⟩), (true, ⟨false, 23112545403715316⟩)], [], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 65622048414108695⟩), (false, ⟨false, 45912965098574843⟩), (false, ⟨false, 43449329684133111⟩), (false, ⟨false, 43295352470730502⟩), (false, ⟨false, 43218363864029198⟩), (true, ⟨false, 54668905293098797⟩), (true, ⟨false, 34959821977564945⟩), (true, ⟨false, 30032551148681482⟩), (true, ⟨false, 29724596721876265⟩), (true, ⟨false, 29686102418525613⟩), (true, ⟨false, 29666855266850287⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64391385793993941⟩), (false, ⟨false, 45864862539978040⟩), (false, ⟨false, 41233231726474065⟩), (false, ⟨false, 40075324023098071⟩), (false, ⟨false, 39496370171410074⟩), (false, ⟨false, 39206893245566075⟩), (false, ⟨false, 39062154782644076⟩), (false, ⟨false, 38989785551183076⟩), (false, ⟨false, 38953600935452576⟩), (true, ⟨false, 52961459452279947⟩), (true, ⟨false, 34434936198264046⟩), (true, ⟨false, 29803305384760071⟩), (true, ⟨false, 27487489978008083⟩), (true, ⟨false, 26329582274632089⟩), (true, ⟨false, 25750628422944092⟩), (true, ⟨false, 25605889960022093⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65554952349567521⟩), (false, ⟨false, 46556996221172423⟩), (false, ⟨false, 41807507189073648⟩), (false, ⟨false, 41213821060061301⟩), (false, ⟨false, 41065399527808214⟩), (false, ⟨false, 40991188761681670⟩), (true, ⟨false, 53709494869884495⟩), (true, ⟨false, 34711538741489397⟩), (true, ⟨false, 29962049709390622⟩), (true, ⟨false, 27587305193341235⟩), (true, ⟨false, 27290462128835061⟩), (true, ⟨false, 27142040596581974⟩), (true, ⟨false, 27067829830455431⟩), (true, ⟨false, 27049277138923795⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 17723177], [0, 0, 0, 17415232], [0, 0, 0, 17107286], [0, 0, 0, 16799341], [0, 0, 0, 16491395]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 63911221687420447⟩), (false, ⟨false, 45136021322864594⟩), (false, ⟨false, 42789121277295112⟩), (false, ⟨false, 41615671254510371⟩), (false, ⟨false, 41322308748814186⟩), (false, ⟨false, 41175627495966093⟩), (false, ⟨false, 41102286869542047⟩), (false, ⟨false, 41065616556330024⟩), (true, ⟨false, 52580784098158425⟩), (true, ⟨false, 33805583733602572⟩), (true, ⟨false, 29111783642463609⟩), (true, ⟨false, 27938333619678868⟩), (true, ⟨false, 27644971113982682⟩), (true, ⟨false, 27571630487558635⟩), (true, ⟨false, 27534960174346612⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 16487244], [0, 0, 0, 16179298], [0, 0, 0, 15871353], [0, 0, 0, 15563408], [0, 0, 0, 15255462]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_307 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_307 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_308 : SlimCountTreeJ := .split 1 t_bn_p40_306 t_bn_p40_307

private theorem ok_bn_p40_308 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_308 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_306 ok_bn_p40_307

private def t_bn_p40_309 : SlimCountTreeJ := .split 3 t_bn_p40_305 t_bn_p40_308

private theorem ok_bn_p40_309 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_309 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_305 ok_bn_p40_308

private def t_bn_p40_310 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75837302486553804⟩), (false, ⟨false, 63197752072128170⟩), (false, ⟨false, 60037864468521761⟩), (false, ⟨false, 59247892567620159⟩), (false, ⟨false, 59149146080007458⟩), (false, ⟨false, 59099772836201108⟩), (true, ⟨false, 103628073733641460⟩), (true, ⟨false, 97308298526428643⟩), (true, ⟨false, 95728354724625438⟩), (true, ⟨false, 94938382823723836⟩), (true, ⟨false, 94543396873273035⟩), (true, ⟨false, 94345903898047634⟩), (true, ⟨false, 94296530654241284⟩)], [], .fast⟩, [], [4], 6, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4, 6], 5, true⟩))) (.split 0 (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward) (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_310 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_310 = true := by
  prawitz_kernel_rfl

private def pc_bn_p40_311 : ProbSlabCache :=
  { n := 14, pL := ⟨162, 400⟩, pU := ⟨163, 400⟩,
    massTbl := [(⟨false, 757594312094185⟩, ⟨false, 803595063192015⟩), (⟨false, 7294642279320368⟩, ⟨false, 7657788249241564⟩), (⟨false, 32610436687510227⟩, ⟨false, 33880886665762045⟩), (⟨false, 89713100085471408⟩, ⟨false, 92247119997536868⟩), (⟨false, 169678890773470078⟩, ⟨false, 172672655289507373⟩), (⟨false, 233397967899372276⟩, ⟨false, 235066976108404440⟩), (⟨false, 240005357959420053⟩, ⟨false, 240783979541758653⟩), (⟨false, 186702847488238224⟩, ⟨false, 189259981508412672⟩), (⟨false, 111198019459905378⟩, ⟨false, 113895379167245676⟩), (⟨false, 50459605469200928⟩, ⟨false, 52222072585827144⟩), (⟨false, 17173227071450450⟩, ⟨false, 17958223273185195⟩), (⟨false, 4250668885523060⟩, ⟨false, 4491277934068744⟩), (⟨false, 723328108670895⟩, ⟨false, 772234497102523⟩), (⟨false, 75746059214406⟩, ⟨false, 81709979245524⟩), (⟨false, 3682731570448⟩, ⟨false, 4014082765829⟩)],
    cumHiTbl := [⟨false, 803595063192015⟩, ⟨false, 8461383312433579⟩, ⟨false, 42342269978195624⟩, ⟨false, 134589389975732492⟩, ⟨false, 307262045265239865⟩, ⟨false, 542329021373644305⟩, ⟨false, 782334379333067361⟩, ⟨false, 969037226821309017⟩, ⟨false, 1080235246281220401⟩, ⟨false, 1130694851750423331⟩, ⟨false, 1147868078821874782⟩, ⟨false, 1152118747707398570⟩, ⟨false, 1152842075816069647⟩, ⟨false, 1152917821875284081⟩, ⟨false, 1152921504606854530⟩],
    cdfMidTbl := [⟨⟨false, 780279966584847⟩, ⟨false, 780279966584849⟩⟩, ⟨⟨false, 8254540699134423⟩, ⟨false, 8254540699134453⟩⟩, ⟨⟨false, 41495331851789145⟩, ⟨false, 41495331851789266⟩⟩, ⟨⟨false, 132470128690633609⟩, ⟨false, 132470128690634094⟩⟩, ⟨⟨false, 303646391163722482⟩, ⟨false, 303646391163723968⟩⟩, ⟨⟨false, 537887592442685360⟩, ⟨false, 537887592442688848⟩⟩, ⟨⟨false, 778293035860569104⟩, ⟨false, 778293035860575595⟩⟩, ⟨⟨false, 966279247255001984⟩, ⟨false, 966279247255011907⟩⟩, ⟨⟨false, 1078823623813509878⟩, ⟨false, 1078823623813525807⟩⟩, ⟨⟨false, 1130159655226161864⟩, ⟨false, 1130159655226181797⟩⟩, ⟨⟨false, 1147721981762069017⟩, ⟨false, 1147721981762089951⟩⟩, ⟨⟨false, 1152091555828419237⟩, ⟨false, 1152091555828440535⟩⟩, ⟨⟨false, 1152838982971347521⟩, ⟨false, 1152838982971369001⟩⟩, ⟨⟨false, 1152917659512708379⟩, ⟨false, 1152917659512729901⟩⟩, ⟨⟨false, 1152921504606835038⟩, ⟨false, 1152921504606856561⟩⟩] }

private theorem pc_bn_p40_311_eq :
    pc_bn_p40_311 = buildProbSlabCache spec_bn_p40.n ⟨162, 400⟩ ⟨163, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_bn_p40_312 : ProbSlabCache :=
  { n := 14, pL := ⟨163, 400⟩, pU := ⟨164, 400⟩,
    massTbl := [(⟨false, 714048815117852⟩, ⟨false, 757594312094186⟩), (⟨false, 6946847794536398⟩, ⟨false, 7294642279320396⟩), (⟨false, 31378558258371961⟩, ⟨false, 32610436687510409⟩), (⟨false, 87221755158864508⟩, ⟨false, 89713100085471772⟩), (⟨false, 166682252443422716⟩, ⟨false, 169678890773471079⟩), (⟨false, 231660079667130114⟩, ⟨false, 233397967899374278⟩), (⟨false, 240783979541755650⟩, ⟨false, 241476184737774987⟩), (⟨false, 189259981508409240⟩, ⟨false, 191777696353485528⟩), (⟨false, 113895379167242673⟩, ⟨false, 116610590791208514⟩), (⟨false, 52222072585825142⟩, ⟨false, 54022985564289742⟩), (⟨false, 17958223273184194⟩, ⟨false, 18770698374032605⟩), (⟨false, 4491277934068380⟩, ⟨false, 4743288957382976⟩), (⟨false, 772234497102432⟩, ⟨false, 824045962935195⟩), (⟨false, 81709979245496⟩, ⟨false, 88098786128668⟩), (⟨false, 4014082765828⟩, ⟨false, 4372942168614⟩)],
    cumHiTbl := [⟨false, 757594312094186⟩, ⟨false, 8052236591414582⟩, ⟨false, 40662673278924991⟩, ⟨false, 130375773364396763⟩, ⟨false, 300054664137867842⟩, ⟨false, 533452632037242120⟩, ⟨false, 774236611579000773⟩, ⟨false, 963496593087413445⟩, ⟨false, 1077391972254659121⟩, ⟨false, 1129614044840486265⟩, ⟨false, 1147572268113671460⟩, ⟨false, 1152063546047740204⟩, ⟨false, 1152835780544842727⟩, ⟨false, 1152917490524088251⟩, ⟨false, 1152921504606854080⟩],
    cdfMidTbl := [⟨⟨false, 735522380989723⟩, ⟨false, 735522380989725⟩⟩, ⟨⟨false, 7854383818983273⟩, ⟨false, 7854383818983303⟩⟩, ⟨⟨false, 39844108948909928⟩, ⟨false, 39844108948910049⟩⟩, ⟨⟨false, 128306181824055716⟩, ⟨false, 128306181824056201⟩⟩, ⟨⟨false, 296486983162269380⟩, ⟨false, 296486983162270866⟩⟩, ⟨⟨false, 529024497063307726⟩, ⟨false, 529024497063311214⟩⟩, ⟨⟨false, 770165407356033169⟩, ⟨false, 770165407356039660⟩⟩, ⟨⟨false, 960689303860342537⟩, ⟨false, 960689303860352460⟩⟩, ⟨⟨false, 1075940149288027504⟩, ⟨false, 1075940149288040430⟩⟩, ⟨⟨false, 1129057875087680018⟩, ⟨false, 1129057875087694946⟩⟩, ⟨⟨false, 1147418864872548749⟩, ⟨false, 1147418864872564678⟩⟩, ⟨⟨false, 1152034697015275645⟩, ⟨false, 1152034697015291938⟩⟩, ⟨⟨false, 1152832465044171847⟩, ⟨false, 1152832465044188322⟩⟩, ⟨⟨false, 1152917314660515661⟩, ⟨false, 1152917314660532164⟩⟩, ⟨⟨false, 1152921504606837683⟩, ⟨false, 1152921504606854187⟩⟩] }

private theorem pc_bn_p40_312_eq :
    pc_bn_p40_312 = buildProbSlabCache spec_bn_p40.n ⟨163, 400⟩ ⟨164, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_bn_p40_313 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 53204928128339301⟩), (false, ⟨false, 32874119334086524⟩), (false, ⟨false, 32238781559266124⟩), (false, ⟨false, 32079947115561024⟩), (false, ⟨false, 32000529893708474⟩), (false, ⟨false, 31960821282782199⟩), (true, ⟨false, 70024156200389967⟩), (true, ⟨false, 49693347406137190⟩), (true, ⟨false, 49058009631316790⟩), (true, ⟨false, 48740340743906590⟩), (true, ⟨false, 48660923522054040⟩), (true, ⟨false, 48621214911127765⟩), (true, ⟨false, 48601360605664627⟩)], [], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 52425732604110462⟩), (false, ⟨false, 32509695039791427⟩), (false, ⟨false, 31264942692021487⟩), (false, ⟨false, 31109348648550244⟩), (false, ⟨false, 31031551626814623⟩), (false, ⟨false, 31012102371380717⟩), (true, ⟨false, 69012384938080108⟩), (true, ⟨false, 49096347373761073⟩), (true, ⟨false, 47851595025991133⟩), (true, ⟨false, 47540406939048648⟩), (true, ⟨false, 47462609917313026⟩), (true, ⟨false, 47423711406445215⟩), (true, ⟨false, 47404262151011310⟩)], [], .fast⟩, [], [4], 5, true⟩)))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 42240540168888423⟩), (false, ⟨false, 31680405126666317⟩), (false, ⟨false, 26400337605555264⟩), (false, ⟨false, 23760303844999737⟩), (false, ⟨false, 23430299624930296⟩), (false, ⟨false, 23265297514895575⟩), (false, ⟨false, 23182796459878215⟩), (false, ⟨false, 23141545932369535⟩), (false, ⟨false, 23120920668615195⟩), (true, ⟨false, 83926697039519908⟩), (true, ⟨false, 73366561997297802⟩), (true, ⟨false, 70726528236742275⟩), (true, ⟨false, 70066519796603393⟩), (true, ⟨false, 69901517686568672⟩), (true, ⟨false, 69880892422814332⟩)], [], .fast⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p40_313 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_313 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_314 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40594527329703426⟩), (false, ⟨false, 30445895497277569⟩), (false, ⟨false, 25371579581064641⟩), (false, ⟨false, 22834421622958177⟩), (false, ⟨false, 21565842643904945⟩), (false, ⟨false, 21526199550809531⟩), (false, ⟨false, 21506378004261824⟩), (true, ⟨false, 81768848078041934⟩), (true, ⟨false, 71620216245616077⟩), (true, ⟨false, 69083058287509613⟩), (true, ⟨false, 67814479308456381⟩), (true, ⟨false, 67497334563693073⟩), (true, ⟨false, 67457691470597659⟩)], [(true, ⟨false, 67451274632042419⟩)], .fast⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p40_314 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_314 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_315 : SlimCountTreeJ := .split 0 t_bn_p40_313 t_bn_p40_314

private theorem ok_bn_p40_315 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_315 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_311_eq pc_bn_p40_312_eq ok_bn_p40_313 ok_bn_p40_314

private def t_bn_p40_316 : SlimCountTreeJ :=
  (.split 2 (.split 3 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47930994699754643⟩), (false, ⟨false, 30800082171367855⟩), (false, ⟨false, 22234625907174461⟩), (false, ⟨false, 21699284890662373⟩), (false, ⟨false, 21565449636534351⟩), (false, ⟨false, 21498532009470340⟩), (false, ⟨false, 21465073195938334⟩), (true, ⟨false, 66078650945269873⟩), (true, ⟨false, 48947738416883085⟩), (true, ⟨false, 40382282152689691⟩), (true, ⟨false, 39311600119665516⟩), (true, ⟨false, 39177764865537494⟩), (true, ⟨false, 39110847238473483⟩)], [], .fast⟩, [], [4], 2, true⟩))) (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)))) .leafJointInward)

private theorem ok_bn_p40_316 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_316 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_317 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 48848781430647083⟩), (false, ⟨false, 31319975424067047⟩), (false, ⟨false, 26937773922422038⟩), (false, ⟨false, 24746673171599533⟩), (false, ⟨false, 23651122796188281⟩), (false, ⟨false, 23103347608482655⟩), (false, ⟨false, 22829460014629842⟩), (false, ⟨false, 22760988116166638⟩), (false, ⟨false, 22726752166935036⟩), (false, ⟨false, 22709634192319235⟩), (true, ⟨false, 66678503492853434⟩), (true, ⟨false, 49149697486273398⟩), (true, ⟨false, 40385294482983380⟩), (true, ⟨false, 40111406889130566⟩), (true, ⟨false, 40094288914514765⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50839684533393178⟩), (false, ⟨false, 32343342217246933⟩), (false, ⟨false, 27719256638210372⟩), (false, ⟨false, 26563235243451231⟩), (false, ⟨false, 26274229894761446⟩), (false, ⟨false, 26129727220416553⟩), (false, ⟨false, 26057475883244107⟩), (false, ⟨false, 26021350214657884⟩), (false, ⟨false, 26003287380364772⟩), (true, ⟨false, 68419849858481092⟩), (true, ⟨false, 49923507542334847⟩), (true, ⟨false, 45299421963298286⟩), (true, ⟨false, 44143400568539145⟩), (true, ⟨false, 43565389871159575⟩), (true, ⟨false, 43276384522469790⟩), (true, ⟨false, 43240258853883566⟩), (true, ⟨false, 43222196019590454⟩)], [], .fast⟩, [], [4], 4, true⟩))) (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 47863312865361168⟩), (false, ⟨false, 30827241141424089⟩), (false, ⟨false, 22309205279455550⟩), (false, ⟨false, 21244450796709482⟩), (false, ⟨false, 21177903641537852⟩), (false, ⟨false, 21144630063952037⟩), (true, ⟨false, 65693034927567519⟩), (true, ⟨false, 48656963203630440⟩), (true, ⟨false, 40138927341661901⟩), (true, ⟨false, 39074172858915833⟩), (true, ⟨false, 38541795617542799⟩), (true, ⟨false, 38525158828749891⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 12445635], [0, 0, 0, 12211598], [0, 0, 0, 11977560], [0, 0, 0, 11743523], [0, 0, 0, 11509485]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 47427337949073278⟩), (false, ⟨false, 30637168925086983⟩), (false, ⟨false, 22242084413093836⟩), (false, ⟨false, 21192698849094692⟩), (false, ⟨false, 20668006067095120⟩), (true, ⟨false, 65007503274161192⟩), (true, ⟨false, 48217334250174897⟩), (true, ⟨false, 39822249738181750⟩), (true, ⟨false, 38772864174182606⟩), (true, ⟨false, 38248171392183034⟩), (true, ⟨false, 37985825001183248⟩), (true, ⟨false, 37854651805683355⟩), (true, ⟨false, 37821858506808382⟩), (true, ⟨false, 37805461857370895⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_317 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_317 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_318 : SlimCountTreeJ :=
  (.split 3 (.slim (.leaf ⟨⟨[(false, ⟨false, 38557459358559081⟩), (false, ⟨false, 19278729679279540⟩), (false, ⟨false, 16868888469369597⟩), (false, ⟨false, 16831234700464754⟩), (false, ⟨false, 16812407816012332⟩), (true, ⟨false, 83648609465699246⟩), (true, ⟨false, 74009244626059475⟩), (true, ⟨false, 69189562206239590⟩), (true, ⟨false, 66779720996329647⟩), (true, ⟨false, 66177260693852161⟩), (true, ⟨false, 65876030542613418⟩), (true, ⟨false, 65838376773708575⟩), (true, ⟨false, 65819549889256153⟩)], [(true, ⟨false, 65809428600300041⟩), (true, ⟨false, 65804367955821985⟩)], .fast⟩, [], [4], 3, true⟩)) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 35510951348520576⟩), (false, ⟨false, 17755475674260288⟩), (false, ⟨false, 13316606755695216⟩), (false, ⟨false, 12206889526053948⟩), (false, ⟨false, 11652030911233314⟩), (false, ⟨false, 11582673584380734⟩), (false, ⟨false, 11565334252667589⟩), (true, ⟨false, 80981054437058296⟩), (true, ⟨false, 63225578762798008⟩), (true, ⟨false, 61006144303515472⟩), (true, ⟨false, 60451285688694838⟩), (true, ⟨false, 60173856381284521⟩), (true, ⟨false, 60035141727579362⟩), (true, ⟨false, 59965784400726783⟩), (true, ⟨false, 59948445069013638⟩)], [(true, ⟨false, 59835333022291169⟩), (true, ⟨false, 59778776998929935⟩), (true, ⟨false, 59750498987249318⟩), (true, ⟨false, 59736359981409009⟩), (true, ⟨false, 59729290478488855⟩), (true, ⟨false, 59725755727028778⟩), (true, ⟨false, 59697912655469225⟩), (true, ⟨false, 59683991119689448⟩), (true, ⟨false, 59677030351799560⟩)], .fast⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 35089355051970679⟩), (false, ⟨false, 17544677525985339⟩), (false, ⟨false, 13158508144489004⟩), (false, ⟨false, 12061965799114920⟩), (false, ⟨false, 11513694626427878⟩), (false, ⟨false, 11376626833256117⟩), (false, ⟨false, 11308092936670237⟩), (true, ⟨false, 80280529171037735⟩), (true, ⟨false, 62735851645052395⟩), (true, ⟨false, 60542766954304227⟩), (true, ⟨false, 59446224608930143⟩), (true, ⟨false, 59377690712344262⟩)], [(true, ⟨false, 59156026390574305⟩), (true, ⟨false, 59128318350353060⟩), (true, ⟨false, 59114464330242438⟩), (true, ⟨false, 59107537320187127⟩), (true, ⟨false, 59104073815159471⟩), (true, ⟨false, 59100677111132104⟩)], .fast⟩, [], [4], 5, true⟩))) .leafJointInward))

private theorem ok_bn_p40_318 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_318 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_319 : SlimCountTreeJ := .split 2 t_bn_p40_317 t_bn_p40_318

private theorem ok_bn_p40_319 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_319 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_317 ok_bn_p40_318

private def t_bn_p40_320 : SlimCountTreeJ := .split 0 t_bn_p40_316 t_bn_p40_319

private theorem ok_bn_p40_320 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_320 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_311_eq pc_bn_p40_312_eq ok_bn_p40_316 ok_bn_p40_319

private def t_bn_p40_321 : SlimCountTreeJ := .split 1 t_bn_p40_315 t_bn_p40_320

private theorem ok_bn_p40_321 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_321 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_315 ok_bn_p40_320

private def t_bn_p40_322 : SlimCountTreeJ := .split 3 t_bn_p40_310 t_bn_p40_321

private theorem ok_bn_p40_322 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_322 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 16⟩, uShiftU := ⟨3, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 16⟩, uShiftU := ⟨4, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_310 ok_bn_p40_321

private def t_bn_p40_323 : SlimCountTreeJ := .split 2 t_bn_p40_309 t_bn_p40_322

private theorem ok_bn_p40_323 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_323 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_309 ok_bn_p40_322

private def t_bn_p40_324 : SlimCountTreeJ := .split 0 t_bn_p40_304 t_bn_p40_323

private theorem ok_bn_p40_324 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_324 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_304 ok_bn_p40_323

private def t_bn_p40_325 : SlimCountTreeJ := .split 1 t_bn_p40_289 t_bn_p40_324

private theorem ok_bn_p40_325 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_325 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_289 ok_bn_p40_324

private def t_bn_p40_326 : SlimCountTreeJ := .split 3 t_bn_p40_282 t_bn_p40_325

private theorem ok_bn_p40_326 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_326 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_282 ok_bn_p40_325

private def t_bn_p40_327 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78253140815838272⟩), (false, ⟨false, 61715241472070200⟩), (false, ⟨false, 53446291800186164⟩), (false, ⟨false, 49311816964244146⟩), (false, ⟨false, 48278198255258641⟩), (false, ⟨false, 48019793578012265⟩), (false, ⟨false, 47890591239389077⟩), (true, ⟨false, 33075798687536144⟩), (true, ⟨false, 16537899343768072⟩), (true, ⟨false, 8268949671884036⟩), (true, ⟨false, 4134474835942018⟩), (true, ⟨false, 2067237417971009⟩), (true, ⟨false, 1808832740724632⟩), (true, ⟨false, 1679630402101444⟩), (true, ⟨false, 1647329817445647⟩), (true, ⟨false, 1631179525117748⟩)], [(false, ⟨false, 46533966683845602⟩), (false, ⟨false, 45855654406073865⟩), (false, ⟨false, 45686076336630930⟩), (false, ⟨false, 45601287301909463⟩), (false, ⟨false, 45558892784548729⟩), (false, ⟨false, 45537695525868362⟩), (false, ⟨false, 45527096896528179⟩), (false, ⟨false, 45521797581858087⟩), (false, ⟨false, 45519147924523041⟩), (false, ⟨false, 45517823095855518⟩), (false, ⟨false, 45517160681521757⟩), (true, ⟨false, 815589762558874⟩), (true, ⟨false, 407794881279437⟩), (true, ⟨false, 203897440639718⟩), (true, ⟨false, 178410260559753⟩), (true, ⟨false, 176817311804755⟩), (true, ⟨false, 176020837427256⟩), (false, ⟨false, 45432206043216849⟩), (false, ⟨false, 45389728724064395⟩), (false, ⟨false, 45368490064488168⟩), (false, ⟨false, 45357870734700055⟩), (false, ⟨false, 45352561069805998⟩), (false, ⟨false, 45349906237358970⟩), (false, ⟨false, 45348578821135456⟩), (false, ⟨false, 45347915113023699⟩), (false, ⟨false, 45347583258967820⟩), (false, ⟨false, 45347417331939881⟩), (false, ⟨false, 45347334368425911⟩), (true, ⟨false, 132015628070442⟩), (true, ⟨false, 110013023392035⟩), (true, ⟨false, 99011721052831⟩), (true, ⟨false, 98667930354730⟩), (true, ⟨false, 98581982680205⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 64165467778753847⟩), (false, ⟨false, 45983454544239116⟩), (false, ⟨false, 41437951235610433⟩), (false, ⟨false, 40301575408453262⟩), (false, ⟨false, 39733387494874677⟩), (false, ⟨false, 39591340516480030⟩), (false, ⟨false, 39555828771881368⟩), (false, ⟨false, 39538072899582037⟩), (true, ⟨false, 53022883410993340⟩), (true, ⟨false, 34840870176478609⟩), (true, ⟨false, 30295366867849926⟩), (true, ⟨false, 28022615213535585⟩), (true, ⟨false, 26886239386378414⟩), (true, ⟨false, 26318051472799829⟩)], [], .fast⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79445256577166882⟩), (false, ⟨false, 60573709270876729⟩), (false, ⟨false, 58214765857590460⟩), (false, ⟨false, 58067331894260068⟩), (false, ⟨false, 57993614912594872⟩), (false, ⟨false, 57956756421762274⟩), (false, ⟨false, 57938327176345975⟩), (true, ⟨false, 37743094612580305⟩), (true, ⟨false, 18871547306290152⟩), (true, ⟨false, 14153660479717614⟩), (true, ⟨false, 11794717066431345⟩), (true, ⟨false, 11204981213109777⟩), (true, ⟨false, 11131264231444581⟩), (true, ⟨false, 11094405740611983⟩), (true, ⟨false, 11075976495195684⟩)], [(false, ⟨false, 57430947013478493⟩), (false, ⟨false, 57304101972761622⟩), (false, ⟨false, 57240679452403187⟩), (false, ⟨false, 57208968192223969⟩), (false, ⟨false, 57193112562134360⟩), (false, ⟨false, 57185184747089556⟩), (false, ⟨false, 57181220839567154⟩), (false, ⟨false, 57150988302701957⟩), (false, ⟨false, 57135872034269359⟩), (false, ⟨false, 57128313900053060⟩), (false, ⟨false, 57124534832944910⟩)], (.ownSingle 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64184915970742864⟩), (false, ⟨false, 46049721897580775⟩), (false, ⟨false, 41515923379290253⟩), (false, ⟨false, 39249024120144992⟩), (false, ⟨false, 38115574490572361⟩), (true, ⟨false, 53003435219004323⟩), (true, ⟨false, 34868241145842234⟩), (true, ⟨false, 25800644109261190⟩), (true, ⟨false, 25233919294474874⟩), (true, ⟨false, 25092238090778295⟩), (true, ⟨false, 25074527940316222⟩)], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 3 (.split 2 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78614651221938411⟩), (false, ⟨false, 62257507081220408⟩), (false, ⟨false, 54078935010861406⟩), (false, ⟨false, 49989648975681905⟩), (false, ⟨false, 47945005958092155⟩), (false, ⟨false, 47817215769492795⟩), (false, ⟨false, 47753320675193115⟩), (false, ⟨false, 47721373128043275⟩), (true, ⟨false, 32714288281436006⟩), (true, ⟨false, 16357144140718003⟩), (true, ⟨false, 8178572070359001⟩), (true, ⟨false, 4089286035179500⟩), (true, ⟨false, 2044643017589750⟩), (true, ⟨false, 1533482263192312⟩), (true, ⟨false, 1277901885993593⟩), (true, ⟨false, 1150111697394234⟩), (true, ⟨false, 1086216603094554⟩)], [(false, ⟨false, 46810868034272840⟩), (false, ⟨false, 46355615487387622⟩), (false, ⟨false, 46127989213945013⟩), (false, ⟨false, 46014176077223709⟩), (false, ⟨false, 45957269508863057⟩), (false, ⟨false, 45928816224682731⟩), (false, ⟨false, 45914589582592568⟩), (false, ⟨false, 45907476261547486⟩), (false, ⟨false, 45903919601024945⟩), (false, ⟨false, 45902141270763675⟩), (false, ⟨false, 45901252105633040⟩), (false, ⟨false, 45900807523067722⟩), (true, ⟨false, 543108301547277⟩), (true, ⟨false, 271554150773638⟩), (true, ⟨false, 135777075386819⟩), (true, ⟨false, 67888537693409⟩), (true, ⟨false, 33944268846704⟩), (true, ⟨false, 16972134423352⟩), (true, ⟨false, 8486067211676⟩), (true, ⟨false, 4243033605838⟩), (true, ⟨false, 2121516802919⟩), (true, ⟨false, 1060758401459⟩), (true, ⟨false, 530379200729⟩), (true, ⟨false, 265189600364⟩), (false, ⟨false, 45900585231785063⟩), (false, ⟨false, 45900474086143734⟩), (false, ⟨false, 45900418513323069⟩), (false, ⟨false, 45900390726912737⟩), (false, ⟨false, 45900376833707571⟩), (false, ⟨false, 45900369887104988⟩), (false, ⟨false, 45900366413803696⟩), (false, ⟨false, 45900364677153050⟩), (false, ⟨false, 45900363808827727⟩), (false, ⟨false, 45900363374665066⟩), (false, ⟨false, 45900363157583735⟩), (false, ⟨false, 45900363049043070⟩), (true, ⟨false, 132594800182⟩), (true, ⟨false, 66297400091⟩), (true, ⟨false, 33148700045⟩), (true, ⟨false, 16574350022⟩), (true, ⟨false, 8287175011⟩), (true, ⟨false, 4143587505⟩), (true, ⟨false, 2071793752⟩), (true, ⟨false, 1035896876⟩), (true, ⟨false, 517948438⟩), (true, ⟨false, 258974219⟩), (true, ⟨false, 129487109⟩), (true, ⟨false, 64743554⟩)], .emptySharpBox⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 64590726602705842⟩), (false, ⟨false, 46418551898430584⟩), (false, ⟨false, 41875508222361769⟩), (false, ⟨false, 40739747303344565⟩), (false, ⟨false, 40455807073590264⟩), (true, ⟨false, 52597624587041345⟩), (true, ⟨false, 34425449882766087⟩), (true, ⟨false, 29882406206697272⟩), (true, ⟨false, 27610884368662865⟩), (true, ⟨false, 26475123449645661⟩), (true, ⟨false, 26439630920926373⟩), (true, ⟨false, 26421884656566729⟩)], [], .fast⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79778958490490087⟩), (false, ⟨false, 61074262140861537⟩), (false, ⟨false, 58736175097157968⟩), (false, ⟨false, 58151653336232075⟩), (false, ⟨false, 57859392455769129⟩), (true, ⟨false, 37409392699257099⟩), (true, ⟨false, 18704696349628549⟩), (true, ⟨false, 14028522262221411⟩), (true, ⟨false, 11690435218517842⟩), (true, ⟨false, 11105913457591950⟩), (true, ⟨false, 10813652577129004⟩), (true, ⟨false, 10667522136897531⟩), (true, ⟨false, 10594456916781794⟩)], [(false, ⟨false, 57375335372502374⟩), (false, ⟨false, 57133306830868997⟩), (false, ⟨false, 57012292560052308⟩), (false, ⟨false, 56951785424643964⟩), (false, ⟨false, 56936658640791878⟩), (false, ⟨false, 56929095248865835⟩), (false, ⟨false, 56925313552902813⟩), (false, ⟨false, 56918206254191060⟩)], (.ownSingle 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64612824755037056⟩), (false, ⟨false, 46487379210959733⟩), (false, ⟨false, 41956017824940402⟩), (false, ⟨false, 39690337131930737⟩), (false, ⟨false, 39123916958678320⟩), (false, ⟨false, 39053114437021768⟩), (true, ⟨false, 52575526434710130⟩), (true, ⟨false, 34450080890632807⟩), (true, ⟨false, 25387358118594146⟩), (true, ⟨false, 25245753075281041⟩), (true, ⟨false, 25174950553624489⟩)], [], (.ownSingle 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))))

private theorem ok_bn_p40_327 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_327 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_328 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_328 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_328 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_329 : SlimCountTreeJ := .split 1 t_bn_p40_327 t_bn_p40_328

private theorem ok_bn_p40_329 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_329 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_327 ok_bn_p40_328

private def t_bn_p40_330 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 78414961500414300⟩), (false, ⟨false, 60058561732500438⟩), (false, ⟨false, 57764011761511205⟩), (false, ⟨false, 56616736776016588⟩), (false, ⟨false, 56329918029642934⟩), (false, ⟨false, 56186508656456107⟩), (false, ⟨false, 56114803969862693⟩), (false, ⟨false, 56078951626565986⟩), (false, ⟨false, 56061025454917633⟩), (true, ⟨false, 36712799535827723⟩), (true, ⟨false, 18356399767913861⟩), (true, ⟨false, 13767299825935395⟩), (true, ⟨false, 11472749854946162⟩), (true, ⟨false, 10325474869451546⟩), (true, ⟨false, 9751837376704238⟩), (true, ⟨false, 9680132690110824⟩), (true, ⟨false, 9662206518462470⟩)], [(false, ⟨false, 55612310970844787⟩), (false, ⟨false, 55387953728808364⟩), (false, ⟨false, 55275775107790153⟩), (false, ⟨false, 55219685797281047⟩), (false, ⟨false, 55191641142026494⟩), (false, ⟨false, 55177618814399218⟩), (false, ⟨false, 55170607650585580⟩), (false, ⟨false, 55167102068678761⟩), (false, ⟨false, 55061907224115540⟩), (false, ⟨false, 55035608512974735⟩), (false, ⟨false, 55022459157404332⟩), (false, ⟨false, 55015884479619131⟩), (false, ⟨false, 55012597140726530⟩)], (.coupledZero 13)⟩, [], [4], 1, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 63154620893990282⟩), (false, ⟨false, 45534574359204484⟩), (false, ⟨false, 36724551091811585⟩), (false, ⟨false, 36449237864705556⟩), (false, ⟨false, 36311581251152542⟩), (false, ⟨false, 36277167097764288⟩), (true, ⟨false, 51973140142251741⟩), (true, ⟨false, 34353093607465943⟩), (true, ⟨false, 25543070340073044⟩), (true, ⟨false, 24441817431648931⟩), (true, ⟨false, 23891190977436875⟩), (true, ⟨false, 23615877750330847⟩), (true, ⟨false, 23547049443554340⟩), (true, ⟨false, 23512635290166086⟩)], [], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79445256577166882⟩), (false, ⟨false, 60573709270876729⟩), (false, ⟨false, 58214765857590460⟩), (false, ⟨false, 58067331894260068⟩), (false, ⟨false, 57993614912594872⟩), (false, ⟨false, 57956756421762274⟩), (false, ⟨false, 57938327176345975⟩), (true, ⟨false, 37743094612580305⟩), (true, ⟨false, 18871547306290152⟩), (true, ⟨false, 14153660479717614⟩), (true, ⟨false, 11794717066431345⟩), (true, ⟨false, 11204981213109777⟩), (true, ⟨false, 11131264231444581⟩), (true, ⟨false, 11094405740611983⟩), (true, ⟨false, 11075976495195684⟩)], [(false, ⟨false, 57430947013478493⟩), (false, ⟨false, 57304101972761622⟩), (false, ⟨false, 57240679452403187⟩), (false, ⟨false, 57208968192223969⟩), (false, ⟨false, 57193112562134360⟩), (false, ⟨false, 57185184747089556⟩), (false, ⟨false, 57181220839567154⟩), (false, ⟨false, 57150988302701957⟩), (false, ⟨false, 57135872034269359⟩), (false, ⟨false, 57128313900053060⟩), (false, ⟨false, 57124534832944910⟩)], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64184915970742864⟩), (false, ⟨false, 46049721897580775⟩), (false, ⟨false, 41515923379290253⟩), (false, ⟨false, 39249024120144992⟩), (false, ⟨false, 38115574490572361⟩), (true, ⟨false, 53003435219004323⟩), (true, ⟨false, 34868241145842234⟩), (true, ⟨false, 25800644109261190⟩), (true, ⟨false, 25233919294474874⟩), (true, ⟨false, 25092238090778295⟩), (true, ⟨false, 25074527940316222⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 17776212], [0, 0, 0, 17157494], [0, 0, 0, 16538775], [0, 0, 0, 15920057], [0, 0, 0, 15301338]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_330 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_330 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_331 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79778958490490087⟩), (false, ⟨false, 61074262140861537⟩), (false, ⟨false, 58736175097157968⟩), (false, ⟨false, 58151653336232075⟩), (false, ⟨false, 57859392455769129⟩), (true, ⟨false, 37409392699257099⟩), (true, ⟨false, 18704696349628549⟩), (true, ⟨false, 14028522262221411⟩), (true, ⟨false, 11690435218517842⟩), (true, ⟨false, 11105913457591950⟩), (true, ⟨false, 10813652577129004⟩), (true, ⟨false, 10667522136897531⟩), (true, ⟨false, 10594456916781794⟩)], [(false, ⟨false, 57375335372502374⟩), (false, ⟨false, 57133306830868997⟩), (false, ⟨false, 57012292560052308⟩), (false, ⟨false, 56951785424643964⟩), (false, ⟨false, 56936658640791878⟩), (false, ⟨false, 56929095248865835⟩), (false, ⟨false, 56925313552902813⟩), (false, ⟨false, 56918206254191060⟩)], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 64535765323730215⟩), (false, ⟨false, 46472734375897513⟩), (false, ⟨false, 41956976638939337⟩), (false, ⟨false, 39699097770460249⟩), (false, ⟨false, 38570158336220705⟩), (false, ⟨false, 38005688619100933⟩), (false, ⟨false, 37723453760541047⟩), (false, ⟨false, 37652895045901075⟩), (true, ⟨false, 52652585866016972⟩), (true, ⟨false, 34589554918184270⟩), (true, ⟨false, 25558039444267919⟩), (true, ⟨false, 24429100010028375⟩), (true, ⟨false, 24146865151468489⟩), (true, ⟨false, 24129225472808496⟩)], [], (.ownSingle 10)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64751211422694655⟩), (false, ⟨false, 46694959212446132⟩), (false, ⟨false, 42180896159884001⟩), (false, ⟨false, 39923864633602935⟩), (false, ⟨false, 38795348870462402⟩), (false, ⟨false, 38231090988892136⟩), (false, ⟨false, 38090026518499569⟩), (true, ⟨false, 52437139767052531⟩), (true, ⟨false, 34380887556804008⟩), (true, ⟨false, 25352761451679746⟩), (true, ⟨false, 24224245688539213⟩), (true, ⟨false, 24153713453342929⟩)], [], (.ownSingle 10)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79351221389802084⟩), (false, ⟨false, 60860393590517536⟩), (false, ⟨false, 58549040115606967⟩), (false, ⟨false, 57393363378151683⟩), (false, ⟨false, 57104444193787862⟩), (false, ⟨false, 57086386744765123⟩), (true, ⟨false, 36981655598569096⟩), (true, ⟨false, 18490827799284548⟩), (true, ⟨false, 13868120849463411⟩), (true, ⟨false, 11556767374552842⟩), (true, ⟨false, 10401090637097558⟩), (true, ⟨false, 10112171452733737⟩), (true, ⟨false, 10039941656642781⟩), (true, ⟨false, 10021884207620042⟩)], [(false, ⟨false, 56626486089967243⟩), (false, ⟨false, 56396535762568303⟩), (false, ⟨false, 56281560598868833⟩), (false, ⟨false, 56224073017019098⟩), (false, ⟨false, 56195329226094231⟩), (false, ⟨false, 56180957330631797⟩), (false, ⟨false, 56173771382900580⟩), (false, ⟨false, 56170178409034972⟩), (false, ⟨false, 56116269765996683⟩), (false, ⟨false, 56089315444477538⟩), (false, ⟨false, 56075838283717966⟩), (false, ⟨false, 56069099703338180⟩), (false, ⟨false, 56065730413148287⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 63148969153329821⟩), (false, ⟨false, 45779336290697316⟩), (false, ⟨false, 37094519859381063⟩), (false, ⟨false, 36008917805466531⟩), (false, ⟨false, 35466116778509265⟩), (false, ⟨false, 35194716265030632⟩), (false, ⟨false, 35160791200845803⟩), (false, ⟨false, 35143828668753388⟩), (true, ⟨false, 51265789695616578⟩), (true, ⟨false, 33896156832984073⟩), (true, ⟨false, 25211340401667820⟩), (true, ⟨false, 23040136293838757⟩), (true, ⟨false, 22497335266881491⟩), (true, ⟨false, 22225934753402858⟩), (true, ⟨false, 22090234496663541⟩), (true, ⟨false, 22022384368293883⟩), (true, ⟨false, 22005421836201468⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 64318466965837585⟩), (false, ⟨false, 46478586984017597⟩), (false, ⟨false, 37558646993107603⟩), (false, ⟨false, 37419272930749634⟩), (false, ⟨false, 37349585899570649⟩), (false, ⟨false, 37332164141775903⟩), (true, ⟨false, 52004395310195461⟩), (true, ⟨false, 34164515328375473⟩), (true, ⟨false, 25244575337465479⟩), (true, ⟨false, 24129582838601729⟩), (true, ⟨false, 23572086589169854⟩), (true, ⟨false, 23502399557990869⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_331 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_331 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_332 : SlimCountTreeJ := .split 0 t_bn_p40_330 t_bn_p40_331

private theorem ok_bn_p40_332 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_332 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_330 ok_bn_p40_331

private def t_bn_p40_333 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_333 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_333 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_334 : SlimCountTreeJ := .split 1 t_bn_p40_332 t_bn_p40_333

private theorem ok_bn_p40_334 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_334 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_332 ok_bn_p40_333

private def t_bn_p40_335 : SlimCountTreeJ := .split 3 t_bn_p40_329 t_bn_p40_334

private theorem ok_bn_p40_335 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_335 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_329 ok_bn_p40_334

private def t_bn_p40_336 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49402494714921592⟩), (false, ⟨false, 31762841655999627⟩), (false, ⟨false, 27352928391269135⟩), (false, ⟨false, 26250450075086512⟩), (false, ⟨false, 25699210916995200⟩), (false, ⟨false, 25423591337949544⟩), (false, ⟨false, 25389138890568837⟩), (true, ⟨false, 67785856474825594⟩), (true, ⟨false, 50146203415903629⟩), (true, ⟨false, 45736290151173137⟩), (true, ⟨false, 43531333518807891⟩), (true, ⟨false, 43393523729285063⟩), (true, ⟨false, 43324618834523649⟩)], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 49360023665038707⟩), (false, ⟨false, 31770495249239955⟩), (false, ⟨false, 27373113145290267⟩), (false, ⟨false, 25174422093315423⟩), (false, ⟨false, 24075076567328001⟩), (false, ⟨false, 24057899293484447⟩), (true, ⟨false, 67828327524708479⟩), (true, ⟨false, 50238799108909727⟩), (true, ⟨false, 45841417004960039⟩), (true, ⟨false, 43642725952985195⟩), (true, ⟨false, 42543380426997773⟩), (true, ⟨false, 42268544045500917⟩), (true, ⟨false, 42131125854752489⟩), (true, ⟨false, 42062416759378275⟩), (true, ⟨false, 42045239485534721⟩)], [], .fast⟩, [], [4], 4, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_336 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_336 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_337 : SlimCountTreeJ :=
  (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 49170077481538225⟩), (false, ⟨false, 31687464597785314⟩), (false, ⟨false, 22946158155908859⟩), (false, ⟨false, 22672992329600219⟩), (false, ⟨false, 22536409416445899⟩), (false, ⟨false, 22468117959868739⟩), (false, ⟨false, 22451045095724449⟩), (true, ⟨false, 68018273708208962⟩), (true, ⟨false, 50535660824456051⟩), (true, ⟨false, 41794354382579596⟩), (true, ⟨false, 41248022729962317⟩), (true, ⟨false, 40974856903653678⟩), (true, ⟨false, 40838273990499358⟩), (true, ⟨false, 40804128262210778⟩), (true, ⟨false, 40787055398066488⟩)], [], (.ownSingle 9)⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 49429216998867506⟩), (false, ⟨false, 31874285249983153⟩), (false, ⟨false, 27485552312762065⟩), (false, ⟨false, 25291185844151521⟩), (false, ⟨false, 24194002609846249⟩), (false, ⟨false, 23645410992693613⟩), (false, ⟨false, 23371115184117295⟩), (false, ⟨false, 23302541231973215⟩), (true, ⟨false, 67759134190879681⟩), (true, ⟨false, 50204202441995328⟩), (true, ⟨false, 41426736567553152⟩), (true, ⟨false, 41289588663264993⟩), (true, ⟨false, 41221014711120913⟩), (true, ⟨false, 41186727735048873⟩), (true, ⟨false, 41169584247012853⟩)], [], .fast⟩, [], [4], 2, true⟩)))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 47783281311137831⟩), (false, ⟨false, 30994066512585117⟩), (false, ⟨false, 22599459113308760⟩), (false, ⟨false, 20500807263489671⟩), (false, ⟨false, 20238475782262284⟩), (false, ⟨false, 20172892911955437⟩), (true, ⟨false, 66631477537808568⟩), (true, ⟨false, 49842262739255854⟩), (true, ⟨false, 41447655339979497⟩), (true, ⟨false, 39349003490160408⟩), (true, ⟨false, 38824340527705635⟩), (true, ⟨false, 38562009046478249⟩), (true, ⟨false, 38529217611324825⟩)], [], .emptyVarId⟩, [], [], 0, false⟩)) (.split 3 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[(false, ⟨false, 46145395183628344⟩), (false, ⟨false, 30232374342363572⟩), (false, ⟨false, 22275863921731186⟩), (false, ⟨false, 18297608711414993⟩), (false, ⟨false, 18048967760770231⟩), (false, ⟨false, 17924647285447850⟩), (false, ⟨false, 17862487047786659⟩), (false, ⟨false, 17831406928956064⟩), (false, ⟨false, 17815866869540766⟩), (true, ⟨false, 64475312375640519⟩), (true, ⟨false, 48562291534375747⟩), (true, ⟨false, 40605781113743361⟩), (true, ⟨false, 36627525903427168⟩), (true, ⟨false, 36130244002137644⟩), (true, ⟨false, 35881603051492882⟩), (true, ⟨false, 35819442813831691⟩), (true, ⟨false, 35788362695001096⟩), (true, ⟨false, 35772822635585798⟩)], [(false, ⟨false, 17597334784013143⟩), (false, ⟨false, 17488068741249331⟩), (false, ⟨false, 17433435719867425⟩), (false, ⟨false, 17406119209176472⟩), (false, ⟨false, 17392460953830996⟩), (false, ⟨false, 17385631826158258⟩), (false, ⟨false, 17382217262321889⟩), (false, ⟨false, 17380509980403704⟩), (false, ⟨false, 17379656339444612⟩), (true, ⟨false, 35675211637383459⟩), (true, ⟨false, 35650808887832874⟩), (true, ⟨false, 35638607513057582⟩), (true, ⟨false, 35632506825669936⟩), (true, ⟨false, 35629456481976113⟩), (true, ⟨false, 35627931310129201⟩), (true, ⟨false, 35627168724205745⟩), (false, ⟨false, 17284021875746305⟩), (false, ⟨false, 17236204643897151⟩), (false, ⟨false, 17212296027972574⟩), (false, ⟨false, 17200341720010286⟩), (false, ⟨false, 17194364566029142⟩), (false, ⟨false, 17192870277533856⟩), (true, ⟨false, 35580639067469889⟩), (true, ⟨false, 35569006653285925⟩), (true, ⟨false, 35563190446193943⟩), (true, ⟨false, 35560282342647952⟩), (true, ⟨false, 35558828290874956⟩), (true, ⟨false, 35558101264988458⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) .leafJointInward) .leafJointInward)))

private theorem ok_bn_p40_337 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_337 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_338 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p40_338 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_338 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_339 : SlimCountTreeJ := .split 1 t_bn_p40_337 t_bn_p40_338

private theorem ok_bn_p40_339 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_339 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_337 ok_bn_p40_338

private def t_bn_p40_340 : SlimCountTreeJ := .split 3 t_bn_p40_336 t_bn_p40_339

private theorem ok_bn_p40_340 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_340 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_336 ok_bn_p40_339

private def t_bn_p40_341 : SlimCountTreeJ := .split 2 t_bn_p40_335 t_bn_p40_340

private theorem ok_bn_p40_341 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_341 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_335 ok_bn_p40_340

private def t_bn_p40_342 : SlimCountTreeJ := .split 1 t_bn_p40_326 t_bn_p40_341

private theorem ok_bn_p40_342 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_342 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_326 ok_bn_p40_341

private def t_bn_p40_343 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 106383399345094214⟩), (false, ⟨false, 99287602619151393⟩), (false, ⟨false, 97513653437665687⟩), (false, ⟨false, 97070166142294260⟩), (false, ⟨false, 96959294318451403⟩), (true, ⟨false, 85149560711313853⟩), (true, ⟨false, 70957967259428211⟩), (true, ⟨false, 67410068896456800⟩), (true, ⟨false, 65636119714971095⟩), (true, ⟨false, 65414376067285381⟩), (true, ⟨false, 65303504243442524⟩), (true, ⟨false, 65248068331521096⟩)], [(false, ⟨false, 96940806658372137⟩)], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 106425523089071949⟩), (false, ⟨false, 99340257299123561⟩), (false, ⟨false, 97568940851636464⟩), (false, ⟨false, 97126111739764689⟩), (true, ⟨false, 85023189479380650⟩), (true, ⟨false, 70852657899483875⟩), (true, ⟨false, 67310025004509681⟩), (true, ⟨false, 65538708557022584⟩), (true, ⟨false, 65317294001086696⟩), (true, ⟨false, 65289617181594710⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)))

private theorem ok_bn_p40_343 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_343 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_344 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 63547571879160636⟩), (false, ⟨false, 56788717910643563⟩), (false, ⟨false, 55099004418514294⟩), (false, ⟨false, 54676576045481977⟩), (false, ⟨false, 54465361858965818⟩), (false, ⟨false, 54359754765707739⟩), (true, ⟨false, 77078426056077633⟩), (true, ⟨false, 70319572087560560⟩), (true, ⟨false, 69474715341495925⟩), (true, ⟨false, 69052286968463608⟩), (true, ⟨false, 68841072781947449⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14835309], [0, 0, 0, 14214663], [0, 0, 0, 13594017], [0, 0, 0, 12973371], [0, 0, 0, 12352725]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53057303236663343⟩), (false, ⟨false, 46425140332080425⟩), (false, ⟨false, 43109058879788966⟩), (false, ⟨false, 41451018153643236⟩), (false, ⟨false, 41036507972106803⟩), (false, ⟨false, 40984694199414749⟩), (false, ⟨false, 40958787313068722⟩), (true, ⟨false, 87568694698574926⟩), (true, ⟨false, 84252613246283467⟩), (true, ⟨false, 82594572520137737⟩), (true, ⟨false, 82490944974753628⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11168330], [0, 0, 0, 10697363], [0, 0, 0, 10226395], [0, 0, 0, 9755428], [0, 0, 0, 9284460]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13064616], [0, 0, 0, 12754985], [0, 0, 0, 12445353], [0, 0, 0, 12135722], [0, 0, 0, 11826090]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9851590], [0, 0, 0, 9616631], [0, 0, 0, 9381672], [0, 0, 0, 9146713], [0, 0, 0, 8911754]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_344 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_344 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_345 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 59809353761911274⟩), (false, ⟨false, 47511245150656000⟩), (false, ⟨false, 46742613362452545⟩), (false, ⟨false, 46358297468350817⟩), (false, ⟨false, 46166139521299953⟩), (false, ⟨false, 46142119777918595⟩), (true, ⟨false, 74957232486954224⟩), (true, ⟨false, 62659123875698950⟩), (true, ⟨false, 61890492087495495⟩), (true, ⟨false, 61866472344114137⟩)], [], .fast⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13142972], [0, 0, 0, 12832649], [0, 0, 0, 12522327], [0, 0, 0, 12212004], [0, 0, 0, 11901681]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48059694592982901⟩), (false, ⟨false, 36044770944737175⟩), (false, ⟨false, 33041040032675743⟩), (false, ⟨false, 32290107304660385⟩), (false, ⟨false, 31914640940652706⟩), (false, ⟨false, 31820774349650786⟩), (true, ⟨false, 86706891655882597⟩), (true, ⟨false, 80699429831759734⟩), (true, ⟨false, 77695698919698302⟩), (true, ⟨false, 76944766191682944⟩), (true, ⟨false, 76757033009679104⟩), (true, ⟨false, 76710099714178144⟩)], [(true, ⟨false, 76700807013335546⟩)], .fast⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9903950], [0, 0, 0, 9668466], [0, 0, 0, 9432983], [0, 0, 0, 9197499], [0, 0, 0, 8962015]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58139103990453325⟩), (false, ⟨false, 46428247010785372⟩), (false, ⟨false, 43500532765868384⟩), (false, ⟨false, 42768604204639137⟩), (false, ⟨false, 42402639924024513⟩), (false, ⟨false, 42311148853870857⟩), (false, ⟨false, 42265403318794029⟩), (false, ⟨false, 42242530551255615⟩), (true, ⟨false, 73697776415225788⟩), (true, ⟨false, 61986919435557835⟩), (true, ⟨false, 59059205190640847⟩), (true, ⟨false, 58327276629411600⟩), (true, ⟨false, 58235785559257944⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14954372], [0, 0, 0, 14644741], [0, 0, 0, 14335109], [0, 0, 0, 14025478], [0, 0, 0, 13715846]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60013395660066847⟩), (false, ⟨false, 47685338446261547⟩), (false, ⟨false, 46914834870398715⟩), (true, ⟨false, 74753190588798652⟩), (true, ⟨false, 62425133374993352⟩), (true, ⟨false, 62328820428010498⟩), (true, ⟨false, 62280663954519071⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13681084], [0, 0, 0, 13371453], [0, 0, 0, 13061821], [0, 0, 0, 12752190], [0, 0, 0, 12442559]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 48302571824249658⟩), (false, ⟨false, 36226928868187243⟩), (false, ⟨false, 33208018129171639⟩), (false, ⟨false, 33019336207983163⟩), (false, ⟨false, 32924995247388925⟩), (false, ⟨false, 32877824767091806⟩), (false, ⟨false, 32854239526943247⟩), (true, ⟨false, 86464014424615841⟩), (true, ⟨false, 80426192946584633⟩), (true, ⟨false, 78916737577076831⟩), (true, ⟨false, 78162009892322930⟩), (true, ⟨false, 77784646049945979⟩), (true, ⟨false, 77595964128757504⟩), (true, ⟨false, 77501623168163266⟩), (true, ⟨false, 77454452687866147⟩)], [(true, ⟨false, 77444859667825253⟩), (true, ⟨false, 77435268989830267⟩)], .fast⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7654442], [0, 0, 0, 7472942], [0, 0, 0, 7291442], [0, 0, 0, 7109942], [0, 0, 0, 6928441]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_345 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_345 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_346 : SlimCountTreeJ := .split 1 t_bn_p40_344 t_bn_p40_345

private theorem ok_bn_p40_346 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_346 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_344 ok_bn_p40_345

private def t_bn_p40_347 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11744001], [0, 0, 0, 11124738], [0, 0, 0, 10505475], [0, 0, 0, 9886212], [0, 0, 0, 9266949]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11810235], [0, 0, 0, 11189589], [0, 0, 0, 10568944], [0, 0, 0, 9948298], [0, 0, 0, 9327652]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11819615], [0, 0, 0, 11200352], [0, 0, 0, 10581089], [0, 0, 0, 9961826], [0, 0, 0, 9342563]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_347 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_347 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_348 : SlimCountTreeJ := .split 3 t_bn_p40_346 t_bn_p40_347

private theorem ok_bn_p40_348 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_348 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_346 ok_bn_p40_347

private def t_bn_p40_349 : SlimCountTreeJ := .split 2 t_bn_p40_343 t_bn_p40_348

private theorem ok_bn_p40_349 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_349 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_343 ok_bn_p40_348

private def t_bn_p40_350 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 110275563839409831⟩), (false, ⟨false, 102687955315452721⟩), (false, ⟨false, 101739504249958082⟩), (false, ⟨false, 101265278717210762⟩), (false, ⟨false, 101146722334023932⟩), (true, ⟨false, 91051302287485317⟩), (true, ⟨false, 75876085239571097⟩), (true, ⟨false, 72082280977592542⟩), (true, ⟨false, 71963724594405712⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71871011206391764⟩), (false, ⟨false, 65605709140305017⟩), (false, ⟨false, 62473058107261643⟩), (false, ⟨false, 62081476728131221⟩), (false, ⟨false, 61885686038566010⟩), (false, ⟨false, 61836738366174707⟩), (false, ⟨false, 61812264529979055⟩), (true, ⟨false, 62530032964668961⟩), (true, ⟨false, 49999428832495467⟩), (true, ⟨false, 48433103315973780⟩), (true, ⟨false, 48237312626408569⟩), (true, ⟨false, 48139417281625963⟩), (true, ⟨false, 48090469609234660⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 110255482183090635⟩), (false, ⟨false, 102662853245053726⟩), (false, ⟨false, 102188313936426419⟩), (false, ⟨false, 102128996522848005⟩), (true, ⟨false, 91111547256442905⟩), (true, ⟨false, 75926289380369087⟩), (true, ⟨false, 74028132145859859⟩), (true, ⟨false, 73079053528605245⟩)], [], (.coupledZero 13)⟩, [], [4], 5, true⟩)))

private theorem ok_bn_p40_350 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_350 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_351 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63910206296692749⟩), (false, ⟨false, 57125022602491651⟩), (false, ⟨false, 56276874640716513⟩), (false, ⟨false, 55852800659828944⟩), (false, ⟨false, 55746782164607052⟩), (true, ⟨false, 76715791638545520⟩), (true, ⟨false, 69930607944344422⟩), (true, ⟨false, 69718570953900637⟩), (true, ⟨false, 69665561706289691⟩), (true, ⟨false, 69639057082484218⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53487257403916578⟩), (false, ⟨false, 46801350228427005⟩), (false, ⟨false, 43458396640682219⟩), (false, ⟨false, 43040527442214120⟩), (false, ⟨false, 42831592842980071⟩), (true, ⟨false, 87138740531321692⟩), (true, ⟨false, 85467263737449298⟩), (true, ⟨false, 84631525340513101⟩), (true, ⟨false, 84213656142045003⟩), (true, ⟨false, 84004721542810954⟩), (true, ⟨false, 83900254243193929⟩), (true, ⟨false, 83848020593385417⟩), (true, ⟨false, 83821903768481161⟩)], [(true, ⟨false, 83809655130629335⟩)], .fast⟩, [], [6], 3, true⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63913977468478276⟩), (false, ⟨false, 57138083735075468⟩), (false, ⟨false, 56291097018400117⟩), (false, ⟨false, 56185223678815698⟩), (false, ⟨false, 56132287009023488⟩), (false, ⟨false, 56105818674127383⟩), (true, ⟨false, 76364585786890840⟩), (true, ⟨false, 72976638920189436⟩), (true, ⟨false, 71282665486838734⟩), (true, ⟨false, 70435678770163383⟩), (true, ⟨false, 70012185411825707⟩), (true, ⟨false, 69800438732656869⟩), (true, ⟨false, 69694565393072450⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13588274], [0, 0, 0, 13280329], [0, 0, 0, 12972383], [0, 0, 0, 12664438], [0, 0, 0, 12356492]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53521204687933270⟩), (false, ⟨false, 46831054101941611⟩), (false, ⟨false, 43485978808945781⟩), (false, ⟨false, 43433712007492721⟩), (true, ⟨false, 86757358567435846⟩), (true, ⟨false, 85084820920937931⟩), (true, ⟨false, 84248552097688973⟩), (true, ⟨false, 84144018494782853⟩)], [(true, ⟨false, 84131589816898263⟩)], .fast⟩, [], [6], 3, true⟩)))))

private theorem ok_bn_p40_351 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_351 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_352 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 58307917459312510⟩), (false, ⟨false, 46577493903668957⟩), (false, ⟨false, 43644888014758069⟩), (false, ⟨false, 42911736542530347⟩), (true, ⟨false, 73442016690878303⟩), (true, ⟨false, 61711593135234750⟩), (true, ⟨false, 58778987246323862⟩), (true, ⟨false, 58595699378266931⟩), (true, ⟨false, 58549877411252698⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11343588], [0, 0, 0, 11109231], [0, 0, 0, 10874874], [0, 0, 0, 10640516], [0, 0, 0, 10406159]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 60214509277901583⟩), (false, ⟨false, 47857619040811574⟩), (false, ⟨false, 47664542630857042⟩), (false, ⟨false, 47616273528368409⟩), (true, ⟨false, 74552076970963915⟩), (true, ⟨false, 68373631852418910⟩), (true, ⟨false, 65284409293146408⟩), (true, ⟨false, 63739798013510157⟩), (true, ⟨false, 62967492373692031⟩), (true, ⟨false, 62774415963737499⟩), (true, ⟨false, 62677877758760233⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13677958], [0, 0, 0, 13369119], [0, 0, 0, 13060281], [0, 0, 0, 12751442], [0, 0, 0, 12442604]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 45984725223867336⟩), (false, ⟨false, 34488543917900502⟩), (false, ⟨false, 28740453264917085⟩), (false, ⟨false, 28695546306690652⟩), (true, ⟨false, 85765208926323477⟩), (true, ⟨false, 80017118273340060⟩), (true, ⟨false, 77143072946848351⟩), (true, ⟨false, 75706050283602497⟩), (true, ⟨false, 74987538951979570⟩), (true, ⟨false, 74628283286168106⟩), (true, ⟨false, 74605829807054889⟩)], [], .fast⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 48539906107479839⟩), (false, ⟨false, 36404929580609879⟩), (false, ⟨false, 34888057514751134⟩), (false, ⟨false, 34129621481821761⟩), (false, ⟨false, 33940012473589418⟩), (false, ⟨false, 33845207969473246⟩), (false, ⟨false, 33797805717415160⟩), (true, ⟨false, 86226680141385659⟩), (true, ⟨false, 80159191877950679⟩), (true, ⟨false, 78642319812091934⟩), (true, ⟨false, 78263101795627247⟩), (true, ⟨false, 78168297291511075⟩), (true, ⟨false, 78144596165482032⟩)], [(true, ⟨false, 78134718767500690⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 10278765], [0, 0, 0, 10044408], [0, 0, 0, 9810051], [0, 0, 0, 9575693], [0, 0, 0, 9341336]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))

private theorem ok_bn_p40_352 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_352 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_353 : SlimCountTreeJ :=
  (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 56932825284494650⟩), (false, ⟨false, 45571682281879036⟩), (false, ⟨false, 42731396531225132⟩), (false, ⟨false, 41311253655898180⟩), (false, ⟨false, 40956217937066442⟩), (false, ⟨false, 40778700077650573⟩), (false, ⟨false, 40756510345223589⟩), (true, ⟨false, 71800731310074404⟩), (true, ⟨false, 60439588307458790⟩), (true, ⟨false, 57599302556804886⟩), (true, ⟨false, 56179159681477934⟩), (true, ⟨false, 56090400751769999⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11357379], [0, 0, 0, 11123341], [0, 0, 0, 10889304], [0, 0, 0, 10655266], [0, 0, 0, 10421229]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14503445], [0, 0, 0, 14195514], [0, 0, 0, 13887583], [0, 0, 0, 13579652], [0, 0, 0, 13271721]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14454152], [0, 0, 0, 14146221], [0, 0, 0, 13838290], [0, 0, 0, 13530359], [0, 0, 0, 13222428]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 13140900], [0, 0, 0, 12832954], [0, 0, 0, 12525009], [0, 0, 0, 12217063], [0, 0, 0, 11909118]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10004108], [0, 0, 0, 9770428], [0, 0, 0, 9536748], [0, 0, 0, 9303069], [0, 0, 0, 9069389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 44721385606990799⟩), (false, ⟨false, 33541039205243099⟩), (false, ⟨false, 27950866004369249⟩), (false, ⟨false, 27601480179314633⟩), (false, ⟨false, 27579643565248719⟩), (true, ⟨false, 84012170987578255⟩), (true, ⟨false, 78421997786704405⟩), (true, ⟨false, 75626911186267480⟩), (true, ⟨false, 74229367886049017⟩), (true, ⟨false, 73530596235939786⟩), (true, ⟨false, 73181210410885170⟩), (true, ⟨false, 73006517498357862⟩), (true, ⟨false, 72919171042094208⟩), (true, ⟨false, 72875497813962381⟩), (true, ⟨false, 72853661199896468⟩)], [(true, ⟨false, 72837273076937821⟩)], .fast⟩, [], [4], 5, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9901091], [0, 0, 0, 9667412], [0, 0, 0, 9433732], [0, 0, 0, 9200052], [0, 0, 0, 8966373]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9929660], [0, 0, 0, 9695980], [0, 0, 0, 9462301], [0, 0, 0, 9228621], [0, 0, 0, 8994942]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_353 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_353 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_354 : SlimCountTreeJ := .split 0 t_bn_p40_352 t_bn_p40_353

private theorem ok_bn_p40_354 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_354 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_311_eq pc_bn_p40_312_eq ok_bn_p40_352 ok_bn_p40_353

private def t_bn_p40_355 : SlimCountTreeJ := .split 1 t_bn_p40_351 t_bn_p40_354

private theorem ok_bn_p40_355 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_355 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨3984552, 32000000⟩, lamU := ⟨4482621, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4482621, 32000000⟩, lamU := ⟨4980690, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_351 ok_bn_p40_354

private def t_bn_p40_356 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11749263], [0, 0, 0, 11131586], [0, 0, 0, 10513909], [0, 0, 0, 9896232], [0, 0, 0, 9278554]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11750227], [0, 0, 0, 11134337], [0, 0, 0, 10518446], [0, 0, 0, 9902555], [0, 0, 0, 9286664]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11824660], [0, 0, 0, 11206983], [0, 0, 0, 10589306], [0, 0, 0, 9971629], [0, 0, 0, 9353952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11918328], [0, 0, 0, 11302437], [0, 0, 0, 10686547], [0, 0, 0, 10070656], [0, 0, 0, 9454765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 8973510], [0, 0, 0, 8506151], [0, 0, 0, 8038792], [0, 0, 0, 7571432], [0, 0, 0, 7104073]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_356 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_356 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_357 : SlimCountTreeJ := .split 3 t_bn_p40_355 t_bn_p40_356

private theorem ok_bn_p40_357 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_357 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_355 ok_bn_p40_356

private def t_bn_p40_358 : SlimCountTreeJ := .split 2 t_bn_p40_350 t_bn_p40_357

private theorem ok_bn_p40_358 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_358 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_350 ok_bn_p40_357

private def t_bn_p40_359 : SlimCountTreeJ := .split 0 t_bn_p40_349 t_bn_p40_358

private theorem ok_bn_p40_359 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_359 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_349 ok_bn_p40_358

private def t_bn_p40_360 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69077056620675455⟩), (false, ⟨false, 57681665402389033⟩), (false, ⟨false, 54832817597817427⟩), (false, ⟨false, 53408393695531624⟩), (false, ⟨false, 53319367201638761⟩), (false, ⟨false, 53297110578165545⟩), (true, ⟨false, 59830117941817274⟩), (true, ⟨false, 48434726723530852⟩), (true, ⟨false, 42737031114387641⟩), (true, ⟨false, 41312607212101838⟩), (true, ⟨false, 40600395260958936⟩), (true, ⟨false, 40244289285387485⟩), (true, ⟨false, 40066236297601760⟩), (true, ⟨false, 40021723050655328⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69259449218358236⟩), (false, ⟨false, 57865002161179122⟩), (false, ⟨false, 55016390396884343⟩), (false, ⟨false, 54304237455810648⟩), (false, ⟨false, 53948160985273801⟩), (false, ⟨false, 53770122750005377⟩), (true, ⟨false, 59647725344134493⟩), (true, ⟨false, 48253278286955379⟩), (true, ⟨false, 42556054758365822⟩), (true, ⟨false, 41131748876218433⟩), (true, ⟨false, 40419595935144738⟩), (true, ⟨false, 40241557699876314⟩), (true, ⟨false, 40197048141059208⟩), (true, ⟨false, 40174793361650655⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66592012675600272⟩), (false, ⟨false, 46165371963532266⟩), (false, ⟨false, 45527039441280140⟩), (false, ⟨false, 45207873180154077⟩), (false, ⟨false, 45167977397513319⟩), (true, ⟨false, 56455750200519685⟩), (true, ⟨false, 36029109488451679⟩), (true, ⟨false, 33475779399443178⟩), (true, ⟨false, 32199114354938927⟩), (true, ⟨false, 32039531224375895⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66791374725437125⟩), (false, ⟨false, 46366877008412324⟩), (false, ⟨false, 45728611454755298⟩), (false, ⟨false, 45688719857651733⟩), (true, ⟨false, 56256388150682832⟩), (true, ⟨false, 35831890433658031⟩), (true, ⟨false, 33278828219029930⟩), (true, ⟨false, 32640562665372905⟩), (true, ⟨false, 32321429888544392⟩), (true, ⟨false, 32161863500130136⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15228801], [0, 0, 0, 14609538], [0, 0, 0, 13990275], [0, 0, 0, 13371012], [0, 0, 0, 12751749]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 98720504969956033⟩), (false, ⟨false, 92638690493415052⟩), (false, ⟨false, 91118236874279806⟩), (false, ⟨false, 90358010064712183⟩), (true, ⟨false, 72981773718491772⟩), (true, ⟨false, 60818144765409810⟩), (true, ⟨false, 54736330288868829⟩), (true, ⟨false, 53976103479301206⟩), (true, ⟨false, 53786046776909300⟩), (true, ⟨false, 53738532601311323⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 98771416979936849⟩), (false, ⟨false, 92702330505891071⟩), (false, ⟨false, 91185058887379626⟩), (false, ⟨false, 90805740982751765⟩), (false, ⟨false, 90616082030437834⟩), (false, ⟨false, 90521252554280869⟩), (false, ⟨false, 90497545185241627⟩), (true, ⟨false, 72829037688549326⟩), (true, ⟨false, 60690864740457771⟩), (true, ⟨false, 54621778266411994⟩), (true, ⟨false, 53863142457156271⟩), (true, ⟨false, 53768312980999305⟩), (true, ⟨false, 53744605611960063⟩)], [], (.coupledZero 14)⟩, [], [4, 6], 4, true⟩)))))

private theorem ok_bn_p40_360 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_360 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_361 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56058563521480423⟩), (false, ⟨false, 44986946979286502⟩), (false, ⟨false, 39451138708189541⟩), (false, ⟨false, 38067186640415301⟩), (false, ⟨false, 37375210606528181⟩), (false, ⟨false, 37331962104410236⟩), (false, ⟨false, 37310337853351263⟩), (true, ⟨false, 72848611041012306⟩), (true, ⟨false, 61776994498818385⟩), (true, ⟨false, 56241186227721424⟩), (true, ⟨false, 54857234159947184⟩), (true, ⟨false, 54165258126060064⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 14999703], [0, 0, 0, 14689380], [0, 0, 0, 14379057], [0, 0, 0, 14068734], [0, 0, 0, 13758411]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54195320221274569⟩), (false, ⟨false, 33265226694363848⟩), (false, ⟨false, 33101710338684857⟩), (true, ⟨false, 71782148498031773⟩), (true, ⟨false, 50852054971121052⟩), (true, ⟨false, 50525022259763071⟩), (true, ⟨false, 50484143170843323⟩), (true, ⟨false, 50463703626383449⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11416074], [0, 0, 0, 11180590], [0, 0, 0, 10945106], [0, 0, 0, 10709622], [0, 0, 0, 10474139]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56078907149457219⟩), (false, ⟨false, 44996116830534134⟩), (false, ⟨false, 39454721671072592⟩), (false, ⟨false, 38069372881207206⟩), (false, ⟨false, 37896204282474032⟩), (true, ⟨false, 72828267413035510⟩), (true, ⟨false, 61745477094112425⟩), (true, ⟨false, 56204081934650883⟩), (true, ⟨false, 54818733144785497⟩), (true, ⟨false, 54732148845418910⟩), (true, ⟨false, 54688856695735616⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13766535], [0, 0, 0, 13456212], [0, 0, 0, 13145889], [0, 0, 0, 12835566], [0, 0, 0, 12525243]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 8415186], [0, 0, 0, 8233281], [0, 0, 0, 8051375], [0, 0, 0, 7869469], [0, 0, 0, 7687564]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9961433], [0, 0, 0, 9725949], [0, 0, 0, 9490465], [0, 0, 0, 9254982], [0, 0, 0, 9019498]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)))) (.slim (.split 2 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56284496457775104⟩), (false, ⟨false, 45179733098278914⟩), (false, ⟨false, 39627351418530819⟩), (false, ⟨false, 38239255998593795⟩), (false, ⟨false, 38152500034847731⟩), (false, ⟨false, 38109122052974699⟩), (true, ⟨false, 72622678104717625⟩), (true, ⟨false, 61517914745221435⟩), (true, ⟨false, 55965533065473340⟩), (true, ⟨false, 55271485355504828⟩), (true, ⟨false, 54924461500520572⟩), (true, ⟨false, 54750949573028444⟩), (true, ⟨false, 54664193609282380⟩), (true, ⟨false, 54620815627409348⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11381037], [0, 0, 0, 11146078], [0, 0, 0, 10911119], [0, 0, 0, 10676160], [0, 0, 0, 10441201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54431736398245197⟩), (false, ⟨false, 43932020303574381⟩), (false, ⟨false, 38682162256238973⟩), (false, ⟨false, 36057233232571269⟩), (false, ⟨false, 34744768720737417⟩), (false, ⟨false, 34088536464820491⟩), (false, ⟨false, 33924478400841259⟩), (true, ⟨false, 71545732321061146⟩), (true, ⟨false, 61046016226390330⟩), (true, ⟨false, 55796158179054922⟩), (true, ⟨false, 53171229155387218⟩), (true, ⟨false, 51858764643553366⟩), (true, ⟨false, 51202532387636440⟩), (true, ⟨false, 51038474323657208⟩), (true, ⟨false, 50956445291667592⟩), (true, ⟨false, 50915430775672784⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11414759], [0, 0, 0, 11179799], [0, 0, 0, 10944840], [0, 0, 0, 10709881], [0, 0, 0, 10474922]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56304065413238769⟩), (false, ⟨false, 45188256683634299⟩), (false, ⟨false, 39630352318832064⟩), (false, ⟨false, 38935614273231784⟩), (false, ⟨false, 38761929761831714⟩), (false, ⟨false, 38718508633981696⟩), (false, ⟨false, 38696798070056687⟩), (true, ⟨false, 72603109149253959⟩), (true, ⟨false, 61487300419649489⟩), (true, ⟨false, 55929396054847254⟩), (true, ⟨false, 55234658009246974⟩), (true, ⟨false, 55147815753546939⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10447321], [0, 0, 0, 10212362], [0, 0, 0, 9977403], [0, 0, 0, 9742444], [0, 0, 0, 9507485]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 43300868781196714⟩), (false, ⟨false, 32475651585897535⟩), (false, ⟨false, 27063042988247946⟩), (false, ⟨false, 24356738689423151⟩), (false, ⟨false, 23680162614716952⟩), (false, ⟨false, 23341874577363853⟩), (true, ⟨false, 85606305781296014⟩), (true, ⟨false, 74781088585996835⟩), (true, ⟨false, 72074784287172040⟩), (true, ⟨false, 71398208212465841⟩), (true, ⟨false, 71059920175112742⟩), (true, ⟨false, 70890776156436192⟩)], [(true, ⟨false, 70876818471301261⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8709688], [0, 0, 0, 8528188], [0, 0, 0, 8346688], [0, 0, 0, 8165188], [0, 0, 0, 7983687]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 40828583402869758⟩), (false, ⟨false, 20414291701434879⟩), (false, ⟨false, 19138398470095199⟩), (false, ⟨false, 18978911816177739⟩), (false, ⟨false, 18958975984438056⟩), (true, ⟨false, 85148885316436585⟩), (true, ⟨false, 74941739465719145⟩), (true, ⟨false, 69838166540360425⟩), (true, ⟨false, 68562273309020745⟩), (true, ⟨false, 67924326693350905⟩), (true, ⟨false, 67764840039433445⟩), (true, ⟨false, 67724968375954080⟩), (true, ⟨false, 67705032544214397⟩)], [(true, ⟨false, 67693614218711151⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8733107], [0, 0, 0, 8551607], [0, 0, 0, 8370106], [0, 0, 0, 8188606], [0, 0, 0, 8007106]⟩) (.active ⟨[5517274, 0, 0, 0], [5335774, 0, 0, 0], [5154274, 0, 0, 0], [4972774, 0, 0, 0], [4791273, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 43348681608119304⟩), (false, ⟨false, 32511511206089478⟩), (false, ⟨false, 27092926005074565⟩), (false, ⟨false, 24383633404567108⟩), (false, ⟨false, 24044971829503676⟩), (false, ⟨false, 23960306435737818⟩), (true, ⟨false, 85558492954373425⟩), (true, ⟨false, 74721322552343599⟩), (true, ⟨false, 72012029951836142⟩), (true, ⟨false, 71673368376772710⟩), (true, ⟨false, 71504037589240994⟩), (true, ⟨false, 71419372195475136⟩), (true, ⟨false, 71398205847033671⟩)], [(true, ⟨false, 71391079774157504⟩)], (.normalized 15 (.active ⟨[0, 0, 0, 10341392], [0, 0, 0, 10106433], [0, 0, 0, 9871474], [0, 0, 0, 9636515], [0, 0, 0, 9401556]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_361 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_361 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_362 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52333979619487112⟩), (false, ⟨false, 32614926653318292⟩), (false, ⟨false, 30150045032547189⟩), (false, ⟨false, 28917604222161638⟩), (false, ⟨false, 28840576671512541⟩), (false, ⟨false, 28802062896187992⟩), (true, ⟨false, 70713783256632846⟩), (true, ⟨false, 50994730290464026⟩), (true, ⟨false, 48529848669692923⟩), (true, ⟨false, 47297407859307372⟩), (true, ⟨false, 46989297656710984⟩), (true, ⟨false, 46835242555412790⟩), (true, ⟨false, 46758215004763693⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11449870], [0, 0, 0, 11214386], [0, 0, 0, 10978902], [0, 0, 0, 10743418], [0, 0, 0, 10507935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50474525009152920⟩), (false, ⟨false, 31964430899845527⟩), (false, ⟨false, 27336907372518678⟩), (false, ⟨false, 25023145608855254⟩), (false, ⟨false, 24444705167939398⟩), (true, ⟨false, 69643532023780653⟩), (true, ⟨false, 51133437914473260⟩), (true, ⟨false, 46505914387146411⟩), (true, ⟨false, 44192152623482987⟩), (true, ⟨false, 43613712182567131⟩), (true, ⟨false, 43324491962109203⟩), (true, ⟨false, 43179881851880239⟩), (true, ⟨false, 43107576796765757⟩), (true, ⟨false, 43071424269208516⟩)], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52356095474542369⟩), (false, ⟨false, 32612730550137249⟩), (false, ⟨false, 30144809934586609⟩), (false, ⟨false, 29527829780698949⟩), (false, ⟨false, 29450707261462991⟩), (false, ⟨false, 29412146001845012⟩), (true, ⟨false, 70691667401577589⟩), (true, ⟨false, 50948302477172469⟩), (true, ⟨false, 48480381861621829⟩), (true, ⟨false, 47863401707734169⟩), (true, ⟨false, 47554911630790339⟩), (true, ⟨false, 47400666592318424⟩), (true, ⟨false, 47362105332700445⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13854870], [0, 0, 0, 13544547], [0, 0, 0, 13234224], [0, 0, 0, 12923901], [0, 0, 0, 12613578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) .leafJointInward) (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52580807677561484⟩), (false, ⟨false, 32789394524293563⟩), (false, ⟨false, 30315467880135072⟩), (false, ⟨false, 29696986219095449⟩), (false, ⟨false, 29677658667187960⟩), (true, ⟨false, 70466955198558473⟩), (true, ⟨false, 50675542045290552⟩), (true, ⟨false, 48201615401132061⟩), (true, ⟨false, 47583133740092438⟩), (true, ⟨false, 47273892909572627⟩), (true, ⟨false, 47196582701942674⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11448557], [0, 0, 0, 11213598], [0, 0, 0, 10978639], [0, 0, 0, 10743680], [0, 0, 0, 10508721]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50731694354781054⟩), (false, ⟨false, 32146241764912266⟩), (false, ⟨false, 27499878617445069⟩), (false, ⟨false, 26338287830578269⟩), (false, ⟨false, 25757492437144869⟩), (false, ⟨false, 25467094740428169⟩), (false, ⟨false, 25394495316248994⟩), (false, ⟨false, 25358195604159406⟩), (true, ⟨false, 69386362678152519⟩), (true, ⟨false, 50800910088283731⟩), (true, ⟨false, 46154546940816534⟩), (true, ⟨false, 43831365367082935⟩), (true, ⟨false, 43540967670366235⟩), (true, ⟨false, 43522817814321441⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11482052], [0, 0, 0, 11247093], [0, 0, 0, 11012134], [0, 0, 0, 10777174], [0, 0, 0, 10542215]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 52602083544273628⟩), (false, ⟨false, 32786636594983694⟩), (false, ⟨false, 30309705726322452⟩), (false, ⟨false, 30290354703911036⟩), (true, ⟨false, 70445679331846330⟩), (true, ⟨false, 50630232382556396⟩), (true, ⟨false, 48153301513895154⟩), (true, ⟨false, 47843685155312498⟩), (true, ⟨false, 47804983110489666⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10514290], [0, 0, 0, 10279331], [0, 0, 0, 10044371], [0, 0, 0, 9809412], [0, 0, 0, 9574453]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) .leafJointInward))

private theorem ok_bn_p40_362 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_362 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_363 : SlimCountTreeJ := .split 1 t_bn_p40_361 t_bn_p40_362

private theorem ok_bn_p40_363 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_363 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_361 ok_bn_p40_362

private def t_bn_p40_364 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11987172], [0, 0, 0, 11366526], [0, 0, 0, 10745880], [0, 0, 0, 10125234], [0, 0, 0, 9504588]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11885987], [0, 0, 0, 11265341], [0, 0, 0, 10644695], [0, 0, 0, 10024049], [0, 0, 0, 9403403]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 11996933], [0, 0, 0, 11377670], [0, 0, 0, 10758407], [0, 0, 0, 10139144], [0, 0, 0, 9519881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9026469], [0, 0, 0, 8556551], [0, 0, 0, 8086633], [0, 0, 0, 7616715], [0, 0, 0, 7146797]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9161052], [0, 0, 0, 8690085], [0, 0, 0, 8219117], [0, 0, 0, 7748149], [0, 0, 0, 7277182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9168354], [0, 0, 0, 8698436], [0, 0, 0, 8228517], [0, 0, 0, 7758599], [0, 0, 0, 7288681]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) .leafJointInward)))

private theorem ok_bn_p40_364 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_364 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_365 : SlimCountTreeJ := .split 3 t_bn_p40_363 t_bn_p40_364

private theorem ok_bn_p40_365 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_365 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_363 ok_bn_p40_364

private def t_bn_p40_366 : SlimCountTreeJ := .split 2 t_bn_p40_360 t_bn_p40_365

private theorem ok_bn_p40_366 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_366 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_360 ok_bn_p40_365

private def t_bn_p40_367 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69441500019154862⟩), (false, ⟨false, 58048927789206352⟩), (false, ⟨false, 55200784731719224⟩), (false, ⟨false, 54488748967347442⟩), (false, ⟨false, 54310740026254496⟩), (false, ⟨false, 54221735555708023⟩), (false, ⟨false, 54199484438071405⟩), (true, ⟨false, 59465674543337867⟩), (true, ⟨false, 48073102313389357⟩), (true, ⟨false, 42376816198415102⟩), (true, ⟨false, 40952744669671538⟩), (true, ⟨false, 40596726787485647⟩), (true, ⟨false, 40418717846392701⟩), (true, ⟨false, 40329713375846228⟩), (true, ⟨false, 40285211140572992⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 69431523027820318⟩), (false, ⟨false, 58089696177684732⟩), (false, ⟨false, 55254239465150835⟩), (false, ⟨false, 54545375287017361⟩), (false, ⟨false, 54368159242483992⟩), (false, ⟨false, 54279551220217308⟩), (false, ⟨false, 54257399214650637⟩), (true, ⟨false, 59092080983321843⟩), (true, ⟨false, 47750254133186257⟩), (true, ⟨false, 42079340708118464⟩), (true, ⟨false, 40661612351851516⟩), (true, ⟨false, 40307180262784779⟩), (true, ⟨false, 40129964218251410⟩), (true, ⟨false, 40085660207118068⟩)], [], (.coupledZero 14)⟩, [], [4], 4, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66990367949314497⟩), (false, ⟨false, 46570041894030445⟩), (false, ⟨false, 46250974299416631⟩), (false, ⟨false, 46171207400763177⟩), (false, ⟨false, 46131323951436450⟩), (true, ⟨false, 56057394926805461⟩), (true, ⟨false, 35637068871521409⟩), (true, ⟨false, 33084528114610902⟩), (true, ⟨false, 32446392925383275⟩), (true, ⟨false, 32286859128076368⟩), (true, ⟨false, 32246975678749641⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15224340], [0, 0, 0, 14606663], [0, 0, 0, 13988986], [0, 0, 0, 13371309], [0, 0, 0, 12753632]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65625048902399488⟩), (false, ⟨false, 45992934930354115⟩), (false, ⟨false, 44765927807101279⟩), (false, ⟨false, 44152424245474861⟩), (false, ⟨false, 43999048355068256⟩), (false, ⟨false, 43922360409864954⟩), (false, ⟨false, 43884016437263303⟩), (true, ⟨false, 54294611313137466⟩), (true, ⟨false, 34662497341092093⟩), (true, ⟨false, 32208483094586421⟩), (true, ⟨false, 30981475971333585⟩), (true, ⟨false, 30367972409707167⟩), (true, ⟨false, 30061220628893958⟩), (true, ⟨false, 30022876656292306⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 15234197], [0, 0, 0, 14926252], [0, 0, 0, 14618307], [0, 0, 0, 14310361], [0, 0, 0, 14002416]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 66988339927874745⟩), (false, ⟨false, 46674580443091743⟩), (false, ⟨false, 46357177951142008⟩), (false, ⟨false, 46198476705167141⟩), (true, ⟨false, 55657902338612723⟩), (true, ⟨false, 35344142853829721⟩), (true, ⟨false, 32804922918231845⟩), (true, ⟨false, 32170117934332376⟩), (true, ⟨false, 32011416688357508⟩), (true, ⟨false, 31991579032610649⟩)], [], (.coupledZero 14)⟩, [], [4], 3, true⟩))))))

private theorem ok_bn_p40_367 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_367 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_368 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 5, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 5, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67189100232690990⟩), (false, ⟨false, 46774960595499866⟩), (false, ⟨false, 46615475129584310⟩), (false, ⟨false, 46535732396626532⟩), (true, ⟨false, 55858662643428968⟩), (true, ⟨false, 35444523006237844⟩), (true, ⟨false, 32892755551588953⟩), (true, ⟨false, 32573784619757841⟩), (true, ⟨false, 32414299153842285⟩), (true, ⟨false, 32334556420884507⟩), (true, ⟨false, 32294685054405618⟩)], [], (.coupledZero 13)⟩, [], [4], 3, true⟩)))))

private theorem ok_bn_p40_368 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_368 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_369 : SlimCountTreeJ := .split 3 t_bn_p40_367 t_bn_p40_368

private theorem ok_bn_p40_369 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_369 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_367 ok_bn_p40_368

private def t_bn_p40_370 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 56377363418125076⟩), (false, ⟨false, 45275758946433696⟩), (false, ⟨false, 39724956710588006⟩), (false, ⟨false, 38337256151626583⟩), (false, ⟨false, 38163793581756405⟩), (false, ⟨false, 38120427939288860⟩), (false, ⟨false, 38098745118055088⟩), (true, ⟨false, 72433862230871899⟩), (true, ⟨false, 61332257759180519⟩), (true, ⟨false, 55781455523334829⟩), (true, ⟨false, 54393754964373406⟩), (true, ⟨false, 54372072143139633⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11384447], [0, 0, 0, 11149728], [0, 0, 0, 10915010], [0, 0, 0, 10680291], [0, 0, 0, 10445573]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 55789746574115629⟩), (false, ⟨false, 44847067758910529⟩), (false, ⟨false, 39375728351307979⟩), (false, ⟨false, 38007893499407341⟩), (false, ⟨false, 37665934786432181⟩), (false, ⟨false, 37494955429944601⟩), (false, ⟨false, 37452210590822706⟩), (true, ⟨false, 71623989882036349⟩), (true, ⟨false, 60681311066831249⟩), (true, ⟨false, 55209971659228699⟩), (true, ⟨false, 53842136807328061⟩), (true, ⟨false, 53500178094352901⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11387431], [0, 0, 0, 11153043], [0, 0, 0, 10918656], [0, 0, 0, 10684269], [0, 0, 0, 10449881]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 6, true⟩)) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 54526653976710478⟩), (false, ⟨false, 44030818117491295⟩), (false, ⟨false, 38782900187881703⟩), (false, ⟨false, 36158941223076907⟩), (false, ⟨false, 34846961740674509⟩), (false, ⟨false, 34190971999473310⟩), (false, ⟨false, 34026974564173010⟩), (false, ⟨false, 33944975846522860⟩), (false, ⟨false, 33924476167110322⟩), (true, ⟨false, 71345882048761144⟩), (true, ⟨false, 60850046189541961⟩), (true, ⟨false, 55602128259932369⟩), (true, ⟨false, 52978169295127573⟩), (true, ⟨false, 51666189812725175⟩), (true, ⟨false, 51010200071523976⟩), (true, ⟨false, 50682205200923377⟩), (true, ⟨false, 50661705521510839⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11418162], [0, 0, 0, 11183443], [0, 0, 0, 10948725], [0, 0, 0, 10714006], [0, 0, 0, 10479288]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10035838], [0, 0, 0, 9801481], [0, 0, 0, 9567123], [0, 0, 0, 9332766], [0, 0, 0, 9098408]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54664772368514367⟩), (false, ⟨false, 44131675733176882⟩), (false, ⟨false, 38865127415508140⟩), (false, ⟨false, 36231853256673769⟩), (false, ⟨false, 34915216177256583⟩), (false, ⟨false, 34750636542329434⟩), (false, ⟨false, 34709491633597647⟩), (true, ⟨false, 71312696350791976⟩), (true, ⟨false, 60779599715454491⟩), (true, ⟨false, 55513051397785749⟩), (true, ⟨false, 52879777238951378⟩), (true, ⟨false, 51563140159534192⟩), (true, ⟨false, 51398560524607043⟩), (true, ⟨false, 51357415615875256⟩), (true, ⟨false, 51336843161509362⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13800288], [0, 0, 0, 13491450], [0, 0, 0, 13182611], [0, 0, 0, 12873773], [0, 0, 0, 12564934]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p40_370 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_370 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_371 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14414853], [0, 0, 0, 14105538], [0, 0, 0, 13796224], [0, 0, 0, 13486909], [0, 0, 0, 13177595]⟩) (.active ⟨[11192915, 0, 0, 0], [10883601, 0, 0, 0], [10574287, 0, 0, 0], [10264972, 0, 0, 0], [9955658, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 39881599023405404⟩), (false, ⟨false, 19940799511702702⟩), (false, ⟨false, 9970399755851351⟩), (false, ⟨false, 7477799816888513⟩), (false, ⟨false, 7166224824518158⟩), (false, ⟨false, 7010437328332980⟩), (true, ⟨false, 88929626625591571⟩), (true, ⟨false, 68988827113888869⟩), (true, ⟨false, 59018427358037518⟩), (true, ⟨false, 58395277373296808⟩), (true, ⟨false, 58083702380926453⟩), (true, ⟨false, 58005808632833864⟩), (true, ⟨false, 57986335195810717⟩)], [(true, ⟨false, 57951419931773121⟩), (true, ⟨false, 57933962299754323⟩), (true, ⟨false, 57925233483744924⟩), (true, ⟨false, 57920869075740224⟩), (true, ⟨false, 57918686871737874⟩), (true, ⟨false, 57910024118544952⟩), (true, ⟨false, 57905692741948491⟩), (true, ⟨false, 57903527053650260⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14424326], [0, 0, 0, 14115448], [0, 0, 0, 13806570], [0, 0, 0, 13497691], [0, 0, 0, 13188813]⟩) (.active ⟨[11206833, 0, 0, 0], [10897955, 0, 0, 0], [10589077, 0, 0, 0], [10280198, 0, 0, 0], [9971320, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 44050191688780937⟩), (false, ⟨false, 25160923479348904⟩), (false, ⟨false, 15716289374632888⟩), (false, ⟨false, 10993972322274880⟩), (false, ⟨false, 8632813796095876⟩), (false, ⟨false, 8042524164551125⟩), (false, ⟨false, 7747379348778749⟩), (true, ⟨false, 81822344336690685⟩), (true, ⟨false, 62933076127258652⟩), (true, ⟨false, 53488442022542636⟩), (true, ⟨false, 48766124970184628⟩), (true, ⟨false, 46404966444005624⟩), (true, ⟨false, 45814676812460873⟩), (true, ⟨false, 45519531996688497⟩), (true, ⟨false, 45445745792745403⟩), (true, ⟨false, 45408852690773856⟩)], [(false, ⟨false, 7562913838921014⟩), (false, ⟨false, 7470681083992146⟩), (false, ⟨false, 7447622895259929⟩), (false, ⟨false, 7436093800893820⟩), (false, ⟨false, 7430329253710766⟩), (false, ⟨false, 7428888116915002⟩), (false, ⟨false, 7428527832716061⟩), (true, ⟨false, 45323537392464653⟩), (true, ⟨false, 45280879743310052⟩), (true, ⟨false, 45259550918732751⟩), (true, ⟨false, 45248886506444101⟩), (true, ⟨false, 45243554300299776⟩), (true, ⟨false, 45240888197227613⟩), (true, ⟨false, 45239555145691532⟩), (true, ⟨false, 45238888619923491⟩), (true, ⟨false, 45238555357039471⟩), (false, ⟨false, 7392375565128586⟩), (false, ⟨false, 7383337498231717⟩), (false, ⟨false, 7378818464783282⟩), (false, ⟨false, 7376558948059065⟩), (false, ⟨false, 7375429189696956⟩), (false, ⟨false, 7374864310515902⟩), (false, ⟨false, 7374581870925375⟩), (true, ⟨false, 45201219499564069⟩), (true, ⟨false, 45182551570826368⟩), (true, ⟨false, 45173217606457517⟩), (true, ⟨false, 45168550624273092⟩), (true, ⟨false, 45166217133180879⟩), (true, ⟨false, 45165633760407826⟩), (true, ⟨false, 45165342074021299⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 43500764688211799⟩), (false, ⟨false, 24898796712973996⟩), (false, ⟨false, 15597812725355095⟩), (false, ⟨false, 10947320731545644⟩), (false, ⟨false, 8622074734640919⟩), (false, ⟨false, 7459451736188556⟩), (false, ⟨false, 7168795986575465⟩), (true, ⟨false, 80974400664638664⟩), (true, ⟨false, 62372432689400861⟩), (true, ⟨false, 53071448701781960⟩), (true, ⟨false, 48420956707972509⟩), (true, ⟨false, 46095710711067784⟩), (true, ⟨false, 44933087712615421⟩), (true, ⟨false, 44642431963002330⟩), (true, ⟨false, 44569768025599057⟩), (true, ⟨false, 44551602041248239⟩)], [(false, ⟨false, 6950804174365647⟩), (false, ⟨false, 6841808268260738⟩), (false, ⟨false, 6787310315208283⟩), (false, ⟨false, 6760061338682056⟩), (false, ⟨false, 6746436850418942⟩), (false, ⟨false, 6739624606287385⟩), (false, ⟨false, 6736218484221607⟩), (false, ⟨false, 6734515423188718⟩), (false, ⟨false, 6733663892672273⟩), (false, ⟨false, 6733238127414051⟩), (false, ⟨false, 6733025244784940⟩), (true, ⟨false, 44161033377705649⟩), (true, ⟨false, 44063391211820001⟩), (true, ⟨false, 44014570128877177⟩), (true, ⟨false, 44002364858141471⟩), (true, ⟨false, 43996262222773618⟩), (true, ⟨false, 43994736563931654⟩), (true, ⟨false, 43993973734510672⟩), (true, ⟨false, 43993592319800181⟩), (true, ⟨false, 43993401612444936⟩), (false, ⟨false, 6514926991260567⟩), (false, ⟨false, 6460402427879473⟩), (false, ⟨false, 6433140146188926⟩), (false, ⟨false, 6419509005343653⟩), (false, ⟨false, 6412693434921016⟩), (false, ⟨false, 6409285649709698⟩), (false, ⟨false, 6407581757104039⟩), (false, ⟨false, 6406729810801209⟩), (false, ⟨false, 6406303837649794⟩), (false, ⟨false, 6406090851074087⟩), (false, ⟨false, 6405984357786233⟩), (true, ⟨false, 43881933163303997⟩), (true, ⟨false, 43854066051018762⟩), (true, ⟨false, 43840132494876145⟩), (true, ⟨false, 43836649105840490⟩), (true, ⟨false, 43834907411322663⟩), (true, ⟨false, 43834471987693206⟩), (true, ⟨false, 43834254275878477⟩), (true, ⟨false, 43834145419971113⟩), (true, ⟨false, 43834090992017431⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[(false, ⟨false, 43610508845930622⟩), (false, ⟨false, 32707881634447966⟩), (false, ⟨false, 27256568028706638⟩), (false, ⟨false, 25893739627271306⟩), (false, ⟨false, 25212325426553640⟩), (false, ⟨false, 25041971876374223⟩), (false, ⟨false, 24999383488829369⟩), (true, ⟨false, 85296665716562107⟩), (true, ⟨false, 74394038505079451⟩), (true, ⟨false, 73031210103644119⟩), (true, ⟨false, 72349795902926453⟩), (true, ⟨false, 72179442352747036⟩), (true, ⟨false, 72158148158974609⟩)], [(true, ⟨false, 72143269256978347⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 7984929], [0, 0, 0, 7803893], [0, 0, 0, 7622858], [0, 0, 0, 7441823], [0, 0, 0, 7260787]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))

private theorem ok_bn_p40_371 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_371 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_372 : SlimCountTreeJ := .split 2 t_bn_p40_370 t_bn_p40_371

private theorem ok_bn_p40_372 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_372 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_370 ok_bn_p40_371

private def t_bn_p40_373 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14537668], [0, 0, 0, 14229251], [0, 0, 0, 13920834], [0, 0, 0, 13612417], [0, 0, 0, 13304000]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14486018], [0, 0, 0, 14177601], [0, 0, 0, 13869184], [0, 0, 0, 13560767], [0, 0, 0, 13252350]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 14548519], [0, 0, 0, 14240588], [0, 0, 0, 13932657], [0, 0, 0, 13624725], [0, 0, 0, 13316794]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 11000628], [0, 0, 0, 10766959], [0, 0, 0, 10533290], [0, 0, 0, 10299621], [0, 0, 0, 10065953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56535012292519781⟩), (false, ⟨false, 45415575124683069⟩), (false, ⟨false, 39855856540764713⟩), (false, ⟨false, 39508374129269815⟩), (false, ⟨false, 39334632923522366⟩), (false, ⟨false, 39291197622085504⟩), (true, ⟨false, 71988591718622380⟩), (true, ⟨false, 60869154550785668⟩), (true, ⟨false, 55309435966867312⟩), (true, ⟨false, 55135694761119863⟩), (true, ⟨false, 55092259459683000⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13750675], [0, 0, 0, 13442730], [0, 0, 0, 13134784], [0, 0, 0, 12826839], [0, 0, 0, 12518893]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54698301024544648⟩), (false, ⟨false, 44182154069488720⟩), (false, ⟨false, 38924080591960756⟩), (false, ⟨false, 36295043853196774⟩), (false, ⟨false, 35637784668505778⟩), (false, ⟨false, 35309155076160280⟩), (false, ⟨false, 35226997678073905⟩), (false, ⟨false, 35185918979030718⟩), (false, ⟨false, 35165379629509124⟩), (true, ⟨false, 70886612344060665⟩), (true, ⟨false, 60370465389004737⟩), (true, ⟨false, 55112391911476773⟩), (true, ⟨false, 52483355172712791⟩), (true, ⟨false, 51826095988021795⟩), (true, ⟨false, 51497466395676297⟩), (true, ⟨false, 51415308997589922⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10467824], [0, 0, 0, 10234144], [0, 0, 0, 10000465], [0, 0, 0, 9766785], [0, 0, 0, 9533105]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p40_373 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_373 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_374 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10953297], [0, 0, 0, 10719259], [0, 0, 0, 10485222], [0, 0, 0, 10251184], [0, 0, 0, 10017147]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 10961336], [0, 0, 0, 10727667], [0, 0, 0, 10493999], [0, 0, 0, 10260330], [0, 0, 0, 10026661]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 3, true⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 36053671332197840⟩), (false, ⟨false, 18026835666098920⟩), (false, ⟨false, 9013417833049460⟩), (false, ⟨false, 4506708916524730⟩), (false, ⟨false, 2253354458262365⟩), (false, ⟨false, 1126677229131182⟩), (false, ⟨false, 1109072897426007⟩), (true, ⟨false, 86803932181229255⟩), (true, ⟨false, 68777096515130335⟩), (true, ⟨false, 59763678682080875⟩), (true, ⟨false, 55256969765556145⟩), (true, ⟨false, 53003615307293780⟩), (true, ⟨false, 52440276692728188⟩), (true, ⟨false, 52299442039086790⟩), (true, ⟨false, 52229024712266091⟩), (true, ⟨false, 52211420380560916⟩)], [(false, ⟨false, 970438785247756⟩), (false, ⟨false, 901121729158630⟩), (false, ⟨false, 866463201114067⟩), (false, ⟨false, 862130885108496⟩), (false, ⟨false, 861589345607799⟩), (true, ⟨false, 51846130497678540⟩), (true, ⟨false, 51663485556237352⟩), (true, ⟨false, 51572163085516758⟩), (true, ⟨false, 51526501850156461⟩), (true, ⟨false, 51503671232476313⟩), (true, ⟨false, 51492255923636239⟩), (true, ⟨false, 51486548269216202⟩), (true, ⟨false, 51483694442006183⟩), (true, ⟨false, 51482267528401174⟩), (true, ⟨false, 51481554071598669⟩), (true, ⟨false, 51481197343197417⟩), (false, ⟨false, 753890677406824⟩), (false, ⟨false, 700041343306336⟩), (false, ⟨false, 686579009781214⟩), (false, ⟨false, 679847843018653⟩), (false, ⟨false, 676482259637372⟩), (false, ⟨false, 674799467946732⟩), (false, ⟨false, 673958072101412⟩), (true, ⟨false, 51458355577754729⟩), (true, ⟨false, 51452645136394057⟩), (true, ⟨false, 51449789915713721⟩), (true, ⟨false, 51448362305373553⟩), (true, ⟨false, 51448005402788511⟩), (true, ⟨false, 51447826951495990⟩)], .emptyRhoBranch⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 35290953128097370⟩), (false, ⟨false, 17645476564048685⟩), (false, ⟨false, 8822738282024342⟩), (false, ⟨false, 4411369141012171⟩), (false, ⟨false, 2205684570506085⟩), (false, ⟨false, 1102842285253042⟩), (false, ⟨false, 551421142626521⟩), (false, ⟨false, 482493499798205⟩), (false, ⟨false, 448029678384047⟩), (true, ⟨false, 85729496044812044⟩), (true, ⟨false, 68084019480763359⟩), (true, ⟨false, 59261281198739016⟩), (true, ⟨false, 54849912057726845⟩), (true, ⟨false, 52644227487220759⟩), (true, ⟨false, 51541385201967716⟩), (true, ⟨false, 51265674630654455⟩), (true, ⟨false, 51127819344997825⟩), (true, ⟨false, 51058891702169510⟩), (true, ⟨false, 51024427880755352⟩)], [(false, ⟨false, 224014839192023⟩), (false, ⟨false, 112007419596011⟩), (false, ⟨false, 56003709798005⟩), (false, ⟨false, 28001854899002⟩), (false, ⟨false, 14000927449501⟩), (false, ⟨false, 7000463724750⟩), (false, ⟨false, 3500231862375⟩), (false, ⟨false, 1750115931187⟩), (false, ⟨false, 875057965593⟩), (false, ⟨false, 437528982796⟩), (false, ⟨false, 218764491398⟩), (false, ⟨false, 109382245699⟩), (true, ⟨false, 50731485398735013⟩), (true, ⟨false, 50585014157724843⟩), (true, ⟨false, 50511778537219758⟩), (true, ⟨false, 50475160726967216⟩), (true, ⟨false, 50456851821840945⟩), (true, ⟨false, 50447697369277809⟩), (true, ⟨false, 50443120142996241⟩), (true, ⟨false, 50440831529855457⟩), (true, ⟨false, 50439687223285065⟩), (true, ⟨false, 50439115069999869⟩), (true, ⟨false, 50438828993357271⟩), (true, ⟨false, 50438685955035972⟩), (false, ⟨false, 54691122849⟩), (false, ⟨false, 27345561424⟩), (false, ⟨false, 13672780712⟩), (false, ⟨false, 6836390356⟩), (false, ⟨false, 3418195178⟩), (false, ⟨false, 1709097589⟩), (false, ⟨false, 854548794⟩), (false, ⟨false, 427274397⟩), (false, ⟨false, 213637198⟩), (false, ⟨false, 106818599⟩), (false, ⟨false, 53409299⟩), (false, ⟨false, 26704649⟩), (true, ⟨false, 50438614435875323⟩), (true, ⟨false, 50438578676294998⟩), (true, ⟨false, 50438560796504836⟩), (true, ⟨false, 50438551856609755⟩), (true, ⟨false, 50438547386662214⟩), (true, ⟨false, 50438545151688444⟩), (true, ⟨false, 50438544034201559⟩), (true, ⟨false, 50438543475458116⟩), (true, ⟨false, 50438543196086395⟩), (true, ⟨false, 50438543056400534⟩), (true, ⟨false, 50438542986557604⟩), (true, ⟨false, 50438542951636139⟩)], .emptySharpBox⟩, [], [], 0, false⟩)))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7692487], [0, 0, 0, 7511975], [0, 0, 0, 7331463], [0, 0, 0, 7150951], [0, 0, 0, 6970439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7714539], [0, 0, 0, 7534027], [0, 0, 0, 7353515], [0, 0, 0, 7173004], [0, 0, 0, 6992492]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩))))

private theorem ok_bn_p40_374 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_374 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_375 : SlimCountTreeJ := .split 2 t_bn_p40_373 t_bn_p40_374

private theorem ok_bn_p40_375 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_375 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_373 ok_bn_p40_374

private def t_bn_p40_376 : SlimCountTreeJ := .split 0 t_bn_p40_372 t_bn_p40_375

private theorem ok_bn_p40_376 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_376 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_311_eq pc_bn_p40_312_eq ok_bn_p40_372 ok_bn_p40_375

private def t_bn_p40_377 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 52677741398366193⟩), (false, ⟨false, 32895533653123224⟩), (false, ⟨false, 30422757684967852⟩), (false, ⟨false, 29804563692929009⟩), (false, ⟨false, 29727289443924153⟩), (false, ⟨false, 29688652319421725⟩), (false, ⟨false, 29669333757170511⟩), (true, ⟨false, 70256123825171333⟩), (true, ⟨false, 50473916079928364⟩), (true, ⟨false, 48001140111772992⟩), (true, ⟨false, 47382946119734149⟩), (true, ⟨false, 47073849123714727⟩), (true, ⟨false, 46919300625705016⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11452075], [0, 0, 0, 11217357], [0, 0, 0, 10982638], [0, 0, 0, 10747920], [0, 0, 0, 10513201]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 50923778470860001⟩), (false, ⟨false, 32296474056920534⟩), (false, ⟨false, 27639647953435667⟩), (false, ⟨false, 26475441427564450⟩), (false, ⟨false, 26184389796096645⟩), (false, ⟨false, 26111626888229694⟩), (true, ⟨false, 69071434716375231⟩), (true, ⟨false, 50444130302435764⟩), (true, ⟨false, 45787304198950897⟩), (true, ⟨false, 44623097673079680⟩), (true, ⟨false, 44040994410144071⟩), (true, ⟨false, 43895468594410169⟩), (true, ⟨false, 43859087140476693⟩), (true, ⟨false, 43840896413509955⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11477341], [0, 0, 0, 11242984], [0, 0, 0, 11008626], [0, 0, 0, 10774269], [0, 0, 0, 10539911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52824113221789132⟩), (false, ⟨false, 32963027056654813⟩), (false, ⟨false, 31721709171333918⟩), (false, ⟨false, 31101050228673470⟩), (false, ⟨false, 30790720757343246⟩), (false, ⟨false, 30635556021678134⟩), (false, ⟨false, 30557973653845578⟩), (false, ⟨false, 30519182469929300⟩), (false, ⟨false, 30499786877971161⟩), (true, ⟨false, 70223649654330826⟩), (true, ⟨false, 50362563489196507⟩), (true, ⟨false, 47879927718554717⟩), (true, ⟨false, 47724762982889605⟩), (true, ⟨false, 47647180615057049⟩), (true, ⟨false, 47608389431140771⟩), (true, ⟨false, 47588993839182632⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13844952], [0, 0, 0, 13536113], [0, 0, 0, 13227275], [0, 0, 0, 12918436], [0, 0, 0, 12609598]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 50985200393709171⟩), (false, ⟨false, 32327185018345119⟩), (false, ⟨false, 27662681174504106⟩), (false, ⟨false, 26496555213543852⟩), (false, ⟨false, 26205023723303788⟩), (true, ⟨false, 69132856639224401⟩), (true, ⟨false, 50474841263860349⟩), (true, ⟨false, 45810337420019336⟩), (true, ⟨false, 44644211459059082⟩), (true, ⟨false, 44061148478578955⟩), (true, ⟨false, 43988265606018939⟩), (true, ⟨false, 43951824169738931⟩)], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)))) .leafJointInward)

private theorem ok_bn_p40_377 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_311 spec_bn_p40 6
      { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_377 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_378 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.split 0 (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[(false, ⟨false, 49667046883692758⟩), (false, ⟨false, 31723283465040708⟩), (false, ⟨false, 27237342610377695⟩), (false, ⟨false, 24994372183046189⟩), (false, ⟨false, 24714000879629750⟩), (false, ⟨false, 24643908053775640⟩), (false, ⟨false, 24608861640848585⟩), (true, ⟨false, 67314692063492702⟩), (true, ⟨false, 49370928644840652⟩), (true, ⟨false, 44884987790177639⟩), (true, ⟨false, 42642017362846133⟩), (true, ⟨false, 42081274756013256⟩), (true, ⟨false, 41941089104305037⟩), (true, ⟨false, 41870996278450927⟩), (true, ⟨false, 41853473071987399⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11483504], [0, 0, 0, 11249824], [0, 0, 0, 11016145], [0, 0, 0, 10782465], [0, 0, 0, 10548785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 52863292672046323⟩), (false, ⟨false, 33035542581181435⟩), (false, ⟨false, 31796308200502379⟩), (false, ⟨false, 31176691010162851⟩), (false, ⟨false, 31021786712577969⟩), (false, ⟨false, 30983060638181748⟩), (false, ⟨false, 30963697600983638⟩), (true, ⟨false, 69782949594441145⟩), (true, ⟨false, 49955199503576257⟩), (true, ⟨false, 48715965122897201⟩), (true, ⟨false, 48096347932557673⟩), (true, ⟨false, 47786539337387909⟩), (true, ⟨false, 47631635039803027⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10501842], [0, 0, 0, 10268162], [0, 0, 0, 10034483], [0, 0, 0, 9800803], [0, 0, 0, 9567123]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51029972730918317⟩), (false, ⟨false, 32404746388653488⟩), (false, ⟨false, 27748439803087280⟩), (false, ⟨false, 27166401479891504⟩), (false, ⟨false, 26875382318293616⟩), (false, ⟨false, 26729872737494672⟩), (false, ⟨false, 26693495342294936⟩), (true, ⟨false, 68677617910718261⟩), (true, ⟨false, 50052391568453432⟩), (true, ⟨false, 45396084982887224⟩), (true, ⟨false, 44232008336495672⟩), (true, ⟨false, 44086498755696728⟩), (true, ⟨false, 44013743965297256⟩), (true, ⟨false, 43995555267697388⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 13882989], [0, 0, 0, 13575044], [0, 0, 0, 13267098], [0, 0, 0, 12959153], [0, 0, 0, 12651207]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p40_378 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_378 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_379 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 38727534073710206⟩), (false, ⟨false, 19363767036855103⟩), (false, ⟨false, 16943296157248215⟩), (false, ⟨false, 16640737297297354⟩), (false, ⟨false, 16489457867321923⟩), (false, ⟨false, 16470547938574994⟩), (true, ⟨false, 83918708192777262⟩), (true, ⟨false, 74236824674349710⟩), (true, ⟨false, 69395882915135934⟩), (true, ⟨false, 66975412035529046⟩), (true, ⟨false, 65765176595725602⟩), (true, ⟨false, 65689536880737886⟩), (true, ⟨false, 65670626951990957⟩)], [(true, ⟨false, 65660627219162380⟩), (true, ⟨false, 65655627352748092⟩)], (.normalized 16 (.active ⟨[0, 0, 0, 8022119], [0, 0, 0, 7841607], [0, 0, 0, 7661095], [0, 0, 0, 7480583], [0, 0, 0, 7300071]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward))

private theorem ok_bn_p40_379 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_379 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_380 : SlimCountTreeJ := .split 2 t_bn_p40_378 t_bn_p40_379

private theorem ok_bn_p40_380 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_312 spec_bn_p40 6
      { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_380 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨2, 4⟩, alU := ⟨3, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨3, 4⟩, alU := ⟨4, 4⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_378 ok_bn_p40_379

private def t_bn_p40_381 : SlimCountTreeJ := .split 0 t_bn_p40_377 t_bn_p40_380

private theorem ok_bn_p40_381 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_381 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨162, 400⟩, pU := ⟨163, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨163, 400⟩, pU := ⟨164, 400⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_311_eq pc_bn_p40_312_eq ok_bn_p40_377 ok_bn_p40_380

private def t_bn_p40_382 : SlimCountTreeJ := .split 1 t_bn_p40_376 t_bn_p40_381

private theorem ok_bn_p40_382 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_382 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨4980690, 32000000⟩, lamU := ⟨5478759, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨5478759, 32000000⟩, lamU := ⟨5976828, 32000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_376 ok_bn_p40_381

private def t_bn_p40_383 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9107770], [0, 0, 0, 8639056], [0, 0, 0, 8170341], [0, 0, 0, 7701626], [0, 0, 0, 7232911]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9030133], [0, 0, 0, 8561418], [0, 0, 0, 8092703], [0, 0, 0, 7623989], [0, 0, 0, 7155274]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 56744867605286356⟩), (false, ⟨false, 45566677657374514⟩), (false, ⟨false, 42772130170396553⟩), (false, ⟨false, 41374856426907573⟩), (false, ⟨false, 40676219555163083⟩), (false, ⟨false, 40326901119290838⟩), (false, ⟨false, 40152241901354715⟩), (true, ⟨false, 72162306957206373⟩), (true, ⟨false, 60984117009294531⟩), (true, ⟨false, 58189569522316570⟩), (true, ⟨false, 56792295778827590⟩), (true, ⟨false, 56093658907083100⟩), (true, ⟨false, 55918999689146977⟩), (true, ⟨false, 55897167286904961⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12524516], [0, 0, 0, 11908626], [0, 0, 0, 11292735], [0, 0, 0, 10676844], [0, 0, 0, 10060953]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 9030500], [0, 0, 0, 8563140], [0, 0, 0, 8095781], [0, 0, 0, 7628422], [0, 0, 0, 7161063]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 52844567581509218⟩), (false, ⟨false, 32959712750441207⟩), (false, ⟨false, 31716909323499456⟩), (false, ⟨false, 31095507610028580⟩), (true, ⟨false, 70203195294610739⟩), (true, ⟨false, 50318340463542728⟩), (true, ⟨false, 49075537036600977⟩), (true, ⟨false, 48454135323130101⟩), (true, ⟨false, 48298784894762382⟩), (true, ⟨false, 48221109680578522⟩), (true, ⟨false, 48201690877032557⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12616869], [0, 0, 0, 11999192], [0, 0, 0, 11381514], [0, 0, 0, 10763837], [0, 0, 0, 10146160]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[(false, ⟨false, 53083703308590442⟩), (false, ⟨false, 33132056893872406⟩), (false, ⟨false, 31885078992952528⟩), (false, ⟨false, 31865594963250654⟩), (true, ⟨false, 69964059567529515⟩), (true, ⟨false, 50012413152811479⟩), (true, ⟨false, 48765435251891601⟩), (true, ⟨false, 48609563014276616⟩), (true, ⟨false, 48570594954872869⟩), (true, ⟨false, 48551110925170996⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 9570627], [0, 0, 0, 9103267], [0, 0, 0, 8635908], [0, 0, 0, 8168549], [0, 0, 0, 7701189]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 7019837], [0, 0, 0, 6658813], [0, 0, 0, 6297789], [0, 0, 0, 5936765], [0, 0, 0, 5575742]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_383 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_383 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_384 : SlimCountTreeJ := .split 3 t_bn_p40_382 t_bn_p40_383

private theorem ok_bn_p40_384 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_384 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨4, 16⟩, uShiftU := ⟨5, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨5, 16⟩, uShiftU := ⟨6, 16⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_382 ok_bn_p40_383

private def t_bn_p40_385 : SlimCountTreeJ := .split 2 t_bn_p40_369 t_bn_p40_384

private theorem ok_bn_p40_385 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_385 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_369 ok_bn_p40_384

private def t_bn_p40_386 : SlimCountTreeJ := .split 0 t_bn_p40_366 t_bn_p40_385

private theorem ok_bn_p40_386 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_386 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_366 ok_bn_p40_385

private def t_bn_p40_387 : SlimCountTreeJ := .split 1 t_bn_p40_359 t_bn_p40_386

private theorem ok_bn_p40_387 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_387 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_359 ok_bn_p40_386

private def t_bn_p40_388 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 3, true⟩) (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩)))))

private theorem ok_bn_p40_388 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_388 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_389 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 3, true⟩))) (.split 3 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 5515876], [0, 0, 0, 5153194], [0, 0, 0, 4790513], [0, 0, 0, 4427832], [0, 0, 0, 4065150]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩)) (.split 0 (.slim (.leaf ⟨⟨[(false, ⟨false, 68882118992514456⟩), (false, ⟨false, 57401765827095380⟩), (false, ⟨false, 51661589244385842⟩), (false, ⟨false, 51616744114833423⟩), (false, ⟨false, 51594321550057214⟩), (true, ⟨false, 100087056545281805⟩), (true, ⟨false, 94346879962572267⟩), (true, ⟨false, 91476791671217498⟩), (true, ⟨false, 90041747525540113⟩), (true, ⟨false, 89862367007330440⟩), (true, ⟨false, 89817521877778021⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 7410260], [0, 0, 0, 6939292], [0, 0, 0, 6468324], [0, 0, 0, 5997357], [0, 0, 0, 5526389]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 4, true⟩)) .leafJointInward))) (.slim (.leaf ⟨⟨[(false, ⟨false, 75670299944642411⟩), (false, ⟨false, 63058583287202009⟩), (false, ⟨false, 61482118705021958⟩), (false, ⟨false, 60693886413931933⟩), (false, ⟨false, 60299770268386920⟩), (false, ⟨false, 60102712195614414⟩), (false, ⟨false, 60004183159228161⟩), (false, ⟨false, 59954918641035034⟩), (false, ⟨false, 59930286381938471⟩), (true, ⟨false, 103683741247611925⟩), (true, ⟨false, 97377882918891724⟩), (true, ⟨false, 95801418336711673⟩), (true, ⟨false, 95407302191166660⟩), (true, ⟨false, 95210244118394154⟩), (true, ⟨false, 95185611859297590⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 5501278], [0, 0, 0, 5031773], [0, 0, 0, 4562268], [0, 0, 0, 4092763], [0, 0, 0, 3623258]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))))

private theorem ok_bn_p40_389 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_8 spec_bn_p40 6
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_389 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_390 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.split 3 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 75837302486553804⟩), (false, ⟨false, 63197752072128170⟩), (false, ⟨false, 60037864468521761⟩), (false, ⟨false, 59247892567620159⟩), (false, ⟨false, 59149146080007458⟩), (false, ⟨false, 59099772836201108⟩), (true, ⟨false, 103628073733641460⟩), (true, ⟨false, 97308298526428643⟩), (true, ⟨false, 95728354724625438⟩), (true, ⟨false, 94938382823723836⟩), (true, ⟨false, 94543396873273035⟩), (true, ⟨false, 94345903898047634⟩), (true, ⟨false, 94296530654241284⟩)], [], (.coupledZero 16)⟩, [], [4, 6], 4, true⟩) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4, 6], 5, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 9511969], [0, 0, 0, 8896078], [0, 0, 0, 8280187], [0, 0, 0, 7664296], [0, 0, 0, 7048405]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩))))) (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5347631], [0, 0, 0, 4880354], [0, 0, 0, 4413077], [0, 0, 0, 3945800], [0, 0, 0, 3478523]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))))

private theorem ok_bn_p40_390 :
    checkJointSubtreeFast sqN_bn_p40 pc_bn_p40_9 spec_bn_p40 6
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_390 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_391 : SlimCountTreeJ := .split 0 t_bn_p40_389 t_bn_p40_390

private theorem ok_bn_p40_391 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_391 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by prawitz_kernel_eq_rfl) pc_bn_p40_8_eq pc_bn_p40_9_eq ok_bn_p40_389 ok_bn_p40_390

private def t_bn_p40_392 : SlimCountTreeJ := .split 1 t_bn_p40_388 t_bn_p40_391

private theorem ok_bn_p40_392 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_392 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1992276, 16000000⟩, lamU := ⟨2490345, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2490345, 16000000⟩, lamU := ⟨2988414, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_388 ok_bn_p40_391

private def t_bn_p40_393 : SlimCountTreeJ := .split 3 t_bn_p40_387 t_bn_p40_392

private theorem ok_bn_p40_393 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_393 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_387 ok_bn_p40_392

private def t_bn_p40_394 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79445256577166882⟩), (false, ⟨false, 60573709270876729⟩), (false, ⟨false, 58214765857590460⟩), (false, ⟨false, 58067331894260068⟩), (false, ⟨false, 57993614912594872⟩), (false, ⟨false, 57956756421762274⟩), (false, ⟨false, 57938327176345975⟩), (true, ⟨false, 37743094612580305⟩), (true, ⟨false, 18871547306290152⟩), (true, ⟨false, 14153660479717614⟩), (true, ⟨false, 11794717066431345⟩), (true, ⟨false, 11204981213109777⟩), (true, ⟨false, 11131264231444581⟩), (true, ⟨false, 11094405740611983⟩), (true, ⟨false, 11075976495195684⟩)], [(false, ⟨false, 57430947013478493⟩), (false, ⟨false, 57304101972761622⟩), (false, ⟨false, 57240679452403187⟩), (false, ⟨false, 57208968192223969⟩), (false, ⟨false, 57193112562134360⟩), (false, ⟨false, 57185184747089556⟩), (false, ⟨false, 57181220839567154⟩), (false, ⟨false, 57150988302701957⟩), (false, ⟨false, 57135872034269359⟩), (false, ⟨false, 57128313900053060⟩), (false, ⟨false, 57124534832944910⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64184915970742864⟩), (false, ⟨false, 46049721897580775⟩), (false, ⟨false, 41515923379290253⟩), (false, ⟨false, 39249024120144992⟩), (false, ⟨false, 38115574490572361⟩), (true, ⟨false, 53003435219004323⟩), (true, ⟨false, 34868241145842234⟩), (true, ⟨false, 25800644109261190⟩), (true, ⟨false, 25233919294474874⟩), (true, ⟨false, 25092238090778295⟩), (true, ⟨false, 25074527940316222⟩)], [], (.coupledZero 13)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64165467778753847⟩), (false, ⟨false, 45983454544239116⟩), (false, ⟨false, 41437951235610433⟩), (false, ⟨false, 40301575408453262⟩), (false, ⟨false, 39733387494874677⟩), (false, ⟨false, 39591340516480030⟩), (false, ⟨false, 39555828771881368⟩), (false, ⟨false, 39538072899582037⟩), (true, ⟨false, 53022883410993340⟩), (true, ⟨false, 34840870176478609⟩), (true, ⟨false, 30295366867849926⟩), (true, ⟨false, 28022615213535585⟩), (true, ⟨false, 26886239386378414⟩), (true, ⟨false, 26318051472799829⟩)], [], (.coupledZero 13)⟩, [], [2, 3, 4, 6, 8], 3, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 79778958490490087⟩), (false, ⟨false, 61074262140861537⟩), (false, ⟨false, 58736175097157968⟩), (false, ⟨false, 58151653336232075⟩), (false, ⟨false, 57859392455769129⟩), (true, ⟨false, 37409392699257099⟩), (true, ⟨false, 18704696349628549⟩), (true, ⟨false, 14028522262221411⟩), (true, ⟨false, 11690435218517842⟩), (true, ⟨false, 11105913457591950⟩), (true, ⟨false, 10813652577129004⟩), (true, ⟨false, 10667522136897531⟩), (true, ⟨false, 10594456916781794⟩)], [(false, ⟨false, 57375335372502374⟩), (false, ⟨false, 57133306830868997⟩), (false, ⟨false, 57012292560052308⟩), (false, ⟨false, 56951785424643964⟩), (false, ⟨false, 56936658640791878⟩), (false, ⟨false, 56929095248865835⟩), (false, ⟨false, 56925313552902813⟩), (false, ⟨false, 56918206254191060⟩)], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64612824755037056⟩), (false, ⟨false, 46487379210959733⟩), (false, ⟨false, 41956017824940402⟩), (false, ⟨false, 39690337131930737⟩), (false, ⟨false, 39123916958678320⟩), (false, ⟨false, 39053114437021768⟩), (true, ⟨false, 52575526434710130⟩), (true, ⟨false, 34450080890632807⟩), (true, ⟨false, 25387358118594146⟩), (true, ⟨false, 25245753075281041⟩), (true, ⟨false, 25174950553624489⟩)], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64590726602705842⟩), (false, ⟨false, 46418551898430584⟩), (false, ⟨false, 41875508222361769⟩), (false, ⟨false, 40739747303344565⟩), (false, ⟨false, 40455807073590264⟩), (true, ⟨false, 52597624587041345⟩), (true, ⟨false, 34425449882766087⟩), (true, ⟨false, 29882406206697272⟩), (true, ⟨false, 27610884368662865⟩), (true, ⟨false, 26475123449645661⟩), (true, ⟨false, 26439630920926373⟩), (true, ⟨false, 26421884656566729⟩)], [], (.coupledZero 14)⟩, [], [2, 3, 4, 6, 8], 5, true⟩)))))

private theorem ok_bn_p40_394 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_394 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_395 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩))))

private theorem ok_bn_p40_395 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_395 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_396 : SlimCountTreeJ := .split 1 t_bn_p40_394 t_bn_p40_395

private theorem ok_bn_p40_396 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_396 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨2988414, 16000000⟩, lamU := ⟨3486483, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨3486483, 16000000⟩, lamU := ⟨3984552, 16000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_394 ok_bn_p40_395

private def t_bn_p40_397 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64165467778753847⟩), (false, ⟨false, 45983454544239116⟩), (false, ⟨false, 41437951235610433⟩), (false, ⟨false, 40301575408453262⟩), (false, ⟨false, 39733387494874677⟩), (false, ⟨false, 39591340516480030⟩), (false, ⟨false, 39555828771881368⟩), (false, ⟨false, 39538072899582037⟩), (true, ⟨false, 53022883410993340⟩), (true, ⟨false, 34840870176478609⟩), (true, ⟨false, 30295366867849926⟩), (true, ⟨false, 28022615213535585⟩), (true, ⟨false, 26886239386378414⟩), (true, ⟨false, 26318051472799829⟩)], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupled 15 ⟨[0, 0, 53657], [0, 0, 80735], [0, 0, 107812], [0, 0, 134890], [0, 0, 161968]⟩)⟩, [], [2, 3, 4, 6, 8], 4, true⟩))) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [3], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64590726602705842⟩), (false, ⟨false, 46418551898430584⟩), (false, ⟨false, 41875508222361769⟩), (false, ⟨false, 40739747303344565⟩), (false, ⟨false, 40455807073590264⟩), (true, ⟨false, 52597624587041345⟩), (true, ⟨false, 34425449882766087⟩), (true, ⟨false, 29882406206697272⟩), (true, ⟨false, 27610884368662865⟩), (true, ⟨false, 26475123449645661⟩), (true, ⟨false, 26439630920926373⟩), (true, ⟨false, 26421884656566729⟩)], [], (.coupledZero 13)⟩, [], [3], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 1084639], [0, 0, 0, 1649323], [0, 0, 0, 2214007], [0, 0, 0, 2778690], [0, 0, 0, 3343374]⟩) (.active ⟨[0, 0, 0, 2051705], [0, 0, 0, 1487021], [0, 0, 0, 922337], [0, 0, 0, 357653], [0, 0, 49739, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩))))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_397 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_397 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_398 : SlimCountTreeJ := .split 3 t_bn_p40_396 t_bn_p40_397

private theorem ok_bn_p40_398 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_398 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_396 ok_bn_p40_397

private def t_bn_p40_399 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 49170077481538225⟩), (false, ⟨false, 31687464597785314⟩), (false, ⟨false, 22946158155908859⟩), (false, ⟨false, 22672992329600219⟩), (false, ⟨false, 22536409416445899⟩), (false, ⟨false, 22468117959868739⟩), (false, ⟨false, 22451045095724449⟩), (true, ⟨false, 68018273708208962⟩), (true, ⟨false, 50535660824456051⟩), (true, ⟨false, 41794354382579596⟩), (true, ⟨false, 41248022729962317⟩), (true, ⟨false, 40974856903653678⟩), (true, ⟨false, 40838273990499358⟩), (true, ⟨false, 40804128262210778⟩), (true, ⟨false, 40787055398066488⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 11516180], [0, 0, 0, 11047465], [0, 0, 0, 10578751], [0, 0, 0, 10110036], [0, 0, 0, 9641321]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 4, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 47856961208970618⟩), (false, ⟨false, 31088157355034709⟩), (false, ⟨false, 22703755428066755⟩), (false, ⟨false, 21655705187195760⟩), (false, ⟨false, 21131680066760263⟩), (false, ⟨false, 20869667506542514⟩), (false, ⟨false, 20804164366488077⟩), (false, ⟨false, 20771412796460858⟩), (false, ⟨false, 20755037011447249⟩), (true, ⟨false, 66186878400982793⟩), (true, ⟨false, 49418074547046884⟩), (true, ⟨false, 41033672620078930⟩), (true, ⟨false, 38937572138336941⟩), (true, ⟨false, 38675559578119192⟩), (true, ⟨false, 38610056438064755⟩)], [], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 49219520619542532⟩), (false, ⟨false, 31769437060320666⟩), (false, ⟨false, 23044395280709733⟩), (false, ⟨false, 22976230891806522⟩), (true, ⟨false, 67549437811554707⟩), (true, ⟨false, 50099354252332841⟩), (true, ⟨false, 41374312472721908⟩), (true, ⟨false, 40828997361496224⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 10574333], [0, 0, 0, 10340654], [0, 0, 0, 10106974], [0, 0, 0, 9873294], [0, 0, 0, 9639615]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) .leafJointInward) .leafJointInward) (.split 2 (.split 1 (.slim (.leaf ⟨⟨[(false, ⟨false, 49360023665038707⟩), (false, ⟨false, 31770495249239955⟩), (false, ⟨false, 27373113145290267⟩), (false, ⟨false, 25174422093315423⟩), (false, ⟨false, 24075076567328001⟩), (false, ⟨false, 24057899293484447⟩), (true, ⟨false, 67828327524708479⟩), (true, ⟨false, 50238799108909727⟩), (true, ⟨false, 45841417004960039⟩), (true, ⟨false, 43642725952985195⟩), (true, ⟨false, 42543380426997773⟩), (true, ⟨false, 42268544045500917⟩), (true, ⟨false, 42131125854752489⟩), (true, ⟨false, 42062416759378275⟩), (true, ⟨false, 42045239485534721⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 12690552], [0, 0, 0, 12074770], [0, 0, 0, 11458987], [0, 0, 0, 10843205], [0, 0, 0, 10227423]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_399 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_399 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_400 : SlimCountTreeJ :=
  (.split 1 (.split 0 .leafJointInward (.split 3 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 49402494714921592⟩), (false, ⟨false, 31762841655999627⟩), (false, ⟨false, 27352928391269135⟩), (false, ⟨false, 26250450075086512⟩), (false, ⟨false, 25699210916995200⟩), (false, ⟨false, 25423591337949544⟩), (false, ⟨false, 25389138890568837⟩), (true, ⟨false, 67785856474825594⟩), (true, ⟨false, 50146203415903629⟩), (true, ⟨false, 45736290151173137⟩), (true, ⟨false, 43531333518807891⟩), (true, ⟨false, 43393523729285063⟩), (true, ⟨false, 43324618834523649⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 7771484], [0, 0, 0, 7304207], [0, 0, 0, 6836930], [0, 0, 0, 6369653], [0, 0, 0, 5902376]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 5514972], [0, 0, 0, 5047695], [0, 0, 0, 4580418], [0, 0, 0, 4113141], [0, 0, 0, 3645864]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [2, 3, 4, 6, 8], 3, true⟩)) .leafJointInward))) .leafJointInward)

private theorem ok_bn_p40_400 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_400 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_401 : SlimCountTreeJ := .split 3 t_bn_p40_399 t_bn_p40_400

private theorem ok_bn_p40_401 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_401 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_399 ok_bn_p40_400

private def t_bn_p40_402 : SlimCountTreeJ := .split 2 t_bn_p40_398 t_bn_p40_401

private theorem ok_bn_p40_402 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_402 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_398 ok_bn_p40_401

private def t_bn_p40_403 : SlimCountTreeJ := .split 1 t_bn_p40_393 t_bn_p40_402

private theorem ok_bn_p40_403 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_403 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_393 ok_bn_p40_402

private def t_bn_p40_404 : SlimCountTreeJ := .split 3 t_bn_p40_342 t_bn_p40_403

private theorem ok_bn_p40_404 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_404 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_342 ok_bn_p40_403

private def t_bn_p40_405 : SlimCountTreeJ := .split 1 t_bn_p40_279 t_bn_p40_404

private theorem ok_bn_p40_405 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_405 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_279 ok_bn_p40_404

private def t_bn_p40_406 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p40_406 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_406 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_407 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 136231435499762074⟩), (false, ⟨false, 134034154282023976⟩), (false, ⟨false, 133484833977589451⟩), (false, ⟨false, 133416168939535135⟩), (true, ⟨false, 136231435499762074⟩), (true, ⟨false, 134034154282023976⟩), (true, ⟨false, 133484833977589451⟩), (true, ⟨false, 133416168939535135⟩)], [(false, ⟨false, 133383596632665131⟩), (true, ⟨false, 133383596632665131⟩)], (.coupledZero 18)⟩, [], [4, 6], 5, true⟩) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [3], 4, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [2, 3, 4, 6, 8], 3, true⟩)))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [2, 3, 4, 6, 8], 3, true⟩) (.split 2 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 2, true⟩))))))

private theorem ok_bn_p40_407 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_407 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_408 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 0 (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 4, true⟩)) (.split 3 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2537068], [0, 0, 0, 2965569], [0, 0, 0, 3394070], [0, 0, 0, 3822572], [0, 0, 0, 4251073]⟩) (.active ⟨[0, 0, 0, 599276], [0, 0, 0, 170774], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 5, true⟩)))) (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p40_408 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_408 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_409 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 18)⟩, [], [4], 4, true⟩))))

private theorem ok_bn_p40_409 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_409 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_410 : SlimCountTreeJ := .split 3 t_bn_p40_408 t_bn_p40_409

private theorem ok_bn_p40_410 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_410 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_408 ok_bn_p40_409

private def t_bn_p40_411 : SlimCountTreeJ :=
  (.split 3 (.split 1 (.split 0 .leafJointInward (.slim (.split 3 (.leaf ⟨⟨[(false, ⟨false, 63511350624574142⟩), (false, ⟨false, 52926125520478451⟩), (false, ⟨false, 50279819244454528⟩), (false, ⟨false, 50197122173328780⟩), (true, ⟨false, 96017900981555806⟩), (true, ⟨false, 90725288429507960⟩), (true, ⟨false, 90063711860501979⟩), (true, ⟨false, 89898317718250483⟩), (true, ⟨false, 89856969182687609⟩)], [], (.normalized 15 (.active ⟨[0, 0, 0, 3731516], [0, 0, 0, 3264239], [0, 0, 0, 2796963], [0, 0, 0, 2329686], [0, 0, 0, 1862409]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 339381], [0, 0, 0, 806658], [0, 0, 0, 1273935]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63164756165883550⟩), (false, ⟨false, 52637296804902958⟩), (false, ⟨false, 50005431964657810⟩), (false, ⟨false, 49923186188400149⟩), (false, ⟨false, 49882063300271318⟩), (false, ⟨false, 49861501856206903⟩), (true, ⟨false, 95671306522865214⟩), (true, ⟨false, 90407576842374918⟩), (true, ⟨false, 89749610632313631⟩), (true, ⟨false, 89585119079798309⟩), (true, ⟨false, 89502873303540648⟩), (true, ⟨false, 89482311859476232⟩)], [], (.normalized 16 (.active ⟨[0, 0, 0, 1440543], [0, 0, 0, 1079583], [0, 0, 0, 718622], [0, 0, 0, 357662], [0, 0, 0, 0]⟩) (.active ⟨[0, 0, 0, 1695801], [0, 0, 0, 2056761], [0, 0, 0, 2417721], [0, 0, 0, 2778682], [0, 0, 0, 3139642]⟩))⟩, [], [2, 3, 4, 6, 8], 4, true⟩)))) .leafJointInward) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [4], 4, true⟩)) .leafJointInward))

private theorem ok_bn_p40_411 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_411 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_412 : SlimCountTreeJ := .split 2 t_bn_p40_410 t_bn_p40_411

private theorem ok_bn_p40_412 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_412 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_410 ok_bn_p40_411

private def t_bn_p40_413 : SlimCountTreeJ := .split 1 t_bn_p40_407 t_bn_p40_412

private theorem ok_bn_p40_413 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_413 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 8000000⟩, lamU := ⟨1494207, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 8000000⟩, lamU := ⟨1992276, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_407 ok_bn_p40_412

private def t_bn_p40_414 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩))

private theorem ok_bn_p40_414 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_414 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_415 : SlimCountTreeJ := .split 3 t_bn_p40_413 t_bn_p40_414

private theorem ok_bn_p40_415 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_415 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_413 ok_bn_p40_414

private def t_bn_p40_416 : SlimCountTreeJ := .split 1 t_bn_p40_406 t_bn_p40_415

private theorem ok_bn_p40_416 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_416 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨498069, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 4000000⟩, lamU := ⟨996138, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_406 ok_bn_p40_415

private def t_bn_p40_417 : SlimCountTreeJ := .split 3 t_bn_p40_405 t_bn_p40_416

private theorem ok_bn_p40_417 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_417 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_405 ok_bn_p40_416

private def t_bn_p40_418 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_418 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_418 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_419 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_419 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_419 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_420 : SlimCountTreeJ := .split 3 t_bn_p40_418 t_bn_p40_419

private theorem ok_bn_p40_420 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_420 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_418 ok_bn_p40_419

private def t_bn_p40_421 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p40_421 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_421 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_422 : SlimCountTreeJ := .split 1 t_bn_p40_420 t_bn_p40_421

private theorem ok_bn_p40_422 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_422 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_420 ok_bn_p40_421

private def t_bn_p40_423 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.split 3 (.split 1 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward)) .leafJointInward) (.split 1 (.slim (.split 0 (.leaf ⟨⟨[(false, ⟨false, 67263316857133543⟩), (false, ⟨false, 62132865721231135⟩), (false, ⟨false, 60850252937255533⟩), (false, ⟨false, 60208946545267732⟩), (false, ⟨false, 60048619947270781⟩), (false, ⟨false, 59968456648272306⟩), (true, ⟨false, 20521804543609632⟩), (true, ⟨false, 17956578975658428⟩), (true, ⟨false, 17315272583670627⟩), (true, ⟨false, 16994619387676726⟩), (true, ⟨false, 16914456088678251⟩)], [(false, ⟨false, 59234461441817518⟩), (false, ⟨false, 58867463838590124⟩), (false, ⟨false, 58683965036976427⟩), (false, ⟨false, 58592215636169578⟩), (false, ⟨false, 58546340935766154⟩), (false, ⟨false, 58523403585564442⟩), (false, ⟨false, 58511934910463586⟩), (false, ⟨false, 58506200572913158⟩), (false, ⟨false, 58420163109900681⟩), (false, ⟨false, 58398653744147561⟩), (false, ⟨false, 58387899061271001⟩), (false, ⟨false, 58382521719832721⟩)], (.coupledZero 16)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74924495489231129⟩), (false, ⟨false, 71769210263514595⟩), (false, ⟨false, 70191567650656328⟩), (false, ⟨false, 69402746344227195⟩), (false, ⟨false, 69205541017619911⟩), (false, ⟨false, 69106938354316269⟩), (false, ⟨false, 69057637022664448⟩), (false, ⟨false, 69032986356838538⟩), (false, ⟨false, 69020661023925583⟩), (true, ⟨false, 25242281805732266⟩), (true, ⟨false, 24453460499303132⟩), (true, ⟨false, 24059049846088565⟩), (true, ⟨false, 24009748514436744⟩), (true, ⟨false, 23985097848610833⟩)], [(false, ⟨false, 68021923891322681⟩), (false, ⟨false, 67772239608171955⟩), (false, ⟨false, 67741029072778114⟩), (false, ⟨false, 67725423805081193⟩), (false, ⟨false, 67717621171232733⟩), (false, ⟨false, 67710136662348309⟩)], (.coupledZero 19)⟩, [], [4], 3, true⟩))) .leafJointInward)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_423 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_423 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_424 : SlimCountTreeJ :=
  (.split 1 (.split 2 (.slim (.leaf ⟨⟨[(false, ⟨false, 61134312620666947⟩), (false, ⟨false, 56959257262775411⟩), (false, ⟨false, 55915493423302527⟩), (false, ⟨false, 55850258183335471⟩), (false, ⟨false, 55833949373343707⟩), (true, ⟨false, 16700221431566144⟩), (true, ⟨false, 14612693752620376⟩), (true, ⟨false, 14090811832883934⟩), (true, ⟨false, 13960341352949823⟩), (true, ⟨false, 13895106112982768⟩)], [(false, ⟨false, 55216762845217895⟩), (false, ⟨false, 54908169581154989⟩), (false, ⟨false, 54753872949123536⟩), (false, ⟨false, 54676724633107809⟩), (false, ⟨false, 54638150475099946⟩), (false, ⟨false, 54618863396096014⟩), (false, ⟨false, 54609219856594048⟩), (false, ⟨false, 54604398086843065⟩), (false, ⟨false, 54595354914180210⟩), (false, ⟨false, 54590833327848783⟩)], .emptyVarId⟩, [], [], 0, false⟩)) .leafJointInward) .leafJointInward)

private theorem ok_bn_p40_424 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_424 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_425 : SlimCountTreeJ := .split 3 t_bn_p40_423 t_bn_p40_424

private theorem ok_bn_p40_425 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_425 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_423 ok_bn_p40_424

private def t_bn_p40_426 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_bn_p40_426 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_426 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_427 : SlimCountTreeJ := .split 1 t_bn_p40_425 t_bn_p40_426

private theorem ok_bn_p40_427 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_427 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨996138, 4000000⟩, lamU := ⟨1494207, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨1494207, 4000000⟩, lamU := ⟨1992276, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_425 ok_bn_p40_426

private def t_bn_p40_428 : SlimCountTreeJ := .split 3 t_bn_p40_422 t_bn_p40_427

private theorem ok_bn_p40_428 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ } t_bn_p40_428 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_422 ok_bn_p40_427

private def t_bn_p40_429 : SlimCountTreeJ := .split 1 t_bn_p40_417 t_bn_p40_428

private theorem ok_bn_p40_429 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 6
      spec_bn_p40.rootBoxShift t_bn_p40_429 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨498069, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨498069, 2000000⟩, lamU := ⟨996138, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 125000⟩, a0U := ⟨20329, 125000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p40_417 ok_bn_p40_428

private def t_bn_p40_430 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .emptySupportVar⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyRhoBranch⟩, [], [], 0, false⟩)))

private theorem ok_bn_p40_430 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 7
      spec_bn_p40.rootBoxShift t_bn_p40_430 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_431 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_431 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 8
      spec_bn_p40.rootBoxShift t_bn_p40_431 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_432 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_432 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 9
      spec_bn_p40.rootBoxShift t_bn_p40_432 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_433 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_433 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 10
      spec_bn_p40.rootBoxShift t_bn_p40_433 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_434 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_434 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 11
      spec_bn_p40.rootBoxShift t_bn_p40_434 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_435 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_435 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 12
      spec_bn_p40.rootBoxShift t_bn_p40_435 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_436 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_436 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 13
      spec_bn_p40.rootBoxShift t_bn_p40_436 = true := by
  prawitz_kernel_rfl

private def t_bn_p40_437 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_bn_p40_437 :
    checkJointSubtreeFast sqN_bn_p40 rc0_bn_p40 spec_bn_p40 14
      spec_bn_p40.rootBoxShift t_bn_p40_437 = true := by
  prawitz_kernel_rfl

private def roots_bn_p40 : List SlimCountTreeJ :=
  [t_bn_p40_1, t_bn_p40_2, t_bn_p40_3, t_bn_p40_4, t_bn_p40_5, t_bn_p40_264, t_bn_p40_429, t_bn_p40_430, t_bn_p40_431, t_bn_p40_432, t_bn_p40_433, t_bn_p40_434, t_bn_p40_435, t_bn_p40_436, t_bn_p40_437]

private theorem roots_bn_p40_ok :
    checkJointCountForestFast spec_bn_p40 roots_bn_p40 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p40_eq rc0_bn_p40_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p40_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p40_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p40_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p40_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p40_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p40_264
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p40_429
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p40_430
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p40_431
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p40_432
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p40_433
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p40_434
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_bn_p40_435
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_bn_p40_436
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_bn_p40_437
    (by decide))))))))))))))))

theorem bn_p40_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p40 P H) :
    Real.sqrt (spec_bn_p40.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p40.n H - gaussianCDF (H / Real.sqrt (spec_bn_p40.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_bn_p40_ok

end BerryEsseen.Data.Finite12To14.N14

end
