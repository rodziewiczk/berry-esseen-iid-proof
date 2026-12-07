module

public import BerryEsseen.Certificates.FiniteCountJointExt

public section
noncomputable section

open MeasureTheory

namespace BerryEsseen.Data.Finite12To14.N14

open BerryEsseen.FiniteCountFast BerryEsseen.FiniteCountJoint

@[expose] def spec_b0_p40 : FiniteCountSpec :=
  { n := 14, scoreCap := ⟨4097321837, 10000000000⟩,
    pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    lamMax := ⟨304057, 1000000⟩, d0 := ⟨104941, 1000000⟩,
    rhoLo := ⟨1, 1⟩, rhoHi := ⟨11, 10⟩,
    rNeg := ⟨8, 5⟩, rPos := ⟨11, 5⟩,
    outer0 := ⟨204037, 500000⟩, outer1 := ⟨260551, 500000⟩,
    hMinus := ⟨793271, 500000⟩, hPlus := ⟨19207, 12500⟩,
    dCap := ⟨462531, 500000⟩,
    bCharge := ⟨1817, 1000000⟩, gCharge := ⟨1759553, 200000⟩, hCharge := ⟨1518213, 500000⟩,
    gapA := ⟨58653, 100000⟩, gapB := ⟨239901, 250000⟩,
    quads := [
    { a := ⟨false, 777773, 1000000⟩, fPlus := ⟨false, 289027, 1000000⟩, fMinus := ⟨false, 564269, 1000000⟩, qBudget := ⟨231163, 500000⟩ },
    { a := ⟨false, 41079, 50000⟩, fPlus := ⟨false, 289027, 1000000⟩, fMinus := ⟨false, 564269, 1000000⟩, qBudget := ⟨261767, 500000⟩ },
    { a := ⟨false, 48629, 62500⟩, fPlus := ⟨false, 144471, 500000⟩, fMinus := ⟨false, 564471, 1000000⟩, qBudget := ⟨462577, 1000000⟩ },
    { a := ⟨false, 821897, 1000000⟩, fPlus := ⟨false, 144471, 500000⟩, fMinus := ⟨false, 564471, 1000000⟩, qBudget := ⟨261899, 500000⟩ },
    { a := ⟨false, 163983, 250000⟩, fPlus := ⟨false, 142881, 500000⟩, fMinus := ⟨false, 286057, 500000⟩, qBudget := ⟨236043, 500000⟩ },
    { a := ⟨false, 347167, 500000⟩, fPlus := ⟨false, 142881, 500000⟩, fMinus := ⟨false, 286057, 500000⟩, qBudget := ⟨133441, 250000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨false, 59533, 500000⟩, ⟨false, 7541, 31250⟩)),
    useAlloc := false }

private def sqN_b0_p40 : Option DInterval := some ⟨⟨false, 4313837264082735680⟩, ⟨false, 4313837264082735681⟩⟩

private theorem sqN_b0_p40_eq :
    sqN_b0_p40 = sqrtCheckedF (DInterval.ofNat spec_b0_p40.n) := by
  prawitz_kernel_eq_rfl

private def rc0_b0_p40 : ProbSlabCache :=
  { n := 14, pL := ⟨40, 100⟩, pU := ⟨41, 100⟩,
    massTbl := [(⟨false, 714048815117852⟩, ⟨false, 903477299768183⟩), (⟨false, 6946847794536398⟩, ⟨false, 8432454797836370⟩), (⟨false, 31378558258371961⟩, ⟨false, 36540637457290967⟩), (⟨false, 87221755158864508⟩, ⟨false, 97441699886109124⟩), (⟨false, 166682252443422716⟩, ⟨false, 178643116457867061⟩), (⟨false, 231660079667130114⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 241476184737774987⟩), (⟨false, 181478721481004376⟩, ⟨false, 191777696353485528⟩), (⟨false, 105862587530585886⟩, ⟨false, 116610590791208514⟩), (⟨false, 47050038902482616⟩, ⟨false, 54022985564289742⟩), (⟨false, 15683346300827205⟩, ⟨false, 18770698374032605⟩), (⟨false, 3802023345655080⟩, ⟨false, 4743288957382976⟩), (⟨false, 633670557609180⟩, ⟨false, 824045962935195⟩), (⟨false, 64991852062466⟩, ⟨false, 88098786128668⟩), (⟨false, 3094850098213⟩, ⟨false, 4372942168614⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 803595063192013⟩, ⟨false, 803595063192015⟩⟩, ⟨⟨false, 8461383312433549⟩, ⟨false, 8461383312433579⟩⟩, ⟨⟨false, 42342269978195503⟩, ⟨false, 42342269978195624⟩⟩, ⟨⟨false, 134589389975732007⟩, ⟨false, 134589389975732492⟩⟩, ⟨⟨false, 307262045265238379⟩, ⟨false, 307262045265239865⟩⟩, ⟨⟨false, 542329021373640817⟩, ⟨false, 542329021373644305⟩⟩, ⟨⟨false, 782334379333060870⟩, ⟨false, 782334379333067361⟩⟩, ⟨⟨false, 969037226821299094⟩, ⟨false, 969037226821309017⟩⟩, ⟨⟨false, 1080235246281204472⟩, ⟨false, 1080235246281220401⟩⟩, ⟨⟨false, 1130694851750405400⟩, ⟨false, 1130694851750423331⟩⟩, ⟨⟨false, 1147868078821855850⟩, ⟨false, 1147868078821874782⟩⟩, ⟨⟨false, 1152118747707378910⟩, ⟨false, 1152118747707398570⟩⟩, ⟨⟨false, 1152842075816049805⟩, ⟨false, 1152842075816069647⟩⟩, ⟨⟨false, 1152917821875264211⟩, ⟨false, 1152917821875284081⟩⟩, ⟨⟨false, 1152921504606834659⟩, ⟨false, 1152921504606854530⟩⟩] }

private theorem rc0_b0_p40_eq :
    rc0_b0_p40 = buildProbSlabCache spec_b0_p40.n
      spec_b0_p40.rootBoxShift.pL spec_b0_p40.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_b0_p40_1 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_1 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 0
      spec_b0_p40.rootBoxShift t_b0_p40_1 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_2 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_2 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 1
      spec_b0_p40.rootBoxShift t_b0_p40_2 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_3 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_3 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 2
      spec_b0_p40.rootBoxShift t_b0_p40_3 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_4 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_4 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 3
      spec_b0_p40.rootBoxShift t_b0_p40_4 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_5 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_5 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 4
      spec_b0_p40.rootBoxShift t_b0_p40_5 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_6 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_6 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_6 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_7 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))

private theorem ok_b0_p40_7 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_7 = true := by
  prawitz_kernel_rfl

private def pc_b0_p40_8 : ProbSlabCache :=
  { n := 14, pL := ⟨80, 200⟩, pU := ⟨81, 200⟩,
    massTbl := [(⟨false, 803595063192013⟩, ⟨false, 903477299768183⟩), (⟨false, 7657788249241536⟩, ⟨false, 8432454797836370⟩), (⟨false, 33880886665761954⟩, ⟨false, 36540637457290967⟩), (⟨false, 92247119997536504⟩, ⟨false, 97441699886109124⟩), (⟨false, 172672655289506372⟩, ⟨false, 178643116457867061⟩), (⟨false, 235066976108402438⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 240005357959423056⟩), (⟨false, 181478721481004376⟩, ⟨false, 186702847488241656⟩), (⟨false, 105862587530585886⟩, ⟨false, 111198019459911384⟩), (⟨false, 47050038902482616⟩, ⟨false, 50459605469202930⟩), (⟨false, 15683346300827205⟩, ⟨false, 17173227071451451⟩), (⟨false, 3802023345655080⟩, ⟨false, 4250668885523788⟩), (⟨false, 633670557609180⟩, ⟨false, 723328108671077⟩), (⟨false, 64991852062466⟩, ⟨false, 75746059214434⟩), (⟨false, 3094850098213⟩, ⟨false, 3682731570449⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 852178306785196⟩, ⟨false, 852178306785198⟩⟩, ⟨⟨false, 8889039827679892⟩, ⟨false, 8889039827679908⟩⟩, ⟨⟨false, 44079732637789911⟩, ⟨false, 44079732637790018⟩⟩, ⟨⟨false, 138903189414822531⟩, ⟨false, 138903189414823366⟩⟩, ⟨⟨false, 314564634971438550⟩, ⟨false, 314564634971440386⟩⟩, ⟨⟨false, 551229846139766492⟩, ⟨false, 551229846139770330⟩⟩, ⟨⟨false, 790370634830774696⟩, ⟨false, 790370634830781537⟩⟩, ⟨⟨false, 974479024450629968⟩, ⟨false, 974479024450640241⟩⟩, ⟨⟨false, 1082998980047688974⟩, ⟨false, 1082998980047702250⟩⟩, ⟨⟨false, 1131734580748181680⟩, ⟨false, 1131734580748196958⟩⟩, ⟨⟨false, 1148149709854413536⟩, ⟨false, 1148149709854430816⟩⟩, ⟨⟨false, 1152170760879294972⟩, ⟨false, 1152170760879312616⟩⟩, ⟨⟨false, 1152847946250640091⟩, ⟨false, 1152847946250657826⟩⟩, ⟨⟨false, 1152918127676315375⟩, ⟨false, 1152918127676333124⟩⟩, ⟨⟨false, 1152921504606839499⟩, ⟨false, 1152921504606857250⟩⟩] }

private theorem pc_b0_p40_8_eq :
    pc_b0_p40_8 = buildProbSlabCache spec_b0_p40.n ⟨80, 200⟩ ⟨81, 200⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p40_9 : ProbSlabCache :=
  { n := 14, pL := ⟨81, 200⟩, pU := ⟨82, 200⟩,
    massTbl := [(⟨false, 714048815117852⟩, ⟨false, 803595063192015⟩), (⟨false, 6946847794536398⟩, ⟨false, 7657788249241564⟩), (⟨false, 31378558258371961⟩, ⟨false, 33880886665762045⟩), (⟨false, 87221755158864508⟩, ⟨false, 92247119997536868⟩), (⟨false, 166682252443422716⟩, ⟨false, 172672655289507373⟩), (⟨false, 231660079667130114⟩, ⟨false, 235066976108404440⟩), (⟨false, 240005357959420053⟩, ⟨false, 241476184737774987⟩), (⟨false, 186702847488238224⟩, ⟨false, 191777696353485528⟩), (⟨false, 111198019459905378⟩, ⟨false, 116610590791208514⟩), (⟨false, 50459605469200928⟩, ⟨false, 54022985564289742⟩), (⟨false, 17173227071450450⟩, ⟨false, 18770698374032605⟩), (⟨false, 4250668885523060⟩, ⟨false, 4743288957382976⟩), (⟨false, 723328108670895⟩, ⟨false, 824045962935195⟩), (⟨false, 75746059214406⟩, ⟨false, 88098786128668⟩), (⟨false, 3682731570448⟩, ⟨false, 4372942168614⟩)],
    cumHiTbl := [⟨false, 803595063192015⟩, ⟨false, 8461383312433579⟩, ⟨false, 42342269978195624⟩, ⟨false, 134589389975732492⟩, ⟨false, 307262045265239865⟩, ⟨false, 542329021373644305⟩, ⟨false, 782334379333067361⟩, ⟨false, 969037226821309017⟩, ⟨false, 1080235246281220401⟩, ⟨false, 1130694851750423331⟩, ⟨false, 1147868078821874782⟩, ⟨false, 1152118747707398570⟩, ⟨false, 1152842075816069647⟩, ⟨false, 1152917821875284081⟩, ⟨false, 1152921504606854530⟩],
    cdfMidTbl := [⟨⟨false, 757594312094185⟩, ⟨false, 757594312094186⟩⟩, ⟨⟨false, 8052236591414553⟩, ⟨false, 8052236591414582⟩⟩, ⟨⟨false, 40662673278924780⟩, ⟨false, 40662673278924991⟩⟩, ⟨⟨false, 130375773364396188⟩, ⟨false, 130375773364396763⟩⟩, ⟨⟨false, 300054664137866266⟩, ⟨false, 300054664137867842⟩⟩, ⟨⟨false, 533452632037238542⟩, ⟨false, 533452632037242120⟩⟩, ⟨⟨false, 774236611578994192⟩, ⟨false, 774236611579000773⟩⟩, ⟨⟨false, 963496593087403432⟩, ⟨false, 963496593087413445⟩⟩, ⟨⟨false, 1077391972254646105⟩, ⟨false, 1077391972254659121⟩⟩, ⟨⟨false, 1129614044840471247⟩, ⟨false, 1129614044840486265⟩⟩, ⟨⟨false, 1147572268113655441⟩, ⟨false, 1147572268113671460⟩⟩, ⟨⟨false, 1152063546047723821⟩, ⟨false, 1152063546047740204⟩⟩, ⟨⟨false, 1152835780544826253⟩, ⟨false, 1152835780544842727⟩⟩, ⟨⟨false, 1152917490524071749⟩, ⟨false, 1152917490524088251⟩⟩, ⟨⟨false, 1152921504606837577⟩, ⟨false, 1152921504606854080⟩⟩] }

private theorem pc_b0_p40_9_eq :
    pc_b0_p40_9 = buildProbSlabCache spec_b0_p40.n ⟨81, 200⟩ ⟨82, 200⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p40_10 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p40_10 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_8 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_10 = true := by
  prawitz_kernel_rfl

private def pc_b0_p40_11 : ProbSlabCache :=
  { n := 14, pL := ⟨160, 400⟩, pU := ⟨161, 400⟩,
    massTbl := [(⟨false, 852178306785196⟩, ⟨false, 903477299768183⟩), (⟨false, 8036861520894696⟩, ⟨false, 8432454797836370⟩), (⟨false, 35190692810110019⟩, ⟨false, 36540637457290967⟩), (⟨false, 94823456777032984⟩, ⟨false, 97441699886109124⟩), (⟨false, 175661445556616019⟩, ⟨false, 178643116457867061⟩), (⟨false, 236665211168327942⟩, ⟨false, 238190821943822748⟩), (⟨false, 238190821943819745⟩, ⟨false, 239140788691011207⟩), (⟨false, 181478721481004376⟩, ⟨false, 184108389619858704⟩), (⟨false, 105862587530585886⟩, ⟨false, 108519955597062009⟩), (⟨false, 47050038902482616⟩, ⟨false, 48735600700494708⟩), (⟨false, 15683346300827205⟩, ⟨false, 16415129106233858⟩), (⟨false, 3802023345655080⟩, ⟨false, 4021051024881800⟩), (⟨false, 633670557609180⟩, ⟨false, 677185371345210⟩), (⟨false, 64991852062466⟩, ⟨false, 70181425675298⟩), (⟨false, 3094850098213⟩, ⟨false, 3376930524126⟩)],
    cumHiTbl := [⟨false, 903477299768183⟩, ⟨false, 9335932097604553⟩, ⟨false, 45876569554895520⟩, ⟨false, 143318269441004644⟩, ⟨false, 321961385898871705⟩, ⟨false, 560152207842694453⟩, ⟨false, 798343029786517201⟩, ⟨false, 979821751267525009⟩, ⟨false, 1085684338798113898⟩, ⟨false, 1132734377700598516⟩, ⟨false, 1148417724001426722⟩, ⟨false, 1152219747347082166⟩, ⟨false, 1152853417904691437⟩, ⟨false, 1152918409756753945⟩, ⟨false, 1152921504606852159⟩],
    cdfMidTbl := [⟨⟨false, 877479763968892⟩, ⟨false, 877479763968894⟩⟩, ⟨⟨false, 9110035211309606⟩, ⟨false, 9110035211309636⟩⟩, ⟨⟨false, 44970634252805198⟩, ⟨false, 44970634252805319⟩⟩, ⟨⟨false, 141098002038359030⟩, ⟨false, 141098002038359515⟩⟩, ⟨⟨false, 318251308745451746⟩, ⟨false, 318251308745454233⟩⟩, ⟨⟨false, 555688517317379110⟩, ⟨false, 555688517317385601⟩⟩, ⟨⟨false, 794364959754505804⟩, ⟨false, 794364959754515298⟩⟩, ⟨⟨false, 977162783845926628⟩, ⟨false, 977162783845939554⟩⟩, ⟨⟨false, 1084351382680325710⟩, ⟨false, 1084351382680341639⟩⟩, ⟨⟨false, 1132239399696112658⟩, ⟨false, 1132239399696130589⟩⟩, ⟨⟨false, 1148285384520817493⟩, ⟨false, 1148285384520836425⟩⟩, ⟨⟨false, 1152195622614368373⟩, ⟨false, 1152195622614388033⟩⟩, ⟨⟨false, 1152850730353423597⟩, ⟨false, 1152850730353443348⟩⟩, ⟨⟨false, 1152918271572063947⟩, ⟨false, 1152918271572083712⟩⟩, ⟨⟨false, 1152921504606836323⟩, ⟨false, 1152921504606856089⟩⟩] }

private theorem pc_b0_p40_11_eq :
    pc_b0_p40_11 = buildProbSlabCache spec_b0_p40.n ⟨160, 400⟩ ⟨161, 400⟩ := by
  prawitz_kernel_eq_rfl

private def pc_b0_p40_12 : ProbSlabCache :=
  { n := 14, pL := ⟨161, 400⟩, pU := ⟨162, 400⟩,
    massTbl := [(⟨false, 803595063192013⟩, ⟨false, 852178306785198⟩), (⟨false, 7657788249241536⟩, ⟨false, 8036861520894710⟩), (⟨false, 33880886665761954⟩, ⟨false, 35190692810110110⟩), (⟨false, 92247119997536504⟩, ⟨false, 94823456777033348⟩), (⟨false, 172672655289506372⟩, ⟨false, 175661445556617020⟩), (⟨false, 235066976108402438⟩, ⟨false, 236665211168329944⟩), (⟨false, 239140788691008204⟩, ⟨false, 240005357959423056⟩), (⟨false, 184108389619855272⟩, ⟨false, 186702847488241656⟩), (⟨false, 108519955597059006⟩, ⟨false, 111198019459911384⟩), (⟨false, 48735600700492706⟩, ⟨false, 50459605469202930⟩), (⟨false, 16415129106231856⟩, ⟨false, 17173227071451451⟩), (⟨false, 4021051024881436⟩, ⟨false, 4250668885523788⟩), (⟨false, 677185371345119⟩, ⟨false, 723328108671077⟩), (⟨false, 70181425675284⟩, ⟨false, 75746059214434⟩), (⟨false, 3376930524124⟩, ⟨false, 3682731570449⟩)],
    cumHiTbl := [⟨false, 852178306785198⟩, ⟨false, 8889039827679908⟩, ⟨false, 44079732637790018⟩, ⟨false, 138903189414823366⟩, ⟨false, 314564634971440386⟩, ⟨false, 551229846139770330⟩, ⟨false, 790370634830781537⟩, ⟨false, 974479024450640241⟩, ⟨false, 1082998980047702250⟩, ⟨false, 1131734580748196958⟩, ⟨false, 1148149709854430816⟩, ⟨false, 1152170760879312616⟩, ⟨false, 1152847946250657826⟩, ⟨false, 1152918127676333124⟩, ⟨false, 1152921504606857250⟩],
    cdfMidTbl := [⟨⟨false, 827555688902308⟩, ⟨false, 827555688902310⟩⟩, ⟨⟨false, 8672853016399658⟩, ⟨false, 8672853016399674⟩⟩, ⟨⟨false, 43203674272334025⟩, ⟨false, 43203674272334132⟩⟩, ⟨⟨false, 136733697464508321⟩, ⟨false, 136733697464508792⟩⟩, ⟨⟨false, 310901502706538921⟩, ⟨false, 310901502706540393⟩⟩, ⟨⟨false, 546776559700987793⟩, ⟨false, 546776559700991267⟩⟩, ⟨⟨false, 786360344006669609⟩, ⟨false, 786360344006676086⟩⟩, ⟨⟨false, 971770496341464425⟩, ⟨false, 971770496341474334⟩⟩, ⟨⟨false, 1081626983351152844⟩, ⟨false, 1081626983351165756⟩⟩, ⟨⟨false, 1131219779024289560⟩, ⟨false, 1131219779024304474⟩⟩, ⟨⟨false, 1148010631228087232⟩, ⟨false, 1148010631228103147⟩⟩, ⟨⟨false, 1152145142576916184⟩, ⟨false, 1152145142576932463⟩⟩, ⟨⟨false, 1152845062475067021⟩, ⟨false, 1152845062475083391⟩⟩, ⟨⟨false, 1152917977852297367⟩, ⟨false, 1152917977852313765⟩⟩, ⟨⟨false, 1152921504606841452⟩, ⟨false, 1152921504606857852⟩⟩] }

private theorem pc_b0_p40_12_eq :
    pc_b0_p40_12 = buildProbSlabCache spec_b0_p40.n ⟨161, 400⟩ ⟨162, 400⟩ := by
  prawitz_kernel_eq_rfl

private def t_b0_p40_13 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16209686], [0, 0, 0, 15217837], [0, 0, 0, 14225988], [0, 0, 0, 13234139], [0, 0, 0, 12242290]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16242242], [0, 0, 0, 15256693], [0, 0, 0, 14271144], [0, 0, 0, 13285595], [0, 0, 0, 12300046]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)))) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20494365], [0, 0, 0, 19502516], [0, 0, 0, 18510667], [0, 0, 0, 17518818], [0, 0, 0, 16526969]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20507025], [0, 0, 0, 19521476], [0, 0, 0, 18535927], [0, 0, 0, 17550377], [0, 0, 0, 16564828]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 16357277], [0, 0, 0, 15370193], [0, 0, 0, 14383109], [0, 0, 0, 13396024], [0, 0, 0, 12408940]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩))))

private theorem ok_b0_p40_13 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_11 spec_b0_p40 5
      { pL := ⟨160, 400⟩, pU := ⟨161, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_13 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_14 : SlimCountTreeJ :=
  (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [8], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20313891], [0, 0, 0, 18365196], [0, 0, 0, 16416501], [0, 0, 0, 14467806], [0, 0, 0, 12519110]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)))

private theorem ok_b0_p40_14 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_12 spec_b0_p40 5
      { pL := ⟨161, 400⟩, pU := ⟨162, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_14 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_15 : SlimCountTreeJ := .split 0 t_b0_p40_13 t_b0_p40_14

private theorem ok_b0_p40_15 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_8 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_15 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨160, 400⟩, pU := ⟨161, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨161, 400⟩, pU := ⟨162, 400⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_11_eq pc_b0_p40_12_eq ok_b0_p40_13 ok_b0_p40_14

private def t_b0_p40_16 : SlimCountTreeJ := .split 3 t_b0_p40_10 t_b0_p40_15

private theorem ok_b0_p40_16 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_8 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_16 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨6, 16⟩, uShiftU := ⟨7, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨7, 16⟩, uShiftU := ⟨8, 16⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_10 ok_b0_p40_15

private def t_b0_p40_17 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 28789113], [0, 0, 0, 26814944], [0, 0, 0, 24840776], [0, 0, 0, 22866607], [0, 0, 0, 20892439]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20497566], [0, 0, 0, 18523398], [0, 0, 0, 16549229], [0, 0, 0, 14575061], [0, 0, 0, 12600892]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20501985], [0, 0, 0, 18553290], [0, 0, 0, 16604594], [0, 0, 0, 14655899], [0, 0, 0, 12707204]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))))

private theorem ok_b0_p40_17 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_8 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨304057, 16000000⟩, lamU := ⟨608114, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_17 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_18 : SlimCountTreeJ := .split 1 t_b0_p40_16 t_b0_p40_17

private theorem ok_b0_p40_18 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_8 spec_b0_p40 5
      { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_18 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨304057, 16000000⟩, lamU := ⟨608114, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_16 ok_b0_p40_17

private def t_b0_p40_19 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 5, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩)))) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20328078], [0, 0, 0, 18405126], [0, 0, 0, 16482173], [0, 0, 0, 14559221], [0, 0, 0, 12636269]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 11210831], [0, 0, 0, 10563006], [0, 0, 0, 9915181], [0, 0, 0, 9267357], [0, 0, 0, 8619532]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 5, true⟩)))))

private theorem ok_b0_p40_19 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_9 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_19 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_20 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 63504278575342524⟩), (false, ⟨false, 58968258677103772⟩), (false, ⟨false, 56700248727984396⟩), (false, ⟨false, 56133246240704552⟩), (false, ⟨false, 56115527412977056⟩), (true, ⟨false, 67386844667702581⟩), (true, ⟨false, 62850824769463829⟩), (true, ⟨false, 61716819794904141⟩), (true, ⟨false, 61149817307624297⟩), (true, ⟨false, 61008066685804336⟩)], [(true, ⟨false, 60994120030386014⟩)], (.normalized 11 (.active ⟨[0, 0, 0, 19788643], [0, 0, 0, 18475240], [0, 0, 0, 17161838], [0, 0, 0, 15848436], [0, 0, 0, 14535033]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 4, true⟩)) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 4 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩)))) (.leaf ⟨⟨[], [], (.emptyJointCubics [0, 0, 1000000])⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 20512239], [0, 0, 0, 18589286], [0, 0, 0, 16666334], [0, 0, 0, 14743381], [0, 0, 0, 12820429]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [8], 3, true⟩)))))

private theorem ok_b0_p40_20 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_9 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨304057, 16000000⟩, lamU := ⟨608114, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_20 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_21 : SlimCountTreeJ := .split 1 t_b0_p40_19 t_b0_p40_20

private theorem ok_b0_p40_21 :
    checkJointSubtreeFast sqN_b0_p40 pc_b0_p40_9 spec_b0_p40 5
      { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_21 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 16000000⟩, lamU := ⟨304057, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨304057, 16000000⟩, lamU := ⟨608114, 16000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_19 ok_b0_p40_20

private def t_b0_p40_22 : SlimCountTreeJ := .split 0 t_b0_p40_18 t_b0_p40_21

private theorem ok_b0_p40_22 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_22 = true :=
  checkJointSubtreeFast_split_ax0 (lBox := { pL := ⟨80, 200⟩, pU := ⟨81, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨81, 200⟩, pU := ⟨82, 200⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) pc_b0_p40_8_eq pc_b0_p40_9_eq ok_b0_p40_18 ok_b0_p40_21

private def t_b0_p40_23 : SlimCountTreeJ := .split 3 t_b0_p40_7 t_b0_p40_22

private theorem ok_b0_p40_23 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_23 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_7 ok_b0_p40_22

private def t_b0_p40_24 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18101148], [0, 0, 0, 17149099], [0, 0, 0, 16197050], [0, 0, 0, 15245001], [0, 0, 0, 14292952]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 25529119], [0, 0, 0, 24198133], [0, 0, 0, 22867148], [0, 0, 0, 21536163], [0, 0, 0, 20205178]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))

private theorem ok_b0_p40_24 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_24 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_25 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19600418], [0, 0, 0, 16930180], [0, 0, 0, 14259943], [0, 0, 0, 11589706], [0, 0, 0, 8919469]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14022935], [0, 0, 0, 12137569], [0, 0, 0, 10252203], [0, 0, 0, 8366838], [0, 0, 0, 6481472]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19679849], [0, 0, 0, 18344730], [0, 0, 0, 17009612], [0, 0, 0, 15674493], [0, 0, 0, 14339374]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 4, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19676753], [0, 0, 0, 17006516], [0, 0, 0, 14336279], [0, 0, 0, 11666042], [0, 0, 0, 8995805]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19447173], [0, 0, 0, 16847925], [0, 0, 0, 14248677], [0, 0, 0, 11649429], [0, 0, 0, 9050182]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19699651], [0, 0, 0, 17100403], [0, 0, 0, 14501155], [0, 0, 0, 11901908], [0, 0, 0, 9302660]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19325076], [0, 0, 0, 16725828], [0, 0, 0, 14126580], [0, 0, 0, 11527333], [0, 0, 0, 8928085]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19517531], [0, 0, 0, 16918283], [0, 0, 0, 14319035], [0, 0, 0, 11719787], [0, 0, 0, 9120540]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p40_25 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_25 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_26 : SlimCountTreeJ := .split 3 t_b0_p40_24 t_b0_p40_25

private theorem ok_b0_p40_26 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_26 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_24 ok_b0_p40_25

private def t_b0_p40_27 : SlimCountTreeJ := .split 1 t_b0_p40_23 t_b0_p40_26

private theorem ok_b0_p40_27 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_27 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_23 ok_b0_p40_26

private def t_b0_p40_28 : SlimCountTreeJ := .split 3 t_b0_p40_6 t_b0_p40_27

private theorem ok_b0_p40_28 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_28 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_6 ok_b0_p40_27

private def t_b0_p40_29 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_29 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_29 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_30 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 31513565], [0, 0, 0, 30178446], [0, 0, 0, 28843328], [0, 0, 0, 27508209], [0, 0, 0, 26173091]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 37916600], [0, 0, 0, 35961853], [0, 0, 0, 34007106], [0, 0, 0, 32052358], [0, 0, 0, 30097611]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.ownSingle 9)⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 26152840], [0, 0, 0, 24817721], [0, 0, 0, 23482603], [0, 0, 0, 22147484], [0, 0, 0, 20812365]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29749846], [0, 0, 0, 27795099], [0, 0, 0, 25840352], [0, 0, 0, 23885605], [0, 0, 0, 21930858]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 14779604], [0, 0, 0, 13444485], [0, 0, 0, 12109366], [0, 0, 0, 10774248], [0, 0, 0, 9439129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 30126251], [0, 0, 0, 28171503], [0, 0, 0, 26216756], [0, 0, 0, 24262009], [0, 0, 0, 22307262]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 15038283], [0, 0, 0, 13703164], [0, 0, 0, 12368046], [0, 0, 0, 11032927], [0, 0, 0, 9697808]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 29554068], [0, 0, 0, 27651289], [0, 0, 0, 25748509], [0, 0, 0, 23845730], [0, 0, 0, 21942951]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 10 (.active ⟨[0, 0, 0, 21599695], [0, 0, 0, 19696916], [0, 0, 0, 17794136], [0, 0, 0, 15891357], [0, 0, 0, 13988578]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 10356181], [0, 0, 0, 9023749], [0, 0, 0, 7691317], [0, 0, 0, 6358885], [0, 0, 0, 5026453]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩)))))

private theorem ok_b0_p40_30 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_30 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_31 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 14698595], [0, 0, 0, 12813229], [0, 0, 0, 10927863], [0, 0, 0, 9042498], [0, 0, 0, 7157132]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.slim (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 20631763], [0, 0, 0, 18032515], [0, 0, 0, 15433268], [0, 0, 0, 12834020], [0, 0, 0, 10234772]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 613806, 0], [0, 0, 1386893, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 31434889076349457⟩), (false, ⟨false, 28515179799577164⟩), (false, ⟨false, 27055325161191018⟩), (false, ⟨false, 26690361501594481⟩), (false, ⟨false, 26678956387232089⟩), (true, ⟨false, 22773634401260978⟩), (true, ⟨false, 19853925124488685⟩), (true, ⟨false, 18394070486102539⟩), (true, ⟨false, 17664143166909466⟩), (true, ⟨false, 17299179507312929⟩), (true, ⟨false, 17207938592413795⟩), (true, ⟨false, 17185128363689011⟩), (true, ⟨false, 17173723249326619⟩), (true, ⟨false, 17168020692145423⟩)], [], (.normalized 12 (.empty [0, 0, 0, 1000000]) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))))

private theorem ok_b0_p40_31 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_31 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_32 : SlimCountTreeJ := .split 1 t_b0_p40_30 t_b0_p40_31

private theorem ok_b0_p40_32 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_32 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_30 ok_b0_p40_31

private def t_b0_p40_33 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18240980], [0, 0, 0, 17288931], [0, 0, 0, 16336882], [0, 0, 0, 15384833], [0, 0, 0, 14432785]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 18162491], [0, 0, 0, 17222727], [0, 0, 0, 16282963], [0, 0, 0, 15343198], [0, 0, 0, 14403434]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)))) .leafJointInward) (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19876252], [0, 0, 0, 17206015], [0, 0, 0, 14535778], [0, 0, 0, 11865541], [0, 0, 0, 9195303]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 5, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 19709899], [0, 0, 0, 17110651], [0, 0, 0, 14511403], [0, 0, 0, 11912156], [0, 0, 0, 9312908]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[(false, ⟨false, 37082929699254871⟩), (false, ⟨false, 36917380905954626⟩), (false, ⟨false, 36834606509304503⟩), (true, ⟨false, 59763334155977558⟩), (true, ⟨false, 59101138982776578⟩), (true, ⟨false, 58770041396176088⟩), (true, ⟨false, 58728654197851026⟩), (true, ⟨false, 58707960598688495⟩)], [], (.normalized 13 (.active ⟨[0, 0, 0, 10224300], [0, 0, 0, 8891869], [0, 0, 0, 7559437], [0, 0, 0, 6227005], [0, 0, 0, 4894573]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))) .leafJointInward)

private theorem ok_b0_p40_33 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_33 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_34 : SlimCountTreeJ := .split 2 t_b0_p40_32 t_b0_p40_33

private theorem ok_b0_p40_34 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_34 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_32 ok_b0_p40_33

private def t_b0_p40_35 : SlimCountTreeJ := .split 3 t_b0_p40_29 t_b0_p40_34

private theorem ok_b0_p40_35 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_35 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_29 ok_b0_p40_34

private def t_b0_p40_36 : SlimCountTreeJ := .split 1 t_b0_p40_28 t_b0_p40_35

private theorem ok_b0_p40_36 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_36 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_28 ok_b0_p40_35

private def t_b0_p40_37 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.split 3 (.split 0 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [8], 2, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 5922263], [0, 0, 0, 7616516], [0, 0, 0, 9902620], [0, 0, 0, 12188725], [0, 0, 0, 14474829]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [8], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8368414], [0, 0, 0, 10700938], [0, 0, 0, 13918741], [0, 0, 0, 17136544], [0, 0, 0, 20354347]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_b0_p40_37 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_37 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_38 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 2597248], [0, 0, 0, 3250857], [0, 0, 0, 4187245], [0, 0, 0, 5123634], [0, 0, 0, 6060022]⟩) (.active ⟨[0, 0, 0, 752613], [0, 0, 0, 99005], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8656658], [0, 0, 0, 11245434], [0, 0, 0, 14483236], [0, 0, 0, 17721039], [0, 0, 0, 20958841]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3407776], [0, 0, 0, 4246685], [0, 0, 0, 5473045], [0, 0, 0, 6699405], [0, 0, 0, 7925765]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 8623039], [0, 0, 0, 11142947], [0, 0, 0, 14360750], [0, 0, 0, 17578553], [0, 0, 0, 20796356]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩)))

private theorem ok_b0_p40_38 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_38 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_39 : SlimCountTreeJ := .split 1 t_b0_p40_37 t_b0_p40_38

private theorem ok_b0_p40_39 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_39 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_37 ok_b0_p40_38

private def t_b0_p40_40 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_b0_p40_40 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_40 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_41 : SlimCountTreeJ := .split 3 t_b0_p40_39 t_b0_p40_40

private theorem ok_b0_p40_41 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_41 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_39 ok_b0_p40_40

private def t_b0_p40_42 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4739124], [0, 0, 0, 5878312], [0, 0, 0, 7538081], [0, 0, 0, 9197850], [0, 0, 0, 10857619]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6734312], [0, 0, 0, 7138591], [0, 0, 0, 8281643], [0, 0, 0, 9424696], [0, 0, 0, 10567748]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5690564], [0, 0, 0, 6307555], [0, 0, 0, 6924546], [0, 0, 0, 7541537], [0, 0, 0, 8158528]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩))) (.split 1 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 4714188], [0, 0, 0, 5825170], [0, 0, 0, 7474687], [0, 0, 0, 9124204], [0, 0, 0, 10773721]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 6784877], [0, 0, 0, 7182397], [0, 0, 0, 8318389], [0, 0, 0, 9454381], [0, 0, 0, 10590373]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5641275], [0, 0, 0, 6254455], [0, 0, 0, 6867635], [0, 0, 0, 7480816], [0, 0, 0, 8093996]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 4782380], [0, 0, 0, 5144049], [0, 0, 0, 5505717], [0, 0, 0, 5867386], [0, 0, 0, 6229055]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 5, true⟩)))))

private theorem ok_b0_p40_42 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_42 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_43 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7045109], [0, 0, 0, 7295471], [0, 0, 0, 8438523], [0, 0, 0, 9581575], [0, 0, 0, 10724627]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 3397662], [0, 0, 0, 3761030], [0, 0, 0, 4124398], [0, 0, 0, 4487765], [0, 0, 0, 4851133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4374028], [0, 0, 0, 4843204], [0, 0, 0, 5312380], [0, 0, 0, 5781556], [0, 0, 0, 6250731]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)))) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.split 3 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 7089147], [0, 0, 0, 7336959], [0, 0, 0, 8472951], [0, 0, 0, 9608943], [0, 0, 0, 10744935]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4362909], [0, 0, 0, 4830715], [0, 0, 0, 5298521], [0, 0, 0, 5766327], [0, 0, 0, 6234133]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 4365234], [0, 0, 0, 4831520], [0, 0, 0, 5297806], [0, 0, 0, 5764092], [0, 0, 0, 6230378]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 45957938485213852⟩), (false, ⟨false, 40265514715709679⟩), (false, ⟨false, 38842408773333635⟩), (false, ⟨false, 38664520530536629⟩), (false, ⟨false, 38642284500187003⟩), (false, ⟨false, 38631166485012190⟩), (false, ⟨false, 38625607477424783⟩), (true, ⟨false, 11384847539008346⟩), (true, ⟨false, 5692423769504173⟩), (true, ⟨false, 4269317827128129⟩), (true, ⟨false, 3557764855940107⟩), (true, ⟨false, 3201988370346096⟩), (true, ⟨false, 3024100127549091⟩), (true, ⟨false, 2935156006150588⟩), (true, ⟨false, 2912919975800962⟩), (true, ⟨false, 2907360968213555⟩)], [(false, ⟨false, 38119042911022373⟩), (false, ⟨false, 37865760627821168⟩), (false, ⟨false, 37739119486220565⟩), (false, ⟨false, 37675798915420264⟩), (false, ⟨false, 37644138630020113⟩), (false, ⟨false, 37628308487320038⟩), (false, ⟨false, 37620393415970000⟩), (false, ⟨false, 37616435880294981⟩), (false, ⟨false, 37614457112457472⟩), (false, ⟨false, 37613467728538717⟩), (true, ⟨false, 2896004089431470⟩), (true, ⟨false, 2893164869735949⟩), (false, ⟨false, 37565961841314760⟩), (false, ⟨false, 37554085369508771⟩), (false, ⟨false, 37548147133605776⟩), (false, ⟨false, 37545178015654279⟩), (false, ⟨false, 37543693456678530⟩), (false, ⟨false, 37542951177190656⟩), (true, ⟨false, 2881863444463542⟩), (true, ⟨false, 2876212731827339⟩), (true, ⟨false, 2873387375509237⟩), (true, ⟨false, 2872681036429711⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 5809364], [0, 0, 0, 6422545], [0, 0, 0, 7035725], [0, 0, 0, 7648905], [0, 0, 0, 8262085]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3698088], [0, 0, 0, 4593937], [0, 0, 0, 5820297], [0, 0, 0, 7046657], [0, 0, 0, 8273017]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩)) .leafJointInward)))

private theorem ok_b0_p40_43 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_43 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_44 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 15)⟩, [], [4], 3, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [4], 4, true⟩))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 17)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_b0_p40_44 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_44 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_45 : SlimCountTreeJ := .split 3 t_b0_p40_43 t_b0_p40_44

private theorem ok_b0_p40_45 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_45 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨4, 8⟩, uShiftU := ⟨5, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨5, 8⟩, uShiftU := ⟨6, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_43 ok_b0_p40_44

private def t_b0_p40_46 : SlimCountTreeJ := .split 1 t_b0_p40_42 t_b0_p40_45

private theorem ok_b0_p40_46 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_46 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_42 ok_b0_p40_45

private def t_b0_p40_47 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 0 (.leaf ⟨⟨[(false, ⟨false, 65956541305050986⟩), (false, ⟨false, 63600950544156308⟩), (false, ⟨false, 63306501699044473⟩), (false, ⟨false, 63232889487766514⟩), (false, ⟨false, 63214486434947024⟩), (true, ⟨false, 86030194885205608⟩), (true, ⟨false, 83674604124310930⟩), (true, ⟨false, 82496808743863591⟩), (true, ⟨false, 82423196532585632⟩), (true, ⟨false, 82404793479766142⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 3513711], [0, 0, 0, 4627532], [0, 0, 0, 5861514], [0, 0, 0, 7095497], [0, 0, 0, 8329479]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4, 6], 5, true⟩) (.leaf ⟨⟨[], [], (.normalized 14 (.active ⟨[0, 0, 0, 3435224], [0, 0, 0, 4477920], [0, 0, 0, 5704280], [0, 0, 0, 6930640], [0, 0, 0, 8157001]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 5, true⟩)) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩))) .leafJointInward)

private theorem ok_b0_p40_47 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_47 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_48 : SlimCountTreeJ := .split 2 t_b0_p40_46 t_b0_p40_47

private theorem ok_b0_p40_48 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_48 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_46 ok_b0_p40_47

private def t_b0_p40_49 : SlimCountTreeJ :=
  (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 20)⟩, [], [4], 5, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) .leafJointInward))

private theorem ok_b0_p40_49 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_49 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_50 : SlimCountTreeJ := .split 3 t_b0_p40_48 t_b0_p40_49

private theorem ok_b0_p40_50 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_50 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_48 ok_b0_p40_49

private def t_b0_p40_51 : SlimCountTreeJ := .split 1 t_b0_p40_41 t_b0_p40_50

private theorem ok_b0_p40_51 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_51 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_41 ok_b0_p40_50

private def t_b0_p40_52 : SlimCountTreeJ := .split 3 t_b0_p40_36 t_b0_p40_51

private theorem ok_b0_p40_52 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_52 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_36 ok_b0_p40_51

private def t_b0_p40_53 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_53 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 2000000⟩, lamU := ⟨608114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_53 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_54 : SlimCountTreeJ := .split 1 t_b0_p40_52 t_b0_p40_53

private theorem ok_b0_p40_54 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 5
      spec_b0_p40.rootBoxShift t_b0_p40_54 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 2000000⟩, lamU := ⟨608114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_52 ok_b0_p40_53

private def t_b0_p40_55 : SlimCountTreeJ :=
  (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p40_55 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_55 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_56 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23215773], [0, 0, 0, 19968906], [0, 0, 0, 16722040], [0, 0, 0, 13475173], [0, 0, 0, 10228306]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.split 0 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [10], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 11702285], [0, 0, 0, 10561271], [0, 0, 0, 9420257], [0, 0, 0, 8279243], [0, 0, 0, 7138229]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [10], 4, true⟩))) (.split 3 (.split 0 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23244054], [0, 0, 0, 21623353], [0, 0, 0, 20002652], [0, 0, 0, 18381951], [0, 0, 0, 16761250]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[(false, ⟨false, 99248425746385302⟩), (false, ⟨false, 97476132429485564⟩), (false, ⟨false, 97254595764873096⟩), (false, ⟨false, 97143827432566862⟩), (false, ⟨false, 97088443266413745⟩), (false, ⟨false, 97060751183337187⟩), (true, ⟨false, 99248425746385302⟩), (true, ⟨false, 97476132429485564⟩), (true, ⟨false, 97254595764873096⟩), (true, ⟨false, 97143827432566862⟩), (true, ⟨false, 97088443266413745⟩), (true, ⟨false, 97060751183337187⟩)], [], (.normalized 11 (.active ⟨[0, 0, 0, 23630039], [0, 0, 0, 22014025], [0, 0, 0, 20398011], [0, 0, 0, 18781997], [0, 0, 0, 17165983]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [8], 3, true⟩)) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p40_56 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_56 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_57 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 25716880], [0, 0, 0, 23424375], [0, 0, 0, 21131871], [0, 0, 0, 18839366], [0, 0, 0, 16546861]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 30177603], [0, 0, 0, 28554170], [0, 0, 0, 26930736], [0, 0, 0, 25307303], [0, 0, 0, 23683869]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 4, true⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, false⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21334934], [0, 0, 0, 20194122], [0, 0, 0, 19053309], [0, 0, 0, 17912496], [0, 0, 0, 16771683]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))))))

private theorem ok_b0_p40_57 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_57 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_58 : SlimCountTreeJ :=
  (.slim (.split 0 (.split 2 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 10)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩))) (.split 2 (.leaf ⟨⟨[], [], (.normalized 11 (.active ⟨[0, 0, 0, 23735067], [0, 0, 0, 20503608], [0, 0, 0, 17272149], [0, 0, 0, 14040690], [0, 0, 0, 10809231]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p40_58 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_58 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_59 : SlimCountTreeJ := .split 3 t_b0_p40_57 t_b0_p40_58

private theorem ok_b0_p40_59 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_59 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 8⟩, uShiftU := ⟨3, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 8⟩, uShiftU := ⟨4, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_57 ok_b0_p40_58

private def t_b0_p40_60 : SlimCountTreeJ := .split 1 t_b0_p40_56 t_b0_p40_59

private theorem ok_b0_p40_60 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_60 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 8000000⟩, lamU := ⟨304057, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 8000000⟩, lamU := ⟨608114, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_56 ok_b0_p40_59

private def t_b0_p40_61 : SlimCountTreeJ := .split 3 t_b0_p40_55 t_b0_p40_60

private theorem ok_b0_p40_61 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_61 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_55 ok_b0_p40_60

private def t_b0_p40_62 : SlimCountTreeJ :=
  (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 0 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))) (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩))))))

private theorem ok_b0_p40_62 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_62 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_63 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[(false, ⟨false, 51314535739306116⟩), (false, ⟨false, 50268195439737327⟩), (false, ⟨false, 49745025289952933⟩), (false, ⟨false, 49614232752506834⟩), (false, ⟨false, 49606058218916452⟩), (true, ⟨false, 16741444793100610⟩), (true, ⟨false, 12556083594825457⟩), (true, ⟨false, 12032913445041063⟩), (true, ⟨false, 11771328370148866⟩), (true, ⟨false, 11640535832702767⟩), (true, ⟨false, 11575139563979718⟩), (true, ⟨false, 11558790496798955⟩)], [(false, ⟨false, 49488613162098397⟩), (false, ⟨false, 49429890633689370⟩), (false, ⟨false, 49400529369484856⟩), (false, ⟨false, 49385848737382599⟩), (false, ⟨false, 49378508421331471⟩), (false, ⟨false, 49374838263305907⟩), (false, ⟨false, 49371224555464818⟩)], (.normalized 13 (.active ⟨[0, 0, 0, 33210231], [0, 0, 0, 31553713], [0, 0, 0, 29897196], [0, 0, 0, 28240679], [0, 0, 0, 26584161]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward)))

private theorem ok_b0_p40_63 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_63 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_64 : SlimCountTreeJ :=
  (.split 0 (.split 2 (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 1, true⟩)) .leafJointInward) .leafJointInward) (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩))) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩))) .leafJointInward)))

private theorem ok_b0_p40_64 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_64 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_65 : SlimCountTreeJ := .split 3 t_b0_p40_63 t_b0_p40_64

private theorem ok_b0_p40_65 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_65 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 8⟩, uShiftU := ⟨1, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 8⟩, uShiftU := ⟨2, 8⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_63 ok_b0_p40_64

private def t_b0_p40_66 : SlimCountTreeJ := .split 1 t_b0_p40_62 t_b0_p40_65

private theorem ok_b0_p40_66 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_66 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_62 ok_b0_p40_65

private def t_b0_p40_67 : SlimCountTreeJ :=
  (.split 1 (.split 3 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) (.split 0 (.split 1 (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)) .leafJointInward) (.slim (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩)))))) .leafJointInward)

private theorem ok_b0_p40_67 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_67 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_68 : SlimCountTreeJ := .split 2 t_b0_p40_66 t_b0_p40_67

private theorem ok_b0_p40_68 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_68 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_66 ok_b0_p40_67

private def t_b0_p40_69 : SlimCountTreeJ :=
  (.slim (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 4, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 26503258], [0, 0, 0, 24210753], [0, 0, 0, 21918248], [0, 0, 0, 19625743], [0, 0, 0, 17333239]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩)) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [6], 3, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 26510432], [0, 0, 0, 24228807], [0, 0, 0, 21947181], [0, 0, 0, 19665555], [0, 0, 0, 17383929]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12473216], [0, 0, 0, 10808800], [0, 0, 0, 9144385], [0, 0, 0, 7479969], [0, 0, 0, 5815553]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [4], 2, true⟩)))))

private theorem ok_b0_p40_69 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_69 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_70 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 11)⟩, [], [4], 3, true⟩)) .leafJointInward) (.split 2 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [4], 2, true⟩)) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 4, true⟩)) .leafJointInward))) (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17630192], [0, 0, 0, 15337687], [0, 0, 0, 13045183], [0, 0, 0, 10752678], [0, 0, 0, 8460173]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 17661632], [0, 0, 0, 15380006], [0, 0, 0, 13098380], [0, 0, 0, 10816754], [0, 0, 0, 8535129]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 4, true⟩))))

private theorem ok_b0_p40_70 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_70 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_71 : SlimCountTreeJ := .split 1 t_b0_p40_69 t_b0_p40_70

private theorem ok_b0_p40_71 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_71 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_69 ok_b0_p40_70

private def t_b0_p40_72 : SlimCountTreeJ :=
  (.split 3 (.split 0 (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 1, true⟩) (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 21482782], [0, 0, 0, 20336529], [0, 0, 0, 19190277], [0, 0, 0, 18044025], [0, 0, 0, 16897772]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) .leafJointInward) (.split 1 (.slim (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [4], 2, true⟩) (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 15616347], [0, 0, 0, 14788089], [0, 0, 0, 13959830], [0, 0, 0, 13131571], [0, 0, 0, 12303313]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩))) (.split 3 (.split 0 .leafJointInward (.split 2 (.slim (.leaf ⟨⟨[], [], (.normalized 12 (.active ⟨[0, 0, 0, 26386834], [0, 0, 0, 25245820], [0, 0, 0, 24104806], [0, 0, 0, 22963792], [0, 0, 0, 21822779]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[(false, ⟨false, 56413301319038483⟩), (false, ⟨false, 55909611128689925⟩), (false, ⟨false, 55657766033515646⟩), (false, ⟨false, 55531843485928506⟩), (false, ⟨false, 55468882212134936⟩), (false, ⟨false, 55437401575238151⟩), (true, ⟨false, 79150056259343754⟩), (true, ⟨false, 78646366068995196⟩), (true, ⟨false, 78520443521408056⟩), (true, ⟨false, 78488962884511271⟩)], [], (.normalized 14 (.active ⟨[0, 0, 0, 11744393], [0, 0, 0, 11128610], [0, 0, 0, 10512828], [0, 0, 0, 9897046], [0, 0, 0, 9281263]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 4, true⟩))))) (.slim (.split 0 (.leaf ⟨⟨[], [], (.normalized 13 (.active ⟨[0, 0, 0, 12322065], [0, 0, 0, 10657649], [0, 0, 0, 8993234], [0, 0, 0, 7328818], [0, 0, 0, 5664402]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [6], 3, true⟩) (.split 1 (.leaf ⟨⟨[], [], (.coupledZero 12)⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], (.coupledZero 13)⟩, [], [6], 3, true⟩)))))

private theorem ok_b0_p40_72 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_72 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_73 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_73 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_73 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_74 : SlimCountTreeJ := .split 1 t_b0_p40_72 t_b0_p40_73

private theorem ok_b0_p40_74 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_74 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨608114, 8000000⟩, lamU := ⟨912171, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨912171, 8000000⟩, lamU := ⟨1216228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_72 ok_b0_p40_73

private def t_b0_p40_75 : SlimCountTreeJ := .split 2 t_b0_p40_71 t_b0_p40_74

private theorem ok_b0_p40_75 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_75 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_71 ok_b0_p40_74

private def t_b0_p40_76 : SlimCountTreeJ := .split 3 t_b0_p40_68 t_b0_p40_75

private theorem ok_b0_p40_76 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_76 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_68 ok_b0_p40_75

private def t_b0_p40_77 : SlimCountTreeJ := .split 1 t_b0_p40_61 t_b0_p40_76

private theorem ok_b0_p40_77 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_77 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨304057, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 4000000⟩, lamU := ⟨608114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_61 ok_b0_p40_76

private def t_b0_p40_78 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 1, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.coupledZero 16)⟩, [], [6], 4, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.split 3 (.split 2 (.slim (.split 1 (.leaf ⟨⟨[], [], (.normalized 16 (.active ⟨[0, 0, 0, 2574426], [0, 0, 0, 3009879], [0, 0, 0, 4318377], [0, 0, 0, 5626874], [0, 0, 0, 6935372]⟩) (.active ⟨[0, 0, 0, 702558], [0, 0, 0, 267106], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.split 3 (.leaf ⟨⟨[], [], (.normalized 15 (.active ⟨[0, 0, 0, 3515302], [0, 0, 0, 3167093], [0, 0, 0, 4014043], [0, 0, 0, 4860993], [0, 0, 0, 5707943]⟩) (.active ⟨[0, 0, 0, 0], [0, 0, 0, 57239], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]⟩))⟩, [], [4], 3, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [4], 3, true⟩)))) (.split 1 (.slim (.leaf ⟨⟨[], [], (.coupledZero 14)⟩, [], [4], 3, true⟩)) .leafJointInward)) (.slim (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))))

private theorem ok_b0_p40_78 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_78 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_79 : SlimCountTreeJ := .split 3 t_b0_p40_77 t_b0_p40_78

private theorem ok_b0_p40_79 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_79 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_77 ok_b0_p40_78

private def t_b0_p40_80 : SlimCountTreeJ :=
  .leafJointInward

private theorem ok_b0_p40_80 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 2000000⟩, lamU := ⟨608114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ } t_b0_p40_80 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_81 : SlimCountTreeJ := .split 1 t_b0_p40_79 t_b0_p40_80

private theorem ok_b0_p40_81 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 6
      spec_b0_p40.rootBoxShift t_b0_p40_81 = true :=
  checkJointSubtreeFast_split_non0 (lBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨304057, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ }) (rBox := { pL := ⟨40, 100⟩, pU := ⟨41, 100⟩, lamL := ⟨304057, 2000000⟩, lamU := ⟨608114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 1000000⟩, a0U := ⟨104941, 1000000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_b0_p40_79 ok_b0_p40_80

private def t_b0_p40_82 : SlimCountTreeJ :=
  (.split 1 (.slim (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [6], 2, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhaseResource⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) .leafJointInward)

private theorem ok_b0_p40_82 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 7
      spec_b0_p40.rootBoxShift t_b0_p40_82 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_83 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_83 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 8
      spec_b0_p40.rootBoxShift t_b0_p40_83 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_84 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_84 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 9
      spec_b0_p40.rootBoxShift t_b0_p40_84 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_85 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_85 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 10
      spec_b0_p40.rootBoxShift t_b0_p40_85 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_86 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_86 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 11
      spec_b0_p40.rootBoxShift t_b0_p40_86 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_87 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_87 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 12
      spec_b0_p40.rootBoxShift t_b0_p40_87 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_88 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_88 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 13
      spec_b0_p40.rootBoxShift t_b0_p40_88 = true := by
  prawitz_kernel_rfl

private def t_b0_p40_89 : SlimCountTreeJ :=
  (.slim (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))

private theorem ok_b0_p40_89 :
    checkJointSubtreeFast sqN_b0_p40 rc0_b0_p40 spec_b0_p40 14
      spec_b0_p40.rootBoxShift t_b0_p40_89 = true := by
  prawitz_kernel_rfl

private def roots_b0_p40 : List SlimCountTreeJ :=
  [t_b0_p40_1, t_b0_p40_2, t_b0_p40_3, t_b0_p40_4, t_b0_p40_5, t_b0_p40_54, t_b0_p40_81, t_b0_p40_82, t_b0_p40_83, t_b0_p40_84, t_b0_p40_85, t_b0_p40_86, t_b0_p40_87, t_b0_p40_88, t_b0_p40_89]

private theorem roots_b0_p40_ok :
    checkJointCountForestFast spec_b0_p40 roots_b0_p40 = true :=
  checkJointCountForestFast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_b0_p40_eq rc0_b0_p40_eq
    (checkJointRootsFast_cons (k := 0) (k1 := 1) (by decide) rfl ok_b0_p40_1
    (checkJointRootsFast_cons (k := 1) (k1 := 2) (by decide) rfl ok_b0_p40_2
    (checkJointRootsFast_cons (k := 2) (k1 := 3) (by decide) rfl ok_b0_p40_3
    (checkJointRootsFast_cons (k := 3) (k1 := 4) (by decide) rfl ok_b0_p40_4
    (checkJointRootsFast_cons (k := 4) (k1 := 5) (by decide) rfl ok_b0_p40_5
    (checkJointRootsFast_cons (k := 5) (k1 := 6) (by decide) rfl ok_b0_p40_54
    (checkJointRootsFast_cons (k := 6) (k1 := 7) (by decide) rfl ok_b0_p40_81
    (checkJointRootsFast_cons (k := 7) (k1 := 8) (by decide) rfl ok_b0_p40_82
    (checkJointRootsFast_cons (k := 8) (k1 := 9) (by decide) rfl ok_b0_p40_83
    (checkJointRootsFast_cons (k := 9) (k1 := 10) (by decide) rfl ok_b0_p40_84
    (checkJointRootsFast_cons (k := 10) (k1 := 11) (by decide) rfl ok_b0_p40_85
    (checkJointRootsFast_cons (k := 11) (k1 := 12) (by decide) rfl ok_b0_p40_86
    (checkJointRootsFast_cons (k := 12) (k1 := 13) (by decide) rfl ok_b0_p40_87
    (checkJointRootsFast_cons (k := 13) (k1 := 14) (by decide) rfl ok_b0_p40_88
    (checkJointRootsFast_cons (k := 14) (k1 := 15) (by decide) rfl ok_b0_p40_89
    (by decide))))))))))))))))

theorem b0_p40_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_b0_p40 P H) :
    Real.sqrt (spec_b0_p40.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_b0_p40.n H - gaussianCDF (H / Real.sqrt (spec_b0_p40.n : ℝ))) <
      esseenConstant :=
  checkJointCountForestFast_lt_esseenConstant hyp (by prawitz_kernel_rfl) roots_b0_p40_ok

end BerryEsseen.Data.Finite12To14.N14

end
