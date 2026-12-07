module

public import BerryEsseen.Certificates.CompactCount10To11Certs
public import BerryEsseen.Certificates.FiniteCountScalarExt

public section
noncomputable section

open MeasureTheory BerryEsseen.FiniteCountFast BerryEsseen.CompactCount10To11

namespace BerryEsseen.Data.Compact10To11.N11

@[expose] def spec_bn_p51 : FiniteCountSpec :=
  { n := 11, scoreCap := ⟨40973218, 100000000⟩,
    pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    lamMax := ⟨432557, 1000000⟩, d0 := ⟨78277, 500000⟩,
    rhoLo := ⟨11, 10⟩, rhoHi := ⟨23, 20⟩,
    rNeg := ⟨2, 1⟩, rPos := ⟨2, 1⟩,
    outer0 := ⟨531269, 1000000⟩, outer1 := ⟨561269, 1000000⟩,
    hMinus := ⟨1745537, 1000000⟩, hPlus := ⟨1745537, 1000000⟩,
    dCap := ⟨653677, 500000⟩,
    bCharge := ⟨90639, 500000⟩, gCharge := ⟨7192889, 1000000⟩, hCharge := ⟨2603301, 1000000⟩,
    gapA := ⟨135739, 200000⟩, gapB := ⟨621627, 1000000⟩,
    quads := [
    { a := ⟨false, 958897, 1000000⟩, fPlus := ⟨false, 0, 1⟩, fMinus := ⟨false, 0, 1⟩, qBudget := ⟨1, 1000⟩ }
  ],
    thetaHiOpt := none,
    betaOpt := (some (⟨true, 57471, 500000⟩, ⟨false, 477, 8000⟩)),
    useAlloc := true }

private def specTight_bn_p51 : FiniteCountSpec :=
  { spec_bn_p51 with rhoLo := ⟨11, 10⟩, thetaHiOpt := (some ⟨72496442, 1000000000⟩) }

private theorem tight_bn_p51_ok :
    checkScalarTightSpec spec_bn_p51 ⟨1000600140, 1000000000⟩ ⟨11, 10⟩
      (some ⟨72496442, 1000000000⟩) [⟨20580815, 1000000000⟩, ⟨19569166, 1000000000⟩, ⟨19512643, 1000000000⟩, ⟨19509479, 1000000000⟩] = true := by
  decide +kernel

private def sqN_bn_p51 : Option DInterval := some ⟨⟨false, 3823808043512916013⟩, ⟨false, 3823808043512916014⟩⟩

private theorem sqN_bn_p51_eq :
    sqN_bn_p51 = sqrtCheckedF (DInterval.ofNat specTight_bn_p51.n) := by
  prawitz_kernel_eq_rfl

private def rc0_bn_p51 : ProbSlabCache :=
  { n := 11, pL := ⟨51, 100⟩, pU := ⟨52, 100⟩,
    massTbl := [(⟨false, 359296801405807⟩, ⟨false, 450771676607583⟩), (⟨false, 4281620216752538⟩, ⟨false, 5160875726058239⟩), (⟨false, 23192109507409590⟩, ⟨false, 26857618574384730⟩), (⟨false, 75374355899081250⟩, ⟨false, 83861543711854260⟩), (⟨false, 163311104448009210⟩, ⟨false, 174568927726717260⟩), (⟨false, 247688508412814238⟩, ⟨false, 254371866116073552⟩), (⟨false, 264754391263667844⟩, ⟨false, 268329217447216002⟩), (⟨false, 196829066391356520⟩, ⟨false, 207635703977012190⟩), (⟨false, 102431452917950805⟩, ⟨false, 112469339654215005⟩), (⟨false, 35537442849084990⟩, ⟨false, 40613928208466525⟩), (⟨false, 7397590144095239⟩, ⟨false, 8799684445167748⟩), (⟨false, 699957508996025⟩, ⟨false, 866635589296824⟩)],
    cumHiTbl := [⟨false, 450771676607583⟩, ⟨false, 5611647402665822⟩, ⟨false, 32469265977050552⟩, ⟨false, 116330809688904812⟩, ⟨false, 290899737415622072⟩, ⟨false, 545271603531695624⟩, ⟨false, 810025994795363930⟩, ⟨false, 1006855061186720780⟩, ⟨false, 1109286514104671750⟩, ⟨false, 1144823956953756795⟩, ⟨false, 1152221547097852056⟩, ⟨false, 1152921504606848082⟩],
    cdfMidTbl := [⟨⟨false, 402678891550633⟩, ⟨false, 402678891550635⟩⟩, ⟨⟨false, 5106134398013181⟩, ⟨false, 5106134398013205⟩⟩, ⟨⟨false, 30078088891087561⟩, ⟨false, 30078088891087640⟩⟩, ⟨⟨false, 109627923307169866⟩, ⟨false, 109627923307170110⟩⟩, ⟨⟨false, 278568808768128136⟩, ⟨false, 278568808768128710⟩⟩, ⟨⟨false, 529715980762666186⟩, ⟨false, 529715980762667222⟩⟩, ⟨⟨false, 796398029375423194⟩, ⟨false, 796398029375424692⟩⟩, ⟨⟨false, 998667918971255164⟩, ⟨false, 998667918971256992⟩⟩, ⟨⟨false, 1106058633550485499⟩, ⟨false, 1106058633550487492⟩⟩, ⟨⟨false, 1144069779947945009⟩, ⟨false, 1144069779947947112⟩⟩, ⟨⟨false, 1152142250213797243⟩, ⟨false, 1152142250213799357⟩⟩, ⟨⟨false, 1152921504606845771⟩, ⟨false, 1152921504606847887⟩⟩] }

private theorem rc0_bn_p51_eq :
    rc0_bn_p51 = buildProbSlabCache specTight_bn_p51.n
      specTight_bn_p51.rootBoxShift.pL specTight_bn_p51.rootBoxShift.pU := by
  prawitz_kernel_eq_rfl

private def t_bn_p51_1 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_1 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 0
      specTight_bn_p51.rootBoxShift t_bn_p51_1 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_2 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_2 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 1
      specTight_bn_p51.rootBoxShift t_bn_p51_2 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_3 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_3 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 2
      specTight_bn_p51.rootBoxShift t_bn_p51_3 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_4 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_4 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 3
      specTight_bn_p51.rootBoxShift t_bn_p51_4 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_5 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_5 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 4
      specTight_bn_p51.rootBoxShift t_bn_p51_5 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_6 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p51_6 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_6 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_7 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87492442017940220⟩), (true, ⟨false, 55576483956865884⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 78025771453618701⟩), (true, ⟨false, 41085754587047227⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 2 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 20143479741938883⟩), (true, ⟨false, 70211458875092457⟩)], [(true, ⟨false, 70165547730984550⟩), (true, ⟨false, 70157644240671045⟩), (true, ⟨false, 70156283646288629⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p51_7 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_7 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_8 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87492442017940220⟩), (true, ⟨false, 55576483956865884⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78025771453618701⟩), (true, ⟨false, 41085754587047227⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84235619876711839⟩), (true, ⟨false, 52360581490297256⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74526580318855588⟩), (true, ⟨false, 37719067052248886⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73255110240203199⟩), (true, ⟨false, 101033454501959723⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87492442017940220⟩), (true, ⟨false, 55576483956865884⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 78025771453618701⟩), (true, ⟨false, 41085754587047227⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78025771453618701⟩), (true, ⟨false, 41085754587047227⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84235619876711839⟩), (true, ⟨false, 52360581490297256⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 74526580318855588⟩), (true, ⟨false, 37719067052248886⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74526580318855588⟩), (true, ⟨false, 37719067052248886⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73255110240203199⟩), (true, ⟨false, 101033454501959723⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p51_8 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨865114, 8000000⟩, lamU := ⟨1297671, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_8 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_9 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53622549959811668⟩), (true, ⟨false, 9908043736474065⟩)], [(false, ⟨false, 51330787223847850⟩), (false, ⟨false, 50676019205330591⟩), (false, ⟨false, 50480641635916715⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 53622549959811668⟩), (true, ⟨false, 9908043736474065⟩)], [(false, ⟨false, 51330787223847850⟩), (false, ⟨false, 50676019205330591⟩), (false, ⟨false, 50480641635916715⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p51_9 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_9 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_10 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 20143479741938883⟩), (true, ⟨false, 70211458875092457⟩)], [(true, ⟨false, 70165547730984550⟩), (true, ⟨false, 70157644240671045⟩), (true, ⟨false, 70156283646288629⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 20143479741938883⟩), (true, ⟨false, 70211458875092457⟩)], [(true, ⟨false, 70165547730984550⟩), (true, ⟨false, 70157644240671045⟩), (true, ⟨false, 70156283646288629⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19691372398614162⟩), (true, ⟨false, 31990997917082839⟩)], [(false, ⟨false, 18853915997322553⟩), (true, ⟨false, 31241243643990541⟩), (false, ⟨false, 18396675481971455⟩), (true, ⟨false, 30892010761046582⟩), (false, ⟨false, 18150367861138972⟩), (true, ⟨false, 30712293252303563⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18887287489803037⟩), (true, ⟨false, 67980718703901699⟩)], [(true, ⟨false, 67871436533126551⟩), (true, ⟨false, 67852039238989228⟩), (true, ⟨false, 67848592921690658⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 20143479741938883⟩), (true, ⟨false, 70211458875092457⟩)], [(true, ⟨false, 70165547730984550⟩), (true, ⟨false, 70157644240671045⟩), (true, ⟨false, 70156283646288629⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19691372398614162⟩), (true, ⟨false, 31990997917082839⟩)], [(false, ⟨false, 18853915997322553⟩), (true, ⟨false, 31241243643990541⟩), (false, ⟨false, 18396675481971455⟩), (true, ⟨false, 30892010761046582⟩), (false, ⟨false, 18150367861138972⟩), (true, ⟨false, 30712293252303563⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18887287489803037⟩), (true, ⟨false, 67980718703901699⟩)], [(true, ⟨false, 67871436533126551⟩), (true, ⟨false, 67852039238989228⟩), (true, ⟨false, 67848592921690658⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p51_10 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_10 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_11 : SlimCountTree1011 := .split 2 t_bn_p51_9 t_bn_p51_10

private theorem ok_bn_p51_11 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_11 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_9 ok_bn_p51_10

private def t_bn_p51_12 : SlimCountTree1011 := .split 1 t_bn_p51_8 t_bn_p51_11

private theorem ok_bn_p51_12 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_12 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨865114, 8000000⟩, lamU := ⟨1297671, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_8 ok_bn_p51_11

private def t_bn_p51_13 : SlimCountTree1011 := .split 3 t_bn_p51_7 t_bn_p51_12

private theorem ok_bn_p51_13 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_13 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_7 ok_bn_p51_12

private def t_bn_p51_14 : SlimCountTree1011 := .split 1 t_bn_p51_6 t_bn_p51_13

private theorem ok_bn_p51_14 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_14 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_6 ok_bn_p51_13

private def t_bn_p51_15 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩))

private theorem ok_bn_p51_15 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_15 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_16 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89900757559408210⟩), (true, ⟨false, 58266643702796762⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 86633973559136285⟩), (true, ⟨false, 55050990309706729⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73255110240203199⟩), (true, ⟨false, 101033454501959723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.leaf ⟨⟨[(false, ⟨false, 132573611217429580⟩), (true, ⟨false, 132573611217429580⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.leaf ⟨⟨[(false, ⟨false, 67607866020650054⟩), (true, ⟨false, 26297617209777367⟩)], [(false, ⟨false, 66371101367364138⟩), (false, ⟨false, 66174277562237901⟩), (false, ⟨false, 66142521330941343⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 46694800836094629⟩), (true, ⟨false, 89293518528751484⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 57114137631910474⟩), (true, ⟨false, 94446316487127871⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p51_16 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_16 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_17 : SlimCountTree1011 :=
  (.split 1 (.leaf ⟨⟨[(false, ⟨false, 132573611217429580⟩), (true, ⟨false, 132573611217429580⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], (.coupledZero 24)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))

private theorem ok_bn_p51_17 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_17 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_18 : SlimCountTree1011 := .split 3 t_bn_p51_16 t_bn_p51_17

private theorem ok_bn_p51_18 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_18 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨2, 4⟩, uShiftU := ⟨3, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨3, 4⟩, uShiftU := ⟨4, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_16 ok_bn_p51_17

private def t_bn_p51_19 : SlimCountTree1011 := .split 1 t_bn_p51_15 t_bn_p51_18

private theorem ok_bn_p51_19 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_19 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_15 ok_bn_p51_18

private def t_bn_p51_20 : SlimCountTree1011 := .split 3 t_bn_p51_14 t_bn_p51_19

private theorem ok_bn_p51_20 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_20 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_14 ok_bn_p51_19

private def t_bn_p51_21 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p51_21 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 2000000⟩, lamU := ⟨865114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_21 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_22 : SlimCountTree1011 := .split 1 t_bn_p51_20 t_bn_p51_21

private theorem ok_bn_p51_22 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 5
      specTight_bn_p51.rootBoxShift t_bn_p51_22 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 2000000⟩, lamU := ⟨865114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_20 ok_bn_p51_21

private def t_bn_p51_23 : SlimCountTree1011 :=
  (.split 3 (.split 1 .leafRhoVariance (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))) (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))

private theorem ok_bn_p51_23 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_23 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_24 : SlimCountTree1011 :=
  (.split 3 (.leaf ⟨⟨[(false, ⟨false, 132573611217429580⟩), (true, ⟨false, 132573611217429580⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 87492442017940220⟩), (true, ⟨false, 55576483956865884⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 78025771453618701⟩), (true, ⟨false, 41085754587047227⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.split 2 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 84235619876711839⟩), (true, ⟨false, 52360581490297256⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 74526580318855588⟩), (true, ⟨false, 37719067052248886⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73255110240203199⟩), (true, ⟨false, 101033454501959723⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))))

private theorem ok_bn_p51_24 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨865114, 8000000⟩, lamU := ⟨1297671, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_24 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_25 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53622549959811668⟩), (true, ⟨false, 9908043736474065⟩)], [(false, ⟨false, 51330787223847850⟩), (false, ⟨false, 50676019205330591⟩), (false, ⟨false, 50480641635916715⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 68175149738755328⟩), (true, ⟨false, 27090641748438919⟩)], [(false, ⟨false, 67618419660329394⟩), (false, ⟨false, 67531752544276238⟩), (false, ⟨false, 67518178195413703⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57595543414485479⟩), (true, ⟨false, 13455677459153039⟩)], [(false, ⟨false, 55654204239015917⟩), (false, ⟨false, 55160478192715036⟩), (false, ⟨false, 55030838813096002⟩)], .emptyVarId⟩, [], [], 0, false⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 64693653962330645⟩), (true, ⟨false, 23636207343714724⟩)], [(false, ⟨false, 63856703511043796⟩), (false, ⟨false, 63716746321726910⟩), (false, ⟨false, 63693102145106485⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 53622549959811668⟩), (true, ⟨false, 9908043736474065⟩)], [(false, ⟨false, 51330787223847850⟩), (false, ⟨false, 50676019205330591⟩), (false, ⟨false, 50480641635916715⟩)], .emptyVarId⟩, [], [], 0, false⟩))))

private theorem ok_bn_p51_25 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_25 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_26 : SlimCountTree1011 :=
  (.split 3 (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 17706149838202315⟩), (true, ⟨false, 68044519792217556⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 10399819415319798⟩), (true, ⟨false, 62852862531106631⟩)], [(true, ⟨false, 62244151872219195⟩), (true, ⟨false, 62106652662325769⟩), (true, ⟨false, 62075346343001436⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 17112025124067619⟩), (true, ⟨false, 66910412880135544⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 9854875443908820⟩), (true, ⟨false, 61748329904628112⟩)], [(true, ⟨false, 61108182111751943⟩), (true, ⟨false, 60960749956550215⟩), (true, ⟨false, 60926501077831752⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19691372398614162⟩), (true, ⟨false, 31990997917082839⟩)], [(false, ⟨false, 18853915997322553⟩), (true, ⟨false, 31241243643990541⟩), (false, ⟨false, 18396675481971455⟩), (true, ⟨false, 30892010761046582⟩), (false, ⟨false, 18150367861138972⟩), (true, ⟨false, 30712293252303563⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.split 0 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 16475125480039584⟩), (true, ⟨false, 65726358869184066⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 9266921639612138⟩), (true, ⟨false, 60594596049767082⟩)], [(true, ⟨false, 59918711878558936⟩), (true, ⟨false, 59759714238335967⟩), (true, ⟨false, 59721955552780909⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 15795802840266057⟩), (true, ⟨false, 64500845204962218⟩)], [(true, ⟨false, 64493563945387652⟩), (true, ⟨false, 64492187297862238⟩), (true, ⟨false, 64491925324170656⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 8636307988873527⟩), (true, ⟨false, 59390730818100838⟩)], [(true, ⟨false, 58674797539873539⟩), (true, ⟨false, 58502426492419148⟩), (true, ⟨false, 58460493768590699⟩)], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩))))) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))))

private theorem ok_bn_p51_26 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_26 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_27 : SlimCountTree1011 := .split 2 t_bn_p51_25 t_bn_p51_26

private theorem ok_bn_p51_27 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_27 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 2⟩, alU := ⟨1, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨1, 2⟩, alU := ⟨2, 2⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_25 ok_bn_p51_26

private def t_bn_p51_28 : SlimCountTree1011 := .split 1 t_bn_p51_24 t_bn_p51_27

private theorem ok_bn_p51_28 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_28 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨865114, 8000000⟩, lamU := ⟨1297671, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨1297671, 8000000⟩, lamU := ⟨1730228, 8000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_24 ok_bn_p51_27

private def t_bn_p51_29 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 0 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 89900757559408210⟩), (true, ⟨false, 58266643702796762⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 74653469824271926⟩), (true, ⟨false, 103231822966080673⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 65901454168788991⟩), (true, ⟨false, 99351090371818677⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 86633973559136285⟩), (true, ⟨false, 55050990309706729⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 1 (.leaf ⟨⟨[(false, ⟨false, 73255110240203199⟩), (true, ⟨false, 101033454501959723⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 64020703309881482⟩), (true, ⟨false, 96872236242323390⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[(false, ⟨false, 132573611217429580⟩), (true, ⟨false, 132573611217429580⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 71073344123399297⟩), (true, ⟨false, 29758058966338182⟩)], [(false, ⟨false, 70123427913544476⟩), (false, ⟨false, 69981961832611030⟩), (false, ⟨false, 69960695848839307⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 67607866020650054⟩), (true, ⟨false, 26297617209777367⟩)], [(false, ⟨false, 66371101367364138⟩), (false, ⟨false, 66174277562237901⟩), (false, ⟨false, 66142521330941343⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩))) (.split 3 (.split 0 (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 22243815707783092⟩), (true, ⟨false, 35192403211203323⟩)], [(false, ⟨false, 22068964036746841⟩), (false, ⟨false, 22025758187522789⟩), (false, ⟨false, 22014987159568001⟩)], .emptyVarId⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 20143479741938883⟩), (true, ⟨false, 70211458875092457⟩)], [(true, ⟨false, 70165547730984550⟩), (true, ⟨false, 70157644240671045⟩), (true, ⟨false, 70156283646288629⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 56202046184725659⟩), (true, ⟨false, 94529754913193086⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 5674508078782501⟩), (true, ⟨false, 59851489801387372⟩)], [(true, ⟨false, 58302418020503159⟩), (false, ⟨false, 5386870335045825⟩), (true, ⟨false, 57879432484568861⟩), (false, ⟨false, 5274336058649298⟩), (true, ⟨false, 57761175567830468⟩)], .emptyVarId⟩, [], [], 0, false⟩))) (.split 1 (.split 3 (.split 2 (.leaf ⟨⟨[(false, ⟨false, 19691372398614162⟩), (true, ⟨false, 31990997917082839⟩)], [(false, ⟨false, 18853915997322553⟩), (true, ⟨false, 31241243643990541⟩), (false, ⟨false, 18396675481971455⟩), (true, ⟨false, 30892010761046582⟩), (false, ⟨false, 18150367861138972⟩), (true, ⟨false, 30712293252303563⟩)], .emptyRhoUpper⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 18887287489803037⟩), (true, ⟨false, 67980718703901699⟩)], [(true, ⟨false, 67871436533126551⟩), (true, ⟨false, 67852039238989228⟩), (true, ⟨false, 67848592921690658⟩)], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.leaf ⟨⟨[(false, ⟨false, 54470506253124802⟩), (true, ⟨false, 92108585501268132⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)) (.split 2 (.leaf ⟨⟨[], [], .emptySharpGap⟩, [], [], 0, false⟩) (.leaf ⟨⟨[(false, ⟨false, 4596959759206241⟩), (true, ⟨false, 57534380848490762⟩)], [(false, ⟨false, 4428947249086019⟩), (true, ⟨false, 55926870591175273⟩), (false, ⟨false, 3990251377155470⟩), (true, ⟨false, 55466402048226639⟩), (false, ⟨false, 3861231184230237⟩), (true, ⟨false, 55330984589785203⟩)], .emptyVarId⟩, [], [], 0, false⟩)))) (.split 0 (.leaf ⟨⟨[(false, ⟨false, 58879324972031339⟩), (true, ⟨false, 96886077356981969⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 57114137631910474⟩), (true, ⟨false, 94446316487127871⟩)], [], (.coupledZero 16)⟩, [], [2, 3, 4, 6, 8], 11, true⟩)))))

private theorem ok_bn_p51_29 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_29 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_30 : SlimCountTree1011 := .split 3 t_bn_p51_28 t_bn_p51_29

private theorem ok_bn_p51_30 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_30 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 4⟩, uShiftU := ⟨1, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 4⟩, uShiftU := ⟨2, 4⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_28 ok_bn_p51_29

private def t_bn_p51_31 : SlimCountTree1011 := .split 1 t_bn_p51_23 t_bn_p51_30

private theorem ok_bn_p51_31 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_31 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 4000000⟩, lamU := ⟨432557, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 4000000⟩, lamU := ⟨865114, 4000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_23 ok_bn_p51_30

private def t_bn_p51_32 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 132573611217429580⟩), (true, ⟨false, 132573611217429580⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 2 (.split 3 (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩)))

private theorem ok_bn_p51_32 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_32 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_33 : SlimCountTree1011 := .split 3 t_bn_p51_31 t_bn_p51_32

private theorem ok_bn_p51_33 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_33 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 2⟩, uShiftU := ⟨1, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨1, 2⟩, uShiftU := ⟨2, 2⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_31 ok_bn_p51_32

private def t_bn_p51_34 : SlimCountTree1011 :=
  .leafJointInward

private theorem ok_bn_p51_34 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 2000000⟩, lamU := ⟨865114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ } t_bn_p51_34 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_35 : SlimCountTree1011 := .split 1 t_bn_p51_33 t_bn_p51_34

private theorem ok_bn_p51_35 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 6
      specTight_bn_p51.rootBoxShift t_bn_p51_35 = true :=
  checkSlimSubtree1011Fast_split_non0 (lBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨0, 2000000⟩, lamU := ⟨432557, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ }) (rBox := { pL := ⟨51, 100⟩, pU := ⟨52, 100⟩, lamL := ⟨432557, 2000000⟩, lamU := ⟨865114, 2000000⟩, alL := ⟨0, 1⟩, alU := ⟨1, 1⟩, uShiftL := ⟨0, 1⟩, uShiftU := ⟨1, 1⟩, a0L := ⟨0, 500000⟩, a0U := ⟨78277, 500000⟩ })
    (by decide) (by prawitz_kernel_eq_rfl) ok_bn_p51_33 ok_bn_p51_34

private def t_bn_p51_36 : SlimCountTree1011 :=
  (.split 1 (.split 3 (.split 1 (.leaf ⟨⟨[(false, ⟨false, 127666145800183963⟩), (true, ⟨false, 127666145800183963⟩)], [], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.split 1 (.split 3 (.leaf ⟨⟨[], [], .fast⟩, [], [], 0, true⟩) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) (.split 2 (.leaf ⟨⟨[(false, ⟨false, 71890596306758873⟩), (true, ⟨false, 30536460649925748⟩)], [(false, ⟨false, 70942776644789424⟩), (false, ⟨false, 70804740432880003⟩), (false, ⟨false, 70784442147775357⟩)], (.coupledZero 20)⟩, [], [2, 3, 4, 6, 8], 11, true⟩) (.split 3 (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩) (.leaf ⟨⟨[(false, ⟨false, 60227127909616592⟩), (true, ⟨false, 97845538314556997⟩)], [], .fast⟩, [2, 4, 6, 8], [2, 3, 4, 6, 8], 11, true⟩)))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩))) (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)) .leafJointInward)

private theorem ok_bn_p51_36 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 7
      specTight_bn_p51.rootBoxShift t_bn_p51_36 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_37 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_37 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 8
      specTight_bn_p51.rootBoxShift t_bn_p51_37 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_38 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_38 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 9
      specTight_bn_p51.rootBoxShift t_bn_p51_38 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_39 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_39 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 10
      specTight_bn_p51.rootBoxShift t_bn_p51_39 = true := by
  prawitz_kernel_rfl

private def t_bn_p51_40 : SlimCountTree1011 :=
  (.leaf ⟨⟨[], [], .emptyPhase⟩, [], [], 0, false⟩)

private theorem ok_bn_p51_40 :
    checkSlimSubtree1011Fast sqN_bn_p51 rc0_bn_p51 specTight_bn_p51 11
      specTight_bn_p51.rootBoxShift t_bn_p51_40 = true := by
  prawitz_kernel_rfl

private def roots_bn_p51 : List SlimCountTree1011 :=
  [t_bn_p51_1, t_bn_p51_2, t_bn_p51_3, t_bn_p51_4, t_bn_p51_5, t_bn_p51_22, t_bn_p51_35, t_bn_p51_36, t_bn_p51_37, t_bn_p51_38, t_bn_p51_39, t_bn_p51_40]

private theorem roots_bn_p51_ok :
    checkSlimCountForest1011Fast specTight_bn_p51 roots_bn_p51 = true :=
  checkSlimCountForest1011Fast_of_parts (by prawitz_kernel_rfl) (by decide)
    sqN_bn_p51_eq rc0_bn_p51_eq
    (checkSlimRoots1011Fast_cons (k := 0) (k1 := 1) (by decide) rfl ok_bn_p51_1
    (checkSlimRoots1011Fast_cons (k := 1) (k1 := 2) (by decide) rfl ok_bn_p51_2
    (checkSlimRoots1011Fast_cons (k := 2) (k1 := 3) (by decide) rfl ok_bn_p51_3
    (checkSlimRoots1011Fast_cons (k := 3) (k1 := 4) (by decide) rfl ok_bn_p51_4
    (checkSlimRoots1011Fast_cons (k := 4) (k1 := 5) (by decide) rfl ok_bn_p51_5
    (checkSlimRoots1011Fast_cons (k := 5) (k1 := 6) (by decide) rfl ok_bn_p51_22
    (checkSlimRoots1011Fast_cons (k := 6) (k1 := 7) (by decide) rfl ok_bn_p51_35
    (checkSlimRoots1011Fast_cons (k := 7) (k1 := 8) (by decide) rfl ok_bn_p51_36
    (checkSlimRoots1011Fast_cons (k := 8) (k1 := 9) (by decide) rfl ok_bn_p51_37
    (checkSlimRoots1011Fast_cons (k := 9) (k1 := 10) (by decide) rfl ok_bn_p51_38
    (checkSlimRoots1011Fast_cons (k := 10) (k1 := 11) (by decide) rfl ok_bn_p51_39
    (checkSlimRoots1011Fast_cons (k := 11) (k1 := 12) (by decide) rfl ok_bn_p51_40
    (by decide)))))))))))))

theorem bn_p51_le_scoreCap {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p51 P H) :
    Real.sqrt (spec_bn_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p51.n H - gaussianCDF (H / Real.sqrt (spec_bn_p51.n : ℝ))) ≤
      spec_bn_p51.scoreCap.toReal :=
  checkSlimCountForest1011Fast_sound (spec := specTight_bn_p51) (checkScalarTightSpec_sound tight_bn_p51_ok hyp) roots_bn_p51_ok

theorem bn_p51_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ}
    (hyp : FiniteCountHyp spec_bn_p51 P H) :
    Real.sqrt (spec_bn_p51.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec_bn_p51.n H - gaussianCDF (H / Real.sqrt (spec_bn_p51.n : ℝ))) <
      esseenConstant :=
  checkSlimCountForest1011Fast_lt_esseenConstant (spec := specTight_bn_p51) (checkScalarTightSpec_sound tight_bn_p51_ok hyp) (by prawitz_kernel_rfl) roots_bn_p51_ok

end BerryEsseen.Data.Compact10To11.N11

end
