module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN15To19Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN15To19Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip11_dbase :
    computeStripDBaseHi supTailN15To19Strip11.rhoLo supTailN15To19Strip11.rhoHi supTailN15To19Strip11.R
      supTailN15To19Strip11.bRhoHiHi supTailN15To19Strip11.bRhoLoHi supTailN15To19Strip11.sRhoLo = some ⟨false, 7200544316909184669⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip11_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip11 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S11G0_head :
    checkSupportHGroupHeader ⟨193, 40⟩ supTailN15To19S11G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S11G0B0_bds :
    computeSubcellBounds ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ ⟨95988557, 250000000⟩ ⟨false, 7200544316909184669⟩
      ⟨829, 4000⟩ ⟨1, 1⟩ supTailN15To19S11G0B0 =
      some (⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩, ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩, ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩, ⟨⟨false, 924200894909464913⟩, ⟨false, 924200894909464913⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S11G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c
      ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 924200894909464913⟩, ⟨false, 924200894909464913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 87711924641047289⟩, ⟨false, 279216442603022868⟩), (⟨false, 90208294539490211⟩, ⟨false, 274112420953764011⟩), (⟨false, 92456736479668773⟩, ⟨false, 269228167806520175⟩), (⟨false, 94477929805096334⟩, ⟨false, 264550050457612493⟩), (⟨false, 96291553331571213⟩, ⟨false, 260066795278954244⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S11G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c
      ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S11G0B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨7867, 9216⟩, [⟨false, 96792079699952569⟩, ⟨false, 92146724661048254⟩, ⟨false, 87735147860136511⟩, ⟨false, 83545259932357954⟩, ⟨false, 79565607446615881⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S11G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c
      ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S11G0B0.highPanels =
      [some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10495054663219051⟩, ⟨false, 10379398534981937⟩, ⟨false, 10265219317261269⟩, ⟨false, 10152496593977440⟩, ⟨false, 10041210244371368⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ ⟨95988557, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨829, 4000⟩ ⟨1, 1⟩ supTailN15To19S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 87711924641047289⟩, ⟨false, 279216442603022868⟩), (⟨false, 90208294539490211⟩, ⟨false, 274112420953764011⟩), (⟨false, 92456736479668773⟩, ⟨false, 269228167806520175⟩), (⟨false, 94477929805096334⟩, ⟨false, 264550050457612493⟩), (⟨false, 96291553331571213⟩, ⟨false, 260066795278954244⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨7867, 9216⟩, [⟨false, 96792079699952569⟩, ⟨false, 92146724661048254⟩, ⟨false, 87735147860136511⟩, ⟨false, 83545259932357954⟩, ⟨false, 79565607446615881⟩]⟩,
      some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10495054663219051⟩, ⟨false, 10379398534981937⟩, ⟨false, 10265219317261269⟩, ⟨false, 10152496593977440⟩, ⟨false, 10041210244371368⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S11G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ ⟨95988557, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7200544316909184669⟩ ⟨829, 4000⟩ ⟨1, 1⟩ supTailN15To19S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S11G0B0_bds supTailN15To19Sl03_a0_eq supTailN15To19Sl03_endN_eq supTailN15To19Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 924200894909464913⟩, ⟨false, 924200894909464913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S11G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 924200894909464913⟩, ⟨false, 924200894909464913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S11G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S11G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ supTailN15To19S11G0B0.c ⟨⟨false, 6715767764334883636⟩, ⟨false, 6715767764334883636⟩⟩ ⟨⟨false, 61435547075155774265⟩, ⟨false, 61435547075155774265⟩⟩ ⟨⟨false, 740854681553298865⟩, ⟨false, 740854681553298865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S11G0B0.highPanels))) = []))))))
    supTailN15To19S11G0B0_fin

private theorem supTailN15To19S11G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨347, 80⟩ ⟨193, 40⟩ ⟨243, 20⟩ ⟨95988557, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7200544316909184669⟩ supTailN15To19S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S11G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S11G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip11_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip11_head supTailN15To19Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S11G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN15To19Strip12_dbase :
    computeStripDBaseHi supTailN15To19Strip12.rhoLo supTailN15To19Strip12.rhoHi supTailN15To19Strip12.R
      supTailN15To19Strip12.bRhoHiHi supTailN15To19Strip12.bRhoLoHi supTailN15To19Strip12.sRhoLo = some ⟨false, 8609004550359708016⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip12_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip12 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S12G0_head :
    checkSupportHGroupHeader ⟨29, 5⟩ supTailN15To19S12G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S12G0B0_bds :
    computeSubcellBounds ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ ⟨8161329, 25000000⟩ ⟨false, 8609004550359708016⟩
      ⟨17241, 100000⟩ ⟨1, 1⟩ supTailN15To19S12G0B0 =
      some (⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩, ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩, ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩, ⟨⟨false, 1112724031582869833⟩, ⟨false, 1112724031582869833⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S12G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c
      ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1112724031582869833⟩, ⟨false, 1112724031582869833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨47, 100⟩, [(⟨false, 93460318295308742⟩, ⟨false, 319073972054506794⟩), (⟨false, 96636575510311363⟩, ⟨false, 313847904938271318⟩), (⟨false, 99562851746461603⟩, ⟨false, 308819595486898727⟩), (⟨false, 102256206609730968⟩, ⟨false, 303979322731849629⟩), (⟨false, 104732342951737562⟩, ⟨false, 299317906610405617⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S12G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c
      ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S12G0B0.highPanels =
      [some ⟨⟨47, 100⟩, ⟨8585, 9216⟩, [⟨false, 102396305914288002⟩, ⟨false, 98871557613890934⟩, ⟨false, 95476420374500146⟩, ⟨false, 92205963289599698⟩, ⟨false, 89055446622914781⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S12G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c
      ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S12G0B0.highPanels =
      [some ⟨⟨8585, 9216⟩, ⟨1023, 1024⟩, [⟨false, 2475865496678309⟩, ⟨false, 2461335541056973⟩, ⟨false, 2446894463745885⟩, ⟨false, 2432541705454576⟩, ⟨false, 2418276710477045⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ ⟨8161329, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17241, 100000⟩ ⟨1, 1⟩ supTailN15To19S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨47, 100⟩, [(⟨false, 93460318295308742⟩, ⟨false, 319073972054506794⟩), (⟨false, 96636575510311363⟩, ⟨false, 313847904938271318⟩), (⟨false, 99562851746461603⟩, ⟨false, 308819595486898727⟩), (⟨false, 102256206609730968⟩, ⟨false, 303979322731849629⟩), (⟨false, 104732342951737562⟩, ⟨false, 299317906610405617⟩)]⟩]
      [some ⟨⟨47, 100⟩, ⟨8585, 9216⟩, [⟨false, 102396305914288002⟩, ⟨false, 98871557613890934⟩, ⟨false, 95476420374500146⟩, ⟨false, 92205963289599698⟩, ⟨false, 89055446622914781⟩]⟩,
      some ⟨⟨8585, 9216⟩, ⟨1023, 1024⟩, [⟨false, 2475865496678309⟩, ⟨false, 2461335541056973⟩, ⟨false, 2446894463745885⟩, ⟨false, 2432541705454576⟩, ⟨false, 2418276710477045⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S12G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ ⟨8161329, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8609004550359708016⟩ ⟨17241, 100000⟩ ⟨1, 1⟩ supTailN15To19S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S12G0B0_bds supTailN15To19Sl03_a0_eq supTailN15To19Sl03_endN_eq supTailN15To19Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1112724031582869833⟩, ⟨false, 1112724031582869833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S12G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1112724031582869833⟩, ⟨false, 1112724031582869833⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S12G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S12G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ supTailN15To19S12G0B0.c ⟨⟨false, 7839866231326559437⟩, ⟨false, 7839866231326559437⟩⟩ ⟨⟨false, 87578444441179070895⟩, ⟨false, 87578444441179070895⟩⟩ ⟨⟨false, 1073928073606583971⟩, ⟨false, 1073928073606583971⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S12G0B0.highPanels))) = []))))))
    supTailN15To19S12G0B0_fin

private theorem supTailN15To19S12G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨193, 40⟩ ⟨29, 5⟩ ⟨141, 10⟩ ⟨8161329, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8609004550359708016⟩ supTailN15To19S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S12G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S12G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip12_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip12_head supTailN15To19Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S12G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
