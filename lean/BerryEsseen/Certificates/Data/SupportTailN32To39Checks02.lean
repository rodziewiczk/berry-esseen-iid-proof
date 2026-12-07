module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN32To39Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `32 ≤ n ≤ 39` on `[19/10, 83/10]` (`R = 2r + 5/2`) — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN32To39Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip09_dbase :
    computeStripDBaseHi supTailN32To39Strip09.rhoLo supTailN32To39Strip09.rhoHi supTailN32To39Strip09.R
      supTailN32To39Strip09.bRhoHiHi supTailN32To39Strip09.bRhoLoHi supTailN32To39Strip09.sRhoLo = some ⟨false, 7513961734634801382⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip09_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip09 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S09G0_head :
    checkSupportHGroupHeader ⟨51, 10⟩ supTailN32To39S09G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S09G0B0_bds :
    computeSubcellBounds ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ ⟨182952331, 500000000⟩ ⟨false, 7513961734634801382⟩
      ⟨19607, 100000⟩ ⟨1, 1⟩ supTailN32To39S09G0B0 =
      some (⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩, ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩, ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩, ⟨⟨false, 977457797558254357⟩, ⟨false, 977457797558254357⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S09G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c
      ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 977457797558254357⟩, ⟨false, 977457797558254357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 80740142589977477⟩, ⟨false, 214121528424982817⟩), (⟨false, 81339312446661174⟩, ⟨false, 211836686941050154⟩), (⟨false, 81885028188482020⟩, ⟨false, 209612341093508833⟩), (⟨false, 82380502765872420⟩, ⟨false, 207446324393955790⟩), (⟨false, 82828806672574658⟩, ⟨false, 205336560148025243⟩), (⟨false, 83232846396152514⟩, ⟨false, 203281057410826665⟩), (⟨false, 83595372913098960⟩, ⟨false, 201277907134170497⟩), (⟨false, 83918989747968293⟩, ⟨false, 199325278496178214⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S09G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c
      ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S09G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1697, 2048⟩, [⟨false, 66053399089215063⟩, ⟨false, 63317986563773441⟩, ⟨false, 60701640148279854⟩, ⟨false, 58199005403542088⟩, ⟨false, 55804974102209939⟩, ⟨false, 53515175389744836⟩, ⟨false, 51324497063736331⟩, ⟨false, 49228472201853844⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S09G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c
      ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S09G0B0.highPanels =
      [some ⟨⟨1697, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12450888359189497⟩, ⟨false, 12333251334950552⟩, ⟨false, 12216996626637526⟩, ⟨false, 12102106284267912⟩, ⟨false, 11988562603472673⟩, ⟨false, 11876348122034150⟩, ⟨false, 11765445616473662⟩, ⟨false, 11655838098688034⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ ⟨182952331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨19607, 100000⟩ ⟨1, 1⟩ supTailN32To39S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 80740142589977477⟩, ⟨false, 214121528424982817⟩), (⟨false, 81339312446661174⟩, ⟨false, 211836686941050154⟩), (⟨false, 81885028188482020⟩, ⟨false, 209612341093508833⟩), (⟨false, 82380502765872420⟩, ⟨false, 207446324393955790⟩), (⟨false, 82828806672574658⟩, ⟨false, 205336560148025243⟩), (⟨false, 83232846396152514⟩, ⟨false, 203281057410826665⟩), (⟨false, 83595372913098960⟩, ⟨false, 201277907134170497⟩), (⟨false, 83918989747968293⟩, ⟨false, 199325278496178214⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1697, 2048⟩, [⟨false, 66053399089215063⟩, ⟨false, 63317986563773441⟩, ⟨false, 60701640148279854⟩, ⟨false, 58199005403542088⟩, ⟨false, 55804974102209939⟩, ⟨false, 53515175389744836⟩, ⟨false, 51324497063736331⟩, ⟨false, 49228472201853844⟩]⟩,
      some ⟨⟨1697, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12450888359189497⟩, ⟨false, 12333251334950552⟩, ⟨false, 12216996626637526⟩, ⟨false, 12102106284267912⟩, ⟨false, 11988562603472673⟩, ⟨false, 11876348122034150⟩, ⟨false, 11765445616473662⟩, ⟨false, 11655838098688034⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S09G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ ⟨182952331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7513961734634801382⟩ ⟨19607, 100000⟩ ⟨1, 1⟩ supTailN32To39S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S09G0B0_bds supTailN32To39Sl02_a0_eq supTailN32To39Sl02_endN_eq supTailN32To39Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 977457797558254357⟩, ⟨false, 977457797558254357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S09G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 977457797558254357⟩, ⟨false, 977457797558254357⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S09G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S09G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ supTailN32To39S09G0B0.c ⟨⟨false, 7032821178101766554⟩, ⟨false, 7032821178101766554⟩⟩ ⟨⟨false, 68365537604500964482⟩, ⟨false, 68365537604500964482⟩⟩ ⟨⟨false, 828698000852398431⟩, ⟨false, 828698000852398431⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S09G0B0.highPanels))) = []))))))
    supTailN32To39S09G0B0_fin

private theorem supTailN32To39S09G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨47, 10⟩ ⟨51, 10⟩ ⟨127, 10⟩ ⟨182952331, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7513961734634801382⟩ supTailN32To39S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S09G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S09G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip09_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip09_head supTailN32To39Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S09G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip10_dbase :
    computeStripDBaseHi supTailN32To39Strip10.rhoLo supTailN32To39Strip10.rhoHi supTailN32To39Strip10.R
      supTailN32To39Strip10.bRhoHiHi supTailN32To39Strip10.bRhoLoHi supTailN32To39Strip10.sRhoLo = some ⟨false, 8669486082939927615⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip10_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip10 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S10G0_head :
    checkSupportHGroupHeader ⟨59, 10⟩ supTailN32To39S10G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S10G0B0_bds :
    computeSubcellBounds ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩ ⟨false, 8669486082939927615⟩
      ⟨16949, 100000⟩ ⟨116949, 200000⟩ supTailN32To39S10G0B0 =
      some (⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩, ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩, ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩, ⟨⟨false, 1132022063263187785⟩, ⟨false, 1132022063263187785⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c
      ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1132022063263187785⟩, ⟨false, 1132022063263187785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 78412599295360540⟩, ⟨false, 223919354888976585⟩), (⟨false, 79254234927126272⟩, ⟨false, 221771108533969867⟩), (⟨false, 80042767306495905⟩, ⟨false, 219671802306880856⟩), (⟨false, 80780755650364859⟩, ⟨false, 217620071447395072⟩), (⟨false, 81470648375375582⟩, ⟨false, 215615415989701656⟩), (⟨false, 82114789621790978⟩, ⟨false, 213655427784081651⟩), (⟨false, 82715875412172603⟩, ⟨false, 211738779457733928⟩), (⟨false, 83275644834248973⟩, ⟨false, 209864188936294140⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c
      ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S10G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1709, 2048⟩, [⟨false, 81942799182991368⟩, ⟨false, 78939477982818221⟩, ⟨false, 76051233634381005⟩, ⟨false, 73273523872762737⟩, ⟨false, 70601989674287409⟩, ⟨false, 68032447737799286⟩, ⟨false, 65560883278716925⟩, ⟨false, 63183443122700796⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c
      ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S10G0B0.highPanels =
      [some ⟨⟨1709, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11580316685962127⟩, ⟨false, 11469260444727680⟩, ⟨false, 11359473258879077⟩, ⟨false, 11250939264532035⟩, ⟨false, 11143642806250728⟩, ⟨false, 11037568434226537⟩, ⟨false, 10932700901495687⟩, ⟨false, 10829025161195236⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16949, 100000⟩ ⟨116949, 200000⟩ supTailN32To39S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 78412599295360540⟩, ⟨false, 223919354888976585⟩), (⟨false, 79254234927126272⟩, ⟨false, 221771108533969867⟩), (⟨false, 80042767306495905⟩, ⟨false, 219671802306880856⟩), (⟨false, 80780755650364859⟩, ⟨false, 217620071447395072⟩), (⟨false, 81470648375375582⟩, ⟨false, 215615415989701656⟩), (⟨false, 82114789621790978⟩, ⟨false, 213655427784081651⟩), (⟨false, 82715875412172603⟩, ⟨false, 211738779457733928⟩), (⟨false, 83275644834248973⟩, ⟨false, 209864188936294140⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1709, 2048⟩, [⟨false, 81942799182991368⟩, ⟨false, 78939477982818221⟩, ⟨false, 76051233634381005⟩, ⟨false, 73273523872762737⟩, ⟨false, 70601989674287409⟩, ⟨false, 68032447737799286⟩, ⟨false, 65560883278716925⟩, ⟨false, 63183443122700796⟩]⟩,
      some ⟨⟨1709, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11580316685962127⟩, ⟨false, 11469260444727680⟩, ⟨false, 11359473258879077⟩, ⟨false, 11250939264532035⟩, ⟨false, 11143642806250728⟩, ⟨false, 11037568434226537⟩, ⟨false, 10932700901495687⟩, ⟨false, 10829025161195236⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S10G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8669486082939927615⟩ ⟨16949, 100000⟩ ⟨116949, 200000⟩ supTailN32To39S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S10G0B0_bds supTailN32To39Sl02_a0_eq supTailN32To39Sl02_endN_eq supTailN32To39Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1132022063263187785⟩, ⟨false, 1132022063263187785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S10G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1132022063263187785⟩, ⟨false, 1132022063263187785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S10G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S10G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G0B0.c ⟨⟨false, 7476401962391727894⟩, ⟨false, 7476401962391727894⟩⟩ ⟨⟨false, 86915012081439504173⟩, ⟨false, 86915012081439504173⟩⟩ ⟨⟨false, 1111501473946081777⟩, ⟨false, 1111501473946081777⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S10G0B0.highPanels))) = []))))))
    supTailN32To39S10G0B0_fin

private theorem supTailN32To39S10G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8669486082939927615⟩ supTailN32To39S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S10G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S10G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S10G1_head :
    checkSupportHGroupHeader ⟨59, 10⟩ supTailN32To39S10G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S10G1B0_bds :
    computeSubcellBounds ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩ ⟨false, 8669486082939927615⟩
      ⟨116949, 200000⟩ ⟨1, 1⟩ supTailN32To39S10G1B0 =
      some (⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩, ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩, ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩, ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G1B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c
      ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S10G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1753, 6400⟩, [(⟨false, 40213209661868599⟩, ⟨false, 213604261388949437⟩), (⟨false, 40892542679305047⟩, ⟨false, 212135590958983560⟩), (⟨false, 41546982434014822⟩, ⟨false, 210688615096805959⟩), (⟨false, 42177234406332796⟩, ⟨false, 209262929133601779⟩), (⟨false, 42783980915572854⟩, ⟨false, 207858136201297043⟩), (⟨false, 43367869874599376⟩, ⟨false, 206473842520879211⟩), (⟨false, 43929546140807682⟩, ⟨false, 205109762536982141⟩), (⟨false, 44469637810788466⟩, ⟨false, 203765490935951477⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G1B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c
      ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S10G1B0.lowPanels =
      [some ⟨⟨1753, 6400⟩, ⟨9, 25⟩, [(⟨false, 33276305835978179⟩, ⟨false, 21412349220178799⟩), (⟨false, 33276509824595015⟩, ⟨false, 20630249557351283⟩), (⟨false, 33247641155021832⟩, ⟨false, 19877563521789817⟩), (⟨false, 33191546295061090⟩, ⟨false, 19153157046969625⟩), (⟨false, 33109980626183027⟩, ⟨false, 18455940725052483⟩), (⟨false, 33004612561890277⟩, ⟨false, 17784868016551516⟩), (⟨false, 32877027486604143⟩, ⟨false, 17138933532851911⟩), (⟨false, 32728731522772489⟩, ⟨false, 16517171388585873⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G1B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c
      ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S10G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1713, 2048⟩, [⟨false, 83359640797514460⟩, ⟨false, 80523858937120953⟩, ⟨false, 77788501414779442⟩, ⟨false, 75149920785610865⟩, ⟨false, 72604604552212506⟩, ⟨false, 70149170099733160⟩, ⟨false, 67780359823260607⟩, ⟨false, 65495036440148552⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G1B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c
      ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S10G1B0.highPanels =
      [some ⟨⟨1713, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11453751527497233⟩, ⟨false, 11347940821350367⟩, ⟨false, 11243275990688345⟩, ⟨false, 11139743527652239⟩, ⟨false, 11037330091496077⟩, ⟨false, 10936022506458180⟩, ⟨false, 10835807759660101⟩, ⟨false, 10736672999032830⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S10G1B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨116949, 200000⟩ ⟨1, 1⟩ supTailN32To39S10G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1753, 6400⟩, [(⟨false, 40213209661868599⟩, ⟨false, 213604261388949437⟩), (⟨false, 40892542679305047⟩, ⟨false, 212135590958983560⟩), (⟨false, 41546982434014822⟩, ⟨false, 210688615096805959⟩), (⟨false, 42177234406332796⟩, ⟨false, 209262929133601779⟩), (⟨false, 42783980915572854⟩, ⟨false, 207858136201297043⟩), (⟨false, 43367869874599376⟩, ⟨false, 206473842520879211⟩), (⟨false, 43929546140807682⟩, ⟨false, 205109762536982141⟩), (⟨false, 44469637810788466⟩, ⟨false, 203765490935951477⟩)]⟩,
      some ⟨⟨1753, 6400⟩, ⟨9, 25⟩, [(⟨false, 33276305835978179⟩, ⟨false, 21412349220178799⟩), (⟨false, 33276509824595015⟩, ⟨false, 20630249557351283⟩), (⟨false, 33247641155021832⟩, ⟨false, 19877563521789817⟩), (⟨false, 33191546295061090⟩, ⟨false, 19153157046969625⟩), (⟨false, 33109980626183027⟩, ⟨false, 18455940725052483⟩), (⟨false, 33004612561890277⟩, ⟨false, 17784868016551516⟩), (⟨false, 32877027486604143⟩, ⟨false, 17138933532851911⟩), (⟨false, 32728731522772489⟩, ⟨false, 16517171388585873⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1713, 2048⟩, [⟨false, 83359640797514460⟩, ⟨false, 80523858937120953⟩, ⟨false, 77788501414779442⟩, ⟨false, 75149920785610865⟩, ⟨false, 72604604552212506⟩, ⟨false, 70149170099733160⟩, ⟨false, 67780359823260607⟩, ⟨false, 65495036440148552⟩]⟩,
      some ⟨⟨1713, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11453751527497233⟩, ⟨false, 11347940821350367⟩, ⟨false, 11243275990688345⟩, ⟨false, 11139743527652239⟩, ⟨false, 11037330091496077⟩, ⟨false, 10936022506458180⟩, ⟨false, 10835807759660101⟩, ⟨false, 10736672999032830⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S10G1B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8669486082939927615⟩ ⟨116949, 200000⟩ ⟨1, 1⟩ supTailN32To39S10G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S10G1B0_bds supTailN32To39Sl02_a0_eq supTailN32To39Sl02_endN_eq supTailN32To39Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S10G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S10G1B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S10G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S10G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1128124401768446132⟩, ⟨false, 1128124401768446132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S10G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S10G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S10G1B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S10G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S10G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ supTailN32To39S10G1B0.c ⟨⟨false, 7848402186814097815⟩, ⟨false, 7848402186814097815⟩⟩ ⟨⟨false, 90507532015805655621⟩, ⟨false, 90507532015805655621⟩⟩ ⟨⟨false, 1103860636461456769⟩, ⟨false, 1103860636461456769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S10G1B0.highPanels))) = []))))))
    supTailN32To39S10G1B0_fin

private theorem supTailN32To39S10G1_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 10⟩ ⟨59, 10⟩ ⟨143, 10⟩ ⟨8036689, 25000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8669486082939927615⟩ supTailN32To39S10G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S10G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S10G1B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S10G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip10_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip10_head supTailN32To39Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S10G0, supTailN32To39S10G1] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S10G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN32To39S10G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN32To39Strip11_dbase :
    computeStripDBaseHi supTailN32To39Strip11.rhoLo supTailN32To39Strip11.rhoHi supTailN32To39Strip11.R
      supTailN32To39Strip11.bRhoHiHi supTailN32To39Strip11.bRhoLoHi supTailN32To39Strip11.sRhoLo = some ⟨false, 9682365356685680546⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip11_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip11 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S11G0_head :
    checkSupportHGroupHeader ⟨67, 10⟩ supTailN32To39S11G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S11G0B0_bds :
    computeSubcellBounds ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ ⟨286275567, 1000000000⟩ ⟨false, 9682365356685680546⟩
      ⟨597, 4000⟩ ⟨1, 1⟩ supTailN32To39S11G0B0 =
      some (⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩, ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩, ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩, ⟨⟨false, 1286253275322895586⟩, ⟨false, 1286253275322895586⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S11G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c
      ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1286253275322895586⟩, ⟨false, 1286253275322895586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 81917590834871351⟩, ⟨false, 256483762657643744⟩), (⟨false, 83005573984797573⟩, ⟨false, 254233817739483494⟩), (⟨false, 84039500240521770⟩, ⟨false, 252029968177065682⟩), (⟨false, 85021539746641201⟩, ⟨false, 249870974360145604⟩), (⟨false, 85953782945476429⟩, ⟨false, 247755634565232423⟩), (⟨false, 86838243471276803⟩, ⟨false, 245682784099077414⟩), (⟨false, 87676860939591595⟩, ⟨false, 243652441845178932⟩), (⟨false, 88471503868815755⟩, ⟨false, 241662497240423388⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S11G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c
      ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S11G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨7179, 8192⟩, [⟨false, 102565953397806872⟩, ⟨false, 99871180690286325⟩, ⟨false, 97251234300384445⟩, ⟨false, 94703971693309807⟩, ⟨false, 92227312861232039⟩, ⟨false, 89819238474485320⟩, ⟨false, 87477788087977335⟩, ⟨false, 85201235415222476⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S11G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c
      ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S11G0B0.highPanels =
      [some ⟨⟨7179, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7495116335758301⟩, ⟨false, 7456759724329087⟩, ⟨false, 7418626721064829⟩, ⟨false, 7380715928880827⟩, ⟨false, 7343025959758003⟩, ⟨false, 7305555434682824⟩, ⟨false, 7268302983587603⟩, ⟨false, 7231267245291213⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ ⟨286275567, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨597, 4000⟩ ⟨1, 1⟩ supTailN32To39S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 81917590834871351⟩, ⟨false, 256483762657643744⟩), (⟨false, 83005573984797573⟩, ⟨false, 254233817739483494⟩), (⟨false, 84039500240521770⟩, ⟨false, 252029968177065682⟩), (⟨false, 85021539746641201⟩, ⟨false, 249870974360145604⟩), (⟨false, 85953782945476429⟩, ⟨false, 247755634565232423⟩), (⟨false, 86838243471276803⟩, ⟨false, 245682784099077414⟩), (⟨false, 87676860939591595⟩, ⟨false, 243652441845178932⟩), (⟨false, 88471503868815755⟩, ⟨false, 241662497240423388⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨7179, 8192⟩, [⟨false, 102565953397806872⟩, ⟨false, 99871180690286325⟩, ⟨false, 97251234300384445⟩, ⟨false, 94703971693309807⟩, ⟨false, 92227312861232039⟩, ⟨false, 89819238474485320⟩, ⟨false, 87477788087977335⟩, ⟨false, 85201235415222476⟩]⟩,
      some ⟨⟨7179, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7495116335758301⟩, ⟨false, 7456759724329087⟩, ⟨false, 7418626721064829⟩, ⟨false, 7380715928880827⟩, ⟨false, 7343025959758003⟩, ⟨false, 7305555434682824⟩, ⟨false, 7268302983587603⟩, ⟨false, 7231267245291213⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S11G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ ⟨286275567, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 9682365356685680546⟩ ⟨597, 4000⟩ ⟨1, 1⟩ supTailN32To39S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S11G0B0_bds supTailN32To39Sl02_a0_eq supTailN32To39Sl02_endN_eq supTailN32To39Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1286253275322895586⟩, ⟨false, 1286253275322895586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S11G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1286253275322895586⟩, ⟨false, 1286253275322895586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S11G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S11G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ supTailN32To39S11G0B0.c ⟨⟨false, 8877495585472721716⟩, ⟨false, 8877495585472721716⟩⟩ ⟨⟨false, 115599853962249586706⟩, ⟨false, 115599853962249586706⟩⟩ ⟨⟨false, 1435004448844115344⟩, ⟨false, 1435004448844115344⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S11G0B0.highPanels))) = []))))))
    supTailN32To39S11G0B0_fin

private theorem supTailN32To39S11G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨59, 10⟩ ⟨67, 10⟩ ⟨159, 10⟩ ⟨286275567, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 9682365356685680546⟩ supTailN32To39S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S11G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S11G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip11_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip11_head supTailN32To39Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S11G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip12_dbase :
    computeStripDBaseHi supTailN32To39Strip12.rhoLo supTailN32To39Strip12.rhoHi supTailN32To39Strip12.R
      supTailN32To39Strip12.bRhoHiHi supTailN32To39Strip12.bRhoLoHi supTailN32To39Strip12.sRhoLo = some ⟨false, 12010303283052256403⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip12_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip12 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S12G0_head :
    checkSupportHGroupHeader ⟨83, 10⟩ supTailN32To39S12G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S12G0B0_bds :
    computeSubcellBounds ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ ⟨234347157, 1000000000⟩ ⟨false, 12010303283052256403⟩
      ⟨753, 6250⟩ ⟨1, 1⟩ supTailN32To39S12G0B0 =
      some (⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩, ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩, ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩, ⟨⟨false, 1594238910214542010⟩, ⟨false, 1594238910214542010⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S12G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c
      ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1594238910214542010⟩, ⟨false, 1594238910214542010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 89035332262426345⟩, ⟨false, 301297800634620738⟩), (⟨false, 90390698760378615⟩, ⟨false, 298918148725894539⟩), (⟨false, 91688620330487191⟩, ⟨false, 296581864733662488⟩), (⟨false, 92931105911061461⟩, ⟨false, 294287918025450628⟩), (⟨false, 94119892900428178⟩, ⟨false, 292035305705868746⟩), (⟨false, 95256776391319348⟩, ⟨false, 289823867016348615⟩), (⟨false, 96343499125084378⟩, ⟨false, 287651938218447226⟩), (⟨false, 97381725312539320⟩, ⟨false, 285518543272702167⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S12G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c
      ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S12G0B0.highPanels =
      [some ⟨⟨11, 25⟩, ⟨53, 64⟩, [⟨false, 97534227061343863⟩, ⟨false, 95637008763440801⟩, ⟨false, 93777550860446099⟩, ⟨false, 91955089500778217⟩, ⟨false, 90168876466495633⟩, ⟨false, 88418178850545103⟩, ⟨false, 86702278740717345⟩, ⟨false, 85020472910170022⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S12G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c
      ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S12G0B0.highPanels =
      [some ⟨⟨53, 64⟩, ⟨1023, 1024⟩, [⟨false, 13835237893985612⟩, ⟨false, 13743525844170166⟩, ⟨false, 13652497981200625⟩, ⟨false, 13562148824634494⟩, ⟨false, 13472472939924419⟩, ⟨false, 13383464938022480⟩, ⟨false, 13295119474987949⟩, ⟨false, 13207431251598502⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ ⟨234347157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨753, 6250⟩ ⟨1, 1⟩ supTailN32To39S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨11, 25⟩, [(⟨false, 89035332262426345⟩, ⟨false, 301297800634620738⟩), (⟨false, 90390698760378615⟩, ⟨false, 298918148725894539⟩), (⟨false, 91688620330487191⟩, ⟨false, 296581864733662488⟩), (⟨false, 92931105911061461⟩, ⟨false, 294287918025450628⟩), (⟨false, 94119892900428178⟩, ⟨false, 292035305705868746⟩), (⟨false, 95256776391319348⟩, ⟨false, 289823867016348615⟩), (⟨false, 96343499125084378⟩, ⟨false, 287651938218447226⟩), (⟨false, 97381725312539320⟩, ⟨false, 285518543272702167⟩)]⟩]
      [some ⟨⟨11, 25⟩, ⟨53, 64⟩, [⟨false, 97534227061343863⟩, ⟨false, 95637008763440801⟩, ⟨false, 93777550860446099⟩, ⟨false, 91955089500778217⟩, ⟨false, 90168876466495633⟩, ⟨false, 88418178850545103⟩, ⟨false, 86702278740717345⟩, ⟨false, 85020472910170022⟩]⟩,
      some ⟨⟨53, 64⟩, ⟨1023, 1024⟩, [⟨false, 13835237893985612⟩, ⟨false, 13743525844170166⟩, ⟨false, 13652497981200625⟩, ⟨false, 13562148824634494⟩, ⟨false, 13472472939924419⟩, ⟨false, 13383464938022480⟩, ⟨false, 13295119474987949⟩, ⟨false, 13207431251598502⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S12G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ ⟨234347157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 12010303283052256403⟩ ⟨753, 6250⟩ ⟨1, 1⟩ supTailN32To39S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S12G0B0_bds supTailN32To39Sl02_a0_eq supTailN32To39Sl02_endN_eq supTailN32To39Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1594238910214542010⟩, ⟨false, 1594238910214542010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S12G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1594238910214542010⟩, ⟨false, 1594238910214542010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S12G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S12G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ supTailN32To39S12G0B0.c ⟨⟨false, 10722169992843676877⟩, ⟨false, 10722169992843676877⟩⟩ ⟨⟨false, 174636608476869572455⟩, ⟨false, 174636608476869572455⟩⟩ ⟨⟨false, 2204484600804414978⟩, ⟨false, 2204484600804414978⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S12G0B0.highPanels))) = []))))))
    supTailN32To39S12G0B0_fin

private theorem supTailN32To39S12G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨67, 10⟩ ⟨83, 10⟩ ⟨191, 10⟩ ⟨234347157, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 12010303283052256403⟩ supTailN32To39S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S12G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S12G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip12_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip12_head supTailN32To39Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S12G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
