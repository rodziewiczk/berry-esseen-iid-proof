module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Data

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N8To9Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip15_dbase :
    computeStripDBaseHi supCol3N8To9Strip15.rhoLo supCol3N8To9Strip15.rhoHi supCol3N8To9Strip15.R
      supCol3N8To9Strip15.bRhoHiHi supCol3N8To9Strip15.bRhoLoHi supCol3N8To9Strip15.sRhoLo = some ⟨false, 2828896373023105302⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip15_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip15 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G0_head :
    checkSupportHGroupHeader ⟨8, 5⟩ supCol3N8To9S15G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G0B0_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2828896373023105302⟩
      ⟨5, 8⟩ ⟨13, 16⟩ supCol3N8To9S15G0B0 =
      some (⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩, ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩, ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩, ⟨⟨false, 259069175428088772⟩, ⟨false, 259069175428088772⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c
      ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 259069175428088772⟩, ⟨false, 259069175428088772⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 42342904160091418⟩, ⟨false, 173927814939269850⟩), (⟨false, 41318401054815672⟩, ⟨false, 165607869829276299⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c
      ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨3319, 4608⟩, [⟨false, 11371348183957634⟩, ⟨false, 8099873746406144⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c
      ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G0B0.highPanels =
      [some ⟨⟨3319, 4608⟩, ⟨1023, 1024⟩, [⟨false, 18989772334368732⟩, ⟨false, 17409016951515245⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5, 8⟩ ⟨13, 16⟩ supCol3N8To9S15G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 42342904160091418⟩, ⟨false, 173927814939269850⟩), (⟨false, 41318401054815672⟩, ⟨false, 165607869829276299⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨3319, 4608⟩, [⟨false, 11371348183957634⟩, ⟨false, 8099873746406144⟩]⟩,
      some ⟨⟨3319, 4608⟩, ⟨1023, 1024⟩, [⟨false, 18989772334368732⟩, ⟨false, 17409016951515245⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ ⟨5, 8⟩ ⟨13, 16⟩ supCol3N8To9S15G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S15G0B0_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 259069175428088772⟩, ⟨false, 259069175428088772⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 259069175428088772⟩, ⟨false, 259069175428088772⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S15G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G0B0.c ⟨⟨false, 2781423129864018330⟩, ⟨false, 2781423129864018330⟩⟩ ⟨⟨false, 4437513749912622304⟩, ⟨false, 4437513749912622304⟩⟩ ⟨⟨false, 58214576958452234⟩, ⟨false, 58214576958452234⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G0B0.highPanels))) = []))))))
    supCol3N8To9S15G0B0_fin

private theorem supCol3N8To9S15G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ supCol3N8To9S15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S15G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S15G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S15G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N8To9S15G1_head :
    checkSupportHGroupHeader ⟨8, 5⟩ supCol3N8To9S15G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G1B0_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2828896373023105302⟩
      ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B0 =
      some (⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩, ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩, ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩, ⟨⟨false, 238496204059372844⟩, ⟨false, 238496204059372844⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 238496204059372844⟩, ⟨false, 238496204059372844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 39213942659130942⟩, ⟨false, 177120269094988967⟩), (⟨false, 38154117024340644⟩, ⟨false, 168613028624839803⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨2335, 3072⟩, [⟨false, 13377108783035411⟩, ⟨false, 9781359338359421⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G1B0.highPanels =
      [some ⟨⟨2335, 3072⟩, ⟨1023, 1024⟩, [⟨false, 17097014026085623⟩, ⟨false, 15913692193405905⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 39213942659130942⟩, ⟨false, 177120269094988967⟩), (⟨false, 38154117024340644⟩, ⟨false, 168613028624839803⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨2335, 3072⟩, [⟨false, 13377108783035411⟩, ⟨false, 9781359338359421⟩]⟩,
      some ⟨⟨2335, 3072⟩, ⟨1023, 1024⟩, [⟨false, 17097014026085623⟩, ⟨false, 15913692193405905⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G1B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S15G1B0_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 238496204059372844⟩, ⟨false, 238496204059372844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 238496204059372844⟩, ⟨false, 238496204059372844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S15G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G1B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 49335916732793163⟩, ⟨false, 49335916732793163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G1B0.highPanels))) = []))))))
    supCol3N8To9S15G1B0_fin

private theorem supCol3N8To9S15G1B1_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2828896373023105302⟩
      ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B1 =
      some (⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩, ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩, ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩, ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B1_low0 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 24957144718053411⟩, ⟨false, 166180972749691771⟩), (⟨false, 25656302925080583⟩, ⟨false, 160028224431062509⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B1_low1 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G1B1.lowPanels =
      [some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 15173974854051361⟩, ⟨false, 10771539161470799⟩), (⟨false, 13273356229941000⟩, ⟨false, 8396689629611468⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B1_high0 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B1.highPanels =
      [some ⟨⟨17, 50⟩, ⟨327, 512⟩, [⟨false, 8134272748084507⟩, ⟨false, 5517989134969887⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B1_high1 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G1B1.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 21672192382547846⟩, ⟨false, 19417002002311084⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B1_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 24957144718053411⟩, ⟨false, 166180972749691771⟩), (⟨false, 25656302925080583⟩, ⟨false, 160028224431062509⟩)]⟩,
      some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 15173974854051361⟩, ⟨false, 10771539161470799⟩), (⟨false, 13273356229941000⟩, ⟨false, 8396689629611468⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨327, 512⟩, [⟨false, 8134272748084507⟩, ⟨false, 5517989134969887⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 21672192382547846⟩, ⟨false, 19417002002311084⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G1B1_ok :
    checkSupportSubcellSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S15G1B1_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B1.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B1_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G1B1.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 255169244476543810⟩, ⟨false, 255169244476543810⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B1.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B1_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G1B1.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B1.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4536676178541713708⟩, ⟨false, 4536676178541713708⟩⟩ ⟨⟨false, 56475087910632333⟩, ⟨false, 56475087910632333⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G1B1.highPanels))) = []))))))
    supCol3N8To9S15G1B1_fin

private theorem supCol3N8To9S15G1B2_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2828896373023105302⟩
      ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B2 =
      some (⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩, ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩, ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩, ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_low0 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1709, 12800⟩, [(⟨false, 7099379472982260⟩, ⟨false, 124131087141687475⟩), (⟨false, 7729703746033947⟩, ⟨false, 122105283965995792⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_low1 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G1B2.lowPanels =
      [some ⟨⟨1709, 12800⟩, ⟨3721, 12800⟩, [(⟨false, 26987309656737345⟩, ⟨false, 49579182814903167⟩), (⟨false, 26126406448853119⟩, ⟨false, 43935926840444862⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_low2 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N8To9S15G1B2.lowPanels =
      [some ⟨⟨3721, 12800⟩, ⟨33, 100⟩, [(⟨false, 5208836113223716⟩, ⟨false, 2743874634930973⟩), (⟨false, 4307583067769563⟩, ⟨false, 2014794642983384⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_high0 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G1B2.highPanels =
      [some ⟨⟨33, 100⟩, ⟨323, 512⟩, [⟨false, 8727303871855274⟩, ⟨false, 5915384390119385⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_high1 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G1B2.highPanels =
      [some ⟨⟨323, 512⟩, ⟨1023, 1024⟩, [⟨false, 21811601370076932⟩, ⟨false, 19509960030165728⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G1B2_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1709, 12800⟩, [(⟨false, 7099379472982260⟩, ⟨false, 124131087141687475⟩), (⟨false, 7729703746033947⟩, ⟨false, 122105283965995792⟩)]⟩,
      some ⟨⟨1709, 12800⟩, ⟨3721, 12800⟩, [(⟨false, 26987309656737345⟩, ⟨false, 49579182814903167⟩), (⟨false, 26126406448853119⟩, ⟨false, 43935926840444862⟩)]⟩,
      some ⟨⟨3721, 12800⟩, ⟨33, 100⟩, [(⟨false, 5208836113223716⟩, ⟨false, 2743874634930973⟩), (⟨false, 4307583067769563⟩, ⟨false, 2014794642983384⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨323, 512⟩, [⟨false, 8727303871855274⟩, ⟨false, 5915384390119385⟩]⟩,
      some ⟨⟨323, 512⟩, ⟨1023, 1024⟩, [⟨false, 21811601370076932⟩, ⟨false, 19509960030165728⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G1B2_ok :
    checkSupportSubcellSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ ⟨13, 16⟩ ⟨29, 32⟩ supCol3N8To9S15G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S15G1B2_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B2.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B2_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G1B2.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B2_low1 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N8To9S15G1B2.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G1B2_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N8To9S15G1B2.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G1B2.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B2_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G1B2.highPanels)) (congrArg₂ List.append supCol3N8To9S15G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G1B2.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4393348691968312422⟩, ⟨false, 4393348691968312422⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G1B2.highPanels))) = []))))))
    supCol3N8To9S15G1B2_fin

private theorem supCol3N8To9S15G1_ok :
    checkSupportHGroupSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ supCol3N8To9S15G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S15G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S15G1B0, supCol3N8To9S15G1B1, supCol3N8To9S15G1B2] at hsc
  cases hsc with
  | head => exact supCol3N8To9S15G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N8To9S15G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N8To9S15G1B2_ok
      | tail _ hsc =>
        nomatch hsc

private theorem supCol3N8To9S15G2_head :
    checkSupportHGroupHeader ⟨8, 5⟩ supCol3N8To9S15G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G2B0_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2828896373023105302⟩
      ⟨29, 32⟩ ⟨1, 1⟩ supCol3N8To9S15G2B0 =
      some (⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩, ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩, ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩, ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G2B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 24798868320521245⟩, ⟨false, 166180972749691771⟩), (⟨false, 25494142763693805⟩, ⟨false, 160028224431062509⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G2B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G2B0.lowPanels =
      [some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 15094951826790743⟩, ⟨false, 10771539161470799⟩), (⟨false, 13206880712779935⟩, ⟨false, 8396689629611468⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G2B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S15G2B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨6271, 9216⟩, [⟨false, 9400584461032104⟩, ⟨false, 6485207791320577⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G2B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c
      ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S15G2B0.highPanels =
      [some ⟨⟨6271, 9216⟩, ⟨1023, 1024⟩, [⟨false, 20674375216413438⟩, ⟨false, 18716221893645376⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S15G2B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨29, 32⟩ ⟨1, 1⟩ supCol3N8To9S15G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6109, 25600⟩, [(⟨false, 24798868320521245⟩, ⟨false, 166180972749691771⟩), (⟨false, 25494142763693805⟩, ⟨false, 160028224431062509⟩)]⟩,
      some ⟨⟨6109, 25600⟩, ⟨17, 50⟩, [(⟨false, 15094951826790743⟩, ⟨false, 10771539161470799⟩), (⟨false, 13206880712779935⟩, ⟨false, 8396689629611468⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨6271, 9216⟩, [⟨false, 9400584461032104⟩, ⟨false, 6485207791320577⟩]⟩,
      some ⟨⟨6271, 9216⟩, ⟨1023, 1024⟩, [⟨false, 20674375216413438⟩, ⟨false, 18716221893645376⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S15G2B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ ⟨29, 32⟩ ⟨1, 1⟩ supCol3N8To9S15G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S15G2B0_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G2B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G2B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G2B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S15G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 253374078669729681⟩, ⟨false, 253374078669729681⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S15G2B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G2B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S15G2B0.highPanels)) (congrArg₂ List.append supCol3N8To9S15G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N8To9S15G2B0.c ⟨⟨false, 2828896373023105302⟩, ⟨false, 2828896373023105302⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 55683256392746708⟩, ⟨false, 55683256392746708⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S15G2B0.highPanels))) = []))))))
    supCol3N8To9S15G2B0_fin

private theorem supCol3N8To9S15G2_ok :
    checkSupportHGroupSpec [8, 9] ⟨3, 2⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2828896373023105302⟩ supCol3N8To9S15G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S15G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S15G2B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S15G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip15_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip15 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip15_head supCol3N8To9Strip15_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S15G0, supCol3N8To9S15G1, supCol3N8To9S15G2] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S15G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N8To9S15G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N8To9S15G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supCol3N8To9Strip16_dbase :
    computeStripDBaseHi supCol3N8To9Strip16.rhoLo supCol3N8To9Strip16.rhoHi supCol3N8To9Strip16.R
      supCol3N8To9Strip16.bRhoHiHi supCol3N8To9Strip16.bRhoLoHi supCol3N8To9Strip16.sRhoLo = some ⟨false, 2920734498723639987⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip16_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip16 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S16G0_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N8To9S16G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S16G0B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N8To9S16G0B0 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩, ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩, ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S16G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S16G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 39063913294105500⟩, ⟨false, 179953152758894413⟩), (⟨false, 39070566286827732⟩, ⟨false, 172117887137618845⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S16G0B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S16G0B0.lowPanels =
      [some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 6304021296837277⟩, ⟨false, 2950802254468976⟩), (⟨false, 5349596181950780⟩, ⟨false, 2180997279936369⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S16G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S16G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨2347, 3072⟩, [⟨false, 17495873706188894⟩, ⟨false, 12930221129234509⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S16G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S16G0B0.highPanels =
      [some ⟨⟨2347, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16742650952635670⟩, ⟨false, 15581293310856625⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S16G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N8To9S16G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3833, 12800⟩, [(⟨false, 39063913294105500⟩, ⟨false, 179953152758894413⟩), (⟨false, 39070566286827732⟩, ⟨false, 172117887137618845⟩)]⟩,
      some ⟨⟨3833, 12800⟩, ⟨17, 50⟩, [(⟨false, 6304021296837277⟩, ⟨false, 2950802254468976⟩), (⟨false, 5349596181950780⟩, ⟨false, 2180997279936369⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨2347, 3072⟩, [⟨false, 17495873706188894⟩, ⟨false, 12930221129234509⟩]⟩,
      some ⟨⟨2347, 3072⟩, ⟨1023, 1024⟩, [⟨false, 16742650952635670⟩, ⟨false, 15581293310856625⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S16G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨58823, 100000⟩ ⟨1, 1⟩ supCol3N8To9S16G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S16G0B0_bds supCol3N8To9Sl02_a0_eq supCol3N8To9Sl02_endN_eq supCol3N8To9Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S16G0B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S16G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S16G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S16G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S16G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S16G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S16G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N8To9S16G0B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S16G0B0.highPanels))) = []))))))
    supCol3N8To9S16G0B0_fin

private theorem supCol3N8To9S16G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ supCol3N8To9S16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S16G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S16G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S16G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip16_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip16 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip16_head supCol3N8To9Strip16_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S16G0] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S16G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
