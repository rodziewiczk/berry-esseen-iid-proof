module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 16)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl16_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl16_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl16_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip16_dbase :
    computeStripDBaseHi supCol3N5Strip16.rhoLo supCol3N5Strip16.rhoHi supCol3N5Strip16.R
      supCol3N5Strip16.bRhoHiHi supCol3N5Strip16.bRhoLoHi supCol3N5Strip16.sRhoLo = some ⟨false, 2477962543038456668⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip16_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip16 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G0_head :
    checkSupportHGroupHeader ⟨39, 32⟩ supCol3N5S16G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G0B0_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨82051, 100000⟩ ⟨182051, 200000⟩ supCol3N5S16G0B0 =
      some (⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩, ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩, ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩, ⟨⟨false, 139627522657967598⟩, ⟨false, 139627522657967598⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c
      ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 139627522657967598⟩, ⟨false, 139627522657967598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30548413486427153⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c
      ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8623879687045235⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c
      ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21665381517063659⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨82051, 100000⟩ ⟨182051, 200000⟩ supCol3N5S16G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30548413486427153⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 8623879687045235⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21665381517063659⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G0B0_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨82051, 100000⟩ ⟨182051, 200000⟩ supCol3N5S16G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G0B0_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 139627522657967598⟩, ⟨false, 139627522657967598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S16G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 139627522657967598⟩, ⟨false, 139627522657967598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S16G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G0B0.highPanels)) (congrArg₂ List.append supCol3N5S16G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G0B0.highPanels)) (congrArg₂ List.append supCol3N5S16G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G0B0.c ⟨⟨false, 2454575647915500247⟩, ⟨false, 2454575647915500247⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 16909950075265057⟩, ⟨false, 16909950075265057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G0B0.highPanels))) = []))))))
    supCol3N5S16G0B0_fin

private theorem supCol3N5S16G0_ok :
    checkSupportHGroupSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ supCol3N5S16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S16G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S16G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S16G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S16G1_head :
    checkSupportHGroupHeader ⟨39, 32⟩ supCol3N5S16G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B0_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B0 =
      some (⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩, ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩, ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩, ⟨⟨false, 123495456708182272⟩, ⟨false, 123495456708182272⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c
      ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 123495456708182272⟩, ⟨false, 123495456708182272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29088877918692630⟩, ⟨false, 193345766003470039⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c
      ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18146191988552392⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c
      ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10988779361509041⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29088877918692630⟩, ⟨false, 193345766003470039⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18146191988552392⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10988779361509041⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B0_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B0_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 123495456708182272⟩, ⟨false, 123495456708182272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 123495456708182272⟩, ⟨false, 123495456708182272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S16G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B0.highPanels)) (congrArg₂ List.append supCol3N5S16G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B0.highPanels)) (congrArg₂ List.append supCol3N5S16G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B0.c ⟨⟨false, 2458663770188719191⟩, ⟨false, 2458663770188719191⟩⟩ ⟨⟨false, 2203768751047222710⟩, ⟨false, 2203768751047222710⟩⟩ ⟨⟨false, 13228244738797934⟩, ⟨false, 13228244738797934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B0.highPanels))) = []))))))
    supCol3N5S16G1B0_fin

private theorem supCol3N5S16G1B1_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B1 =
      some (⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩, ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩, ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩, ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c
      ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 19651733018072956⟩, ⟨false, 188116899921221264⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c
      ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B1.lowPanels =
      [some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 8880398837419110⟩, ⟨false, 9002011568573751⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c
      ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨379, 512⟩, [⟨false, 8776213785989399⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c
      ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B1.highPanels =
      [some ⟨⟨379, 512⟩, ⟨1023, 1024⟩, [⟨false, 17717022790587497⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 19651733018072956⟩, ⟨false, 188116899921221264⟩)]⟩,
      some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 8880398837419110⟩, ⟨false, 9002011568573751⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨379, 512⟩, [⟨false, 8776213785989399⟩]⟩,
      some ⟨⟨379, 512⟩, ⟨1023, 1024⟩, [⟨false, 17717022790587497⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B1_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B1_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 136662431658341245⟩, ⟨false, 136662431658341245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B1.highPanels)) (congrArg₂ List.append supCol3N5S16G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B1.highPanels)) (congrArg₂ List.append supCol3N5S16G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B1.c ⟨⟨false, 2477153963026663584⟩, ⟨false, 2477153963026663584⟩⟩ ⟨⟨false, 2157015941198167075⟩, ⟨false, 2157015941198167075⟩⟩ ⟨⟨false, 16199385779641285⟩, ⟨false, 16199385779641285⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B1.highPanels))) = []))))))
    supCol3N5S16G1B1_fin

private theorem supCol3N5S16G1B2_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B2 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩, ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩, ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17660139319157714⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11650243162027125⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6147608938085483⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B2.highPanels =
      [some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17660139319157714⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11650243162027125⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6147608938085483⟩]⟩,
      some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B2_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B2_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 144291686595904418⟩, ⟨false, 144291686595904418⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B2.highPanels)) (congrArg₂ List.append supCol3N5S16G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B2.highPanels)) (congrArg₂ List.append supCol3N5S16G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2069393502340260359⟩, ⟨false, 2069393502340260359⟩⟩ ⟨⟨false, 18058550159310695⟩, ⟨false, 18058550159310695⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B2.highPanels))) = []))))))
    supCol3N5S16G1B2_fin

private theorem supCol3N5S16G1B3_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B3 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩, ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩, ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11610183738190591⟩, ⟨false, 168629264306985141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B3.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17286672496249459⟩, ⟨false, 27889709423185096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨21, 32⟩, [⟨false, 5450592067321647⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B3.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20762138704535534⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11610183738190591⟩, ⟨false, 168629264306985141⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17286672496249459⟩, ⟨false, 27889709423185096⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨21, 32⟩, [⟨false, 5450592067321647⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20762138704535534⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B3_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B3_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 148280307392229534⟩, ⟨false, 148280307392229534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B3.highPanels)) (congrArg₂ List.append supCol3N5S16G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B3.highPanels)) (congrArg₂ List.append supCol3N5S16G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1984772740977893525⟩, ⟨false, 1984772740977893525⟩⟩ ⟨⟨false, 19070725519888532⟩, ⟨false, 19070725519888532⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B3.highPanels))) = []))))))
    supCol3N5S16G1B3_fin

private theorem supCol3N5S16G1B4_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B4 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩, ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩, ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6769081522119881⟩, ⟨false, 148474443321640228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 22343367210757359⟩, ⟨false, 48028188437509888⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4547066988223245⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B4.highPanels =
      [some ⟨⟨421, 700⟩, ⟨701, 768⟩, [⟨false, 17670403584920004⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G1B4.highPanels =
      [some ⟨⟨701, 768⟩, ⟨1023, 1024⟩, [⟨false, 3806549916556445⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6769081522119881⟩, ⟨false, 148474443321640228⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 22343367210757359⟩, ⟨false, 48028188437509888⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4547066988223245⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨701, 768⟩, [⟨false, 17670403584920004⟩]⟩,
      some ⟨⟨701, 768⟩, ⟨1023, 1024⟩, [⟨false, 3806549916556445⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B4_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B4_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 150308147602954245⟩, ⟨false, 150308147602954245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G1B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B4.highPanels)) (congrArg₂ List.append supCol3N5S16G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B4.highPanels)) (congrArg₂ List.append supCol3N5S16G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G1B4.highPanels)) (congrArg₂ List.append supCol3N5S16G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1930962735612474939⟩, ⟨false, 1930962735612474939⟩⟩ ⟨⟨false, 19595904097161991⟩, ⟨false, 19595904097161991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G1B4.highPanels))) = []))))))))
    supCol3N5S16G1B4_fin

private theorem supCol3N5S16G1B5_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B5 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩, ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩, ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4749486393855727⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20403852881827502⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G1B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4042804604654477⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G1B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4647456252006988⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G1B5.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G1B5.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4749486393855727⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20403852881827502⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4042804604654477⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4647456252006988⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G1B5_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨182051, 200000⟩ ⟨746153, 800000⟩ supCol3N5S16G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G1B5_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S16G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 151234400251819657⟩, ⟨false, 151234400251819657⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G1B5.highPanels)) (congrArg₂ List.append supCol3N5S16G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G1B5.highPanels)) (congrArg₂ List.append supCol3N5S16G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G1B5.highPanels)) (congrArg₂ List.append supCol3N5S16G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G1B5.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 1909248851849934787⟩, ⟨false, 1909248851849934787⟩⟩ ⟨⟨false, 19838162206304776⟩, ⟨false, 19838162206304776⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G1B5.highPanels))) = []))))))))
    supCol3N5S16G1B5_fin

private theorem supCol3N5S16G1_ok :
    checkSupportHGroupSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ supCol3N5S16G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S16G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S16G1B0, supCol3N5S16G1B1, supCol3N5S16G1B2, supCol3N5S16G1B3, supCol3N5S16G1B4, supCol3N5S16G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S16G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S16G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S16G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S16G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S16G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S16G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S16G2_head :
    checkSupportHGroupHeader ⟨39, 32⟩ supCol3N5S16G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B0_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B0 =
      some (⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩, ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩, ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩, ⟨⟨false, 130229103457923912⟩, ⟨false, 130229103457923912⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c
      ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 130229103457923912⟩, ⟨false, 130229103457923912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28491812538350922⟩, ⟨false, 197311359143754226⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c
      ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1459, 1792⟩, [⟨false, 14066049513281149⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c
      ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B0.highPanels =
      [some ⟨⟨1459, 1792⟩, ⟨1023, 1024⟩, [⟨false, 12379297691856804⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28491812538350922⟩, ⟨false, 197311359143754226⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1459, 1792⟩, [⟨false, 14066049513281149⟩]⟩,
      some ⟨⟨1459, 1792⟩, ⟨1023, 1024⟩, [⟨false, 12379297691856804⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B0_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G2B0_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 130229103457923912⟩, ⟨false, 130229103457923912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 130229103457923912⟩, ⟨false, 130229103457923912⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S16G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B0.highPanels)) (congrArg₂ List.append supCol3N5S16G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B0.highPanels)) (congrArg₂ List.append supCol3N5S16G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B0.c ⟨⟨false, 2471476843020242375⟩, ⟨false, 2471476843020242375⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 14710124947524489⟩, ⟨false, 14710124947524489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G2B0.highPanels))) = []))))))
    supCol3N5S16G2B0_fin

private theorem supCol3N5S16G2B1_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B1 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩, ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩, ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 20319832500831019⟩, ⟨false, 188116899921221264⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B1.lowPanels =
      [some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 9162161516078248⟩, ⟨false, 9002011568573751⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6053635622852498⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B1.highPanels =
      [some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 20319832500831019⟩, ⟨false, 188116899921221264⟩)]⟩,
      some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 9162161516078248⟩, ⟨false, 9002011568573751⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6053635622852498⟩]⟩,
      some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B1_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G2B1_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 141691501444408489⟩, ⟨false, 141691501444408489⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B1.highPanels)) (congrArg₂ List.append supCol3N5S16G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B1.highPanels)) (congrArg₂ List.append supCol3N5S16G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B1.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 17413571957283433⟩, ⟨false, 17413571957283433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G2B1.highPanels))) = []))))))
    supCol3N5S16G2B1_fin

private theorem supCol3N5S16G2B2_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B2 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩, ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩, ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 12333713522559265⟩, ⟨false, 170733473700519289⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B2.lowPanels =
      [some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 17416798950957286⟩, ⟨false, 26320477242729369⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨8143, 12800⟩, [⟨false, 4454648487639116⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B2.highPanels =
      [some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 21067843023235181⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 12333713522559265⟩, ⟨false, 170733473700519289⟩)]⟩,
      some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 17416798950957286⟩, ⟨false, 26320477242729369⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨8143, 12800⟩, [⟨false, 4454648487639116⟩]⟩,
      some ⟨⟨8143, 12800⟩, ⟨1023, 1024⟩, [⟨false, 21067843023235181⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B2_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G2B2_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 148427430942532781⟩, ⟨false, 148427430942532781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B2.highPanels)) (congrArg₂ List.append supCol3N5S16G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B2.highPanels)) (congrArg₂ List.append supCol3N5S16G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B2.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2145342680256903515⟩, ⟨false, 2145342680256903515⟩⟩ ⟨⟨false, 19108588198042968⟩, ⟨false, 19108588198042968⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G2B2.highPanels))) = []))))))
    supCol3N5S16G2B2_fin

private theorem supCol3N5S16G2B3_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B3 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩, ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩, ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4734430850401944⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20343612046242449⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_low2 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G2B3.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4054474529657202⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4718684187691800⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B3.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G2B3.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4734430850401944⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20343612046242449⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4054474529657202⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4718684187691800⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B3_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G2B3_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B3.highPanels)) (congrArg₂ List.append supCol3N5S16G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B3.highPanels)) (congrArg₂ List.append supCol3N5S16G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G2B3.highPanels)) (congrArg₂ List.append supCol3N5S16G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B3.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2075156180212374213⟩, ⟨false, 2075156180212374213⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G2B3.highPanels))) = []))))))))
    supCol3N5S16G2B3_fin

private theorem supCol3N5S16G2B4_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B4 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩, ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩, ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4734430846983584⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20343598611949153⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4049479637880197⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4718684187691800⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G2B4.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S16G2B4.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4734430846983584⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20343598611949153⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4049479637880197⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4718684187691800⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11779817445107837⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9518839224454794⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G2B4_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨746153, 800000⟩ ⟨382051, 400000⟩ supCol3N5S16G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G2B4_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S16G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 150744284001312279⟩, ⟨false, 150744284001312279⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G2B4.highPanels)) (congrArg₂ List.append supCol3N5S16G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G2B4.highPanels)) (congrArg₂ List.append supCol3N5S16G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S16G2B4.highPanels)) (congrArg₂ List.append supCol3N5S16G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G2B4.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2043618225741736843⟩, ⟨false, 2043618225741736843⟩⟩ ⟨⟨false, 19709788626778417⟩, ⟨false, 19709788626778417⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S16G2B4.highPanels))) = []))))))))
    supCol3N5S16G2B4_fin

private theorem supCol3N5S16G2_ok :
    checkSupportHGroupSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ supCol3N5S16G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S16G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S16G2B0, supCol3N5S16G2B1, supCol3N5S16G2B2, supCol3N5S16G2B3, supCol3N5S16G2B4] at hsc
  cases hsc with
  | head => exact supCol3N5S16G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S16G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S16G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S16G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S16G2B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S16G3_head :
    checkSupportHGroupHeader ⟨39, 32⟩ supCol3N5S16G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G3B0_bds :
    computeSubcellBounds ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩ ⟨false, 2477962543038456668⟩
      ⟨382051, 400000⟩ ⟨1, 1⟩ supCol3N5S16G3B0 =
      some (⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩, ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩, ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩, ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17794651958010667⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11627049825495404⟩, ⟨false, 13390488756864659⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S16G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6191451133884713⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c
      ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S16G3B0.highPanels =
      [some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S16G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨382051, 400000⟩ ⟨1, 1⟩ supCol3N5S16G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17794651958010667⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11627049825495404⟩, ⟨false, 13390488756864659⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 6191451133884713⟩]⟩,
      some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19653325897207583⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S16G3B0_ok :
    checkSupportSubcellSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ ⟨382051, 400000⟩ ⟨1, 1⟩ supCol3N5S16G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S16G3B0_bds supCol3N5Sl16_a0_eq supCol3N5Sl16_endN_eq supCol3N5Sl16_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S16G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S16G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 145464581002672854⟩, ⟨false, 145464581002672854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S16G3B0.highPanels)) (congrArg₂ List.append supCol3N5S16G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S16G3B0.highPanels)) (congrArg₂ List.append supCol3N5S16G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ supCol3N5S16G3B0.c ⟨⟨false, 2477962543038456668⟩, ⟨false, 2477962543038456668⟩⟩ ⟨⟨false, 2207286816077947358⟩, ⟨false, 2207286816077947358⟩⟩ ⟨⟨false, 18353326086582831⟩, ⟨false, 18353326086582831⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S16G3B0.highPanels))) = []))))))
    supCol3N5S16G3B0_fin

private theorem supCol3N5S16G3_ok :
    checkSupportHGroupSpec [5] ⟨389, 320⟩ ⟨39, 32⟩ ⟨13, 5⟩ ⟨930539897, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2477962543038456668⟩ supCol3N5S16G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S16G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S16G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S16G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip16_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip16 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip16_head supCol3N5Strip16_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S16G0, supCol3N5S16G1, supCol3N5S16G2, supCol3N5S16G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S16G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S16G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S16G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S16G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
