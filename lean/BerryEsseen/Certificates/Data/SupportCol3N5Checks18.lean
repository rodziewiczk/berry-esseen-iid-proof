module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 18)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl18_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl18_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl18_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip19_dbase :
    computeStripDBaseHi supCol3N5Strip19.rhoLo supCol3N5Strip19.rhoHi supCol3N5Strip19.R
      supCol3N5Strip19.bRhoHiHi supCol3N5Strip19.bRhoLoHi supCol3N5Strip19.sRhoLo = some ⟨false, 2488032077602266043⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip19_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip19 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G0_head :
    checkSupportHGroupHeader ⟨197, 160⟩ supCol3N5S19G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G0B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨40609, 50000⟩ ⟨90609, 100000⟩ supCol3N5S19G0B0 =
      some (⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩, ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩, ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩, ⟨⟨false, 144221447936908184⟩, ⟨false, 144221447936908184⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c
      ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 144221447936908184⟩, ⟨false, 144221447936908184⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30790449358719618⟩, ⟨false, 192715388280862752⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c
      ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 12013649631451904⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c
      ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G0B0.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18374913488614284⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨40609, 50000⟩ ⟨90609, 100000⟩ supCol3N5S19G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 30790449358719618⟩, ⟨false, 192715388280862752⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 12013649631451904⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18374913488614284⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G0B0_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨40609, 50000⟩ ⟨90609, 100000⟩ supCol3N5S19G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G0B0_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 144221447936908184⟩, ⟨false, 144221447936908184⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 144221447936908184⟩, ⟨false, 144221447936908184⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S19G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G0B0.highPanels)) (congrArg₂ List.append supCol3N5S19G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G0B0.highPanels)) (congrArg₂ List.append supCol3N5S19G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G0B0.c ⟨⟨false, 2464185248656398317⟩, ⟨false, 2464185248656398317⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 18040973268263550⟩, ⟨false, 18040973268263550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G0B0.highPanels))) = []))))))
    supCol3N5S19G0B0_fin

private theorem supCol3N5S19G0_ok :
    checkSupportHGroupSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ supCol3N5S19G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S19G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S19G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S19G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S19G1_head :
    checkSupportHGroupHeader ⟨197, 160⟩ supCol3N5S19G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B0 =
      some (⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩, ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩, ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩, ⟨⟨false, 127579139631907906⟩, ⟨false, 127579139631907906⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c
      ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 127579139631907906⟩, ⟨false, 127579139631907906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29947422880935046⟩, ⟨false, 193345766003470039⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c
      ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 19535165982655380⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c
      ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11210432058980862⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29947422880935046⟩, ⟨false, 193345766003470039⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 19535165982655380⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11210432058980862⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B0_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G1B0_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 127579139631907906⟩, ⟨false, 127579139631907906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 127579139631907906⟩, ⟨false, 127579139631907906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S19G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B0.highPanels)) (congrArg₂ List.append supCol3N5S19G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B0.highPanels)) (congrArg₂ List.append supCol3N5S19G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B0.c ⟨⟨false, 2469310964028819927⟩, ⟨false, 2469310964028819927⟩⟩ ⟨⟨false, 2262162325683633133⟩, ⟨false, 2262162325683633133⟩⟩ ⟨⟨false, 14117558571143328⟩, ⟨false, 14117558571143328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B0.highPanels))) = []))))))
    supCol3N5S19G1B0_fin

private theorem supCol3N5S19G1B1_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B1 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩, ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩, ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 25607958269180057⟩, ⟨false, 194063722371471213⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B1.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 4324819435018668⟩, ⟨false, 3150245215671936⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨189, 256⟩, [⟨false, 8663536163908009⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B1.highPanels =
      [some ⟨⟨189, 256⟩, ⟨1023, 1024⟩, [⟨false, 18434526870620513⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 25607958269180057⟩, ⟨false, 194063722371471213⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 4324819435018668⟩, ⟨false, 3150245215671936⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨189, 256⟩, [⟨false, 8663536163908009⟩]⟩,
      some ⟨⟨189, 256⟩, ⟨1023, 1024⟩, [⟨false, 18434526870620513⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B1_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G1B1_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 141102226317752092⟩, ⟨false, 141102226317752092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B1.highPanels)) (congrArg₂ List.append supCol3N5S19G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B1.highPanels)) (congrArg₂ List.append supCol3N5S19G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B1.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2214819769913509403⟩, ⟨false, 2214819769913509403⟩⟩ ⟨⟨false, 17269031926519146⟩, ⟨false, 17269031926519146⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B1.highPanels))) = []))))))
    supCol3N5S19G1B1_fin

private theorem supCol3N5S19G1B2_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B2 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩, ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩, ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 18180196885441466⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11994748768748096⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨377, 512⟩, [⟨false, 8502979758626972⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B2.highPanels =
      [some ⟨⟨377, 512⟩, ⟨1023, 1024⟩, [⟨false, 18540864998873217⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 18180196885441466⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11994748768748096⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨377, 512⟩, [⟨false, 8502979758626972⟩]⟩,
      some ⟨⟨377, 512⟩, ⟨1023, 1024⟩, [⟨false, 18540864998873217⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B2_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G1B2_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 148922979885927937⟩, ⟨false, 148922979885927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B2.highPanels)) (congrArg₂ List.append supCol3N5S19G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B2.highPanels)) (congrArg₂ List.append supCol3N5S19G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B2.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2124445148961312906⟩, ⟨false, 2124445148961312906⟩⟩ ⟨⟨false, 19236395408954874⟩, ⟨false, 19236395408954874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B2.highPanels))) = []))))))
    supCol3N5S19G1B2_fin

private theorem supCol3N5S19G1B3_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B3 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩, ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩, ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11958527637947007⟩, ⟨false, 168629264306985141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B3.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17750359722291758⟩, ⟨false, 27887842700289424⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨167, 256⟩, [⟨false, 5751153434054447⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B3.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 21637884312411854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11958527637947007⟩, ⟨false, 168629264306985141⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17750359722291758⟩, ⟨false, 27887842700289424⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨167, 256⟩, [⟨false, 5751153434054447⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 21637884312411854⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B3_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G1B3_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 153006615537812604⟩, ⟨false, 153006615537812604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B3.highPanels)) (congrArg₂ List.append supCol3N5S19G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B3.highPanels)) (congrArg₂ List.append supCol3N5S19G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B3.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2035469716275230111⟩, ⟨false, 2035469716275230111⟩⟩ ⟨⟨false, 20305826810229630⟩, ⟨false, 20305826810229630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G1B3.highPanels))) = []))))))
    supCol3N5S19G1B3_fin

private theorem supCol3N5S19G1B4_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B4 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩, ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩, ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4887159594652694⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20948573244141205⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S19G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4167524761544896⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4872419246612088⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G1B4.highPanels =
      [some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 10515822215064391⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S19G1B4.highPanels =
      [some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11736276165500356⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4887159594652694⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20948573244141205⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4167524761544896⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4872419246612088⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 10515822215064391⟩]⟩,
      some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11736276165500356⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G1B4_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨90609, 100000⟩ ⟨371827, 400000⟩ supCol3N5S19G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G1B4_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S19G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S19G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 155759040766095859⟩, ⟨false, 155759040766095859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S19G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G1B4.highPanels)) (congrArg₂ List.append supCol3N5S19G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G1B4.highPanels)) (congrArg₂ List.append supCol3N5S19G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S19G1B4.highPanels)) (congrArg₂ List.append supCol3N5S19G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G1B4.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 1994864078661917695⟩, ⟨false, 1994864078661917695⟩⟩ ⟨⟨false, 21042957984071443⟩, ⟨false, 21042957984071443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S19G1B4.highPanels))) = []))))))))
    supCol3N5S19G1B4_fin

private theorem supCol3N5S19G1_ok :
    checkSupportHGroupSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ supCol3N5S19G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S19G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S19G1B0, supCol3N5S19G1B1, supCol3N5S19G1B2, supCol3N5S19G1B3, supCol3N5S19G1B4] at hsc
  cases hsc with
  | head => exact supCol3N5S19G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S19G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S19G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S19G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S19G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S19G2_head :
    checkSupportHGroupHeader ⟨197, 160⟩ supCol3N5S19G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G2B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨371827, 400000⟩ ⟨190609, 200000⟩ supCol3N5S19G2B0 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩, ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩, ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4868222512444188⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G2B0.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20877079356770306⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S19G2B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4194536462347316⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 5160208958591533⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G2B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1781, 2048⟩, [⟨false, 14352717053341704⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_high2 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S19G2B0.highPanels =
      [some ⟨⟨1781, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7670170336463128⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨371827, 400000⟩ ⟨190609, 200000⟩ supCol3N5S19G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4868222512444188⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20877079356770306⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4194536462347316⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 5160208958591533⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1781, 2048⟩, [⟨false, 14352717053341704⟩]⟩,
      some ⟨⟨1781, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7670170336463128⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G2B0_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨371827, 400000⟩ ⟨190609, 200000⟩ supCol3N5S19G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G2B0_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S19G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 155143145647926318⟩, ⟨false, 155143145647926318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S19G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G2B0.highPanels)) (congrArg₂ List.append supCol3N5S19G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G2B0.highPanels)) (congrArg₂ List.append supCol3N5S19G2B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S19G2B0.highPanels)) (congrArg₂ List.append supCol3N5S19G2B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G2B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 20876872835971157⟩, ⟨false, 20876872835971157⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S19G2B0.highPanels))) = []))))))))
    supCol3N5S19G2B0_fin

private theorem supCol3N5S19G2_ok :
    checkSupportHGroupSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ supCol3N5S19G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S19G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S19G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S19G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S19G3_head :
    checkSupportHGroupHeader ⟨197, 160⟩ supCol3N5S19G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G3B0_bds :
    computeSubcellBounds ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩ ⟨false, 2488032077602266043⟩
      ⟨190609, 200000⟩ ⟨1, 1⟩ supCol3N5S19G3B0 =
      some (⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩, ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩, ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩, ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 18280066778454283⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 12080262867547365⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S19G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨711, 1024⟩, [⟨false, 6486574625647969⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c
      ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S19G3B0.highPanels =
      [some ⟨⟨711, 1024⟩, ⟨1023, 1024⟩, [⟨false, 20419959469417260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S19G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨190609, 200000⟩ ⟨1, 1⟩ supCol3N5S19G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 18280066778454283⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 12080262867547365⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨711, 1024⟩, [⟨false, 6486574625647969⟩]⟩,
      some ⟨⟨711, 1024⟩, ⟨1023, 1024⟩, [⟨false, 20419959469417260⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S19G3B0_ok :
    checkSupportSubcellSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ ⟨190609, 200000⟩ ⟨1, 1⟩ supCol3N5S19G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S19G3B0_bds supCol3N5Sl18_a0_eq supCol3N5Sl18_endN_eq supCol3N5Sl18_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S19G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 149791303748106806⟩, ⟨false, 149791303748106806⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S19G3B0.highPanels)) (congrArg₂ List.append supCol3N5S19G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S19G3B0.highPanels)) (congrArg₂ List.append supCol3N5S19G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ supCol3N5S19G3B0.c ⟨⟨false, 2488032077602266043⟩, ⟨false, 2488032077602266043⟩⟩ ⟨⟨false, 2267536262447724526⟩, ⟨false, 2267536262447724526⟩⟩ ⟨⟨false, 19461372338794993⟩, ⟨false, 19461372338794993⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S19G3B0.highPanels))) = []))))))
    supCol3N5S19G3B0_fin

private theorem supCol3N5S19G3_ok :
    checkSupportHGroupSpec [5] ⟨49, 40⟩ ⟨197, 160⟩ ⟨13, 5⟩ ⟨463386913, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2488032077602266043⟩ supCol3N5S19G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S19G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S19G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S19G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip19_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip19 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip19_head supCol3N5Strip19_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S19G0, supCol3N5S19G1, supCol3N5S19G2, supCol3N5S19G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S19G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S19G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S19G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S19G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
