module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 09)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl09_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl09_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl09_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip09_dbase :
    computeStripDBaseHi supCol3N5Strip09.rhoLo supCol3N5Strip09.rhoHi supCol3N5Strip09.R
      supCol3N5Strip09.bRhoHiHi supCol3N5Strip09.bRhoLoHi supCol3N5Strip09.sRhoLo = some ⟨false, 2469171929311728110⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip09_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip09 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G0_head :
    checkSupportHGroupHeader ⟨773, 640⟩ supCol3N5S09G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G0B0_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨41397, 50000⟩ ⟨91397, 100000⟩ supCol3N5S09G0B0 =
      some (⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩, ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩, ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩, ⟨⟨false, 135538755658960924⟩, ⟨false, 135538755658960924⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c
      ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 135538755658960924⟩, ⟨false, 135538755658960924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29742306714096852⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c
      ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7995924792885843⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c
      ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21115243385444255⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41397, 50000⟩ ⟨91397, 100000⟩ supCol3N5S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29742306714096852⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7995924792885843⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 21115243385444255⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G0B0_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨41397, 50000⟩ ⟨91397, 100000⟩ supCol3N5S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G0B0_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 135538755658960924⟩, ⟨false, 135538755658960924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 135538755658960924⟩, ⟨false, 135538755658960924⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G0B0.highPanels)) (congrArg₂ List.append supCol3N5S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G0B0.highPanels)) (congrArg₂ List.append supCol3N5S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G0B0.c ⟨⟨false, 2446248672348477295⟩, ⟨false, 2446248672348477295⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 15934089365298158⟩, ⟨false, 15934089365298158⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G0B0.highPanels))) = []))))))
    supCol3N5S09G0B0_fin

private theorem supCol3N5S09G0_ok :
    checkSupportHGroupSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ supCol3N5S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S09G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S09G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S09G1_head :
    checkSupportHGroupHeader ⟨773, 640⟩ supCol3N5S09G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B0_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B0 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩, ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩, ⟨⟨false, 128947596337512182⟩, ⟨false, 128947596337512182⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 128947596337512182⟩, ⟨false, 128947596337512182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28556387385601444⟩, ⟨false, 192796075493031091⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7550964597552673⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B0.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21222801797802750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 28556387385601444⟩, ⟨false, 192796075493031091⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 7550964597552673⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 21222801797802750⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B0_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B0_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 128947596337512182⟩, ⟨false, 128947596337512182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 128947596337512182⟩, ⟨false, 128947596337512182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S09G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B0.highPanels)) (congrArg₂ List.append supCol3N5S09G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B0.highPanels)) (congrArg₂ List.append supCol3N5S09G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 14422042207367842⟩, ⟨false, 14422042207367842⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G1B0.highPanels))) = []))))))
    supCol3N5S09G1B0_fin

private theorem supCol3N5S09G1B1_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B1 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩, ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩, ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17427953352544862⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B1.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11291695294104574⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7724317124725586⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B1.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21328409338864973⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17427953352544862⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11291695294104574⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7724317124725586⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21328409338864973⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B1_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B1_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 142499672196318787⟩, ⟨false, 142499672196318787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B1.highPanels)) (congrArg₂ List.append supCol3N5S09G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B1.highPanels)) (congrArg₂ List.append supCol3N5S09G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B1.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17612783259674585⟩, ⟨false, 17612783259674585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G1B1.highPanels))) = []))))))
    supCol3N5S09G1B1_fin

private theorem supCol3N5S09G1B2_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B2 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩, ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩, ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4924345698081537⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B2.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨17881, 51200⟩, [(⟨false, 23371911243185893⟩, ⟨false, 57314778127912443⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B2.lowPanels =
      [some ⟨⟨17881, 51200⟩, ⟨9, 25⟩, [(⟨false, 840747410173525⟩, ⟨false, 587474724159528⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3992019606988680⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B2.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6595, 7168⟩, [⟨false, 21258822219048617⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B2.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3452175130555994⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4924345698081537⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨17881, 51200⟩, [(⟨false, 23371911243185893⟩, ⟨false, 57314778127912443⟩)]⟩,
      some ⟨⟨17881, 51200⟩, ⟨9, 25⟩, [(⟨false, 840747410173525⟩, ⟨false, 587474724159528⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3992019606988680⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6595, 7168⟩, [⟨false, 21258822219048617⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3452175130555994⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B2_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B2_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B2_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B2_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 146343820458981830⟩, ⟨false, 146343820458981830⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B2.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B2.highPanels)) (congrArg₂ List.append supCol3N5S09G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B2.highPanels)) (congrArg₂ List.append supCol3N5S09G1B2_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B2.highPanels)) (congrArg₂ List.append supCol3N5S09G1B2_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B2.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2043792012329606999⟩, ⟨false, 2043792012329606999⟩⟩ ⟨⟨false, 18575864619537881⟩, ⟨false, 18575864619537881⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B2.highPanels))) = []))))))))
    supCol3N5S09G1B2_fin

private theorem supCol3N5S09G1B3_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B3 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩, ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩, ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4940421179042210⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21490760974790149⟩, ⟨false, 55786150805978631⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B3.lowPanels =
      [some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2752409981480696⟩, ⟨false, 2110421004089509⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4003538755011972⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨789, 896⟩, [⟨false, 17606413950108145⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B3.highPanels =
      [some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 7065847174038370⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4940421179042210⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21490760974790149⟩, ⟨false, 55786150805978631⟩)]⟩,
      some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2752409981480696⟩, ⟨false, 2110421004089509⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4003538755011972⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨789, 896⟩, [⟨false, 17606413950108145⟩]⟩,
      some ⟨⟨789, 896⟩, ⟨1023, 1024⟩, [⟨false, 7065847174038370⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B3_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B3_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 146833833900604754⟩, ⟨false, 146833833900604754⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B3.highPanels)) (congrArg₂ List.append supCol3N5S09G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B3.highPanels)) (congrArg₂ List.append supCol3N5S09G1B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B3.highPanels)) (congrArg₂ List.append supCol3N5S09G1B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B3.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1987263652946137785⟩, ⟨false, 1987263652946137785⟩⟩ ⟨⟨false, 18700470666736789⟩, ⟨false, 18700470666736789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B3.highPanels))) = []))))))))
    supCol3N5S09G1B3_fin

private theorem supCol3N5S09G1B4_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B4 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩, ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩, ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988124040454⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453454385242834⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825496782100716⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B4.highPanels =
      [some ⟨⟨421, 700⟩, ⟨11775, 14336⟩, [⟨false, 11417350565050890⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B4.highPanels =
      [some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 13192268066325330⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988124040454⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453454385242834⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825496782100716⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨11775, 14336⟩, [⟨false, 11417350565050890⟩]⟩,
      some ⟨⟨11775, 14336⟩, ⟨1023, 1024⟩, [⟨false, 13192268066325330⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B4_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B4_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B4.highPanels)) (congrArg₂ List.append supCol3N5S09G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B4.highPanels)) (congrArg₂ List.append supCol3N5S09G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B4.highPanels)) (congrArg₂ List.append supCol3N5S09G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B4.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982787659918636372⟩, ⟨false, 1982787659918636372⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B4.highPanels))) = []))))))))
    supCol3N5S09G1B4_fin

private theorem supCol3N5S09G1B5_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B5 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩, ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩, ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123938798⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453450830641096⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825365604150528⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B5.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B5.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123938798⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453450830641096⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825365604150528⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B5_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B5_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B5.highPanels)) (congrArg₂ List.append supCol3N5S09G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B5.highPanels)) (congrArg₂ List.append supCol3N5S09G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B5.highPanels)) (congrArg₂ List.append supCol3N5S09G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B5.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1982022215554370630⟩, ⟨false, 1982022215554370630⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B5.highPanels))) = []))))))))
    supCol3N5S09G1B5_fin

private theorem supCol3N5S09G1B6_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B6 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩, ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩, ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123705536⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453442715341442⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825065416231815⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B6.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B6.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123705536⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453442715341442⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3825065416231815⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B6_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B6_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B6.highPanels)) (congrArg₂ List.append supCol3N5S09G1B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B6.highPanels)) (congrArg₂ List.append supCol3N5S09G1B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B6.highPanels)) (congrArg₂ List.append supCol3N5S09G1B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B6.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1980267366842958637⟩, ⟨false, 1980267366842958637⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B6.highPanels))) = []))))))))
    supCol3N5S09G1B6_fin

private theorem supCol3N5S09G1B7_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B7 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩, ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩, ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B7.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123113295⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B7.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453422367193131⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B7.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3824308332445614⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B7.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B7.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B7.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B7_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B7 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988123113295⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453422367193131⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3824308332445614⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B7_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B7 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B7_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B7.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B7_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B7.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B7_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B7.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B7_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B7.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B7.highPanels)) (congrArg₂ List.append supCol3N5S09G1B7_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B7.highPanels)) (congrArg₂ List.append supCol3N5S09G1B7_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B7.highPanels)) (congrArg₂ List.append supCol3N5S09G1B7_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B7.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1975821599516518144⟩, ⟨false, 1975821599516518144⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B7.highPanels))) = []))))))))
    supCol3N5S09G1B7_fin

private theorem supCol3N5S09G1B8_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B8 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩, ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩, ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B8.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988117222573⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B8.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453290905459023⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_low2 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B8.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3817209234341526⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G1B8.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G1B8.highPanels =
      [some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_high2 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S09G1B8.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G1B8_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B8 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4951988117222573⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20453290905459023⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3817209234341526⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4011876908112750⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨6029, 7168⟩, [⟨false, 13471796137949611⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11152918333772121⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G1B8_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨91397, 100000⟩ ⟨191397, 200000⟩ supCol3N5S09G1B8 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G1B8_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B8.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B8_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B8.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B8_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B8.lowPanels)) (congrArg₂ List.append supCol3N5S09G1B8_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 147186392713911665⟩, ⟨false, 147186392713911665⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B8.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G1B8.highPanels)) (congrArg₂ List.append supCol3N5S09G1B8_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G1B8.highPanels)) (congrArg₂ List.append supCol3N5S09G1B8_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S09G1B8.highPanels)) (congrArg₂ List.append supCol3N5S09G1B8_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G1B8.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 1932333745944532163⟩, ⟨false, 1932333745944532163⟩⟩ ⟨⟨false, 18790380883320694⟩, ⟨false, 18790380883320694⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S09G1B8.highPanels))) = []))))))))
    supCol3N5S09G1B8_fin

private theorem supCol3N5S09G1_ok :
    checkSupportHGroupSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ supCol3N5S09G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S09G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S09G1B0, supCol3N5S09G1B1, supCol3N5S09G1B2, supCol3N5S09G1B3, supCol3N5S09G1B4, supCol3N5S09G1B5, supCol3N5S09G1B6, supCol3N5S09G1B7, supCol3N5S09G1B8] at hsc
  cases hsc with
  | head => exact supCol3N5S09G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S09G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S09G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S09G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S09G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S09G1B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S09G1B6_ok
              | tail _ hsc =>
                cases hsc with
                | head => exact supCol3N5S09G1B7_ok
                | tail _ hsc =>
                  cases hsc with
                  | head => exact supCol3N5S09G1B8_ok
                  | tail _ hsc =>
                    nomatch hsc

private theorem supCol3N5S09G2_head :
    checkSupportHGroupHeader ⟨773, 640⟩ supCol3N5S09G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G2B0_bds :
    computeSubcellBounds ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩ ⟨false, 2469171929311728110⟩
      ⟨191397, 200000⟩ ⟨1, 1⟩ supCol3N5S09G2B0 =
      some (⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩, ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩, ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩, ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17324550447825881⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G2B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11349374441791081⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S09G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7698442504107877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c
      ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S09G2B0.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21328409338864973⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S09G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨191397, 200000⟩ ⟨1, 1⟩ supCol3N5S09G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17324550447825881⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11349374441791081⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7698442504107877⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21328409338864973⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S09G2B0_ok :
    checkSupportSubcellSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ ⟨191397, 200000⟩ ⟨1, 1⟩ supCol3N5S09G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S09G2B0_bds supCol3N5Sl09_a0_eq supCol3N5Sl09_endN_eq supCol3N5Sl09_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S09G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S09G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 141593951888914059⟩, ⟨false, 141593951888914059⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S09G2B0.highPanels)) (congrArg₂ List.append supCol3N5S09G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S09G2B0.highPanels)) (congrArg₂ List.append supCol3N5S09G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ supCol3N5S09G2B0.c ⟨⟨false, 2469171929311728110⟩, ⟨false, 2469171929311728110⟩⟩ ⟨⟨false, 2154568550504392343⟩, ⟨false, 2154568550504392343⟩⟩ ⟨⟨false, 17389602962048040⟩, ⟨false, 17389602962048040⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S09G2B0.highPanels))) = []))))))
    supCol3N5S09G2B0_fin

private theorem supCol3N5S09G2_ok :
    checkSupportHGroupSpec [5] ⟨193, 160⟩ ⟨773, 640⟩ ⟨13, 5⟩ ⟨186770551, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2469171929311728110⟩ supCol3N5S09G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S09G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S09G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S09G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip09_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip09_head supCol3N5Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S09G0, supCol3N5S09G1, supCol3N5S09G2] at hgrp
  cases hgrp with
  | head => exact supCol3N5S09G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S09G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S09G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
