module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Data

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N8To9Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip17_dbase :
    computeStripDBaseHi supCol3N8To9Strip17.rhoLo supCol3N8To9Strip17.rhoHi supCol3N8To9Strip17.R
      supCol3N8To9Strip17.bRhoHiHi supCol3N8To9Strip17.bRhoLoHi supCol3N8To9Strip17.sRhoLo = some ⟨false, 3062963527285050871⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9Strip17_head :
    checkSupportStripHeader [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip17 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G0_head :
    checkSupportHGroupHeader ⟨7361, 4000⟩ supCol3N8To9S17G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G0B0_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩ ⟨false, 3062963527285050871⟩
      ⟨2717, 5000⟩ ⟨7717, 10000⟩ supCol3N8To9S17G0B0 =
      some (⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩, ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩, ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩, ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G0B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c
      ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 51422832467481111⟩, ⟨false, 186005344913530892⟩), (⟨false, 50601706447694644⟩, ⟨false, 177375443516746242⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G0B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c
      ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1843, 2304⟩, [⟨false, 25864432919642828⟩, ⟨false, 20028365203274692⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G0B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c
      ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G0B0.highPanels =
      [some ⟨⟨1843, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15208491701067266⟩, ⟨false, 14486881134406864⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G0B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2717, 5000⟩ ⟨7717, 10000⟩ supCol3N8To9S17G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 51422832467481111⟩, ⟨false, 186005344913530892⟩), (⟨false, 50601706447694644⟩, ⟨false, 177375443516746242⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1843, 2304⟩, [⟨false, 25864432919642828⟩, ⟨false, 20028365203274692⟩]⟩,
      some ⟨⟨1843, 2304⟩, ⟨1023, 1024⟩, [⟨false, 15208491701067266⟩, ⟨false, 14486881134406864⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G0B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ ⟨2717, 5000⟩ ⟨7717, 10000⟩ supCol3N8To9S17G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S17G0B0_bds supCol3N8To9Sl03_a0_eq supCol3N8To9Sl03_endN_eq supCol3N8To9Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G0B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 321426615372612568⟩, ⟨false, 321426615372612568⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S17G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G0B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G0B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G0B0.c ⟨⟨false, 3011373323957853960⟩, ⟨false, 3011373323957853960⟩⟩ ⟨⟨false, 6100060013653713959⟩, ⟨false, 6100060013653713959⟩⟩ ⟨⟨false, 89611537868854710⟩, ⟨false, 89611537868854710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S17G0B0.highPanels))) = []))))))
    supCol3N8To9S17G0B0_fin

private theorem supCol3N8To9S17G0_ok :
    checkSupportHGroupSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ supCol3N8To9S17G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S17G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S17G0B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S17G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N8To9S17G1_head :
    checkSupportHGroupHeader ⟨7361, 4000⟩ supCol3N8To9S17G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G1B0_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩ ⟨false, 3062963527285050871⟩
      ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B0 =
      some (⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩, ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩, ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩, ⟨⟨false, 294997215820076274⟩, ⟨false, 294997215820076274⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 294997215820076274⟩, ⟨false, 294997215820076274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 49119422001820370⟩, ⟨false, 191870792097702542⟩), (⟨false, 48156160175648942⟩, ⟨false, 182885857630988433⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1237, 1536⟩, [⟨false, 24595802883652982⟩, ⟨false, 19000447690116844⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G1B0.highPanels =
      [some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 13889359356045791⟩, ⟨false, 13171478906372328⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 49119422001820370⟩, ⟨false, 191870792097702542⟩), (⟨false, 48156160175648942⟩, ⟨false, 182885857630988433⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1237, 1536⟩, [⟨false, 24595802883652982⟩, ⟨false, 19000447690116844⟩]⟩,
      some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 13889359356045791⟩, ⟨false, 13171478906372328⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G1B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S17G1B0_bds supCol3N8To9Sl03_a0_eq supCol3N8To9Sl03_endN_eq supCol3N8To9Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 294997215820076274⟩, ⟨false, 294997215820076274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G1B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 294997215820076274⟩, ⟨false, 294997215820076274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N8To9S17G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G1B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G1B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G1B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241629⟩, ⟨false, 6308843410929241629⟩⟩ ⟨⟨false, 75480730469393176⟩, ⟨false, 75480730469393176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S17G1B0.highPanels))) = []))))))
    supCol3N8To9S17G1B0_fin

private theorem supCol3N8To9S17G1B1_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩ ⟨false, 3062963527285050871⟩
      ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B1 =
      some (⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩, ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩, ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩, ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_low0 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 5154942379479951⟩, ⟨false, 117358481254055714⟩), (⟨false, 5670974393939400⟩, ⟨false, 116002361874853308⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_low1 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G1B1.lowPanels =
      [some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 31875162603872866⟩, ⟨false, 67766467631351176⟩), (⟨false, 31792037150988009⟩, ⟨false, 61663851844487889⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_low2 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N8To9S17G1B1.lowPanels =
      [some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 11653214974186483⟩, ⟨false, 5991596236532428⟩), (⟨false, 10132639821027574⟩, ⟨false, 4589228345990451⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_high0 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G1B1.highPanels =
      [some ⟨⟨7, 20⟩, ⟨31, 50⟩, [⟨false, 14632334119426646⟩, ⟨false, 10660754506212078⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_high1 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G1B1.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1927, 2048⟩, [⟨false, 22520821224723122⟩, ⟨false, 19843072273285301⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_high2 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N8To9S17G1B1.highPanels =
      [some ⟨⟨1927, 2048⟩, ⟨1023, 1024⟩, [⟨false, 1885415982129815⟩, ⟨false, 1870142062172293⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G1B1_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨123, 1024⟩, [(⟨false, 5154942379479951⟩, ⟨false, 117358481254055714⟩), (⟨false, 5670974393939400⟩, ⟨false, 116002361874853308⟩)]⟩,
      some ⟨⟨123, 1024⟩, ⟨1471, 5120⟩, [(⟨false, 31875162603872866⟩, ⟨false, 67766467631351176⟩), (⟨false, 31792037150988009⟩, ⟨false, 61663851844487889⟩)]⟩,
      some ⟨⟨1471, 5120⟩, ⟨7, 20⟩, [(⟨false, 11653214974186483⟩, ⟨false, 5991596236532428⟩), (⟨false, 10132639821027574⟩, ⟨false, 4589228345990451⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨31, 50⟩, [⟨false, 14632334119426646⟩, ⟨false, 10660754506212078⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1927, 2048⟩, [⟨false, 22520821224723122⟩, ⟨false, 19843072273285301⟩]⟩,
      some ⟨⟨1927, 2048⟩, ⟨1023, 1024⟩, [⟨false, 1885415982129815⟩, ⟨false, 1870142062172293⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G1B1_ok :
    checkSupportSubcellSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ ⟨7717, 10000⟩ ⟨17717, 20000⟩ supCol3N8To9S17G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S17G1B1_bds supCol3N8To9Sl03_a0_eq supCol3N8To9Sl03_endN_eq supCol3N8To9Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G1B1.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G1B1.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_low1 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N8To9S17G1B1.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 321017230253192939⟩, ⟨false, 321017230253192939⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N8To9S17G1B1.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G1B1.highPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G1B1.highPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_high1 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N8To9S17G1B1.highPanels)) (congrArg₂ List.append supCol3N8To9S17G1B1_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G1B1.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6308843410929241630⟩, ⟨false, 6308843410929241630⟩⟩ ⟨⟨false, 89383415703199024⟩, ⟨false, 89383415703199024⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N8To9S17G1B1.highPanels))) = []))))))))
    supCol3N8To9S17G1B1_fin

private theorem supCol3N8To9S17G1_ok :
    checkSupportHGroupSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ supCol3N8To9S17G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S17G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S17G1B0, supCol3N8To9S17G1B1] at hsc
  cases hsc with
  | head => exact supCol3N8To9S17G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N8To9S17G1B1_ok
    | tail _ hsc =>
      nomatch hsc

private theorem supCol3N8To9S17G2_head :
    checkSupportHGroupHeader ⟨7361, 4000⟩ supCol3N8To9S17G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G2B0_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩ ⟨false, 3062963527285050871⟩
      ⟨17717, 20000⟩ ⟨1, 1⟩ supCol3N8To9S17G2B0 =
      some (⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩, ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩, ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩, ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G2B0_low0 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 28122245631821385⟩, ⟨false, 176076339243583475⟩), (⟨false, 29135830475965166⟩, ⟨false, 169962897125622372⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G2B0_low1 :
    evalSupportLowChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G2B0.lowPanels =
      [some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 20477058133544581⟩, ⟨false, 13478566464475600⟩), (⟨false, 18452486609970490⟩, ⟨false, 10752759169361991⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G2B0_high0 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N8To9S17G2B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨6287, 9216⟩, [⟨false, 17211479897683351⟩, ⟨false, 12677229473017755⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G2B0_high1 :
    evalSupportHighChunk16 [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c
      ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N8To9S17G2B0.highPanels =
      [some ⟨⟨6287, 9216⟩, ⟨1023, 1024⟩, [⟨false, 23595882390658753⟩, ⟨false, 21512500636292184⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N8To9S17G2B0_fin :
    checkSupportSubcellHeaderAndFinish [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17717, 20000⟩ ⟨1, 1⟩ supCol3N8To9S17G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1257, 5120⟩, [(⟨false, 28122245631821385⟩, ⟨false, 176076339243583475⟩), (⟨false, 29135830475965166⟩, ⟨false, 169962897125622372⟩)]⟩,
      some ⟨⟨1257, 5120⟩, ⟨7, 20⟩, [(⟨false, 20477058133544581⟩, ⟨false, 13478566464475600⟩), (⟨false, 18452486609970490⟩, ⟨false, 10752759169361991⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨6287, 9216⟩, [⟨false, 17211479897683351⟩, ⟨false, 12677229473017755⟩]⟩,
      some ⟨⟨6287, 9216⟩, ⟨1023, 1024⟩, [⟨false, 23595882390658753⟩, ⟨false, 21512500636292184⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N8To9S17G2B0_ok :
    checkSupportSubcellSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ ⟨17717, 20000⟩ ⟨1, 1⟩ supCol3N8To9S17G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N8To9S17G2B0_bds supCol3N8To9Sl03_a0_eq supCol3N8To9Sl03_endN_eq supCol3N8To9Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G2B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G2B0_low0 (Eq.trans (evalSupportLowChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G2B0.lowPanels)) (congrArg₂ List.append supCol3N8To9S17G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 309944972467190850⟩, ⟨false, 309944972467190850⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S17G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N8To9S17G2B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G2B0_high0 (Eq.trans (evalSupportHighChunks_step [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N8To9S17G2B0.highPanels)) (congrArg₂ List.append supCol3N8To9S17G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ supCol3N8To9S17G2B0.c ⟨⟨false, 3062963527285050871⟩, ⟨false, 3062963527285050871⟩⟩ ⟨⟨false, 6343577890519779327⟩, ⟨false, 6343577890519779327⟩⟩ ⟨⟨false, 83323873805655769⟩, ⟨false, 83323873805655769⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N8To9S17G2B0.highPanels))) = []))))))
    supCol3N8To9S17G2B0_fin

private theorem supCol3N8To9S17G2_ok :
    checkSupportHGroupSpec [8, 9] ⟨17, 10⟩ ⟨7361, 4000⟩ ⟨19, 5⟩ ⟨767070903, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3062963527285050871⟩ supCol3N8To9S17G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N8To9S17G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N8To9S17G2B0] at hsc
  cases hsc with
  | head => exact supCol3N8To9S17G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N8To9Strip17_ok :
    checkSupportStripSpec [8, 9] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N8To9Strip17 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N8To9Strip17_head supCol3N8To9Strip17_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N8To9S17G0, supCol3N8To9S17G1, supCol3N8To9S17G2] at hgrp
  cases hgrp with
  | head => exact supCol3N8To9S17G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N8To9S17G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N8To9S17G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
