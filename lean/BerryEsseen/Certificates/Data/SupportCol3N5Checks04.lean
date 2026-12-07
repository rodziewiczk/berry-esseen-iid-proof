module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 04)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl04_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl04_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl04_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip04_dbase :
    computeStripDBaseHi supCol3N5Strip04.rhoLo supCol3N5Strip04.rhoHi supCol3N5Strip04.R
      supCol3N5Strip04.bRhoHiHi supCol3N5Strip04.bRhoLoHi supCol3N5Strip04.sRhoLo = some ⟨false, 2464783729056518226⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip04_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip04 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G0_head :
    checkSupportHGroupHeader ⟨1539, 1280⟩ supCol3N5S04G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G0B0_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨8317, 10000⟩ ⟨18317, 20000⟩ supCol3N5S04G0B0 =
      some (⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩, ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩, ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩, ⟨⟨false, 133466584979470180⟩, ⟨false, 133466584979470180⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c
      ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 133466584979470180⟩, ⟨false, 133466584979470180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29337314316865350⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c
      ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7461707012928120⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c
      ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G0B0.highPanels =
      [some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20931634377726947⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨8317, 10000⟩ ⟨18317, 20000⟩ supCol3N5S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29337314316865350⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7461707012928120⟩]⟩,
      some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20931634377726947⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G0B0_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨8317, 10000⟩ ⟨18317, 20000⟩ supCol3N5S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G0B0_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 133466584979470180⟩, ⟨false, 133466584979470180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 133466584979470180⟩, ⟨false, 133466584979470180⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G0B0.highPanels)) (congrArg₂ List.append supCol3N5S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G0B0.highPanels)) (congrArg₂ List.append supCol3N5S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G0B0.c ⟨⟨false, 2442111125298819472⟩, ⟨false, 2442111125298819472⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 15450600266283163⟩, ⟨false, 15450600266283163⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G0B0.highPanels))) = []))))))
    supCol3N5S04G0B0_fin

private theorem supCol3N5S04G0_ok :
    checkSupportHGroupSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ supCol3N5S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S04G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S04G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S04G1_head :
    checkSupportHGroupHeader ⟨1539, 1280⟩ supCol3N5S04G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B0_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B0 =
      some (⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩, ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩, ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩, ⟨⟨false, 118024341699468455⟩, ⟨false, 118024341699468455⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c
      ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 118024341699468455⟩, ⟨false, 118024341699468455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28246367615035272⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c
      ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17286254510694885⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c
      ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11444922482426254⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28246367615035272⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17286254510694885⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11444922482426254⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B0_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B0_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 118024341699468455⟩, ⟨false, 118024341699468455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 118024341699468455⟩, ⟨false, 118024341699468455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S04G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B0.highPanels)) (congrArg₂ List.append supCol3N5S04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B0.highPanels)) (congrArg₂ List.append supCol3N5S04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B0.c ⟨⟨false, 2445484580319983783⟩, ⟨false, 2445484580319983783⟩⟩ ⟨⟨false, 2127128661002991072⟩, ⟨false, 2127128661002991072⟩⟩ ⟨⟨false, 12082128035544808⟩, ⟨false, 12082128035544808⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B0.highPanels))) = []))))))
    supCol3N5S04G1B0_fin

private theorem supCol3N5S04G1B1_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B1 =
      some (⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩, ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩, ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩, ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c
      ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23863697867898292⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c
      ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4021482577994483⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c
      ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10460596627665225⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c
      ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18297321141157240⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23863697867898292⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4021482577994483⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10460596627665225⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18297321141157240⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B1_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B1_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 130704984864307050⟩, ⟨false, 130704984864307050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B1.highPanels)) (congrArg₂ List.append supCol3N5S04G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B1.highPanels)) (congrArg₂ List.append supCol3N5S04G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B1.c ⟨⟨false, 2462615697033989598⟩, ⟨false, 2462615697033989598⟩⟩ ⟨⟨false, 2081252562478400234⟩, ⟨false, 2081252562478400234⟩⟩ ⟨⟨false, 14817828447223221⟩, ⟨false, 14817828447223221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B1.highPanels))) = []))))))
    supCol3N5S04G1B1_fin

private theorem supCol3N5S04G1B2_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B2 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩, ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩, ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16929199309193050⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11209123900839316⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7415090541633463⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B2.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21147774115412517⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16929199309193050⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11209123900839316⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7415090541633463⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21147774115412517⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B2_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B2_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 138070491676675966⟩, ⟨false, 138070491676675966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B2.highPanels)) (congrArg₂ List.append supCol3N5S04G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B2.highPanels)) (congrArg₂ List.append supCol3N5S04G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1997561595692748989⟩, ⟨false, 1997561595692748989⟩⟩ ⟨⟨false, 16534916380399895⟩, ⟨false, 16534916380399895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B2.highPanels))) = []))))))
    supCol3N5S04G1B2_fin

private theorem supCol3N5S04G1B3_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B3 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩, ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩, ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14558536894670785⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13987725136421410⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4470861006854014⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B3.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23815680781367268⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14558536894670785⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13987725136421410⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4470861006854014⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23815680781367268⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B3_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B3_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 141927418179537745⟩, ⟨false, 141927418179537745⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B3.highPanels)) (congrArg₂ List.append supCol3N5S04G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B3.highPanels)) (congrArg₂ List.append supCol3N5S04G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1918720224854196307⟩, ⟨false, 1918720224854196307⟩⟩ ⟨⟨false, 17471607521084791⟩, ⟨false, 17471607521084791⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G1B3.highPanels))) = []))))))
    supCol3N5S04G1B3_fin

private theorem supCol3N5S04G1B4_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B4 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩, ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩, ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6928470907512438⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21362077255448884⟩, ⟨false, 44953141926234012⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G1B4.lowPanels =
      [some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 399634105577644⟩, ⟨false, 280911582160050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3723516439285458⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20993560097377445⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G1B4.highPanels =
      [some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3438021249705328⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6928470907512438⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨36313, 102400⟩, [(⟨false, 21362077255448884⟩, ⟨false, 44953141926234012⟩)]⟩,
      some ⟨⟨36313, 102400⟩, ⟨9, 25⟩, [(⟨false, 399634105577644⟩, ⟨false, 280911582160050⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3723516439285458⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6595, 7168⟩, [⟨false, 20993560097377445⟩]⟩,
      some ⟨⟨6595, 7168⟩, ⟨1023, 1024⟩, [⟨false, 3438021249705328⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B4_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B4_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 143890095470308121⟩, ⟨false, 143890095470308121⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B4.highPanels)) (congrArg₂ List.append supCol3N5S04G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B4.highPanels)) (congrArg₂ List.append supCol3N5S04G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G1B4.highPanels)) (congrArg₂ List.append supCol3N5S04G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1868948207876460184⟩, ⟨false, 1868948207876460184⟩⟩ ⟨⟨false, 17958169304435599⟩, ⟨false, 17958169304435599⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G1B4.highPanels))) = []))))))))
    supCol3N5S04G1B4_fin

private theorem supCol3N5S04G1B5_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B5 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩, ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩, ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4558793033872387⟩, ⟨false, 132165816667896046⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B5.lowPanels =
      [some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19615631861599242⟩, ⟨false, 56325042399357080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G1B5.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3903263432688646⟩, ⟨false, 3447852258154799⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G1B5.highPanels =
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3920658533497400⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G1B5.highPanels =
      [some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3687715663348995⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G1B5.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20975334407725429⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨361, 2560⟩, [(⟨false, 4558793033872387⟩, ⟨false, 132165816667896046⟩)]⟩,
      some ⟨⟨361, 2560⟩, ⟨789, 2560⟩, [(⟨false, 19615631861599242⟩, ⟨false, 56325042399357080⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 3903263432688646⟩, ⟨false, 3447852258154799⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨221, 400⟩, [⟨false, 3920658533497400⟩]⟩,
      some ⟨⟨221, 400⟩, ⟨369, 512⟩, [⟨false, 3687715663348995⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 20975334407725429⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G1B5_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨18317, 20000⟩ ⟨74951, 80000⟩ supCol3N5S04G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G1B5_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 145128951033220263⟩, ⟨false, 145128951033220263⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G1B5.highPanels)) (congrArg₂ List.append supCol3N5S04G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G1B5.highPanels)) (congrArg₂ List.append supCol3N5S04G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G1B5.highPanels)) (congrArg₂ List.append supCol3N5S04G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G1B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1849148975831288172⟩, ⟨false, 1849148975831288172⟩⟩ ⟨⟨false, 18268730649781098⟩, ⟨false, 18268730649781098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G1B5.highPanels))) = []))))))))
    supCol3N5S04G1B5_fin

private theorem supCol3N5S04G1_ok :
    checkSupportHGroupSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ supCol3N5S04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S04G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S04G1B0, supCol3N5S04G1B1, supCol3N5S04G1B2, supCol3N5S04G1B3, supCol3N5S04G1B4, supCol3N5S04G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S04G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S04G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S04G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S04G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S04G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S04G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S04G2_head :
    checkSupportHGroupHeader ⟨1539, 1280⟩ supCol3N5S04G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B0_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B0 =
      some (⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩, ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩, ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩, ⟨⟨false, 121312716873642442⟩, ⟨false, 121312716873642442⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c
      ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 121312716873642442⟩, ⟨false, 121312716873642442⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27961836071293979⟩, ⟨false, 191545897813061917⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c
      ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13827800172132142⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c
      ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B0.highPanels =
      [some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15224119453557761⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 27961836071293979⟩, ⟨false, 191545897813061917⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1429, 1792⟩, [⟨false, 13827800172132142⟩]⟩,
      some ⟨⟨1429, 1792⟩, ⟨1023, 1024⟩, [⟨false, 15224119453557761⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B0_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B0_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 121312716873642442⟩, ⟨false, 121312716873642442⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 121312716873642442⟩, ⟨false, 121312716873642442⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S04G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B0.highPanels)) (congrArg₂ List.append supCol3N5S04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B0.highPanels)) (congrArg₂ List.append supCol3N5S04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B0.c ⟨⟨false, 2441065849781789900⟩, ⟨false, 2441065849781789900⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 12764767780338210⟩, ⟨false, 12764767780338210⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B0.highPanels))) = []))))))
    supCol3N5S04G2B0_fin

private theorem supCol3N5S04G2B1_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B1 =
      some (⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩, ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩, ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩, ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c
      ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21791299621816575⟩, ⟨false, 187052602981203707⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c
      ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B1.lowPanels =
      [some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6272291333431754⟩, ⟨false, 5570453144115602⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c
      ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8037677706318257⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c
      ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B1.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20501464571431877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 21791299621816575⟩, ⟨false, 187052602981203707⟩)]⟩,
      some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 6272291333431754⟩, ⟨false, 5570453144115602⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨185, 256⟩, [⟨false, 8037677706318257⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 20501464571431877⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B1_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B1_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 133055250405175614⟩, ⟨false, 133055250405175614⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B1.highPanels)) (congrArg₂ List.append supCol3N5S04G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B1.highPanels)) (congrArg₂ List.append supCol3N5S04G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B1.c ⟨⟨false, 2457817972117248404⟩, ⟨false, 2457817972117248404⟩⟩ ⟨⟨false, 2108957442304794698⟩, ⟨false, 2108957442304794698⟩⟩ ⟨⟨false, 15355511706255363⟩, ⟨false, 15355511706255363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B1.highPanels))) = []))))))
    supCol3N5S04G2B1_fin

private theorem supCol3N5S04G2B2_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B2 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩, ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩, ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17141226875433025⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11228503936428828⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5678166751065587⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B2.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22750403595991602⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17141226875433025⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11228503936428828⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5678166751065587⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22750403595991602⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B2_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B2_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 139931455761658317⟩, ⟨false, 139931455761658317⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B2.highPanels)) (congrArg₂ List.append supCol3N5S04G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B2.highPanels)) (congrArg₂ List.append supCol3N5S04G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B2.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2035130045254617601⟩, ⟨false, 2035130045254617601⟩⟩ ⟨⟨false, 16983647397794103⟩, ⟨false, 16983647397794103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B2.highPanels))) = []))))))
    supCol3N5S04G2B2_fin

private theorem supCol3N5S04G2B3_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B3 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩, ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩, ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6912493842245020⟩, ⟨false, 147259447956021705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B3.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21746918320476542⟩, ⟨false, 45236822269319481⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3852797241535712⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B3.highPanels =
      [some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23405431864842017⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B3.highPanels =
      [some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 930209185429143⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6912493842245020⟩, ⟨false, 147259447956021705⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 21746918320476542⟩, ⟨false, 45236822269319481⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 3852797241535712⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨3439, 3584⟩, [⟨false, 23405431864842017⟩]⟩,
      some ⟨⟨3439, 3584⟩, ⟨1023, 1024⟩, [⟨false, 930209185429143⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B3_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B3_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 143546607937284966⟩, ⟨false, 143546607937284966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G2B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B3.highPanels)) (congrArg₂ List.append supCol3N5S04G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B3.highPanels)) (congrArg₂ List.append supCol3N5S04G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B3.highPanels)) (congrArg₂ List.append supCol3N5S04G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B3.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1963873544277609203⟩, ⟨false, 1963873544277609203⟩⟩ ⟨⟨false, 17872533878468373⟩, ⟨false, 17872533878468373⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B3.highPanels))) = []))))))))
    supCol3N5S04G2B3_fin

private theorem supCol3N5S04G2B4_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B4 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩, ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩, ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4863577758257894⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20120769422198769⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3749863759179505⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3759556440117965⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨1763, 2048⟩, [⟨false, 15340206150374217⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B4.highPanels =
      [some ⟨⟨1763, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9031142337447867⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4863577758257894⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20120769422198769⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3749863759179505⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3759556440117965⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨1763, 2048⟩, [⟨false, 15340206150374217⟩]⟩,
      some ⟨⟨1763, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9031142337447867⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B4_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B4_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 144465505403847296⟩, ⟨false, 144465505403847296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B4.highPanels)) (congrArg₂ List.append supCol3N5S04G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B4.highPanels)) (congrArg₂ List.append supCol3N5S04G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B4.highPanels)) (congrArg₂ List.append supCol3N5S04G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B4.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1911616503274336264⟩, ⟨false, 1911616503274336264⟩⟩ ⟨⟨false, 18102084286046795⟩, ⟨false, 18102084286046795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B4.highPanels))) = []))))))))
    supCol3N5S04G2B4_fin

private theorem supCol3N5S04G2B5_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B5 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩, ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩, ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4874603031250463⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20162761653049431⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_low2 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3756563918618056⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3767170116877127⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B5.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7546995992404807⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B5.highPanels =
      [some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16759205892464835⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4874603031250463⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20162761653049431⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3756563918618056⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3767170116877127⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨11209, 14336⟩, [⟨false, 7546995992404807⟩]⟩,
      some ⟨⟨11209, 14336⟩, ⟨1023, 1024⟩, [⟨false, 16759205892464835⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B5_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B5_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B5.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B5.highPanels)) (congrArg₂ List.append supCol3N5S04G2B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B5.highPanels)) (congrArg₂ List.append supCol3N5S04G2B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B5.highPanels)) (congrArg₂ List.append supCol3N5S04G2B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B5.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1902748568869809255⟩, ⟨false, 1902748568869809255⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B5.highPanels))) = []))))))))
    supCol3N5S04G2B5_fin

private theorem supCol3N5S04G2B6_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B6 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩, ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩, ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4874603030973847⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20162761653049431⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_low2 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B6.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3756297011726106⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G2B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3660093692029969⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G2B6.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6060117722390403⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_high2 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S04G2B6.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18349182083293309⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G2B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4874603030973847⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20162761653049431⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3756297011726106⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3660093692029969⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6060117722390403⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18349182083293309⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G2B6_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨74951, 80000⟩ ⟨30317, 32000⟩ supCol3N5S04G2B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G2B6_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B6.lowPanels)) (congrArg₂ List.append supCol3N5S04G2B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 144801757826951992⟩, ⟨false, 144801757826951992⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G2B6.highPanels)) (congrArg₂ List.append supCol3N5S04G2B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G2B6.highPanels)) (congrArg₂ List.append supCol3N5S04G2B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S04G2B6.highPanels)) (congrArg₂ List.append supCol3N5S04G2B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G2B6.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 1900811006731633890⟩, ⟨false, 1900811006731633890⟩⟩ ⟨⟨false, 18186449802517397⟩, ⟨false, 18186449802517397⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S04G2B6.highPanels))) = []))))))))
    supCol3N5S04G2B6_fin

private theorem supCol3N5S04G2_ok :
    checkSupportHGroupSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ supCol3N5S04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S04G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S04G2B0, supCol3N5S04G2B1, supCol3N5S04G2B2, supCol3N5S04G2B3, supCol3N5S04G2B4, supCol3N5S04G2B5, supCol3N5S04G2B6] at hsc
  cases hsc with
  | head => exact supCol3N5S04G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S04G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S04G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S04G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S04G2B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S04G2B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S04G2B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N5S04G3_head :
    checkSupportHGroupHeader ⟨1539, 1280⟩ supCol3N5S04G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G3B0_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨30317, 32000⟩ ⟨38317, 40000⟩ supCol3N5S04G3B0 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩, ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩, ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11833797838882550⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G3B0.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16757295284391488⟩, ⟨false, 25845572257478986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4104939439216080⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G3B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24145916525116232⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨30317, 32000⟩ ⟨38317, 40000⟩ supCol3N5S04G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11833797838882550⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16757295284391488⟩, ⟨false, 25845572257478986⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4104939439216080⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24145916525116232⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G3B0_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨30317, 32000⟩ ⟨38317, 40000⟩ supCol3N5S04G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G3B0_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 142252310678518865⟩, ⟨false, 142252310678518865⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G3B0.highPanels)) (congrArg₂ List.append supCol3N5S04G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G3B0.highPanels)) (congrArg₂ List.append supCol3N5S04G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G3B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 17551689176166726⟩, ⟨false, 17551689176166726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G3B0.highPanels))) = []))))))
    supCol3N5S04G3B0_fin

private theorem supCol3N5S04G3_ok :
    checkSupportHGroupSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ supCol3N5S04G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S04G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S04G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S04G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S04G4_head :
    checkSupportHGroupHeader ⟨1539, 1280⟩ supCol3N5S04G4 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G4B0_bds :
    computeSubcellBounds ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩ ⟨false, 2464783729056518226⟩
      ⟨38317, 40000⟩ ⟨1, 1⟩ supCol3N5S04G4B0 =
      some (⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩, ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩, ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩, ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G4B0_low0 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17106534033245372⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G4B0_low1 :
    evalSupportLowChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G4B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11209522314017862⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G4B0_high0 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S04G4B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5669870064679609⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G4B0_high1 :
    evalSupportHighChunk16 [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c
      ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S04G4B0.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22750403595991602⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S04G4B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨38317, 40000⟩ ⟨1, 1⟩ supCol3N5S04G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17106534033245372⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11209522314017862⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5669870064679609⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22750403595991602⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S04G4B0_ok :
    checkSupportSubcellSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ ⟨38317, 40000⟩ ⟨1, 1⟩ supCol3N5S04G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S04G4B0_bds supCol3N5Sl04_a0_eq supCol3N5Sl04_endN_eq supCol3N5Sl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G4B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G4B0.lowPanels)) (congrArg₂ List.append supCol3N5S04G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 139627075070282766⟩, ⟨false, 139627075070282766⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S04G4B0.highPanels)) (congrArg₂ List.append supCol3N5S04G4B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S04G4B0.highPanels)) (congrArg₂ List.append supCol3N5S04G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ supCol3N5S04G4B0.c ⟨⟨false, 2464783729056518226⟩, ⟨false, 2464783729056518226⟩⟩ ⟨⟨false, 2128209417717614831⟩, ⟨false, 2128209417717614831⟩⟩ ⟨⟨false, 16909841662924428⟩, ⟨false, 16909841662924428⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S04G4B0.highPanels))) = []))))))
    supCol3N5S04G4B0_fin

private theorem supCol3N5S04G4_ok :
    checkSupportHGroupSpec [5] ⟨769, 640⟩ ⟨1539, 1280⟩ ⟨13, 5⟩ ⟨233878837, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464783729056518226⟩ supCol3N5S04G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S04G4_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S04G4B0] at hsc
  cases hsc with
  | head => exact supCol3N5S04G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip04_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip04_head supCol3N5Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S04G0, supCol3N5S04G1, supCol3N5S04G2, supCol3N5S04G3, supCol3N5S04G4] at hgrp
  cases hgrp with
  | head => exact supCol3N5S04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S04G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S04G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supCol3N5S04G4_ok
          | tail _ hgrp =>
            nomatch hgrp

end BerryEsseen
