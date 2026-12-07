module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip03_dbase :
    computeStripDBaseHi supCol3N5Strip03.rhoLo supCol3N5Strip03.rhoHi supCol3N5Strip03.R
      supCol3N5Strip03.bRhoHiHi supCol3N5Strip03.bRhoLoHi supCol3N5Strip03.sRhoLo = some ⟨false, 2464157231510914866⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip03_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip03 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G0_head :
    checkSupportHGroupHeader ⟨769, 640⟩ supCol3N5S03G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G0B0_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨10403, 12500⟩ ⟨22903, 25000⟩ supCol3N5S03G0B0 =
      some (⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩, ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩, ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩, ⟨⟨false, 133169100667204085⟩, ⟨false, 133169100667204085⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c
      ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 133169100667204085⟩, ⟨false, 133169100667204085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29278182488761611⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c
      ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7416421631374110⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c
      ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G0B0.highPanels =
      [some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20892154868186184⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10403, 12500⟩ ⟨22903, 25000⟩ supCol3N5S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29278182488761611⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨183, 256⟩, [⟨false, 7416421631374110⟩]⟩,
      some ⟨⟨183, 256⟩, ⟨1023, 1024⟩, [⟨false, 20892154868186184⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G0B0_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨10403, 12500⟩ ⟨22903, 25000⟩ supCol3N5S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G0B0_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 133169100667204085⟩, ⟨false, 133169100667204085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 133169100667204085⟩, ⟨false, 133169100667204085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S03G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G0B0.highPanels)) (congrArg₂ List.append supCol3N5S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G0B0.highPanels)) (congrArg₂ List.append supCol3N5S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G0B0.c ⟨⟨false, 2441521694179589222⟩, ⟨false, 2441521694179589222⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 15381801190844590⟩, ⟨false, 15381801190844590⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G0B0.highPanels))) = []))))))
    supCol3N5S03G0B0_fin

private theorem supCol3N5S03G0_ok :
    checkSupportHGroupSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ supCol3N5S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S03G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S03G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S03G1_head :
    checkSupportHGroupHeader ⟨769, 640⟩ supCol3N5S03G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B0_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B0 =
      some (⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩, ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩, ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩, ⟨⟨false, 117760208209579598⟩, ⟨false, 117760208209579598⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c
      ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 117760208209579598⟩, ⟨false, 117760208209579598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28190541130830279⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c
      ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17233845761830631⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c
      ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11428495311767551⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28190541130830279⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17233845761830631⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11428495311767551⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B0_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G1B0_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 117760208209579598⟩, ⟨false, 117760208209579598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 117760208209579598⟩, ⟨false, 117760208209579598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S03G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B0.highPanels)) (congrArg₂ List.append supCol3N5S03G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B0.highPanels)) (congrArg₂ List.append supCol3N5S03G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B0.c ⟨⟨false, 2444746004359153298⟩, ⟨false, 2444746004359153298⟩⟩ ⟨⟨false, 2123478318868026698⟩, ⟨false, 2123478318868026698⟩⟩ ⟨⟨false, 12028109964253313⟩, ⟨false, 12028109964253313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B0.highPanels))) = []))))))
    supCol3N5S03G1B0_fin

private theorem supCol3N5S03G1B1_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B1 =
      some (⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩, ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩, ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩, ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c
      ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23817092053516672⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c
      ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4012885164259337⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c
      ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10412573840615663⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c
      ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18257545555472130⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23817092053516672⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4012885164259337⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10412573840615663⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18257545555472130⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B1_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G1B1_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 130416979664312402⟩, ⟨false, 130416979664312402⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B1.highPanels)) (congrArg₂ List.append supCol3N5S03G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B1.highPanels)) (congrArg₂ List.append supCol3N5S03G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B1.c ⟨⟨false, 2461812049605430610⟩, ⟨false, 2461812049605430610⟩⟩ ⟨⟨false, 2077647614959596554⟩, ⟨false, 2077647614959596554⟩⟩ ⟨⟨false, 14752598955608607⟩, ⟨false, 14752598955608607⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B1.highPanels))) = []))))))
    supCol3N5S03G1B1_fin

private theorem supCol3N5S03G1B2_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B2 =
      some (⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩, ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩, ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩, ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16895465694808049⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10956055023886851⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7499612176312524⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B2.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21107169924497260⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16895465694808049⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 10956055023886851⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7499612176312524⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21107169924497260⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B2_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G1B2_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 137769480873122305⟩, ⟨false, 137769480873122305⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B2.highPanels)) (congrArg₂ List.append supCol3N5S03G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B2.highPanels)) (congrArg₂ List.append supCol3N5S03G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B2.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1994154462942299897⟩, ⟨false, 1994154462942299897⟩⟩ ⟨⟨false, 16462898631179623⟩, ⟨false, 16462898631179623⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B2.highPanels))) = []))))))
    supCol3N5S03G1B2_fin

private theorem supCol3N5S03G1B3_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B3 =
      some (⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩, ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩, ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩, ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14529280677545488⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13961293580848475⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨41, 64⟩, [⟨false, 4532372873404216⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B3.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 23726800311872583⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14529280677545488⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 13961293580848475⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨41, 64⟩, [⟨false, 4532372873404216⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 23726800311872583⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B3_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G1B3_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 141619890847462663⟩, ⟨false, 141619890847462663⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B3.highPanels)) (congrArg₂ List.append supCol3N5S03G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B3.highPanels)) (congrArg₂ List.append supCol3N5S03G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B3.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1915591530014749261⟩, ⟨false, 1915591530014749261⟩⟩ ⟨⟨false, 17395974837407963⟩, ⟨false, 17395974837407963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G1B3.highPanels))) = []))))))
    supCol3N5S03G1B3_fin

private theorem supCol3N5S03G1B4_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B4 =
      some (⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩, ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩, ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩, ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4875701625449577⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20167334525363934⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S03G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3754344668101210⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3647971004593344⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G1B4.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6032857916597872⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S03G1B4.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18302861464723783⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4875701625449577⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20167334525363934⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3754344668101210⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3647971004593344⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6032857916597872⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18302861464723783⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G1B4_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨22903, 25000⟩ ⟨93709, 100000⟩ supCol3N5S03G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G1B4_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S03G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S03G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 144833129460078010⟩, ⟨false, 144833129460078010⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S03G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G1B4.highPanels)) (congrArg₂ List.append supCol3N5S03G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G1B4.highPanels)) (congrArg₂ List.append supCol3N5S03G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S03G1B4.highPanels)) (congrArg₂ List.append supCol3N5S03G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G1B4.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 1880909471083468375⟩, ⟨false, 1880909471083468375⟩⟩ ⟨⟨false, 18194330928325318⟩, ⟨false, 18194330928325318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S03G1B4.highPanels))) = []))))))))
    supCol3N5S03G1B4_fin

private theorem supCol3N5S03G1_ok :
    checkSupportHGroupSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ supCol3N5S03G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S03G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S03G1B0, supCol3N5S03G1B1, supCol3N5S03G1B2, supCol3N5S03G1B3, supCol3N5S03G1B4] at hsc
  cases hsc with
  | head => exact supCol3N5S03G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S03G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S03G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S03G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S03G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S03G2_head :
    checkSupportHGroupHeader ⟨769, 640⟩ supCol3N5S03G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G2B0_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨93709, 100000⟩ ⟨47903, 50000⟩ supCol3N5S03G2B0 =
      some (⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩, ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩, ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩, ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4865226349984466⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G2B0.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20127798963617409⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S03G2B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3771576543612636⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3750198271441048⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G2B0.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9287444166200165⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_high2 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S03G2B0.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14992465408008938⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨93709, 100000⟩ ⟨47903, 50000⟩ supCol3N5S03G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4865226349984466⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20127798963617409⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3771576543612636⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3750198271441048⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9287444166200165⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 14992465408008938⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G2B0_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨93709, 100000⟩ ⟨47903, 50000⟩ supCol3N5S03G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G2B0_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S03G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 144513647136044854⟩, ⟨false, 144513647136044854⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S03G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G2B0.highPanels)) (congrArg₂ List.append supCol3N5S03G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G2B0.highPanels)) (congrArg₂ List.append supCol3N5S03G2B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S03G2B0.highPanels)) (congrArg₂ List.append supCol3N5S03G2B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G2B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 18114150985225068⟩, ⟨false, 18114150985225068⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S03G2B0.highPanels))) = []))))))))
    supCol3N5S03G2B0_fin

private theorem supCol3N5S03G2_ok :
    checkSupportHGroupSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ supCol3N5S03G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S03G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S03G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S03G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S03G3_head :
    checkSupportHGroupHeader ⟨769, 640⟩ supCol3N5S03G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G3B0_bds :
    computeSubcellBounds ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩ ⟨false, 2464157231510914866⟩
      ⟨47903, 50000⟩ ⟨1, 1⟩ supCol3N5S03G3B0 =
      some (⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩, ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩, ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩, ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17074839831795065⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G3B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11070357360848793⟩, ⟨false, 13179532345762739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S03G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5649596211681726⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c
      ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S03G3B0.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22702739121963633⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S03G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨47903, 50000⟩ ⟨1, 1⟩ supCol3N5S03G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17074839831795065⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11070357360848793⟩, ⟨false, 13179532345762739⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5649596211681726⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22702739121963633⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S03G3B0_ok :
    checkSupportSubcellSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ ⟨47903, 50000⟩ ⟨1, 1⟩ supCol3N5S03G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S03G3B0_bds supCol3N5Sl03_a0_eq supCol3N5Sl03_endN_eq supCol3N5Sl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S03G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 139344272790337245⟩, ⟨false, 139344272790337245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S03G3B0.highPanels)) (congrArg₂ List.append supCol3N5S03G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S03G3B0.highPanels)) (congrArg₂ List.append supCol3N5S03G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ supCol3N5S03G3B0.c ⟨⟨false, 2464157231510914866⟩, ⟨false, 2464157231510914866⟩⟩ ⟨⟨false, 2124443827319503759⟩, ⟨false, 2124443827319503759⟩⟩ ⟨⟨false, 16841412257367142⟩, ⟨false, 16841412257367142⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S03G3B0.highPanels))) = []))))))
    supCol3N5S03G3B0_fin

private theorem supCol3N5S03G3_ok :
    checkSupportHGroupSpec [5] ⟨615, 512⟩ ⟨769, 640⟩ ⟨13, 5⟩ ⟨467876599, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2464157231510914866⟩ supCol3N5S03G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S03G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S03G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S03G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip03_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip03_head supCol3N5Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S03G0, supCol3N5S03G1, supCol3N5S03G2, supCol3N5S03G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S03G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S03G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S03G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S03G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
